#!/usr/bin/env python3
"""Count the instructions of benchmark processes under Cachegrind and write them as JSON.

Each (variant, n) cell is one process, `bench VARIANT N 1`, run under
`valgrind --tool=cachegrind --cache-sim=no`. With the cache simulation off the only event is
`Ir`: the instructions the process executes in user space, from the loader to exit. That is the
quantity the regression gate compares, for three reasons:

- It repeats, nearly. The same binary in the same environment gives nearly the same count; it
  does not depend on load or on where ASLR put the code (the bimodality in
  docs/slotmap/benchmarks.md moves cycles, not instructions). Two things move it from process
  to process. mimalloc purges freed memory on a timer, which costs tens of thousands of
  instructions that depend on the host's speed; MIMALLOC_PURGE_DELAY=-1 below turns that off.
  And Lean's runtime seeds `IO.stdGenRef` from 8 random bytes at startup: a seed of 2^63 or
  more is a bignum, and GMP runs, a few thousand instructions in about half the processes.
- It needs no hardware counters. GitHub-hosted runners expose no PMU, so `perf stat -e
  instructions:u` cannot count there; Cachegrind counts by instrumenting the code.
- It does not depend on which host CPU the runner landed on. On any host with AVX2, Valgrind
  answers CPUID with one fixed model (VEX's `amd64g_dirtyhelper_CPUID_avx2`), so glibc's
  ifunc choices (memcpy, memset) are the same on every runner.

Cachegrind's `Ir` is not `perf stat`'s `instructions:u`: it counts from the dynamic loader on and
can count a `rep`-prefixed string instruction once per iteration where the PMU counts it once. Compare a count from here only with
another count from here, in the same runner image.

Every process runs under `timeout`. A lost in-place update (reset/reuse) can make the ring
quadratic, and under Valgrind that would never finish; a timeout is reported as a failure.

Usage:
  scripts/ci/bench_ir.py --variants "gen-proof arrayidx" --ns "125000 1000000" --out ir.json
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import tempfile

CHECKSUM = re.compile(r"\(checksum (\d+)\)")


def sh(cmd):
    """First line of a command's output, or None when it is not there."""
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=30).stdout
        return out.strip().splitlines()[0] if out.strip() else None
    except (OSError, subprocess.SubprocessError):
        return None


def cpu_model():
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return None


def environment(toolchain_file):
    toolchain = None
    if os.path.exists(toolchain_file):
        with open(toolchain_file) as f:
            toolchain = f.read().strip()
    os_name = None
    if os.path.exists("/etc/os-release"):
        with open("/etc/os-release") as f:
            for line in f:
                if line.startswith("PRETTY_NAME="):
                    os_name = line.split("=", 1)[1].strip().strip('"')
    return {
        "valgrind": sh(["valgrind", "--version"]),
        "glibc": sh(["ldd", "--version"]),
        "os": os_name,
        # Set by GitHub-hosted runners; absent elsewhere.
        "runner_image": " ".join(filter(None, [os.environ.get("ImageOS"),
                                               os.environ.get("ImageVersion")])) or None,
        "host_cpu": cpu_model(),
        "lean_toolchain": toolchain,
    }


def run_cell(bench, variant, n, timeout, tmpdir):
    out = os.path.join(tmpdir, f"cachegrind.{variant}.{n}.out")
    # A fixed, minimal environment: the loader and libc read the environment and argv, and the
    # runner's differs from run to run (GITHUB_REF, GITHUB_RUN_ID, ...). Only a few hundred
    # instructions, but there is no reason to count them.
    # MIMALLOC_PURGE_DELAY=-1: Lean's allocator (mimalloc) returns freed memory to the OS after
    # a delay in milliseconds, so how often it purges, and re-zeroes what it purged, depends on
    # how fast the host runs under Valgrind: tens of thousands of instructions that differ from
    # process to process and with the CPU model. Never purging takes the clock out of the count.
    cmd = ["timeout", "-k", "10", str(timeout),
           "env", "-i", "PATH=/usr/bin:/bin", "LC_ALL=C", "MIMALLOC_PURGE_DELAY=-1",
           "valgrind", "--tool=cachegrind", "--cache-sim=no", "--branch-sim=no",
           f"--cachegrind-out-file={out}", bench, variant, str(n), "1"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    cell = {"variant": variant, "n": n}
    if p.returncode in (124, 137):
        cell["error"] = f"timeout after {timeout} s"
        return cell
    if p.returncode != 0:
        # The program's own last words, without Valgrind's `==pid==` lines.
        lines = [l for l in (p.stderr + p.stdout).splitlines()
                 if l.strip() and not l.startswith("==")]
        cell["error"] = f"exit {p.returncode}: " + "; ".join(lines[-2:]).replace("|", "/")
        return cell
    m = CHECKSUM.search(p.stdout)
    cell["checksum"] = m.group(1) if m else None
    try:
        with open(out) as f:
            for line in f:
                if line.startswith("summary:"):
                    cell["ir"] = int(line.split()[1])
    except OSError as e:
        cell["error"] = f"no cachegrind output: {e}"
        return cell
    if "ir" not in cell:
        cell["error"] = "no summary line in the cachegrind output"
    return cell


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--bench", default=".lake/build/bin/bench")
    ap.add_argument("--variants", required=True, help="space-separated")
    ap.add_argument("--ns", required=True, help="space-separated")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1,
                    help="processes at once; the counts do not depend on it")
    ap.add_argument("--timeout", type=int, default=600, help="seconds per process")
    ap.add_argument("--toolchain-file", default="lean-toolchain")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()

    if not os.access(a.bench, os.X_OK):
        sys.exit(f"not executable: {a.bench} (run `lake build` first)")

    cells = [(v, int(n)) for v in a.variants.split() for n in a.ns.split()]
    results, failed = {}, []
    with tempfile.TemporaryDirectory() as tmp, cf.ThreadPoolExecutor(a.jobs) as pool:
        futs = [pool.submit(run_cell, a.bench, v, n, a.timeout, tmp) for v, n in cells]
        for fut in cf.as_completed(futs):
            c = fut.result()
            entry = {k: c[k] for k in ("ir", "checksum", "error") if k in c}
            results.setdefault(c["variant"], {})[str(c["n"])] = entry
            if "error" in c:
                failed.append(c)
                print(f"::error title=bench {c['variant']} n={c['n']}::{c['error']}")
            else:
                print(f"{c['variant']:>12} n={c['n']:<8} Ir {c['ir']:>16,}  checksum {c['checksum']}")

    doc = {
        "schema": 1,
        "instrument": {
            "tool": "cachegrind --cache-sim=no",
            "event": "Ir",
            "scope": "whole process, user space, one repetition per process",
        },
        "env": environment(a.toolchain_file),
        "commit": os.environ.get("GITHUB_SHA"),
        "results": results,
    }
    with open(a.out, "w") as f:
        json.dump(doc, f, indent=2, sort_keys=True)
        f.write("\n")
    if failed:
        sys.exit(f"{len(failed)} of {len(cells)} processes failed")


if __name__ == "__main__":
    main()
