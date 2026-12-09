#!/usr/bin/env python3
"""Time benchmark processes natively on whatever machine this is, and write the samples as JSON.

This is the timing half of the public results. On a GitHub-hosted runner there are no hardware
counters, so there are no cycles; what can be measured is time:

- `cpu_ms`: user + system CPU time of the whole process, from getrusage. This is the closest thing
  to `perf stat`'s `task-clock`, which is the `ms` column of the table measured on the
  maintainer's machine.
- `phase_ms`: the `total` the benchmark prints itself, build + bump + sum + free, which leaves
  out starting the process and Lean's module initialization.
- `wall_ms`: wall-clock time around the process, for reference.

How it is shaped, following scripts/bench-cycles.sh: one repetition per process, many processes,
the order inside a round shuffled so that drift over the sweep does not land on one cell, and a
distribution reported rather than a minimum (the code layout a process gets is part of its cost;
see the note on bimodality in docs/slotmap/benchmarks.md). Ratios are taken inside a round,
between processes that ran seconds apart on the same VM, and then summarized over rounds.

Every process runs under `timeout`; a timeout is a failure (a quadratic ring never finishes).

Usage:
  scripts/ci/bench_time.py --variants "arrayidx gen-proof" --ns "1000000" --rounds 40 --out t.json
"""
import argparse
import json
import os
import random
import re
import resource
import shutil
import subprocess
import sys
import time

TOTAL = re.compile(r"total ([0-9.]+) ms(?:\s+build ([0-9.]+)\s+bump ([0-9.]+)\s+sum ([0-9.]+)"
                   r"\s+free ([0-9.]+))?")


def cpu_info():
    model, n = None, 0
    with open("/proc/cpuinfo") as f:
        for line in f:
            if line.startswith("model name"):
                model = model or line.split(":", 1)[1].strip()
                n += 1
    return {"host_cpu": model, "vcpus": n,
            "runner_image": " ".join(filter(None, [os.environ.get("ImageOS"),
                                                   os.environ.get("ImageVersion")])) or None}


def one(bench, variant, n, timeout, pin):
    cmd = ["timeout", "-k", "5", str(timeout)] + pin + [bench, variant, str(n), "1"]
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.perf_counter_ns()
    p = subprocess.run(cmd, capture_output=True, text=True)
    t1 = time.perf_counter_ns()
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    s = {"variant": variant, "n": n}
    if p.returncode in (124, 137):
        s["error"] = f"timeout after {timeout} s"
        return s
    if p.returncode != 0:
        s["error"] = f"exit {p.returncode}"
        return s
    m = TOTAL.search(p.stdout)
    if not m:
        s["error"] = "no timing line in the output"
        return s
    s["phase_ms"] = float(m.group(1))
    if m.group(2):
        s["phases_ms"] = [float(m.group(i)) for i in range(2, 6)]
    s["cpu_ms"] = 1000 * ((r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime))
    s["wall_ms"] = (t1 - t0) / 1e6
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench", default=".lake/build/bin/bench")
    ap.add_argument("--variants", required=True)
    ap.add_argument("--ns", required=True)
    ap.add_argument("--rounds", type=int, default=40)
    ap.add_argument("--timeout", type=int, default=120, help="seconds per process")
    ap.add_argument("--cpu", default="1", help="core to pin to with taskset; '' for none")
    ap.add_argument("--seed", type=int, default=0, help="for the order inside each round")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()

    if not os.access(a.bench, os.X_OK):
        sys.exit(f"not executable: {a.bench}")
    pin = ["taskset", "-c", a.cpu] if a.cpu and shutil.which("taskset") else []
    cells = [(v, int(n)) for v in a.variants.split() for n in a.ns.split()]

    # One untimed process first, so the first timed one does not pay for the page cache
    # loading a 130 MB executable.
    one(a.bench, cells[0][0], cells[0][1], a.timeout, pin)

    samples, failed = [], 0
    rng = random.Random(a.seed)
    for r in range(a.rounds):
        order = cells[:]
        rng.shuffle(order)
        for v, n in order:
            s = one(a.bench, v, n, a.timeout, pin)
            s["round"] = r
            samples.append(s)
            if "error" in s:
                failed += 1
                print(f"::error title=bench {v} n={n}::{s['error']}")
        print(f"round {r + 1}/{a.rounds}", file=sys.stderr)

    doc = {"schema": 1, "env": cpu_info(), "commit": os.environ.get("GITHUB_SHA"),
           "pinned": bool(pin), "rounds": a.rounds, "samples": samples}
    with open(a.out, "w") as f:
        json.dump(doc, f, indent=1)
    if failed:
        sys.exit(f"{failed} processes failed")


if __name__ == "__main__":
    main()
