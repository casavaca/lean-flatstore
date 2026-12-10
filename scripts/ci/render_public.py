#!/usr/bin/env python3
"""Render the public benchmark table from bench_ir.py's and bench_time.py's JSON.

The table follows the conventions of docs/slotmap/benchmarks.md: the five published rows in
order of cost, a column relative to `arrayidx` (the `Array` `for` row), ratios given in both
directions, and the time columns said to be what they are: one run on a shared VM whose CPU
model is printed above them.

Instructions repeat to 10^-5 (see bench_ir.py) and are given as a number. Time is given as a median with the 10th and
90th percentiles over the processes, and each ratio as the median and the same percentiles of
the ratios taken inside each round. A percentage is rounded to a whole number: the spread
printed beside it is the reason.
"""
import argparse
import json
import statistics as st
import sys
from collections import defaultdict

ROWS = [  # (variant, label), in the order of the published table
    ("arrayidx2", "`Array` + index, loops optimized by hand"),
    ("arrayidx", "`Array` + index, `for` loops"),
    ("gen-proof", "FlatStore"),
    ("own-gen", "FlatStore, schema with an own field"),
    ("hashmap", "`Std.HashMap`, `for` loops"),
]
CONTROL = "arrayidx"
PAIRS = [  # (a, b): "a takes N% of b's", and the reverse
    ("gen-proof", "arrayidx"),
    ("gen-proof", "hashmap"),
    ("own-gen", "hashmap"),
    ("own-gen", "arrayidx"),
    ("own-gen", "gen-proof"),
    ("arrayidx2", "arrayidx"),
]
LABEL = dict(ROWS)


def q(xs, p):
    """Percentile by linear interpolation; enough for 40 samples."""
    xs = sorted(xs)
    if not xs:
        return float("nan")
    k = (len(xs) - 1) * p
    i = int(k)
    return xs[i] if i + 1 >= len(xs) else xs[i] + (xs[i + 1] - xs[i]) * (k - i)


def sup(n):
    return {125000: "125000", 1000000: "10⁶", 2000000: "2·10⁶"}.get(n, str(n))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ir", required=True)
    ap.add_argument("--time", required=True)
    ap.add_argument("--n", type=int, default=1000000, help="the n of the headline table")
    ap.add_argument("--run-url", default="")
    ap.add_argument("--date", default="")
    a = ap.parse_args()

    ir_doc = json.load(open(a.ir))
    t_doc = json.load(open(a.time))
    ir = {(v, int(n)): e.get("ir") for v, by in ir_doc["results"].items() for n, e in by.items()}

    by_cell = defaultdict(list)            # (v, n) -> samples
    by_round = defaultdict(dict)           # (n, round) -> v -> cpu_ms
    for s in t_doc["samples"]:
        if "error" in s:
            continue
        by_cell[(s["variant"], s["n"])].append(s)
        by_round[(s["n"], s["round"])][s["variant"]] = s["cpu_ms"]
    ns = sorted({n for _, n in by_cell} | {n for _, n in ir})

    def ratios(x, y, n):
        """x's cpu_ms over y's, one ratio per round in which both ran."""
        return [r[x] / r[y] for (m, _), r in by_round.items() if m == n and x in r and y in r]

    env = t_doc["env"]
    out = []
    w = out.append
    w("# FlatStore benchmarks on a GitHub-hosted runner\n")
    w(f"Measured {a.date or '(date)'} at commit `{(ir_doc.get('commit') or '')[:12]}`"
      + (f", [run]({a.run_url})" if a.run_url else "") + ".  ")
    w(f"Machine: **{env.get('host_cpu')}**, {env.get('vcpus')} vCPUs, image "
      f"`{env.get('runner_image')}`; Lean `{ir_doc['env'].get('lean_toolchain')}`.\n")
    w("Two kinds of number. **Instructions** are counted by Cachegrind (`Ir`, whole process) and "
      "repeat: the same commit in the same runner image gives the same count to within 10⁻⁵, "
      "whichever CPU the runner landed on, so they are given to three decimals. **Time** is CPU time "
      "(user + system) of the whole process on a shared virtual machine, one process per sample, "
      f"{t_doc['rounds']} rounds with the order shuffled in each. It is one run on one machine: "
      "runs land on different CPU models, so read the ratios, measured inside each round, and "
      "not the milliseconds across runs. There are no cycles here: the runner exposes no "
      "hardware counters. The cycles table measured on a fixed machine is in "
      "[`docs/slotmap/benchmarks.md`]"
      "(https://github.com/casavaca/lean-flatstore/blob/main/docs/slotmap/benchmarks.md).\n")

    n = a.n
    w(f"## n = {sup(n)}, whole ring\n")
    w("| | variant | instructions ×10⁹ | instructions, of `arrayidx` | CPU ms, median (p10–p90) "
      "| time, of `arrayidx`, median (p10–p90) |")
    w("|---|---|---|---|---|---|")
    for v, label in ROWS:
        i = ir.get((v, n))
        ic = ir.get((CONTROL, n))
        ss = [s["cpu_ms"] for s in by_cell.get((v, n), [])]
        rs = ratios(v, CONTROL, n)
        w(f"| {label} | `{v}` | {f'{i / 1e9:.3f}' if i else '—'} "
          f"| {f'{100 * i / ic:.0f}%' if i and ic else '—'} "
          f"| {f'{st.median(ss):.0f} ({q(ss, .1):.0f}–{q(ss, .9):.0f}), N={len(ss)}' if ss else '—'} "
          f"| {f'{100 * st.median(rs):.0f}% ({100 * q(rs, .1):.0f}–{100 * q(rs, .9):.0f}%)' if rs else '—'} |")

    w("\n## Ratios, both directions\n")
    w(f"At n = {sup(n)}. Instructions repeat to 10⁻⁵; time is the median of the per-round ratios, "
      "with the 10th to 90th percentile.\n")
    w("| | instructions: takes of the other's | the other takes of its | time: takes of the "
      "other's | the other takes of its |")
    w("|---|---|---|---|---|")
    for x, y in PAIRS:
        ix, iy = ir.get((x, n)), ir.get((y, n))
        rs = ratios(x, y, n)
        inv = [1 / r for r in rs]
        w(f"| {LABEL[x]}, of {LABEL[y]} "
          f"| {f'{100 * ix / iy:.0f}%' if ix and iy else '—'} "
          f"| {f'{100 * iy / ix:.0f}%' if ix and iy else '—'} "
          f"| {f'{100 * st.median(rs):.0f}% ({100 * q(rs, .1):.0f}–{100 * q(rs, .9):.0f}%)' if rs else '—'} "
          f"| {f'{100 * st.median(inv):.0f}% ({100 * q(inv, .1):.0f}–{100 * q(inv, .9):.0f}%)' if inv else '—'} |")

    w("\n## Over n\n")
    w("The share of the other row's time, median of the per-round ratios; instructions beside it.\n")
    w("| | " + " | ".join(f"n = {sup(m)}" for m in ns) + " |")
    w("|---|" + "---|" * len(ns))
    for x, y in PAIRS[:4]:
        row = []
        for m in ns:
            rs = ratios(x, y, m)
            ix, iy = ir.get((x, m)), ir.get((y, m))
            t = f"{100 * st.median(rs):.0f}%" if rs else "—"
            i = f"{100 * ix / iy:.0f}%" if ix and iy else "—"
            row.append(f"time {t}, instr. {i}")
        w(f"| {LABEL[x]}, of {LABEL[y]} | " + " | ".join(row) + " |")

    w("\n## Instructions at every n\n")
    w("| variant | " + " | ".join(f"n = {sup(m)}, ×10⁹" for m in ns) + " |")
    w("|---|" + "---|" * len(ns))
    for v, _ in ROWS:
        w(f"| `{v}` | " + " | ".join(f"{ir[(v, m)] / 1e9:.3f}" if ir.get((v, m)) else "—"
                                     for m in ns) + " |")

    failed = [s for s in t_doc["samples"] if "error" in s]
    if failed:
        w(f"\n> {len(failed)} timed processes failed and are left out: "
          + "; ".join(f"`{s['variant']}` n={s['n']}: {s['error']}" for s in failed[:5]) + "\n")

    print("\n".join(out))


if __name__ == "__main__":
    main()
