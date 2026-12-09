#!/usr/bin/env python3
"""Compare instruction counts from `bench_ir.py` with the committed baseline.

Writes a markdown report (to $GITHUB_STEP_SUMMARY when it is set, and to stdout) and exits 1
when any cell regressed. A cell is one variant at one n.

What fails:
- a process that failed or timed out (a lost reset/reuse can turn the ring quadratic);
- a count above the baseline by more than --fail-above percent;
- a checksum different from the baseline's: the workload computed something else.

What does not fail:
- a count below the baseline by more than --fail-above percent. The report says the baseline is
  stale and prints the new one, because a stale baseline lets a later regression through by the
  amount of the improvement;
- a cell the baseline does not have yet.

Accepting a regression, or recording an improvement, is the same act: commit the new baseline in
the pull request that causes it (scripts/ci/update_baseline.sh). The diff of the baseline file is
then part of what the reviewer sees.

Why one percent: the counts repeat to 10^-5 (4,349 instructions at most, over five runs of one
commit on three CPU models; see bench_ir.py for what is left), so any threshold above that only
absorbs changes of environment (a glibc update in the runner image). The smallest losses this file has to
catch are the reuse lost in one place only, +5.5% (allocation) and +10.8% (a write) on `gen` at
n = 10^6, which scripts/check-reuse.sh cannot see; one percent catches both with room.
"""
import argparse
import json
import os
import sys

CONTROL = "arrayidx"


def load(path):
    if not path or not os.path.exists(path):
        return None
    with open(path) as f:
        return json.load(f)


def cells(doc):
    if not doc:
        return {}
    return {(v, int(n)): e for v, by_n in doc["results"].items() for n, e in by_n.items()}


def g(x):
    """Instructions in units of 10^9, three decimals, as the docs give them."""
    return f"{x / 1e9:.3f}"


def pct(x):
    """A percentage that does not pretend to be more precise than it is."""
    if abs(x - 100) < 1:
        return f"{x:.2f}%"
    return f"{x:.1f}%"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", required=True)
    ap.add_argument("--current", required=True)
    ap.add_argument("--fail-above", type=float, default=1.0, help="percent")
    ap.add_argument("--notice-at", type=float, default=0.1, help="percent")
    ap.add_argument("--no-fail", action="store_true", help="report only")
    ap.add_argument("--bmf-out", help="also write github-action-benchmark customSmallerIsBetter JSON")
    a = ap.parse_args()

    base_doc, cur_doc = load(a.baseline), load(a.current)
    if cur_doc is None:
        sys.exit(f"no current results at {a.current}")
    base, cur = cells(base_doc), cells(cur_doc)

    out = []
    w = out.append
    w("## Instructions against the baseline\n")
    w(f"Cachegrind `Ir`, whole process, one process per cell. Fails above "
      f"+{a.fail_above:g}%; changes over {a.notice_at:g}% are flagged.\n")
    if base_doc is None:
        w(f"> No baseline at `{a.baseline}` yet: nothing to compare. The counts below can be "
          f"committed as the first one (`scripts/ci/update_baseline.sh`).\n")

    # Environment: a change here explains a shift in the controls.
    if base_doc:
        diffs = [k for k in sorted(set(base_doc["env"]) | set(cur_doc["env"]))
                 if k != "host_cpu" and base_doc["env"].get(k) != cur_doc["env"].get(k)]
        if diffs:
            w("> ⚠️ The environment differs from the baseline's: "
              + "; ".join(f"`{k}` {base_doc['env'].get(k)!r} → {cur_doc['env'].get(k)!r}"
                          for k in diffs)
              + ". A shift in every row, the controls included, is that and not the code.\n")

    fails, stale, notices = [], [], []
    w("| variant | n | baseline ×10⁹ | this ×10⁹ | this takes, of baseline | baseline takes, of this "
      "| this, of `arrayidx` | |")
    w("|---|---|---|---|---|---|---|---|")
    for key in sorted(set(base) | set(cur), key=lambda k: (k[0], k[1])):
        v, n = key
        b, c = base.get(key), cur.get(key)
        if c is None:
            notices.append(f"{v} n={n} is in the baseline and was not measured")
            w(f"| `{v}` | {n} | {g(b['ir']) if b and 'ir' in b else '—'} | — | | | | not measured |")
            continue
        if "error" in c:
            fails.append(f"{v} n={n}: {c['error']}")
            w(f"| `{v}` | {n} | {g(b['ir']) if b and 'ir' in b else '—'} | — | | | | ❌ {c['error']} |")
            continue
        ctrl = cur.get((CONTROL, n))
        rel = pct(100 * c["ir"] / ctrl["ir"]) if ctrl and "ir" in ctrl else ""
        if b is None or "ir" not in b:
            w(f"| `{v}` | {n} | — | {g(c['ir'])} | | | {rel} | new |")
            continue
        p = 100 * c["ir"] / b["ir"]
        q = 100 * b["ir"] / c["ir"]
        verdict = "same"
        if b.get("checksum") != c.get("checksum"):
            verdict = f"❌ checksum {b.get('checksum')} → {c.get('checksum')}"
            fails.append(f"{v} n={n}: checksum changed")
        elif p > 100 + a.fail_above:
            verdict = "❌ regressed"
            fails.append(f"{v} n={n}: takes {pct(p)} of the baseline's instructions")
        elif p < 100 - a.fail_above:
            verdict = "improved: baseline stale"
            stale.append(f"{v} n={n}: takes {pct(p)} of the baseline's instructions")
        elif abs(p - 100) > a.notice_at:
            verdict = "changed"
        w(f"| `{v}` | {n} | {g(b['ir'])} | {g(c['ir'])} | {pct(p)} | {pct(q)} | {rel} | {verdict} |")

    # Marginal instructions per object between the two smallest n, exact because the counts are
    # linear in n (docs/slotmap/benchmarks.md); the n are chosen at the same phase of an Array's
    # doubling so the growth term cancels.
    ns = sorted({n for _, n in cur})
    if len(ns) >= 2:
        n0, n1 = ns[0], ns[-1]
        w(f"\n**Marginal instructions per object**, between n = {n0} and n = {n1}:\n")
        w("| variant | baseline | this | this takes, of baseline |")
        w("|---|---|---|---|")

        def slope(cs, v):
            x, y = cs.get((v, n0)), cs.get((v, n1))
            if not x or not y or "ir" not in x or "ir" not in y:
                return None
            return (y["ir"] - x["ir"]) / (n1 - n0)

        for v in sorted({v for v, _ in cur}):
            sc, sb = slope(cur, v), slope(base, v)
            w(f"| `{v}` | {f'{sb:.1f}' if sb else '—'} | {f'{sc:.1f}' if sc else '—'} | "
              f"{pct(100 * sc / sb) if sc and sb else ''} |")

    if stale:
        w("\n> The baseline is stale: these cells are cheaper than it says, and until it is "
          "refreshed a regression of that size passes unseen. Refresh it with "
          "`scripts/ci/update_baseline.sh <run id>`, or paste the JSON below into "
          "`Bench/baseline-ir.json`.\n")
    if stale or fails or base_doc is None:
        w("<details><summary>These counts as a baseline</summary>\n\n```json")
        w(json.dumps(cur_doc, indent=2, sort_keys=True))
        w("```\n</details>")

    report = "\n".join(out) + "\n"
    print(report)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as f:
            f.write(report)

    for s in stale:
        print(f"::warning title=baseline stale::{s}")
    for s in notices:
        print(f"::notice::{s}")
    for s in fails:
        print(f"::error title=instruction gate::{s}")

    if a.bmf_out:
        env = cur_doc["env"]
        extra = f"cachegrind Ir, whole process; {env.get('valgrind')}; {env.get('runner_image')}"
        bmf = [{"name": f"{v} n={n}", "unit": "instructions", "value": e["ir"], "extra": extra}
               for (v, n), e in sorted(cur.items()) if "ir" in e]
        with open(a.bmf_out, "w") as f:
            json.dump(bmf, f, indent=2)

    if fails and not a.no_fail:
        sys.exit(1)


if __name__ == "__main__":
    main()
