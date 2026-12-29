#!/usr/bin/env bash
# The instrument. What it measures and why it is shaped this way:
#
# Instructions are exact and do not depend on where the loader put the code, so they answer "how
# much work is this" and they are what `scripts/check-reuse.sh` and any CI gate should use.
# Cycles do not behave that way. `gen`'s cycle count is **bimodal**: about one process in three
# lands in a code layout whose front end stalls about 115e6 cycles more, which shows up as `bump`
# +26% and `sum` +33%. Turning ASLR off with `setarch -R` collapses the two modes into one, but
# into an arbitrary one, so an A/B under `-R` compares A's layout against B's rather than removing
# the variable. The mode is a property of the process, so repetitions inside one process are one
# sample, not five.
#
# So: one repetition per process, many processes, and report the distribution rather than a point.
# A change that only shifts how often the slow mode happens is a real change, and a minimum hides
# it -- a minimum reports the cost of the luckiest layout. The clusters are separated on
# `stalled-cycles-frontend`, which is what distinguishes them mechanically.
#
# The three `n` are 125000, 1000000 and 2000000: 8x and 16x of the first, so all three sit at the
# same phase of an `Array`'s doubling and the growth term cancels out of the slope. Kernel cycles
# are included: zeroing transparent huge pages costs about 40 cycles per object and moves the ratio
# by nearly 3%.
#
# A slope per object is reported for instructions and **not** for cycles. Instructions really are
# linear in `n` -- `bump` is 646.0n + 29 and `sum` is 441.0n + 28 -- but cycles are not, because
# which cache holds the data changes with `n`: `gen` costs about 964 cycles per object between
# 125000 and 10^6 and about 1178 between 10^6 and 2*10^6, 22% apart, while `arrayidx2`, whose
# working set is smaller, stays within 3%. There is no single marginal cycle cost to quote, so
# cycles are reported at each `n`, and so is the ratio against the control. A cycle slope would
# read as precision that is not there.
#
# Every process pays for starting the Lean runtime before it reaches the workload: about 0.178e9
# instructions and 0.12e9 cycles, the same at every `n`, which pushes every ratio towards 1. So
# each round also runs the `startup` variant, which does nothing between its clock readings, and
# the summary gives each variant twice: as the whole process, and with that median subtracted.
# Subtract it before quoting a ratio; the whole-process figure is the one to compare against
# `check-reuse.sh` and against anything measured with `perf stat` by hand.
#
# Each run's checksum is read back and compared, within the **group** the line names: every
# variant that builds the ring has to arrive at the same number at the same `n`, in every round,
# and so does every churn contestant. The group is the `group=` token the churn workload prints;
# a line without one, which is every ring line, is group `ring`. That is what keeps the two
# workloads' checksums from being compared against each other, and what puts `churn-null` -- which
# reads no value out of any store and cannot agree with the contestants -- in a group of its own.
# A variant that reports 0 built nothing -- the `b-*` build-only variants, `startup`, and a churn
# variant stopped before it has read anything -- and is left out of the comparison.
#
# The per-phase table is read off the line generically, as every `<name> <number>` pair, so a
# workload with its own phase names needs no change here; one table is printed per set of phase
# names, which is one for the ring's four and one for the churn's nine.
#
# The sibling thread has to be idle, which is what the check below is for. On this machine `cpu2`'s
# sibling is `cpu10`; `--cpu 6` is on the other CCX, whose pair was free when these were taken.
#
# Usage:
#   # With no `--variants`: the rows `docs/slotmap/benchmarks.md` publishes, 40 rounds at the
#   # three published sizes, as two runs one after the other. First the ring's five rows
#   # ($RING_ROWS), then the churn's ($CHURN_ROWS). The control is the last variant of a run, so
#   # the ring's ratios are against `arrayidx` and the churn's against the driver-only
#   # `churn-null`. Every other option is handed to both runs; `--out x.csv` becomes `x.ring.csv`
#   # and `x.churn.csv`.
#   scripts/bench-cycles.sh
#   scripts/bench-cycles.sh --bins "a.bin b.bin"              # the same, A/B, bootstrapped
#   # Anything else is named: a probe, at the one size its row is published at.
#   scripts/bench-cycles.sh --ns 1000000 --variants "gen-for gen-proof"
#   scripts/bench-cycles.sh --rounds 10 --variants "gen hand"
#   # The last table is in the docs' terms, against `gen-proof` or `churn-gen` if the run has one;
#   # `--base` names another.
#   scripts/bench-cycles.sh --ns 1000000 --variants "gen-proof-grow gen-proof" --base gen-proof
#   # Check that an unsupported event is skipped rather than fatal:
#   scripts/bench-cycles.sh --rounds 1 --ns 125000 --dram-event no_such_event:u
set -uo pipefail

ROUNDS=40
VARIANTS=""
# The published rows of each workload, control last.
RING_ROWS="gen-proof own-gen hashmap arrayidx2 arrayidx"
CHURN_ROWS="churn-gen churn-arena1l churn-hashmap churn-tomb-flat churn-null"
NS="125000 1000000 2000000"
BINS=".lake/build/bin/bench"
CPU=2
OUT=""
# Local-DRAM refills, an AMD-only event: present on Zen, absent everywhere else, and the one event
# here that is worth running without. `--dram-event` names it so that the skip path is testable.
DRAM_EVENT=ls_refills_from_sys.ls_mabresp_lcl_dram:u
# The variant that measures the per-process floor; one unit of it per round, per binary.
STARTUP_VARIANT=startup
# The row the docs' table is in percent of, `auto` being whichever of the two published FlatStore
# rows the run has, and the churn's driver, whose phases every churn row also spends.
BASE=auto
DRIVER_VARIANT=churn-null

ARGS=("$@")
while [ $# -gt 0 ]; do
  case "$1" in
    --rounds)      ROUNDS=$2; shift 2 ;;
    --variants)    VARIANTS=$2; shift 2 ;;
    --ns)          NS=$2; shift 2 ;;
    --bins)        BINS=$2; shift 2 ;;
    --cpu)         CPU=$2; shift 2 ;;
    --out)         OUT=$2; shift 2 ;;
    --dram-event)  DRAM_EVENT=$2; shift 2 ;;
    --base)        BASE=$2; shift 2 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

# No variants named: the published rows, one run per workload, since a run has one control. A later
# option overrides an earlier one, so the `--out` appended here is the one the run reads.
if [ -z "$VARIANTS" ]; then
  ring_out=(); churn_out=()
  if [ -n "$OUT" ]; then
    ring_out=(--out "${OUT%.csv}.ring.csv"); churn_out=(--out "${OUT%.csv}.churn.csv")
  fi
  "$0" "${ARGS[@]}" --variants "$RING_ROWS" "${ring_out[@]}" || exit $?
  exec "$0" "${ARGS[@]}" --variants "$CHURN_ROWS" "${churn_out[@]}"
fi

[ -n "$OUT" ] || OUT=$(mktemp -t bench-cycles.XXXXXX.csv)

# The sibling thread shares the front end with $CPU, so it has to be idle or the measurement is of
# two programs.
SIB=$(tr ',' ' ' < /sys/devices/system/cpu/cpu$CPU/topology/thread_siblings_list | tr -d '\n')
for c in $SIB; do
  [ "$c" = "$CPU" ] && continue
  u=$(ps -eo psr=,pcpu= | awk -v c="$c" '$1==c && $2>5.0 {s+=$2} END {print s+0}')
  awk -v c="$c" -v u="$u" 'BEGIN { if (u > 5.0)
    printf "warning: sibling cpu %s is %.0f%% busy; these will be noise\n", c, u }' >&2
done
awk -v l="$(cut -d' ' -f1 /proc/loadavg)" \
  'BEGIN { if (l > 1.0) printf "warning: load average is %s\n", l }' >&2

# Free memory has to be there before the first run. When almost all of it is page cache, every
# page fault reclaims some first, and kernel cycles go from a steady 0.06e9 per run to anything
# between 0.1e9 and 0.8e9. Dropping the cache needs root; allocating a block, touching it and
# letting it go makes the kernel reclaim the same pages and needs nothing.
free_kb=$(awk '/^MemFree:/ {print $2}' /proc/meminfo)
if [ "$free_kb" -lt $((6 * 1024 * 1024)) ]; then
  echo "free memory is $((free_kb / 1024)) MB; reclaiming page cache" >&2
  timeout 120 python3 -c '
import mmap
n = 10 << 30
m = mmap.mmap(-1, n)
for i in range(0, n, 4096): m[i:i+1] = b"\x01"
m.close()'
  free_kb=$(awk '/^MemFree:/ {print $2}' /proc/meminfo)
  echo "free memory is now $((free_kb / 1024)) MB" >&2
  [ "$free_kb" -lt $((4 * 1024 * 1024)) ] \
    && echo "warning: still short of free memory; kernel cycles will be noise" >&2
fi

# Probe one event at a time, so that an event this PMU does not have costs its own column and
# nothing else. `instructions` and `cycles` are the measurement and are fatal when missing; the
# front-end stalls only feed the layout-mode clustering, and the DRAM refills are AMD-only.
probe=$(mktemp)
supported() {
  timeout 60 perf stat -x, -e "$1" true >/dev/null 2>"$probe" || return 1
  grep -q 'not supported\|not counted\|<not' "$probe" && return 1
  return 0
}
EVENTS=""
for ev in instructions:u cycles:u cycles:k; do
  supported "$ev" || { echo "perf cannot count $ev; nothing to measure" >&2; exit 2; }
  EVENTS=${EVENTS:+$EVENTS,}$ev
done
for ev in stalled-cycles-frontend:u "$DRAM_EVENT"; do
  if supported "$ev"; then
    EVENTS=$EVENTS,$ev
  else
    echo "note: $ev is not supported here; its column stays empty" >&2
  fi
done
# Wall time on the CPU, a software event: it takes no counter, so the others stay unmultiplexed.
EVENTS=$EVENTS,task-clock
rm -f "$probe"

for b in $BINS; do [ -x "$b" ] || { echo "not executable: $b" >&2; exit 2; }; done

echo "bin,variant,n,round,instructions,cycles_u,cycles_k,frontend,dram,task_ms,phases,grp,checksum" > "$OUT"
tmp=$(mktemp)
sout=$(mktemp)
# Every nonzero checksum seen, keyed by cell and by (checksum group, n), so that a mismatch can
# name both what it disagrees with and where that came from. The group is the `group=` token on the
# line, which is what says who has to agree with whom: the churn contestants agree among
# themselves, the ones that stop at the same phase agree among themselves, `churn-null` reads no
# value and so is its own group, and a ring line has no token and is group `ring`.
declare -A ck_at_grp ck_at_grp_src ck_at_cell ck_at_cell_src
# One repetition per process, and the order inside a round is shuffled so that drift over the
# sweep does not land on one cell.
for round in $(seq 1 "$ROUNDS"); do
  cells=$(for b in $BINS; do
            echo "$b|$STARTUP_VARIANT|1"
            for v in $VARIANTS; do for n in $NS; do echo "$b|$v|$n"; done; done
          done | shuf)
  for cell in $cells; do
    IFS='|' read -r b v n <<< "$cell"
    timeout 300 taskset -c "$CPU" perf stat -x, -o "$tmp" -e "$EVENTS" \
      "$b" "$v" "$n" 1 >"$sout" 2>/dev/null
    rc=$?
    [ "$rc" -eq 0 ] || { echo "$b $v n=$n round $round exited $rc" >&2; exit 1; }
    # `phases|group|checksum`, the fields separated by a character the output never contains.
    # The phases are read generically, as every `<name> <number>` pair on the line: a workload with
    # its own phase names needs nothing here, and `total`, which is also a name and a number, is
    # the one pair that is skipped. A one-phase variant leaves the list empty.
    IFS='|' read -r phases grp ck <<< "$(awk '
      /checksum/ { ph=""; g=""; c="";
        for (i = 1; i <= NF; i++) {
          if ($i ~ /^group=/) { g = substr($i, 7); continue }
          if ($i == "(checksum") { c=$(i+1); gsub(/\)/, "", c); continue }
          if ($i == "total") { i++; continue }
          if ($i ~ /^[a-z][a-z0-9-]*$/ && $(i+1) ~ /^[0-9]+\.[0-9]+$/) {
            ph = ph (ph == "" ? "" : ";") $i "=" $(i+1); i++ } }
        if (g == "") g = "ring"
        printf "%s|%s|%s\n", ph, g, c; exit }' "$sout")"
    [ -n "${ck:-}" ] || { echo "$b $v n=$n round $round printed no checksum:" >&2
                          cat "$sout" >&2; exit 1; }
    # A checksum of 0 means the run built no ring (`b-*`, `startup`), so it compares with nothing.
    if [ "$ck" != 0 ]; then
      cellkey="$b|$v|$n"
      if [ -n "${ck_at_cell[$cellkey]:-}" ] && [ "${ck_at_cell[$cellkey]}" != "$ck" ]; then
        echo "checksum mismatch: $b $v n=$n round $round gave $ck, but round" \
             "${ck_at_cell_src[$cellkey]} of the same variant gave ${ck_at_cell[$cellkey]}" >&2
        exit 1
      fi
      grpkey="$grp|$n"
      if [ -n "${ck_at_grp[$grpkey]:-}" ] && [ "${ck_at_grp[$grpkey]}" != "$ck" ]; then
        echo "checksum mismatch: $b $v n=$n round $round gave $ck, but" \
             "${ck_at_grp_src[$grpkey]} gave ${ck_at_grp[$grpkey]} at the same n in group $grp" >&2
        exit 1
      fi
      ck_at_cell[$cellkey]=$ck; ck_at_cell_src[$cellkey]=$round
      ck_at_grp[$grpkey]=$ck; ck_at_grp_src[$grpkey]="$b $v round $round"
    fi
    awk -F, -v b="$b" -v v="$v" -v n="$n" -v r="$round" \
        -v ph="$phases" -v grp="$grp" -v ck="$ck" '
      $3 == "instructions:u" { i=$1; if ($5+0 != 100) bad=1 }
      $3 == "cycles:u"       { cu=$1; if ($5+0 != 100) bad=1 }
      $3 == "cycles:k"       { ck_=$1; if ($5+0 != 100) bad=1 }
      $3 ~ /stalled-cycles-frontend/ { f=$1; if ($5+0 != 100) bad=1 }
      $3 ~ /ls_refills_from_sys/     { d=$1; if ($5+0 != 100) bad=1 }
      $3 ~ /task-clock/              { ms=$1 }
      END { if (!bad && i != "" && cu != "")
              printf "%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s\n",
                     b,v,n,r,i,cu,ck_,f,d,ms,ph,grp,ck }' "$tmp" >> "$OUT"
  done
  printf '\rround %d/%d' "$round" "$ROUNDS" >&2
done
printf '\n' >&2
rm -f "$tmp" "$sout"
echo "raw: $OUT" >&2

python3 - "$OUT" "$VARIANTS" "$STARTUP_VARIANT" "$BASE" "$DRIVER_VARIANT" <<'PY'
import csv, sys, statistics as st, random, collections, itertools
startup_variant=sys.argv[3]
rows=list(csv.DictReader(open(sys.argv[1])))
def num(s, default=0):
    return int(s) if s not in ('', None) else default
for r in rows:
    for k in ('instructions','cycles_u','cycles_k','n','round'):
        r[k]=int(r[k])
    # An absent event leaves its column empty; 0 keeps the clustering from splitting on it.
    r['frontend']=num(r['frontend']); r['dram']=num(r['dram'])
    r['cyc']=r['cycles_u']+r['cycles_k']
    r['ms']=float(r['task_ms'])
cells=collections.defaultdict(list)
boot=collections.defaultdict(list)
for r in rows:
    (boot if r['variant']==startup_variant else cells)[
        (r['bin'],r['variant'],r['n'])].append(r)

# An instruction count far from the others is a different program, not a slower one. The limit is 5%
# because a variant that allocates on every operation is not repeatable to better than that: from
# process to process `churn-arena-rec` spreads over 8% in all and `churn-hashmap` over 4%, with
# their cycles steady, while the variants that allocate nothing per operation stay within 0.1%.
dropped=0
for d in (cells, boot):
    for k,v in d.items():
        med=st.median(x['instructions'] for x in v)
        keep=[x for x in v if abs(x['instructions']-med) <= 5e-2*med]
        dropped += len(v)-len(keep); d[k]=keep

def cluster(v):
    """Split on front-end stalls: the biggest relative gap, if it is wide enough to be the layout
    mode rather than ordinary spread."""
    s=sorted(v, key=lambda x: x['frontend'])
    if len(s) < 6: return s, []
    gaps=[((s[i+1]['frontend']-s[i]['frontend'])/max(s[i]['frontend'],1), i)
          for i in range(len(s)-1)]
    g,i=max(gaps)
    if g > 0.25 and i+1 >= 3 and len(s)-i-1 >= 3: return s[:i+1], s[i+1:]
    return s, []

print(f"\n{len(rows)} runs kept, {dropped} dropped on instruction mismatch\n")

# The per-process floor, one unit a round: what every row above also paid before its workload.
floor={}
for b in sorted({k[0] for k in boot}):
    v=[row for k,lst in boot.items() if k[0]==b for row in lst]
    if not v: continue
    floor[b]=dict(cyc=st.median(x['cyc'] for x in v),
                  instructions=st.median(x['instructions'] for x in v),
                  ms=st.median(x['ms'] for x in v), n=len(v))
print(f"per-process startup, from `{startup_variant}` (subtracted in the last table)")
for b,f in floor.items():
    print(f"  {b.split('/')[-1]:28} {f['n']:>3} runs  {f['cyc']:>13,.0f} cyc  "
          f"{f['instructions']:>14,.0f} instr  {f['ms']:>6.1f} ms")

# Wide enough for the longest variant name in this run, and never narrower than it was, so a run
# of ring variants prints the columns it always did.
vw=max(12, max((len(k[1]) for k in cells), default=12))
hdr=(f"\n{'bin':28} {'variant':{vw}} {'n':>8} {'N':>3} {'fast cyc':>13} "
     f"{'slow cyc':>13} {'slow%':>6} {'instr':>14} {'fast ms':>8} {'GHz':>5}")
print(hdr); print('-'*(len(hdr)-1))
fast={}; instr={}; wall={}
for k in sorted(cells):
    v=cells[k]
    if not v: continue
    f,s=cluster(v)
    fm=st.median(x['cyc'] for x in f); fast[k]=fm
    ms=st.median(x['ms'] for x in f); wall[k]=ms
    sm=st.median(x['cyc'] for x in s) if s else None
    im=st.median(x['instructions'] for x in v); instr[k]=im
    b=k[0].split('/')[-1]
    print(f"{b:28} {k[1]:{vw}} {k[2]:>8} {len(v):>3} {fm:>13,.0f} "
          f"{(f'{sm:,.0f}' if sm else '—'):>13} {100*len(s)/len(v):>5.0f}% {im:>14,.0f} {ms:>8.1f} {fm/ms/1e6:>5.2f}")

# The phases, kept apart from the table above because they are wall time from the program's own
# clock and the table above is the counters' view of the whole process. One table per set of phase
# names, so that two workloads in one run are two tables and neither has the other's columns: the
# names come off the line itself and nothing here knows them.
def phase_pairs(row):
    return [p.split('=',1) for p in row['phases'].split(';')] if row['phases'] else []
byshape=collections.OrderedDict()
for k in sorted(cells):
    v=[x for x in cells[k] if x['phases']]
    if not v: continue
    names=tuple(nm for nm,_ in phase_pairs(v[0]))
    byshape.setdefault(names, []).append((k,v))
for names, items in byshape.items():
    phdr=(f"\n{'bin':28} {'variant':{vw}} {'n':>8} {'N':>3} "
          + ' '.join(f'{nm+" ms":>9}' for nm in names) + f" {'sum of '+str(len(names)):>9}")
    print(phdr); print('-'*(len(phdr)-1))
    for k,v in items:
        cols=[dict(phase_pairs(x)) for x in v]
        meds=[st.median(float(d[nm]) for d in cols if nm in d) for nm in names]
        b=k[0].split('/')[-1]
        print(f"{b:28} {k[1]:{vw}} {k[2]:>8} {len(v):>3} "
              + ' '.join(f'{m:>9.2f}' for m in meds) + f" {sum(meds):>9.2f}")

def slope(pts):
    """Least squares through (n, y); the three n are chosen so the growth term is constant."""
    n=len(pts); sx=sum(p[0] for p in pts); sy=sum(p[1] for p in pts)
    sxx=sum(p[0]*p[0] for p in pts); sxy=sum(p[0]*p[1] for p in pts)
    return (n*sxy-sx*sy)/(n*sxx-sx*sx)

print("\nmarginal instructions per object  (cycles are not linear in n, see the table above)")
print('-'*76)
instr_slope={}
bins=sorted({k[0] for k in cells}); vars_=[v for v in sys.argv[2].split() if v != startup_variant]
for b in bins:
    for v in vars_:
        ns=sorted({k[2] for k in cells if k[0]==b and k[1]==v})
        if len(ns) < 2: continue
        ip=[(n,st.median(x['instructions'] for x in cells[(b,v,n)])) for n in ns]
        si=slope(ip); instr_slope[(b,v)]=si
        seg=[ (ip[j+1][1]-ip[j][1])/(ip[j+1][0]-ip[j][0]) for j in range(len(ip)-1) ]
        flag=''
        if len(seg)>1 and (max(seg)-min(seg))/min(seg) > 0.02:
            flag='  NONLINEAR (segments ' + ' '.join(f'{x:.0f}' for x in seg) + ')'
        print(f"  {b.split('/')[-1]+' '+v:46} {si:>10.1f}{flag}")

if len(vars_) >= 2:
    ctrl=vars_[-1]
    print(f"\nratio against the control `{ctrl}`, whole process and with startup subtracted")
    rhdr=(f"  {'bin':20} {'variant':{vw}} {'n':>8} {'cyc':>8} {'instr':>8}    "
          f"{'cyc-s':>8} {'instr-s':>8}")
    print(rhdr); print('  '+'-'*(len(rhdr)-3))
    for b in bins:
        f=floor.get(b)
        for n in sorted({k[2] for k in cells if k[0]==b}):
            if (b,ctrl,n) not in fast: continue
            for v in vars_[:-1]:
                if (b,v,n) not in fast: continue
                rc=fast[(b,v,n)]/fast[(b,ctrl,n)]
                ri=instr[(b,v,n)]/instr[(b,ctrl,n)]
                if f:
                    sc=((fast[(b,v,n)]-f['cyc'])/(fast[(b,ctrl,n)]-f['cyc']))
                    si=((instr[(b,v,n)]-f['instructions'])
                        /(instr[(b,ctrl,n)]-f['instructions']))
                    tail=f"{sc:>7.3f}x {si:>7.3f}x"
                else:
                    tail=f"{'—':>8} {'—':>8}"
                print(f"  {b.split('/')[-1]:20} {v:{vw}} {n:>8} "
                      f"{rc:>7.3f}x {ri:>7.3f}x    {tail}")

if len(bins) == 2:
    nmax=max({k[2] for k in cells})
    print(f"\nA/B at n={nmax}: {bins[0].split('/')[-1]} -> {bins[1].split('/')[-1]}")
    print("2000 bootstrap resamples over rounds, 95% interval on fast-cluster median cycles")
    rounds=sorted({r['round'] for r in rows})
    def med(b, v, rs):
        sub=[x for x in cells.get((b,v,nmax),[]) if x['round'] in rs]
        if len(sub) < 3: return None
        f,_=cluster(sub)
        return st.median(x['cyc'] for x in f)
    for v in vars_:
        a0,b0=med(bins[0],v,set(rounds)), med(bins[1],v,set(rounds))
        if a0 is None or b0 is None: continue
        ds=[]
        for _ in range(2000):
            rs=set(random.choices(rounds,k=len(rounds)))
            a,bb=med(bins[0],v,rs), med(bins[1],v,rs)
            if a and bb: ds.append(100*(bb/a-1))
        ds.sort(); lo,hi=ds[int(.025*len(ds))],ds[int(.975*len(ds))]
        verdict='no difference' if lo<0<hi else ('faster' if hi<0 else 'slower')
        print(f"  {v:{vw}} {a0:>13,.0f} -> {b0:>13,.0f} cyc   "
              f"{100*(b0/a0-1):>+6.2f}%  [{lo:+.2f}%, {hi:+.2f}%]  {verdict}")

# The table `docs/slotmap/benchmarks.md` prints: every row in percent of one FlatStore row, at each
# n. A phase is the fast cluster's median time; when the run has the churn's driver, its time is
# taken off both sides first, since it is the same loop for every contestant. `phases` adds up
# every phase but `prep`, which builds the driver's own arrays: for the churn that is the docs'
# "eight phases". `whole` is the process's cycles with the startup median taken off both sides.
base=sys.argv[4]; driver=sys.argv[5]
if base == 'auto':
    base=next((v for v in ('gen-proof','churn-gen') if v in vars_), '')
if base and base in vars_:
    sub=driver if driver in vars_ and driver != base else None
    shown=[v for v in vars_ if v not in (base, sub)]
    print(f"\nin percent of `{base}`, as the docs print it"
          + (f"; phases with `{sub}`'s time taken off" if sub else "")
          + "; whole with startup taken off")
    def phase_med(b, v, n):
        f,_=cluster(cells[(b,v,n)])
        cols=[dict(phase_pairs(x)) for x in f if x['phases']]
        names=[nm for nm,_ in phase_pairs(f[0])] if f and f[0]['phases'] else []
        return {nm: st.median(float(d[nm]) for d in cols if nm in d) for nm in names}
    for b in bins:
        f=floor.get(b)
        for n in sorted({k[2] for k in cells if k[0]==b}):
            if (b,base,n) not in fast: continue
            bp=phase_med(b,base,n)
            dp=phase_med(b,sub,n) if sub and (b,sub,n) in cells else {}
            names=[nm for nm in bp if nm != 'prep']
            def net(p, nm): return p[nm]-dp.get(nm, 0.0)
            phdr=(f"\n  {b.split('/')[-1]+' n='+str(n):30} "
                  + ' '.join(f'{nm:>7}' for nm in names) + f" {'phases':>7} {'whole':>7}")
            print(phdr); print('  '+'-'*(len(phdr)-3))
            for v in shown:
                if (b,v,n) not in fast: continue
                vp=phase_med(b,v,n)
                if [nm for nm in vp if nm != 'prep'] != names: continue
                pct=[]
                for nm in names:
                    d=net(bp,nm)
                    pct.append(f"{100*net(vp,nm)/d:>6.0f}%" if d > 0 else f"{'—':>7}")
                tb=sum(net(bp,nm) for nm in names); tv=sum(net(vp,nm) for nm in names)
                pct.append(f"{100*tv/tb:>6.0f}%" if tb > 0 else f"{'—':>7}")
                if f:
                    w=(fast[(b,v,n)]-f['cyc'])/(fast[(b,base,n)]-f['cyc'])
                    pct.append(f"{100*w:>6.0f}%")
                else:
                    pct.append(f"{'—':>7}")
                print(f"  {v:30} " + ' '.join(pct))
PY
