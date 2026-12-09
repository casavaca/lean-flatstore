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
# The sibling thread has to be idle, which is what the check below is for. On this machine `cpu2`'s
# sibling is `cpu10`; `--cpu 6` is on the other CCX, whose pair was free when these were taken.
#
# Usage:
#   scripts/bench-cycles.sh                                   # 40 rounds, gen vs arrayidx2
#   scripts/bench-cycles.sh --rounds 10 --variants "gen hand"
#   scripts/bench-cycles.sh --bins "a.bin b.bin"              # A/B two binaries, bootstrapped
set -uo pipefail

ROUNDS=40
VARIANTS="gen arrayidx2"
NS="125000 1000000 2000000"
BINS=".lake/build/bin/bench"
CPU=2
OUT=""
EVENTS=instructions:u,cycles:u,cycles:k,stalled-cycles-frontend:u
EVENTS=$EVENTS,ls_refills_from_sys.ls_mabresp_lcl_dram:u
# Wall time on the CPU, a software event: it takes no counter, so the others stay unmultiplexed.
EVENTS=$EVENTS,task-clock

while [ $# -gt 0 ]; do
  case "$1" in
    --rounds)   ROUNDS=$2; shift 2 ;;
    --variants) VARIANTS=$2; shift 2 ;;
    --ns)       NS=$2; shift 2 ;;
    --bins)     BINS=$2; shift 2 ;;
    --cpu)      CPU=$2; shift 2 ;;
    --out)      OUT=$2; shift 2 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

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

perf stat -x, -e "$EVENTS" true >/dev/null 2>/tmp/bc.probe \
  || { echo "perf cannot count these events" >&2; exit 2; }
grep -q 'not supported\|not counted' /tmp/bc.probe \
  && { echo "some events are unsupported:" >&2; cat /tmp/bc.probe >&2; exit 2; }

for b in $BINS; do [ -x "$b" ] || { echo "not executable: $b" >&2; exit 2; }; done

echo "bin,variant,n,round,instructions,cycles_u,cycles_k,frontend,dram,task_ms" > "$OUT"
tmp=$(mktemp)
# One repetition per process, and the order inside a round is shuffled so that drift over the
# sweep does not land on one cell.
for round in $(seq 1 "$ROUNDS"); do
  cells=$(for b in $BINS; do for v in $VARIANTS; do for n in $NS
          do echo "$b|$v|$n"; done; done; done | shuf)
  for cell in $cells; do
    IFS='|' read -r b v n <<< "$cell"
    timeout 300 nice taskset -c "$CPU" perf stat -x, -o "$tmp" -e "$EVENTS" \
      "$b" "$v" "$n" 1 >/dev/null 2>&1
    awk -F, -v b="$b" -v v="$v" -v n="$n" -v r="$round" '
      $3 == "instructions:u" { i=$1; if ($5+0 != 100) bad=1 }
      $3 == "cycles:u"       { cu=$1; if ($5+0 != 100) bad=1 }
      $3 == "cycles:k"       { ck=$1; if ($5+0 != 100) bad=1 }
      $3 ~ /stalled-cycles-frontend/ { f=$1; if ($5+0 != 100) bad=1 }
      $3 ~ /ls_refills_from_sys/     { d=$1; if ($5+0 != 100) bad=1 }
      $3 ~ /task-clock/              { ms=$1 }
      END { if (!bad && i != "" && cu != "")
              printf "%s,%s,%s,%s,%s,%s,%s,%s,%s,%s\n", b,v,n,r,i,cu,ck,f,d,ms }' "$tmp" >> "$OUT"
  done
  printf '\rround %d/%d' "$round" "$ROUNDS" >&2
done
printf '\n' >&2
rm -f "$tmp"
echo "raw: $OUT" >&2

python3 - "$OUT" "$VARIANTS" <<'PY'
import csv, sys, statistics as st, random, collections, itertools
rows=list(csv.DictReader(open(sys.argv[1])))
for r in rows:
    for k in ('instructions','cycles_u','cycles_k','frontend','dram','n','round'):
        r[k]=int(r[k])
    r['cyc']=r['cycles_u']+r['cycles_k']
    r['ms']=float(r['task_ms'])
cells=collections.defaultdict(list)
for r in rows: cells[(r['bin'],r['variant'],r['n'])].append(r)

# An instruction count that is off by more than 0.01% is a different program, not a slower one.
dropped=0
for k,v in cells.items():
    med=st.median(x['instructions'] for x in v)
    keep=[x for x in v if abs(x['instructions']-med) <= 1e-4*med]
    dropped += len(v)-len(keep); cells[k]=keep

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
hdr=(f"{'bin':28} {'variant':10} {'n':>8} {'N':>3} {'fast cyc':>13} "
     f"{'slow cyc':>13} {'slow%':>6} {'instr':>14} {'fast ms':>8} {'GHz':>5}")
print(hdr); print('-'*len(hdr))
fast={}
for k in sorted(cells):
    v=cells[k]
    if not v: continue
    f,s=cluster(v)
    fm=st.median(x['cyc'] for x in f); fast[k]=fm
    ms=st.median(x['ms'] for x in f)
    sm=st.median(x['cyc'] for x in s) if s else None
    im=st.median(x['instructions'] for x in v)
    b=k[0].split('/')[-1]
    print(f"{b:28} {k[1]:10} {k[2]:>8} {len(v):>3} {fm:>13,.0f} "
          f"{(f'{sm:,.0f}' if sm else '—'):>13} {100*len(s)/len(v):>5.0f}% {im:>14,.0f} {ms:>8.1f} {fm/ms/1e6:>5.2f}")

def slope(pts):
    """Least squares through (n, y); the three n are chosen so the growth term is constant."""
    n=len(pts); sx=sum(p[0] for p in pts); sy=sum(p[1] for p in pts)
    sxx=sum(p[0]*p[0] for p in pts); sxy=sum(p[0]*p[1] for p in pts)
    return (n*sxy-sx*sy)/(n*sxx-sx*sx)

print("\nmarginal instructions per object  (cycles are not linear in n, see the table above)")
print('-'*76)
instr_slope={}
bins=sorted({k[0] for k in cells}); vars_=sys.argv[2].split()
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
    print(f"\nratio against the control `{ctrl}`")
    for b in bins:
        for n in sorted({k[2] for k in cells if k[0]==b}):
            if (b,ctrl,n) not in fast: continue
            for v in vars_[:-1]:
                if (b,v,n) not in fast: continue
                rc=fast[(b,v,n)]/fast[(b,ctrl,n)]
                ri=(st.median(x['instructions'] for x in cells[(b,v,n)])
                    / st.median(x['instructions'] for x in cells[(b,ctrl,n)]))
                print(f"  {b.split('/')[-1]:20} {v:10} n={n:<8} "
                      f"{rc:.3f}x cycles   {ri:.3f}x instructions")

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
        print(f"  {v:10} {a0:>13,.0f} -> {b0:>13,.0f} cyc   "
              f"{100*(b0/a0-1):>+6.2f}%  [{lo:+.2f}%, {hi:+.2f}%]  {verdict}")
PY
