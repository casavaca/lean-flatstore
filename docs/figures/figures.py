"""The SVG figures of the docs. `python3 -B docs/figures/figures.py [name ...]` rewrites the named
figures (all of them when none is named) under docs/ and prints each path it wrote. The SVG files
are not edited by hand. Each has a light and a dark theme (`prefers-color-scheme`, see svglib.py)
and no background of its own. To look at one as an image:
`magick -density 150 -background white docs/img/mem-write.svg -flatten mem-write.png`."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from svglib import *

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def slot_map():
    f = Fig(700, 432)
    f.text(20, 30, "A handle leads straight to its slot; a stale handle reads as dead", 16,
           "start", "bold")
    f.text(72, 56, "one table, size class 0: circles (kind 0) and squares (kind 1)", 13,
           "start", "bold")
    hy, hh, by, bh = 90, 28, 118, 64
    f.text(14, hy + 19, "header", 12, "start", fill=HDR[0])
    f.text(14, by + 37, "object", 12, "start", fill=FLD[0])
    x0, sw = 72, 124
    cw = (42, 36, 46)        # a header word: kind or link, live bit, generation
    # (top field, live bit, generation, object); object None is free, "retired" slot 0
    slots = [(("link 0", "live 0", "gen max"), "retired"),
             (("kind 1", "live 1", "gen 2"), ("e", "square", "side 5")),
             (("link 0", "live 0", "gen 1"), None),
             (("kind 1", "live 1", "gen 1"), ("c", "square", "side 3")),
             (("kind 0", "live 1", "gen 2"), ("f", "circle", "radius 6"))]
    mid = lambda i: x0 + sw * i + sw / 2
    for i, (hdr, obj) in enumerate(slots):
        x = x0 + sw * i
        dead = obj is None or obj == "retired"
        f.text(mid(i), hy - 8, f"slot {i}", 12, weight="normal" if i == 0 else "bold",
               fill=MUTED if i == 0 else INK)
        xx = x
        for j, (w, s) in enumerate(zip(cw, hdr)):
            if i == 0:
                col = GREY
            elif j == 2:
                col = GEN
            else:
                col = GREY if dead else HDR
            f.rect(xx, hy, w, hh, col=col, sw=1.2, rx=0)
            f.text(xx + w / 2, hy + 18, s, 11, fill=MUTED if i == 0 else INK,
                   weight="bold" if j == 2 and i else "normal")
            xx += w
        if dead:
            f.rect(x, by, sw, bh, col=GREY, sw=1.2, rx=0)
            if i == 0:
                f.text(mid(i), by + 28, "retired", 12, fill=MUTED)
                f.text(mid(i), by + 45, "never handed out", 10, fill=MUTED)
            else:
                f.text(mid(i), by + 28, "free", 12, fill=MUTED)
                f.text(mid(i), by + 45, "no object", 10, fill=MUTED)
            continue
        f.rect(x, by, sw, bh, col=FLD, sw=1.3, rx=0)
        name, kind, field = obj
        cx, cy = x + 44, by + bh / 2
        f.text(x + 14, cy + 5, name, 15, weight="bold", mono=True, fill=PTR[0])
        if kind == "circle":
            r = 18
            f.path(f"M {cx - r} {cy} a {r} {r} 0 1 0 {2 * r} 0 a {r} {r} 0 1 0 {-2 * r} 0",
                   INK, 1.6, arrow=False, fill=PAPER)
        else:
            f.rect(cx - 16, cy - 16, 32, 32, sw=1.6, rx=0, fill=PAPER, stroke=INK)
        f.text(x + 94, cy + 5, field, 12)
    # the handles, one under each slot column, and the alive test on each
    py, ph, pw = 240, 44, 116
    f.text(14, py + 27, "handles", 12, "start", fill=PTR[0])
    # name, kind, slot, gen, the slot's header (live, kind, gen), arrow end x offset
    hs = [("a", "circle", 0, 1, 1, (1, 1, 2), -14),
          ("e", "square", 1, 1, 2, (1, 1, 2), 14),
          ("b", "circle", 0, 2, 1, (0, None, 1), 0),
          ("d", "circle", 0, 4, 1, (1, 0, 2), -14),
          ("f", "circle", 0, 4, 2, (1, 0, 2), 14)]
    for i, (name, ty, kd, slot, gen, (hl, hk, hg), dx) in enumerate(hs):
        cx = mid(i)
        ok_live, ok_kind, ok_gen = hl == 1, hk == kd, hg == gen
        ok = ok_live and ok_kind and ok_gen
        col = PTR if ok else BAD
        f.rect(cx - pw / 2, py, pw, ph, col=col, sw=1.5, rx=4)
        f.rich(cx, py + 18, [(name, {"mono": True, "weight": "bold", "fill": col[0]}),
                             (" : Ptr " + ty, {"mono": True})], 12, anchor="middle")
        f.text(cx, py + 35, f"slot {slot}, gen {gen}", 11)
        f.line(cx, py - 2, mid(slot) + dx, by + bh + 4, col[0], 2,
               dash=None if ok else "6,4", arrow=True)
        mark = lambda good: ("✓ ", OK) if good else ("✗ ", BAD[0])
        lines = []
        m, c = mark(ok_live)
        lines.append((m + ("live" if ok_live else "live is 0"), c))
        if hk is None:
            lines.append(("– no kind: free", MUTED))
        else:
            m, c = mark(ok_kind)
            lines.append((m + (f"kind {kd}" if ok_kind else f"kind {kd} ≠ {hk}"), c))
        m, c = mark(ok_gen)
        lines.append((m + (f"gen {gen}" if ok_gen else f"gen {gen} ≠ {hg}"), c))
        for j, (s, c) in enumerate(lines):
            f.text(cx - 40, py + ph + 20 + 17 * j, s, 12, "start", fill=c,
                   weight="normal" if c in (OK, MUTED) else "bold")
        f.text(cx, py + ph + 20 + 17 * 3 + 6, "alive" if ok else "dead", 13, weight="bold",
               fill=OK if ok else BAD[0])
    f.text(20, 398, "Alive: the slot's live bit is 1, and its kind and generation are the "
           "handle's.", 13, "start", fill=MUTED)
    f.text(20, 418, "A dead handle reads 0 and writes nothing. c, alive in slot 3, has no handle "
           "drawn.", 13, "start", fill=MUTED)
    return f.svg("A handle leads straight to its slot",
                 "One table, size class 0, holding circles (kind 0) and squares (kind 1). Each "
                 "slot has a header (kind number or free list link, live bit, generation) and "
                 "an object. Slot 0 is retired: link 0, live 0, the last generation. Slot 1 "
                 "holds a square of side 5, header kind 1, live 1, generation 2. Slot 2 is "
                 "free: link 0, live 0, generation 1. Slot 3 holds a square of side 3 at "
                 "generation 1. Slot 4 holds a circle of radius 6 at generation 2. Handle a, a "
                 "circle handle to slot 1 at generation 1, is dead: the slot holds kind 1 at "
                 "generation 2. Handle e, a square handle to slot 1 at generation 2, is alive. "
                 "Handle b, a circle handle to slot 2 at generation 1, is dead: the live bit "
                 "is 0. Handle d, a circle handle to slot 4 at generation 1, is dead: the slot "
                 "is at generation 2. Handle f, a circle handle to slot 4 at generation 2, is "
                 "alive. The objects are named by their handles: e in slot 1, c in slot 3, f in "
                 "slot 4; c is alive, and its handle is not drawn")


def handle_bits():
    f = Fig(700, 250)
    f.text(20, 30, "A handle: slot and generation in one Nat, the kind in its type", 16,
           "start", "bold")
    xt, x1, x2, x3, xr = 32, 250, 440, 590, 604
    f.text(xt - 14, 62, "handle : type", 13, "start", fill=MUTED)
    f.text((x1 + x2) / 2, 62, "bits 19 and up", 13, fill=MUTED)
    f.text((x2 + x3) / 2, 62, "bits 0 – 18", 13, fill=MUTED)
    f.text(xr, 62, "header kind", 13, "start", fill=MUTED)
    rows = [("a", "Ptr circle", 1, 1, "0"), ("e", "Ptr square", 1, 2, "1"),
            ("f", "Ptr circle", 4, 2, "0")]
    y = 72
    for name, ty, slot, gen, kd in rows:
        f.rich(xt, y + 17, [(name, {"mono": True, "weight": "bold", "fill": PTR[0]}),
                            (" : " + ty, {"mono": True})], 14)
        f.text(xt, y + 34, f"raw = 2^19 · {slot} + {gen}", 12, "start", fill=MUTED, mono=True)
        f.rect(x1, y, x2 - x1, 40, col=PTR, sw=1.3, rx=0)
        f.text((x1 + x2) / 2, y + 25, f"slot = {slot}", 14)
        f.rect(x2, y, x3 - x2, 40, col=GEN, sw=1.3, rx=0)
        f.text((x2 + x3) / 2, y + 25, f"generation = {gen}", 14, weight="bold")
        f.text(xr, y + 25, f"must be {kd}", 13, "start", "bold")
        y += 50
    # the kind is in the type, not in the number
    f.rect(xt - 14, 68, 214, 156, sw=2, rx=4, fill="none", stroke=INK, dash="6,4")
    f.text(xt - 14, 242, "the kind: in the type, not in the number", 12, "start", "bold")
    f.text(x1, 242, "a and e name slot 1; their types ask for different kinds", 12,
           "start", fill=MUTED)
    return f.svg("What a handle is made of",
                 "A handle is one Nat: the slot number in bits 19 and up, the generation in bits "
                 "0 to 18. Its kind is in its type, Ptr circle or Ptr square, and fixes the kind "
                 "number the slot's header must hold: 0 for a circle, 1 for a square. a is slot "
                 "1 at generation 1, e slot 1 at generation 2, f slot 4 at generation 2")


def store_map():
    f = Fig(700, 340)
    f.text(20, 30, "A store: one table per size class", 16, "start", "bold")
    # left: the 32 tables
    rows = [("class 0", "1 word", ""), ("class 1", "2 words", "node"), ("class 2", "3 words", "edge"),
            ("class 3", "4 words", ""), ("class 4", "6 words", ""), ("⋮", "", ""),
            ("class 31", "", "")]
    x0, y0, rw, rh = 20, 50, 230, 32
    f.text(x0, y0 - 4 + 0, "", 12)
    for i, (c, w, k) in enumerate(rows):
        y = y0 + i * rh
        if c == "⋮":
            f.text(x0 + 40, y + 21, "⋮", 16)
            continue
        hi = c == "class 2"
        f.rect(x0, y, rw, rh - 4, col=(INK, "#ffffff"), sw=2.5 if hi else 1)
        f.text(x0 + 10, y + 19, c, 13, "start", "bold" if hi else "normal")
        f.text(x0 + 78, y + 19, w, 13, "start", fill=MUTED)
        if k:
            f.text(x0 + rw - 10, y + 19, k, 13, "end", "bold", mono=True)
    f.text(x0, y0 + 7 * rh + 18, "A kind's width picks its class;", 13, "start", fill=MUTED)
    f.text(x0, y0 + 7 * rh + 36, "kinds of one class share a table.", 13, "start", fill=MUTED)

    # right: the table of class 2
    tx, ty, tw, th = 300, 50, 380, 272
    f.rect(tx, ty, tw, th, col=(INK, "#ffffff"), sw=1.5, rx=6)
    f.text(tx + 12, ty + 22, "Table of class 2: slots 3 words wide", 14, "start", "bold")
    f.line(x0 + rw, y0 + 2 * rh + 14, tx, ty + 22 + 0, INK, 1.5, arrow=True)

    cw = 20
    # hdr: one word per slot, contiguous
    hx, hy = tx + 70, ty + 50
    f.text(tx + 14, hy + 17, "hdr", 14, "start", "bold", fill=HDR[0], mono=True)
    for s in range(5):
        col = GREY if s == 0 else HDR
        f.rect(hx + s * cw, hy, cw, 24, col=col, sw=1.2, rx=0)
        f.text(hx + s * cw + cw / 2, hy + 17, str(s), 12, fill=MUTED if s == 0 else INK)
    f.text(hx + 5 * cw + 12, hy + 17, "one word per slot", 13, "start", fill=MUTED)

    # fld: three words per slot
    fx, fy = tx + 70, ty + 140
    f.text(tx + 14, fy + 17, "fld", 14, "start", "bold", fill=FLD[0], mono=True)
    for s in range(5):
        for j in range(3):
            col = GREY if s == 0 else FLD
            f.rect(fx + (3 * s + j) * cw, fy, cw, 24, col=col, sw=1.2, rx=0)
        f.text(fx + 3 * s * cw + 1.5 * cw, fy + 42, f"slot {s}", 12, fill=MUTED)
        # slot s's header word leads to slot s's field words
        f.line(hx + s * cw + cw / 2, hy + 24, fx + 3 * s * cw + 1.5 * cw, fy, GREY[0], 1,
               dash="3,3")
    # brackets: slot boundaries
    for s in range(6):
        f.line(fx + 3 * s * cw, fy - 4, fx + 3 * s * cw, fy + 28, INK, 1.6)
    f.rich(tx + 14, fy + 72, [("a field of slot ", {}), ("s", {"mono": True}),
                              (" is at ", {}), ("fld[s × 3 + field index]", {"mono": True})], 13)
    f.rich(tx + 14, fy + 94, [("Table.next = 5", {"mono": True}),
                              ("   first slot never used", {"fill": MUTED})], 13)
    f.text(tx + 14, fy + 114, "slot 0 is retired when the table is made (grey)", 13, "start",
           fill=MUTED)
    return f.svg("A store: one table per size class",
                 "A store holds one table per size class; a table is a header memory with one "
                 "word per slot and a field memory with a slot's width of words per slot")


def two_memories():
    f = Fig(700, 320)
    f.text(20, 30, "Chain: b made first (value 7, next .nil), then a (value 5, next b)", 15,
           "start", "bold")
    cw = 64
    # hdr: one word per slot, drawn in the middle of the slot's column
    hx, hy = 110, 72
    f.text(20, hy + 24, "hdr", 15, "start", "bold", fill=HDR[0], mono=True)
    hlab = ["retired", "b's hdr", "a's hdr"]
    for s in range(3):
        col = GREY if s == 0 else HDR
        cx = hx + s * 2 * cw + cw / 2
        f.rect(cx, hy, cw, 36, col=col, sw=1.3, rx=0)
        f.text(cx + cw / 2, hy + 23, hlab[s], 12, fill=MUTED if s == 0 else INK)
        f.text(cx + cw / 2, hy - 8, f"hdr[{s}]", 12, fill=MUTED, mono=True)
    # fld: two words per slot
    fx, fy = 110, 160
    f.text(20, fy + 32, "fld", 15, "start", "bold", fill=FLD[0], mono=True)
    vals = ["0", "0", "7", ".nil", "5", "b"]
    labs = ["", "", "b.value", "b.next", "a.value", "a.next"]
    for i in range(6):
        col = GREY if i < 2 else FLD
        if i == 5:
            col = PTR
        f.rect(fx + i * cw, fy, cw, 52, col=col, sw=1.3, rx=0)
        f.text(fx + i * cw + cw / 2, fy + 40, vals[i], 15, mono=True,
               fill=MUTED if i < 2 else INK, weight="bold" if i == 5 else "normal")
        f.text(fx + i * cw + cw / 2, fy + 17, labs[i], 11, mono=True, fill=MUTED)
        f.text(fx + i * cw + cw / 2, fy - 8, f"fld[{i}]", 12, fill=MUTED, mono=True)
    for s in range(4):
        f.line(fx + 2 * s * cw, hy - 24, fx + 2 * s * cw, fy + 56, INK, 2)
    for s, name in enumerate(["slot 0", "slot 1: b", "slot 2: a"]):
        f.text(fx + 2 * s * cw + cw, fy + 80, name, 14, weight="bold",
               fill=MUTED if s == 0 else INK)
    # a.next holds b's handle: it leads to slot 1
    x5 = fx + 5 * cw + cw / 2
    f.path(f"M {x5} {fy + 52} L {x5} {fy + 118} L {fx + 3 * cw} {fy + 118} L {fx + 3 * cw} {fy + 88}",
           PTR[0], 2)
    f.text(fx + 4 * cw, fy + 140, "b's handle: slot 1, generation 1", 13, fill=PTR[0])
    # address formulas
    f.text(fx + 6 * cw + 14, hy + 23, "hdr[slot]", 13, "start", mono=True)
    f.text(fx + 6 * cw + 14, fy + 22, "fld[slot × 2", 13, "start", mono=True)
    f.text(fx + 6 * cw + 14, fy + 40, "    + index]", 13, "start", mono=True)
    return f.svg("Two memories: hdr and fld",
                 "Two memories: hdr holds one header word per slot, fld holds two field words per "
                 "slot; a.next in fld[5] holds a handle to slot 1, where b is")


def header_words():
    f = Fig(700, 588)
    f.text(20, 30, "The header words of section 1's table, four steps on", 16, "start", "bold")
    # ---- part 1: the table's header words over four steps
    cw = (40, 34, 50)                  # a header word: kind or link, live bit, generation
    ww = sum(cw)
    x0, gap = 100, 24
    xs = [x0 + (ww + gap) * i for i in range(4)]
    heads = [("1. section 1's end", "as in the first figure"), ("2. g = new circle", "takes slot 2"),
             ("3. free c, free g", "both go on the list"),
             ("4. slot 2 used up", "2^19 − 3 uses later, not drawn",
              "freed at gen max: retired")]
    for x, (a, *bs) in zip(xs, heads):
        f.text(x, 62, a, 12, "start", "bold")
        for k, b in enumerate(bs):
            f.text(x, 78 + 15 * k, b, 11, "start", fill=MUTED)
    y0, rh = 106, 30
    R = ("retired",)
    L = lambda s, g: ("link " + str(s), "live 0", "gen " + str(g))
    K = lambda k, g: ("kind " + str(k), "live 1", "gen " + str(g))
    # cols[c][slot]; None is the zero header of a slot never used
    cols = [[L(0, "max"), K(1, 2), L(0, 1), K(1, 1), K(0, 2), None],
            [L(0, "max"), K(1, 2), K(0, 2), K(1, 1), K(0, 2), None],
            [L(0, "max"), K(1, 2), L(3, 2), L(0, 1), K(0, 2), None],
            [L(0, "max"), K(1, 2), L(0, "max"), L(0, 1), K(0, 2), None]]
    changed = {(1, 2), (2, 2), (2, 3), (3, 2)}
    for s in range(6):
        y = y0 + rh * s
        f.text(16, y + 19, f"hdr[{s}]", 12, "start", mono=True, fill=HDR[0])
        for c, x in enumerate(xs):
            w = cols[c][s]
            if w is None:
                f.rect(x, y, ww, rh - 4, col=GREY, sw=1.2, rx=0)
                f.text(x + ww / 2, y + 17, "0: never used", 11, fill=MUTED)
                continue
            retired = w[0] == "link 0" and w[2] == "gen max"
            dead = w[1] == "live 0"
            xx = x
            for j, (cwj, lab) in enumerate(zip(cw, w)):
                col = GREY if retired else (GEN if j == 2 else (GREY if dead else HDR))
                bold = j == 2 and not retired or (j == 0 and lab == "link 3")
                f.rect(xx, y, cwj, rh - 4, col=col, sw=1.2, rx=0)
                f.text(xx + cwj / 2, y + 17, lab, 11, weight="bold" if bold else "normal",
                       fill=MUTED if retired else INK)
                xx += cwj
            if (c, s) in changed:
                f.rect(x, y, ww, rh - 4, sw=2.6, rx=0, fill="none", stroke=INK)
    # the link in column 3: slot 2's header names slot 3
    x = xs[2]
    f.path(f"M {x - 2} {y0 + rh * 2 + 13} C {x - 14} {y0 + rh * 2 + 16} {x - 14} "
           f"{y0 + rh * 3 + 10} {x - 3} {y0 + rh * 3 + 13}", HDR[0], 1.6)
    # freeHead, next and the list under each column
    yb = y0 + rh * 6 + 8
    f.text(16, yb + 14, "freeHead", 12, "start", mono=True)
    f.text(16, yb + 32, "Table.next", 12, "start", mono=True)
    f.text(16, yb + 50, "free list", 12, "start", fill=MUTED)
    lists = [("2", "5", "2 → end"), ("0", "5", "empty"), ("2", "5", "2 → 3 → end"),
             ("3", "5", "3 → end")]
    for c, (x, (h, n, l)) in enumerate(zip(xs, lists)):
        f.text(x + ww / 2, yb + 14, h, 12, weight="bold" if c else "normal", mono=True)
        f.text(x + ww / 2, yb + 32, n, 12, mono=True)
        f.text(x + ww / 2, yb + 50, l, 12, fill=MUTED)
    # ---- part 2: two of those words, and a handle, in bits
    yp = yb + 76
    f.line(20, yp, 680, yp, GREY[0], 1, dash="4,4")
    f.text(20, yp + 24, "Three words in bits: the generation sits in the same bits in each",
           13, "start", "bold")
    x1, x2, x3, x4 = 240, 400, 460, 580          # bits 20+ | bit 19 | bits 0-18
    f.text((x1 + x2) / 2, yp + 46, "bits 20 and up", 12, fill=MUTED)
    f.text((x2 + x3) / 2, yp + 46, "bit 19", 12, fill=MUTED)
    f.text((x3 + x4) / 2, yp + 46, "bits 0 – 18", 12, fill=MUTED)
    rows = [("hdr[1]", "1572866 = mkHdr 1 2", HDR[0],
             [(x1, x2, HDR, "kind 1"), (x2, x3, HDR, "live 1"), (x3, x4, GEN, "gen 2")]),
            ("hdr[2]", "3145730 = deadHdr 3 2  (step 3)", HDR[0],
             [(x1, x2, GREY, "link 3"), (x2, x3, GREY, "live 0"), (x3, x4, GEN, "gen 2")]),
            ("e", "524290 = mkRaw 1 2", PTR[0],
             [(x1, x3, PTR, "slot 1"), (x3, x4, GEN, "gen 2")])]
    y = yp + 54
    for name, val, nc, cells in rows:
        f.text(20, y + 15, name, 13, "start", "bold", mono=True, fill=nc)
        f.text(20, y + 31, val, 11, "start", mono=True, fill=MUTED)
        for a, b_, col, lab in cells:
            f.rect(a, y, b_ - a, 34, col=col, sw=1.3, rx=0)
            f.text((a + b_) / 2, y + 22, lab, 13, weight="bold" if col is GEN else "normal")
        y += 44
    f.rect(x3 - 4, yp + 50, x4 - x3 + 8, 136, sw=2.4, rx=4, fill="none", stroke=GEN[0],
           dash="6,4")
    f.rich(x4 + 10, yp + 120, [("h % 2^19", {"mono": True, "weight": "bold"})], 12)
    f.text(x4 + 10, yp + 136, "= 2 in all", 12, "start", fill=MUTED)
    yy = y + 14
    f.rich(20, yy, [("alive e:  ", {"weight": "bold", "fill": OK}),
                    ("hdr[1] == mkHdr 1 (genOf e)", {"mono": True}),
                    ("  1572866 = 1572866, equal", {"fill": OK}),
                    ("   (1 is a square's kind number)", {"fill": MUTED})], 12)
    return f.svg("The header words of section 1's table, four steps on",
                 "Six header words, hdr[0] to hdr[5], over four steps. 1: as section 1 left "
                 "them; slot 2 is free with link 0 at generation 1, freeHead is 2, "
                 "Table.next is 5. "
                 "2: a new circle g takes slot 2 at generation 2, and freeHead becomes 0. 3: "
                 "freeing c and then g puts slot 3 and then slot 2 on the list: hdr[2] is link "
                 "3, live 0, generation 2, and freeHead is 2. 4, after 2^19 - 3 more uses of "
                 "slot 2 that are not drawn: slot 2 is taken and freed until "
                 "its generation is the largest, 2^19 - 1; that free retires it, writing link 0, "
                 "live 0, the largest generation, as in slot 0, and freeHead stays 3. Below, "
                 "hdr[1] = 1572866 is kind 1, live 1, generation 2; hdr[2] in step 3 is 3145730, "
                 "link 3, live 0, generation 2; handle e = 524290 is slot 1, generation 2. The "
                 "generation is bits 0 to 18 in all three. alive e compares hdr[1] with mkHdr 1 "
                 "(genOf e), and both are 1572866")


def read_and_new():
    f = Fig(700, 500)
    f.text(20, 30, "A generated read and a generated new, on section 1's table", 16, "start",
           "bold")
    f.text(72, 56, "size class 0, slot width 1: slot s is hdr[s] and fld[s * 1]", 13, "start",
           fill=MUTED)
    hy, hh, fy, fh = 90, 28, 118, 32
    f.text(14, hy + 19, "hdr", 12, "start", mono=True, fill=HDR[0])
    f.text(14, fy + 21, "fld", 12, "start", mono=True, fill=FLD[0])
    x0, sw = 72, 116
    cw = (36, 32, 48)        # a header word: kind or link, live bit, generation
    mid = lambda i: x0 + sw * i + sw / 2
    # the table after step 2: (header, field word, field label); slot 2 is what `new` wrote
    slots = [(("link 0", "live 0", "gen max"), "0", None),
             (("kind 1", "live 1", "gen 2"), "5", "e.side"),
             (("kind 0", "live 1", "gen 2"), "7", "g.radius"),
             (("kind 1", "live 1", "gen 1"), "3", "c.side"),
             (("kind 0", "live 1", "gen 2"), "6", "f.radius")]
    for i, (hdr, val, lab) in enumerate(slots):
        x = x0 + sw * i
        f.text(mid(i), hy - 8, f"slot {i}", 12, weight="normal" if i == 0 else "bold",
               fill=MUTED if i == 0 else INK)
        xx = x
        for j, (w, s) in enumerate(zip(cw, hdr)):
            col = GREY if i == 0 else (GEN if j == 2 else HDR)
            f.rect(xx, hy, w, hh, col=col, sw=1.2, rx=0)
            f.text(xx + w / 2, hy + 18, s, 11, fill=MUTED if i == 0 else INK,
                   weight="bold" if j == 2 and i else "normal")
            xx += w
        f.rect(x, fy, sw, fh, col=GREY if i == 0 else FLD, sw=1.2, rx=0)
        if lab:
            f.text(x + 10, fy + 21, lab, 11, "start", fill=MUTED)
        f.text(x + sw - 14, fy + 22, val, 15, "end", "bold", fill=MUTED if i == 0 else INK)
        if i == 2:      # the two words `new` wrote
            f.rect(x, hy, sw, hh, sw=2.8, rx=0, fill="none", stroke=INK)
            f.rect(x, fy, sw, fh, sw=2.8, rx=0, fill="none", stroke=INK)
    # ---- the two steps, one panel each
    py = 210
    f.line(350, py - 8, 350, 440, GREY[0], 1, dash="4,4")
    panels = [
        (20, "1. read", "Shapes.square.side s e", PTR[0],
         "e: slot 1, gen 2.  The macro fixes the square's", "class 0, width 1, index 0, kind 1:",
         [("tabs[0]", "the table of class 0"),
          ("hdr[1] == mkHdr 1 2", "1572866 = 1572866: alive"),
          ("fld[1 * 1 + 0]", "reads 5")]),
        (366, "2. new", "Shapes.circle.new s 7", INK,
         "The macro fixes the circle's class 0, width 1,", "index 0, kind 0. freeHead is 2:",
         [("tabs[0]", "the table of class 0, taken out"),
          ("hdr[2]", "link 0, gen 1: the claim; freeHead := 0"),
          ("hdr[2] := mkHdr 0 2", "kind 0, live 1, gen 1 + 1 = 2"),
          ("fld[2 * 1 + 0] := 7", "the circle's radius")])]
    for x, head, call, col, n1, n2, steps in panels:
        f.rich(x, py + 12, [(head + "  ", {"weight": "bold"}),
                            (call, {"mono": True, "weight": "bold", "fill": col})], 13)
        f.text(x, py + 36, n1, 12, "start", fill=MUTED)
        f.text(x, py + 53, n2, 12, "start", fill=MUTED)
        for j, (code, what) in enumerate(steps):
            y = py + 84 + 40 * j
            f.text(x, y, code, 13, "start", mono=True, weight="bold")
            f.text(x + 14, y + 17, what, 12, "start", fill=MUTED)
    # the read follows e to slot 1; new's two writes are the outlined words of slot 2
    f.line(170, py - 4, mid(1) - 10, fy + fh + 4, PTR[0], 2, arrow=True)
    f.line(470, py - 4, mid(2) + 20, fy + fh + 4, INK, 1.6, arrow=True)
    f.text(20, 458, "No field list, no codec lookup, no closure: each line is one array access.",
           13, "start")
    f.text(20, 478, "Thick outline: a word new wrote. The handle it returns, g, is slot 2, gen 2.",
           13, "start", fill=MUTED)
    return f.svg("A generated read and a generated new, on section 1's table",
                 "Section 1's table: one table of size class 0, slot width 1. Step 1 reads "
                 "Shapes.square.side s e, with e at slot 1, generation 2; the macro has fixed "
                 "class 0, width 1, index 0, kind 1, so the read is tabs[0], then hdr[1] == "
                 "mkHdr 1 2 (1572866 on both sides, alive), then fld[1 * 1 + 0], which holds 5. "
                 "Step 2 runs Shapes.circle.new s 7: the claim takes slot 2 off the free list at "
                 "generation 2 and sets freeHead to 0, reading hdr[2] (link 0, generation 1), then writes hdr[2] := mkHdr 0 2 and "
                 "fld[2 * 1 + 0] := 7. Those two words are outlined. The new handle g is slot 2, "
                 "generation 2")


def laws():
    f = Fig(900, 860)
    f.text(20, 30, "The laws, one step at a time: what each operation changes, and what it keeps",
           16, "start", "bold")
    f.text(20, 52, "Section 1's table, slots 1 to 4 (slot 0 is retired). b is a dead handle to "
           "slot 2. Thick outline: the words a step wrote. Orange: a read.", 12, "start",
           fill=MUTED)
    x0, sw = 82, 118
    cw = (40, 34, 44)        # a header word: kind or link, live bit, generation
    hh, oh = 22, 34
    lx = 565                 # the laws column
    K = lambda k, g: ("kind " + str(k), "live 1", "gen " + str(g))
    L = lambda l, g: ("link " + str(l), "live 0", "gen " + str(g))
    E = lambda v: ("e", "square", f"side {v}")
    C = ("c", "square", "side 3")
    F = ("f", "circle", "radius 6")
    G = ("g", "circle", "radius 7")
    S0 = [(K(1, 2), E(5)), (L(0, 1), None), (K(1, 1), C), (K(0, 2), F)]
    S1 = [(K(1, 2), E(9)), (L(0, 1), None), (K(1, 1), C), (K(0, 2), F)]
    S2 = [(K(1, 2), E(9)), (K(0, 2), G), (K(1, 1), C), (K(0, 2), F)]
    S3 = [(K(1, 2), E(9)), (K(0, 2), G), (L(0, 1), None), (K(0, 2), F)]

    def table(y, name, slots, changed=(), first=False, reads=(), sub=None):
        f.text(20, y + 34, name, 15, "start", "bold", mono=True)
        if sub:
            f.text(20, y + 50, sub, 10, "start", fill=MUTED)
        for i, (hdr, obj) in enumerate(slots):
            x = x0 + sw * i
            if first:
                f.text(x + sw / 2, y - 4, f"slot {i + 1}", 12, weight="bold")
            dead = obj is None
            xx = x
            for j, (w, s) in enumerate(zip(cw, hdr)):
                c_ = GEN if j == 2 else (GREY if dead else HDR)
                f.rect(xx, y, w, hh, col=c_, sw=1.2, rx=0)
                f.text(xx + w / 2, y + 15, s, 10, weight="bold" if j == 2 else "normal")
                xx += w
            oy = y + hh
            if dead:
                f.rect(x, oy, sw, oh, col=GREY, sw=1.2, rx=0)
                f.text(x + sw / 2, oy + 22, "free", 12, fill=MUTED)
            else:
                f.rect(x, oy, sw, oh, col=FLD, sw=1.3, rx=0)
                hn, shape, field = obj
                f.text(x + 12, oy + 22, hn, 14, weight="bold", mono=True, fill=PTR[0])
                cx, cy = x + 34, oy + oh / 2
                if shape == "circle":
                    r = 10
                    f.path(f"M {cx - r} {cy} a {r} {r} 0 1 0 {2 * r} 0 a {r} {r} 0 1 0 "
                           f"{-2 * r} 0", INK, 1.3, arrow=False, fill=PAPER)
                else:
                    f.rect(cx - 9, cy - 9, 18, 18, sw=1.3, rx=0, fill=PAPER, stroke=INK)
                f.text(x + 52, oy + 22, field, 12, "start")
            if (i, "h") in changed:
                f.rect(x, y, sw, hh, sw=2.8, rx=0, fill="none", stroke=INK)
            if (i, "o") in changed:
                f.rect(x, oy, sw, oh, sw=2.8, rx=0, fill="none", stroke=INK)
        for k, (law, says) in enumerate(reads):
            ry = y + (hh + oh) / 2 - 11 * (len(reads) - 1) + 4 + 22 * k
            f.text(lx, ry, law, 12, "start", "bold", mono=True, fill=PTR[0])
            f.text(lx + 115, ry, says, 12, "start", mono=True)
        return y + hh + oh

    def step(y, op, laws, gap=None):
        """A down arrow labelled with the operation; the laws it shows, to the right."""
        h = gap or max(64, 22 * len(laws) + 20)
        ax = x0 + 2 * sw
        f.line(ax, y + 6, ax, y + h - 6, INK, 1.8, arrow=True)
        f.rich(ax + 14, y + h / 2 + 5, [(op, {"mono": True, "weight": "bold"})], 13)
        ly = y + h / 2 - 11 * (len(laws) - 1) + 4
        for k, (law, says, col) in enumerate(laws):
            f.text(lx, ly + 22 * k, law, 12, "start", "bold", mono=True, fill=col)
            f.text(lx + 115, ly + 22 * k, says, 12, "start", mono=True)
        return y + h

    y = 92
    y = table(y, "s0", S0, first=True)
    y = step(y, "set b radius 9", [("set_dead", "b is dead: store unchanged", INK)])
    y = table(y, "s0", S0, sub="unchanged")
    y = step(y, "set e side 9", [("get_set_self", "e.side = 9", INK),
                                 ("get_set_other", "c.side, f.radius: unchanged", OK),
                                 ("alive_set", "every header: unchanged", OK)])
    y = table(y, "s1", S1, {(0, "o")}, reads=[("get e side", "9   (get_set_self)"),
                                              ("get b radius", "0   (get_dead)")])
    y = step(y, "g := new circle 7", [("alloc_fresh", "g alive, g.radius = 7", INK),
                                           ("alloc_fresh", "e, c, f: unchanged", OK),
                                           ("alloc_fresh", "b: still dead", OK)])
    y = table(y, "s2", S2, {(1, "h"), (1, "o")})
    y = step(y, "free c", [("free_dead", "c dead: c.side reads 0", INK),
                           ("free_dead", "e, g, f: unchanged", OK)])
    y = table(y, "s3", S3, {(2, "h")})
    f.line(20, y + 20, 880, y + 20, GREY[0], 1, dash="4,4")
    f.rich(20, y + 44, [("freed_*  ", {"mono": True, "weight": "bold"}),
                        ("b was freed before s0: it stays dead in s0 to s3, and in every store "
                         "after.", {"fill": MUTED})], 12)
    f.rich(20, y + 66, [("Laws stated loosely: the hypotheses (alive, a different field, ...) are "
                         "left out. The table below the figure has them.", {"fill": MUTED})], 12)
    f.h = y + 84
    return f.svg("The laws, one step at a time",
                 "Section 1's table in a chain of stores. set b radius 9 on dead b leaves the "
                 "store unchanged (set_dead). set e side 9: e's side is 9 (get_set_self), c and f "
                 "and every header unchanged (get_set_other, alive_set). Reads: e's side is 9, "
                 "dead b's radius is 0 (get_dead). new circle 7 makes g alive with radius 7 in "
                 "slot 2, the rest unchanged, b still dead (alloc_fresh). free c: c is dead and "
                 "reads 0, the rest unchanged (free_dead). b stays dead throughout (freed_*)")

def own_ops():
    f = Fig(700, 700)
    f.text(20, 30, "Stack: a put, a take and a free, in three memories", 16, "start", "bold")
    f.text(20, 52, "Class 1, slots 1 and 2. Slot 0 is retired and not drawn. s2 and s3 both "
           "start from s1.", 12, "start", fill=MUTED)
    x0, sw = 170, 160
    hw = (52, 46, 62)        # a header word: kind or link, live bit, generation
    hh, fh, ph = 24, 34, 28
    K = lambda g: ("kind 0", "live 1", "gen " + str(g))
    L = lambda l, g: ("link " + str(l), "live 0", "gen " + str(g))
    NIL, B = ("next", ".nil"), ("next", "b")
    # each slot: (header, (value, next), par, dead)
    rows = [
        ("s0", "b := new 7", "a := new 5", None,
         [(K(1), ("7", NIL), ("0", ""), False), (K(1), ("5", NIL), ("0", ""), False)], set(),
         [[("", "Both alive; nothing owns either, so both par words are 0.")]]),
        ("s1", "put a.next b", None, INK,
         [(K(1), ("7", NIL), ("161", "a.next"), False), (K(1), ("5", B), ("0", ""), False)],
         {(1, "next"), (0, "par")},
         [[("", "a.next holds b's handle; par[1] names the field that holds b:")],
          [("161 = 5 × 32 + 1", {"mono": True, "weight": "bold", "fill": PAR[0]}),
           ("   5: a.next is fld[5] (slot 2 × 2 words + index 1);  1: class 1",
            {"fill": PAR[0]})],
          [("free b  ", {"mono": True, "weight": "bold", "fill": BAD[0]}),
           ("refused: par[1] ≠ 0, b has an owner", {"fill": BAD[0]})]]),
        ("s2", "take a.next", "from s1", INK,
         [(K(1), ("7", NIL), ("0", ""), False), (K(1), ("5", NIL), ("0", ""), False)],
         {(1, "next"), (0, "par")},
         [[("", "Hands back b: alive, with no owner, so put or free may take it.")]]),
        ("s3", "free a", "from s1", INK,
         [(K(1), ("7", NIL), ("0", ""), False), (L(0, 1), ("5", B), ("0", ""), True)],
         {(1, "hdr"), (0, "par")},
         [[("", "a is dead, and par[1] is cleared: b is alive with no owner, as after a take.")],
          [("", "b is leaked unless a handle to it was kept. a's words stay; get reads 0.")]]),
    ]
    y = 92
    for name, what, what2, col, slots, changed, notes in rows:
        f.text(20, y + 22, name, 15, "start", "bold", mono=True)
        f.text(20, y + 42, what, 11, "start", mono=True, fill=col or MUTED,
               weight="bold" if col else "normal")
        if what2:
            f.text(20, y + 58, what2, 11, "start", mono=what2 != "from s1",
                   fill=MUTED if what2 == "from s1" else MUTED)
        for i, (hdr, (val, nxt), (pv, pl), dead) in enumerate(slots):
            x = x0 + sw * i
            if y == 92:
                f.text(x + sw / 2, y - 4, f"slot {i + 1}: {'ba'[i]}", 12, weight="bold")
            xx = x
            for j, (w, s) in enumerate(zip(hw, hdr)):
                c_ = GEN if j == 2 else (GREY if dead else HDR)
                f.rect(xx, y + 4, w, hh, col=c_, sw=1.2, rx=0)
                f.text(xx + w / 2, y + 21, s, 11, weight="bold" if j == 2 else "normal")
                xx += w
            fy = y + 4 + hh
            fc = GREY if dead else FLD
            f.rect(x, fy, sw / 2, fh, col=fc, sw=1.2, rx=0)
            f.text(x + sw / 4, fy + 25, f"value {val}", 12, fill=MUTED if dead else INK)
            ptr = nxt[1] == "b"
            f.rect(x + sw / 2, fy, sw / 2, fh, col=GREY if dead else (PTR if ptr else FLD),
                   sw=1.2, rx=0)
            f.rich(x + sw * 3 / 4, fy + 25,
                   [("next ", {"fill": MUTED if dead else INK}),
                    (nxt[1], {"mono": True, "weight": "bold" if ptr else "normal",
                              "fill": MUTED if dead else (PTR[0] if ptr else INK)})],
                   12, anchor="middle")
            for j in range(2):   # each field word's address in fld
                f.text(x + 3 + j * sw / 2, fy + 10, f"fld[{2 * (i + 1) + j}]", 8, "start",
                       fill=MUTED, mono=True)
            py = fy + fh
            f.rect(x, py, sw, ph, col=PAR if pv != "0" else GREY, sw=1.2, rx=0)
            f.rich(x + sw / 2, py + 19,
                   [(pv, {"mono": True, "weight": "bold" if pv != "0" else "normal",
                          "fill": PAR[0] if pv != "0" else MUTED})] +
                   ([("  (" + pl + ")", {"fill": PAR[0]})] if pl else []), 12, anchor="middle")
            if (i, "hdr") in changed:
                f.rect(x, y + 4, sw, hh, sw=2.8, rx=0, fill="none", stroke=INK)
            if (i, "next") in changed:
                f.rect(x + sw / 2, fy, sw / 2, fh, sw=2.8, rx=0, fill="none", stroke=INK)
            if (i, "par") in changed:
                f.rect(x, py, sw, ph, sw=2.8, rx=0, fill="none", stroke=INK)
        # which memory each line is
        lx = x0 + 2 * sw + 12
        f.text(lx, y + 21, "hdr", 12, "start", "bold", fill=HDR[0], mono=True)
        f.text(lx, y + 4 + hh + 22, "fld", 12, "start", "bold", fill=FLD[0], mono=True)
        f.text(lx, y + 4 + hh + fh + 19, "par", 12, "start", "bold", fill=PAR[0], mono=True)
        ly = y + 4 + hh + fh + ph + 20
        for k, line in enumerate(notes):
            runs = []
            for a, b in line:
                if isinstance(b, dict):
                    runs.append((a, b))
                else:
                    runs.append((b, {"fill": MUTED}))
            f.rich(x0, ly + 17 * k, runs, 12)
        y += 4 + hh + fh + ph + 20 + 17 * len(notes) + 18
    f.line(20, y - 6, 680, y - 6, GREY[0], 1, dash="4,4")
    f.text(20, y + 14, "Thick outline: the words a step wrote. Every other word is as it was.",
           12, "start", fill=MUTED)
    f.text(20, y + 34, "par[slot]: 0 when nothing owns the object, else the owning field's "
           "address × 32 + the owner's class.", 12, "start", fill=MUTED)
    f.h = y + 50
    return f.svg("Stack: a put, a take and a free, in three memories",
                 "Two cells of Stack, b in slot 1 (value 7) and a in slot 2 (value 5), each "
                 "drawn as its header word, its two field words and its par word. s0: both "
                 "alive, both next fields .nil, both par words 0. s1, put a.next b: a.next holds "
                 "b and par[1] becomes 161 = 5 * 32 + 1: a.next is fld[5] and the class is 1; "
                 "free b is refused. s2, take a.next from s1: a.next is .nil again and par[1] is "
                 "0; b comes back alive with no owner. s3, free a from s1: a's header becomes "
                 "link 0, live 0, generation 1, and par[1] becomes 0; b stays alive with no owner, "
                 "leaked unless a handle to it was kept")


def why_check():
    f = Fig(780, 600)
    f.text(20, 30, "Reading b through a.next: when the header test can fail", 16, "start", "bold")
    f.text(20, 52, "Two slots of one class: b in slot 1, a in slot 2. a.next holds b's handle: "
           "slot 1, gen 1.", 12, "start", fill=MUTED)
    x0, sw = 250, 170
    hw = (52, 50, 68)
    hh, fh, ph = 24, 34, 26

    def slots(y, cells, par=None):
        # cells: (title, header triple, dead, value text, next text)
        for i, (title, hdr, dead, val, nxt) in enumerate(cells):
            x = x0 + sw * i
            f.text(x + sw / 2, y - 6, title, 12, weight="bold")
            xx = x
            for j, (w, s) in enumerate(zip(hw, hdr)):
                c_ = GEN if j == 2 else (GREY if dead else HDR)
                f.rect(xx, y, w, hh, col=c_, sw=1.2, rx=0)
                f.text(xx + w / 2, y + 17, s, 11, weight="bold" if j == 2 else "normal")
                xx += w
            fy = y + hh
            f.rect(x, fy, sw / 2, fh, col=FLD, sw=1.2, rx=0)
            f.text(x + sw / 4, fy + 22, val, 12)
            ptr = nxt not in (".nil", "")
            f.rect(x + sw / 2, fy, sw / 2, fh, col=PTR if ptr else FLD, sw=1.2, rx=0)
            f.rich(x + sw * 3 / 4, fy + 22,
                   [("next ", {}), (nxt, {"mono": True, "weight": "bold" if ptr else "normal",
                                          "fill": PTR[0] if ptr else INK})], 12, anchor="middle")
            if par:
                pv, pl = par[i]
                f.rect(x, fy + fh, sw, ph, col=PAR if pv != "0" else GREY, sw=1.2, rx=0)
                f.rich(x + sw / 2, fy + fh + 18,
                       [(pv, {"mono": True, "weight": "bold" if pv != "0" else "normal",
                              "fill": PAR[0] if pv != "0" else MUTED})] +
                       ([("  (" + pl + ")", {"fill": PAR[0]})] if pl else []), 12,
                       anchor="middle")
        lx = x0 + 2 * sw + 10
        f.text(lx, y + 17, "hdr", 12, "start", "bold", fill=HDR[0], mono=True)
        f.text(lx, y + hh + 22, "fld", 12, "start", "bold", fill=FLD[0], mono=True)
        if par:
            f.text(lx, y + hh + fh + 18, "par", 12, "start", "bold", fill=PAR[0], mono=True)

    # ---- weak next
    y = 96
    f.text(20, y - 14, "weak next  (Chain: next : Ptr? cell)", 14, "start", "bold")
    steps = [("a.next := b", INK), ("free b", INK), ("x := new 3", INK)]
    for k, (t, c) in enumerate(steps):
        f.text(20, y + 14 + 18 * k, t, 12, "start", mono=True, fill=c)
    f.text(20, y + 14 + 18 * 3, "all allowed: x reuses", 11, "start", fill=MUTED)
    f.text(20, y + 14 + 18 * 3 + 15, "slot 1, at gen 2", 11, "start", fill=MUTED)
    slots(y, [("slot 1: x (was b)", ("kind 0", "live 1", "gen 2"), False, "value 3", ".nil"),
              ("slot 2: a", ("kind 0", "live 1", "gen 1"), False, "value 5", "b")])
    ry = y + hh + fh + 34
    f.rich(x0, ry, [("value s b", {"mono": True, "weight": "bold"}),
                    ("   tests  ", {"fill": MUTED}),
                    ("hdr[1] == mkHdr 0 1", {"mono": True, "weight": "bold", "fill": HDR[0]}),
                    ("   gen 2 ≠ gen 1: fails", {"fill": BAD[0], "weight": "bold"})], 12)
    f.rich(x0, ry + 20, [("→ reads the default 0.  ", {}),
                         ("Without the test it would read x's 3.", {"fill": BAD[0]})], 12)
    f.rect(x0 - 8, ry + 32, 420, 26, col=BAD, sw=1.2, rx=4)
    f.text(x0 + 2, ry + 50, "The test is needed: it catches a dead b.", 12, "start", "bold",
           fill=BAD[0])
    # ---- own next
    y = ry + 120
    f.line(20, y - 44, 760, y - 44, GREY[0], 1, dash="4,4")
    f.text(20, y - 14, "own next  (Stack: next : cell?)", 14, "start", "bold")
    f.text(20, y + 14, "putNext a b", 12, "start", mono=True)
    f.rich(20, y + 32, [("free b", {"mono": True, "fill": BAD[0], "weight": "bold"}),
                        ("  refused", {"fill": BAD[0]})], 12)
    f.text(20, y + 50, "par[1] ≠ 0: b has an owner", 11, "start", fill=MUTED)
    f.text(20, y + 66, "(rule 2: b is freed only", 11, "start", fill=MUTED)
    f.text(20, y + 81, "through a.next)", 11, "start", fill=MUTED)
    slots(y, [("slot 1: b", ("kind 0", "live 1", "gen 1"), False, "value 7", ".nil"),
              ("slot 2: a", ("kind 0", "live 1", "gen 1"), False, "value 5", "b")],
          par=[("161", "a.next"), ("0", "")])
    ry = y + hh + fh + ph + 34
    f.rich(x0, ry, [("value s b", {"mono": True, "weight": "bold"}),
                    ("   tests  ", {"fill": MUTED}),
                    ("hdr[1] == mkHdr 0 1", {"mono": True, "weight": "bold", "fill": HDR[0]}),
                    ("   passes", {"fill": OK, "weight": "bold"})], 12)
    f.text(x0, ry + 20, "and passes every time: in a store where a is alive and a.next holds b,",
           12, "start")
    f.text(x0, ry + 36, "b is alive too (alive_childA).", 12, "start")
    f.rect(x0 - 8, ry + 48, 500, 26, col=GREY, sw=1.2, rx=4)
    f.text(x0 + 2, ry + 66, "The test cannot fail: a wasted load and branch, at every cell.", 12,
           "start", "bold", fill=MUTED)
    f.h = ry + 92
    return f.svg("Reading b through a.next: when the header test can fail",
                 "Top, a weak next as in Chain: a.next := b, free b and x := new 3 are all "
                 "allowed, and x reuses slot 1 at generation 2 while a.next still holds b (slot 1, "
                 "generation 1). value s b tests hdr[1] against mkHdr 0 1, the test fails, and "
                 "the read gives the default 0; without the test it would read x's 3. The test "
                 "is needed. Bottom, an own next as in Stack: after putNext a b, free b is "
                 "refused because par[1] = 161 names a.next. In a store where a is alive and "
                 "a.next holds b, b is alive too (alive_childA), so the same test passes every "
                 "time: a wasted load and branch at every cell")


def unchecked_walk():
    f = Fig(780, 560)
    f.text(20, 30, "A walk down a's list, on s4: a header test per cell, or a proof", 16,
           "start", "bold")
    f.text(20, 52, "Class 1, slot width 2: slot s is hdr[s], and fld[2s] (value), fld[2s + 1] "
           "(next).", 12, "start", fill=MUTED)
    # ---- the table: s4 of the push figure
    x0, sw, y = 130, 150, 92
    hw = (48, 46, 56)
    hh, fh = 24, 34
    slots = [("b", "7", ".nil"), ("a", "5", "c"), ("c", "9", "b")]
    for i, (nm, val, nxt) in enumerate(slots):
        x = x0 + sw * i
        f.text(x + sw / 2, y - 6, f"slot {i + 1}: {nm}", 12, weight="bold")
        xx = x
        for j, (w, s) in enumerate(zip(hw, ("kind 0", "live 1", "gen 1"))):
            f.rect(xx, y, w, hh, col=GEN if j == 2 else HDR, sw=1.2, rx=0)
            f.text(xx + w / 2, y + 17, s, 11, weight="bold" if j == 2 else "normal")
            xx += w
        fy = y + hh
        ptr = nxt != ".nil"
        f.rect(x, fy, sw / 2, fh, col=FLD, sw=1.2, rx=0)
        f.text(x + sw / 4, fy + 25, f"value {val}", 12)
        f.rect(x + sw / 2, fy, sw / 2, fh, col=PTR if ptr else FLD, sw=1.2, rx=0)
        f.rich(x + sw * 3 / 4, fy + 25,
               [("next ", {}), (nxt, {"mono": True, "weight": "bold" if ptr else "normal",
                                      "fill": PTR[0] if ptr else INK})], 12, anchor="middle")
        for j in range(2):
            f.text(x + 3 + j * sw / 2, fy + 10, f"fld[{2 * (i + 1) + j}]", 8, "start",
                   fill=MUTED, mono=True)
    lx = x0 + 3 * sw + 12
    f.text(lx, y + 17, "hdr", 12, "start", "bold", fill=HDR[0], mono=True)
    f.text(lx, y + hh + 22, "fld", 12, "start", "bold", fill=FLD[0], mono=True)
    f.rich(20, y + hh + fh + 30,
           [("the walk: ", {"fill": MUTED}), ("a → c → b", {"mono": True, "weight": "bold"}),
            ("   sums 5 + 9 + 7 = 21", {"fill": MUTED})], 13)
    # ---- the two walks
    py = 196
    f.line(390, py - 6, 390, py + 280, GREY[0], 1, dash="4,4")
    hdr_test = {"a": "hdr[2] == mkHdr 0 1", "c": "hdr[3] == mkHdr 0 1",
                "b": "hdr[1] == mkHdr 0 1"}
    proof = {"a": ("hp", "given once, by the caller"),
             "c": ("alive_next", "a alive, a.next = c: c alive"),
             "b": ("alive_next", "c alive, c.next = b: b alive")}
    reads = {"a": ("fld[4] → 5", "fld[5] → c"), "c": ("fld[6] → 9", "fld[7] → b"),
             "b": ("fld[2] → 7", "fld[3] → .nil")}
    for x, head, sub in ((20, "value s p,  next s p", "checked: each read tests the header first"),
                         (406, "valueU s p hp,  nextU s p hp", "a proof per cell instead")):
        f.text(x, py + 12, head, 13, "start", "bold", mono=True)
        f.text(x, py + 31, sub, 12, "start", fill=MUTED)
    for k, c in enumerate("acb"):
        ry = py + 66 + 62 * k
        for x, left in ((20, True), (406, False)):
            f.rect(x, ry - 14, 22, 22, col=PTR, sw=1.2, rx=4)
            f.text(x + 11, ry + 2, c, 13, weight="bold", mono=True)
            if left:
                f.rich(x + 32, ry + 1,
                       [(hdr_test[c], {"mono": True, "weight": "bold", "fill": HDR[0]}),
                        ("  before each read", {"fill": HDR[0]})], 12)
            else:
                nm, why = proof[c]
                f.rich(x + 32, ry + 1,
                       [(nm, {"mono": True, "weight": "bold", "fill": OK}),
                        ("  " + why, {"fill": OK})], 12)
            f.rich(x + 32, ry + 21,
                   [(reads[c][0], {"mono": True, "fill": FLD[0]}), ("     ", {}),
                    (reads[c][1], {"mono": True, "fill": FLD[0]})], 12)
    fy2 = py + 66 + 62 * 3 - 6
    f.text(20, fy2, "a header word read and a branch, per read", 12, "start", "bold", fill=HDR[0])
    f.text(406, fy2, "no header word read", 12, "start", "bold", fill=OK)
    f.text(406, fy2 + 17, "the proofs are erased when compiled", 12, "start", fill=MUTED)
    f.line(20, fy2 + 36, 760, fy2 + 36, GREY[0], 1, dash="4,4")
    f.text(20, fy2 + 56, "Why a proof exists: in s4, a is alive and a.next holds c. By "
           "alive_childA, c is alive in s4 too.", 12, "start", fill=MUTED)
    f.h = fy2 + 72
    return f.svg("A walk down a's list, on s4: a header test per cell, or a proof",
                 "s4 of the push figure: b in slot 1 (value 7, next .nil), a in slot 2 (value 5, "
                 "next c), c in slot 3 (value 9, next b). The walk a, c, b sums to 21. Left, the "
                 "checked reads value and next each test the header, hdr[2], hdr[3], hdr[1], "
                 "against the handle before reading the field words. Right, "
                 "valueU and nextU take a proof that the cell is alive instead: hp from the "
                 "caller for a, then alive_next for c and for b; they read only fld. The proof "
                 "exists because, in s4, a is alive and a.next holds c, and by alive_childA c is "
                 "alive in s4 too")


def _chain(f, x, y, objs, tail, written=False, gap=30, h=40):
    """Objects in a row, each [name | own field], the field's arrow to the next object.

    objs: list of (name, field, name_width, field_width). tail: what the last field holds,
    "empty" or "rest" (the rest of the list). written: outline the first object's field.
    Returns the x of each object's left edge."""
    xs = []
    for i, (name, fld, nw, fw) in enumerate(objs):
        xs.append(x)
        f.rect(x, y, nw, h, col=(INK, "#ffffff"), sw=1.3, rx=0)
        f.text(x + nw / 2, y + h / 2 + 5, name, 14, weight="bold")
        hi = written and i == 0
        f.rect(x + nw, y, fw, h, col=FLD, sw=3 if hi else 1.3, rx=0,
               stroke=INK if hi else None)
        f.text(x + nw + fw / 2, y + 15, fld, 11, mono=True, fill=MUTED)
        last = i == len(objs) - 1
        cx, cy = x + nw + fw / 2, y + h - 11
        if last and tail == "empty":
            f.text(cx, cy + 5, "empty", 12, fill=MUTED)
        else:
            f.dot(cx, cy, 3.5, PTR[0])
            nx = x + nw + fw + gap
            if last:
                f.line(cx, cy, nx - 2, cy, PTR[0], 2, arrow=True)
                f.text(nx + 4, cy + 5, "…", 15, "start")
            else:
                f.line(cx, cy, nx - 2, cy, PTR[0], 2, arrow=True)
        x = x + nw + fw + gap
    return xs


def _badge(f, x, y, text, col=INK):
    f.rect(x, y, 8 + 7.2 * len(text), 22, col=(col, "#ffffff"), sw=1.5, rx=11)
    f.text(x + 4 + 3.6 * len(text), y + 15, text, 12, weight="bold", fill=col)


def own_push():
    f = Fig(620, 700)
    f.text(20, 30, "Stack: a push, in one pass", 16, "start", "bold")
    f.text(20, 52, "Class 1, slots 1 to 3. s4 starts from s1, the put of the figure above.", 12, "start", fill=MUTED)
    x0, sw = 130, 136
    hw = (46, 40, 50)        # a header word: kind, live bit, generation
    hh, fh, ph = 24, 34, 28
    NIL = ".nil"
    # each slot: (alive, value, next, par); None = never used
    U = None
    rows = [
        ("s1", "put a.next b", None,
         [(True, "7", NIL, "161", "a.next"), (True, "5", "b", "0", ""), U], set(),
         [[("", "a.next holds b, and par[1] = 161 names a.next. Slot 3 is unused.")]]),
        ("s4", "pushNext a 9", "from s1",
         [(True, "7", NIL, "225", "c.next"), (True, "5", "c", "0", ""),
          (True, "9", "b", "161", "a.next")],
         {(0, "par"), (1, "next"), (2, "all")},
         [[("", "The new cell c goes in a.next, and the old head b goes in c.next.")],
          [("225 = 7 × 32 + 1", {"mono": True, "weight": "bold", "fill": PAR[0]}),
           ("   7: c.next is fld[7] (slot 3 × 2 words + index 1);  1: class 1",
            {"fill": PAR[0]})],
          [("", "The three steps takeNext, newIntoNext, putNext would write a.next")],
          [("", "twice (.nil, then c) and par[1] twice (0, then 225).")]]),
    ]
    y = 92
    for name, what, what2, slots, changed, notes in rows:
        f.text(20, y + 22, name, 15, "start", "bold", mono=True)
        f.text(20, y + 42, what, 11, "start", mono=True, fill=INK if what2 else MUTED,
               weight="bold" if what2 else "normal")
        if what2:
            f.text(20, y + 58, what2, 11, "start", fill=MUTED)
        for i, sl in enumerate(slots):
            x = x0 + sw * i
            if y == 92:
                f.text(x + sw / 2, y - 4, f"slot {i + 1}: {'bacd'[i]}", 12, weight="bold")
            fy, py = y + 4 + hh, y + 4 + hh + fh
            if sl is None:
                f.rect(x, y + 4, sw, hh, col=GREY, sw=1.2, rx=0)
                f.text(x + sw / 2, y + 21, "unused", 11, fill=MUTED)
                f.rect(x, fy, sw, fh, col=GREY, sw=1.2, rx=0)
                f.rect(x, py, sw, ph, col=GREY, sw=1.2, rx=0)
                f.text(x + sw / 2, py + 19, "0", 12, mono=True, fill=MUTED)
                continue
            _, val, nxt, pv, pl = sl
            xx = x
            for j, (w, lab) in enumerate(zip(hw, ("kind 0", "live 1", "gen 1"))):
                f.rect(xx, y + 4, w, hh, col=GEN if j == 2 else HDR, sw=1.2, rx=0)
                f.text(xx + w / 2, y + 21, lab, 11, weight="bold" if j == 2 else "normal")
                xx += w
            f.rect(x, fy, sw / 2, fh, col=FLD, sw=1.2, rx=0)
            f.text(x + sw / 4, fy + 25, f"value {val}", 12)
            ptr = nxt != NIL
            f.rect(x + sw / 2, fy, sw / 2, fh, col=PTR if ptr else FLD, sw=1.2, rx=0)
            f.rich(x + sw * 3 / 4, fy + 25,
                   [("next ", {}), (nxt, {"mono": True, "weight": "bold" if ptr else "normal",
                                          "fill": PTR[0] if ptr else INK})], 12, anchor="middle")
            for j in range(2):   # each field word's address in fld
                f.text(x + 3 + j * sw / 2, fy + 10, f"fld[{2 * (i + 1) + j}]", 8, "start",
                       fill=MUTED, mono=True)
            f.rect(x, py, sw, ph, col=PAR if pv != "0" else GREY, sw=1.2, rx=0)
            f.rich(x + sw / 2, py + 19,
                   [(pv, {"mono": True, "weight": "bold" if pv != "0" else "normal",
                          "fill": PAR[0] if pv != "0" else MUTED})] +
                   ([("  (" + pl + ")", {"fill": PAR[0]})] if pl else []), 12, anchor="middle")
            if (i, "all") in changed:
                f.rect(x, y + 4, sw, hh + fh + ph, sw=2.8, rx=0, fill="none", stroke=INK)
            if (i, "next") in changed:
                f.rect(x + sw / 2, fy, sw / 2, fh, sw=2.8, rx=0, fill="none", stroke=INK)
            if (i, "par") in changed:
                f.rect(x, py, sw, ph, sw=2.8, rx=0, fill="none", stroke=INK)
        lx = x0 + 3 * sw + 12
        f.text(lx, y + 21, "hdr", 12, "start", "bold", fill=HDR[0], mono=True)
        f.text(lx, y + 4 + hh + 22, "fld", 12, "start", "bold", fill=FLD[0], mono=True)
        f.text(lx, y + 4 + hh + fh + 19, "par", 12, "start", "bold", fill=PAR[0], mono=True)
        ly = y + 4 + hh + fh + ph + 20
        for k, line in enumerate(notes):
            runs = [(b, {"fill": MUTED}) if not isinstance(b, dict) else (a, b) for a, b in line]
            f.rich(x0, ly + 17 * k, runs, 12)
        y += 4 + hh + fh + ph + 20 + 17 * len(notes) + 18
    f.line(20, y - 6, 600, y - 6, GREY[0], 1, dash="4,4")
    f.text(20, y + 14, "Thick outline: the words a step wrote. Every other word is as it was.", 12, "start", fill=MUTED)
    f.h = y + 30
    return f.svg("Stack: a push, in one pass",
                 "Three slots of class 1. s1: b in slot 1 (value 7), a in slot 2 (value 5), "
                 "a.next holds b, par[1] = 161 names a.next; slot 3 unused. s4, pushNext "
                 "a 9 from s1: a new cell c in slot 3 with value 9 and next b; a.next holds c; "
                 "par[1] = 225 = 7 * 32 + 1 names c.next and par[3] = 161 names a.next. The "
                 "three steps takeNext, newIntoNext and putNext would write a.next and par[1] "
                 "twice each")


def ctor_bug():
    f = Fig(780, 430)
    f.text(20, 30, "A macro bug that WritesFields cannot see", 16, "start", "bold")
    f.rich(20, 56, [("Graph.edge.new s x y z", {"mono": True, "weight": "bold"}),
                    ("  should store  ", {}), ("src := x, dst := y, next := z", {"mono": True})],
           13)
    # the one list
    f.rect(235, 76, 310, 36, col=BAD, sw=2, rx=4)
    f.rich(390, 99, [("the macro's list: [", {"mono": True}), ("y, x", {"mono": True,
            "weight": "bold", "fill": BAD[0]}), (", z]", {"mono": True})], 13, "middle")
    f.text(555, 99, "bug: x and y swapped", 12, "start", fill=BAD[0])
    f.line(330, 112, 150, 150, INK, 1.5, arrow=True)
    f.line(450, 112, 630, 150, INK, 1.5, arrow=True)
    f.text(205, 126, "builds", 12, fill=MUTED)
    f.text(575, 126, "builds", 12, fill=MUTED)
    # left: the writer
    f.text(20, 170, "the writer: what new runs", 14, "start", "bold")
    # right: the witness
    f.text(420, 170, "the WritesFields proof: its init", 14, "start", "bold")
    for i, (fld, v) in enumerate(zip(["src", "dst", "next"], ["y", "x", "z"])):
        y = 184 + i * 36
        bad = v != ["x", "y", "z"][i]
        f.rich(20, y + 21, [(f"fld[base+{i}]", {"mono": True, "fill": MUTED})], 12)
        f.rect(120, y, 120, 30, col=FLD, sw=1.5, rx=3)
        f.rich(180, y + 20, [(f"{fld} := ", {"mono": True}),
                             (v, {"mono": True, "weight": "bold", "fill": BAD[0] if bad else INK})],
               12, "middle")
        f.rect(420, y, 120, 30, sw=1.5, rx=3)
        f.rich(480, y + 20, [(f"{fld} ↦ ", {"mono": True}),
                             (v, {"mono": True, "weight": "bold", "fill": BAD[0] if bad else INK})],
               12, "middle")
        f.line(244, y + 15, 416, y + 15, OK, 1.5, dash="5,4")
        f.text(330, y + 10, "=", 15, weight="bold", fill=OK)
    f.text(560, 220, "WritesFields asks:", 12, "start", fill=MUTED)
    f.text(560, 238, "writer = initFields init ?", 12, "start", mono=True)
    f.text(560, 256, "yes, word for word ✓", 12, "start", fill=OK, weight="bold")
    f.rect(20, 310, 740, 100, col=BAD, sw=2, rx=6)
    f.rich(34, 334, [("Everything typechecks, and the proof holds. ", {"weight": "bold"}),
                     ("Yet new stores y in src.", {"fill": BAD[0], "weight": "bold"})], 13)
    f.text(34, 356, "Both sides come from the same list, so a swap in it swaps both, and they still "
           "agree.", 13, "start")
    f.text(34, 378, "To catch it, the check needs an order that does not come from this list:",
           13, "start")
    f.text(34, 398, "the order the fields are written in the schema.", 13, "start", weight="bold")
    return f.svg("A macro bug that WritesFields cannot see",
                 "The macro builds both the writer and the WritesFields init from one list of "
                 "values; with x and y swapped in it, the writer stores y in src and the init "
                 "says src is y, so the two agree and the proof holds, though the object is wrong")


def ctor_law():
    f = Fig(780, 520)
    f.text(20, 30, "new.eq_alloc: two independent ways to say which value goes in which field",
           16, "start", "bold")
    # the schema and the call
    f.rect(250, 46, 280, 92, sw=1.5, rx=4)
    for i, s in enumerate(["edge where", "  src  : Ptr node", "  dst  : Ptr node",
                           "  next : Ptr? edge"]):
        f.rich(262, 66 + i * 19, [(s, {"mono": True})], 12)
    f.rich(390, 156, [("call: ", {"fill": MUTED}), ("Graph.edge.new s x y z", {"mono": True,
                                                                               "weight": "bold"})],
           13, "middle")
    f.line(330, 164, 200, 196, INK, 1.5, arrow=True)
    f.line(450, 164, 580, 196, INK, 1.5, arrow=True)

    def column(x, title, sub, vals, col, verdict, vcol, right=False):
        f.text(x, 214, title, 14, "start", "bold")
        f.text(x, 232, sub, 12, "start", fill=MUTED)
        for i, (fld, v) in enumerate(zip(["src", "dst", "next"], vals)):
            y = 246 + i * 36
            bx = x if right else x + 100
            f.rich(x + 130 if right else x, y + 21,
                   [(f"fld[base+{i}]", {"mono": True, "fill": MUTED})], 12)
            f.rect(bx, y, 120, 30, col=FLD, sw=1.5, rx=3)
            f.rich(bx + 60, y + 20, [(f"{fld} := ", {"mono": True}),
                                     (v, {"mono": True, "weight": "bold",
                                          "fill": BAD[0] if v != ["x", "y", "z"][i] else INK})],
                   12, "middle")
        f.text(x, 372, verdict, 12, "start", fill=vcol)

    column(20, "what new runs: the macro's writer", "built from the macro's list of values",
           ["y", "x", "z"], FLD, "", MUTED)
    f.text(20, 372, "here with a bug: x and y swapped", 12, "start", fill=BAD[0])
    f.text(20, 390, "WritesFields: some init matches it ✓", 12, "start", fill=MUTED)
    f.text(20, 406, "(src ↦ y, dst ↦ x: it is true, so it passes)", 12, "start", fill=MUTED)
    column(420, "what the law says: alloc with this init", "new s src dst next: each field gets "
           "its namesake", ["x", "y", "z"], FLD, "", MUTED, right=True)
    f.text(420, 372, "built from the field list alone;", 12, "start", fill=MUTED)
    f.text(420, 390, "it never sees the writer", 12, "start", fill=MUTED)
    # the comparison
    for i, ok in enumerate([False, False, True]):
        y = 246 + i * 36 + 15
        f.line(244, y, 416, y, BAD[0] if not ok else OK, 1.5, dash="5,4")
        f.text(330, y - 5, "≠" if not ok else "=", 15, weight="bold", fill=BAD[0] if not ok else OK)
    f.rect(20, 428, 740, 76, col=BAD, sw=2, rx=6)
    f.rich(34, 452, [("Proving the law, Lean compares the two word by word. ", {"weight": "bold"}),
                     ("Here src and dst differ,", {})], 13)
    f.rich(34, 472, [("so slot_schema reports: ", {}), ("could not prove Graph.edge.new.eq_alloc",
                                                       {"mono": True, "fill": BAD[0]})], 13)
    f.text(34, 492, "With a correct writer the two columns are equal word for word, and the proof is "
           "rfl.", 13, "start")
    return f.svg("What new.eq_alloc catches",
                 "For Graph.edge.new s x y z, a buggy writer stores y in src and x in dst; "
                 "its WritesFields proof still holds. The law new.eq_alloc pairs the declared "
                 "fields with the arguments by position, src with x, dst with y, next with z. "
                 "Lean compares the two word by word, finds src and dst differ, and the law fails")

def _obj(f, x, y, name, field, nw=40, fw=48, h=40, dead=False, dot=True):
    col = GREY if dead else (INK, "#ffffff")
    f.rect(x, y, nw, h, col=col, sw=1.3, rx=0, dash="4,3" if dead else None)
    f.text(x + nw / 2, y + h / 2 + 5, name, 14, weight="bold", fill=MUTED if dead else INK)
    if field:
        f.rect(x + nw, y, fw, h, col=GREY if dead else FLD, sw=1.3, rx=0,
               dash="4,3" if dead else None)
        f.text(x + nw + fw / 2, y + 15, field, 11, mono=True, fill=MUTED)
        if dot:
            f.dot(x + nw + fw / 2, y + h - 11, 3.5, PTR[0])
    return x + nw + fw / 2, y + h - 11


def free_owned():
    f = Fig(700, 340)
    f.text(20, 30, "free and ownership: p.next owns c", 16, "start", "bold")
    # before, shared
    for px, title in [(20, "free c"), (370, "free p")]:
        f.text(px, 64, title, 15, "start", "bold", mono=True)
        f.text(px, 84, "before:", 12, "start", fill=MUTED)
        cx, cy = _obj(f, px + 60, 70, "p", "next")
        f.line(cx, cy, px + 60 + 88 + 40 - 2, cy, PTR[0], 2, arrow=True)
        _obj(f, px + 60 + 88 + 40, 70, "c", "", dot=False)
        f.text(px + 60 + 88 + 40 + 50, 95, "", 12)
    f.line(355, 50, 355, 330, GREY[0], 1, dash="4,4")
    # left: refused
    px = 20
    f.text(px, 150, "after:", 12, "start", fill=MUTED)
    cx, cy = _obj(f, px + 60, 136, "p", "next")
    f.line(cx, cy, px + 188 - 2, cy, PTR[0], 2, arrow=True)
    _obj(f, px + 188, 136, "c", "", dot=False)
    f.rect(px + 60, 192, 230, 30, col=BAD, sw=1.5, rx=4)
    f.text(px + 175, 212, "refused: c has an owner", 13, weight="bold", fill=BAD[0])
    f.text(px, 248, "If it ran, p.next would hold a dead", 12, "start")
    f.text(px, 264, "object, and an unchecked read down", 12, "start")
    f.text(px, 280, "the list would read a dead slot.", 12, "start")
    f.text(px, 306, "Free c through its owner:", 12, "start")
    f.text(px, 324, "s.freeAt p Stack.CellOwn.next", 12, "start", "bold", mono=True)
    # right: leak, not dangle
    px = 370
    f.text(px, 150, "after:", 12, "start", fill=MUTED)
    _obj(f, px + 60, 136, "p", "next", dead=True, dot=False)
    _obj(f, px + 188, 136, "c", "", dot=False)
    f.text(px + 60 + 44, 196, "dead", 12, fill=MUTED)
    f.text(px + 208, 196, "alive, no owner", 12, "start", weight="bold")
    f.text(px, 248, "c is leaked: nothing owns it, but it", 12, "start")
    f.text(px, 264, "is alive, readable through a handle", 12, "start")
    f.text(px, 280, "you kept, and can still be freed.", 12, "start")
    f.text(px, 306, "No own field is left pointing at a dead object.", 12, "start")
    return f.svg("free and ownership",
                 "free c is refused while p.next owns c; free p leaves c alive with no owner "
                 "(leaked, not dangling)")


def mem_flow():
    f = Fig(700, 420)
    f.text(20, 30, "Your code passes the memory along; at run time it is one array", 16,
           "start", "bold")
    xs, bw, by, bh = [150, 340, 530], 80, 70, 40
    f.text(20, by + 18, "your code", 14, "start", "bold")
    f.text(20, by + 36, "a value per step", 12, "start", fill=MUTED)
    for x, name in zip(xs, ["m0", "m1", "m2"]):
        f.rect(x, by, bw, bh, sw=1.5, rx=4)
        f.text(x + bw / 2, by + 25, name, 13, mono=True, weight="bold")
    for x, op in zip(xs, ["write 0 5", "write 1 7"]):
        f.line(x + bw, by + 20, x + 190 - 2, by + 20, INK, 1.5, arrow=True)
        f.text(x + bw + 55, by + 12, op, 11, mono=True, fill=MUTED)
    ry, rh = 180, 50
    f.text(20, ry + 22, "at run time", 14, "start", "bold")
    f.text(20, ry + 40, "one array", 12, "start", fill=MUTED)
    f.rect(150, ry, 460, rh, sw=1.5, rx=4)
    f.text(380, ry + 22, "the array: #[], then #[5], then #[5, 7]", 14, weight="bold")
    f.text(380, ry + 40, "each write changes it in place", 12, fill=MUTED)
    for x in xs:
        f.line(x + bw / 2, by + bh, x + bw / 2, ry - 2, GREY[0], 1.5, dash="4,3", arrow=True)

    # what is lost: a second reference makes the write copy
    f.line(20, 262, 680, 262, GREY[0], 1, dash="4,4")
    f.rich(20, 290, [("Keep an old memory, ", {"weight": "bold"}),
                     ("let old := m1", {"mono": True, "weight": "bold"}),
                     (", and write to m1:", {"weight": "bold"})], 13)
    y = 310
    for x, name in [(120, "old"), (220, "m1")]:
        f.rect(x, y, 80, 34, sw=1.5, rx=4)
        f.text(x + 40, y + 22, name, 13, mono=True, weight="bold")
        f.line(x + 40, y + 34, 210, y + 62, GREY[0], 1.5, dash="4,3", arrow=True)
    f.rect(140, y + 64, 140, 30, sw=1.5, rx=4)
    f.text(210, y + 84, "the array #[5]", 12, weight="bold", mono=True)
    f.line(282, y + 79, 400, y + 79, BAD[0], 2, arrow=True)
    f.text(341, y + 72, "write 1 7", 11, mono=True, fill=MUTED)
    f.rect(402, y + 64, 170, 30, col=BAD, sw=2, rx=4)
    f.text(487, y + 84, "a copy, #[5, 7]", 12, weight="bold", fill=BAD[0])
    f.text(402, y + 52, "two references: the write copies first", 12, "start", fill=BAD[0])
    return f.svg("A memory is passed along and changed in place",
                 "Your code makes a new memory value at each write (m0, m1, m2); at run time all "
                 "of them are one array, written in place. If an old memory is kept, the next "
                 "write copies the array first")


def design_map():
    f = Fig(700, 290)
    f.text(20, 30, "Mem, what uses it, and what it is at run time", 16, "start", "bold")
    rows = [
        ("the slot map", "uses Mem to keep its objects' words", GREY,
         "docs/slotmap/design.md", "MemPrim/Store.lean, Schema/"),
        ("Mem", "address ↦ value, 0 if never written", None,
         "this file", "MemPrim/Mem.lean"),
        ("Array Nat", "what a Mem is at run time", None,
         "this file", "Lean's runtime"),
    ]
    y, h, gap, x0, w = 56, 50, 16, 20, 370
    for i, (name, sub, col, doc, src) in enumerate(rows):
        if col:
            f.rect(x0, y, w, h, col=col, sw=1.3, rx=5, dash="4,3")
        else:
            f.rect(x0, y, w, h, sw=3 if name == "Mem" else 1.3, rx=5)
        f.text(x0 + 12, y + 21, name, 14, "start", "bold", mono=name != "the slot map",
               fill=MUTED if col else INK)
        f.text(x0 + 12, y + 40, sub, 12, "start", fill=MUTED)
        if i < len(rows) - 1:
            f.line(x0 + 60, y + h, x0 + 60, y + h + gap - 2, INK, 1.3, arrow=True)
        f.text(420, y + 21, doc, 13, "start", "bold" if "this file" in doc else "normal",
               fill=INK if "this file" in doc else MUTED)
        f.text(420, y + 40, src, 12, "start", fill=MUTED, mono="/" in src)
        y += h + gap
    f.text(x0 + 72, 56 + h + gap / 2 + 4, "uses", 11, "start", fill=MUTED)
    f.text(x0 + 72, 56 + 2 * h + gap * 1.5 + 4, "is, at run time", 11, "start", fill=MUTED)
    f.text(20, y + 14, "This file is about the two bottom boxes; codecs, testing and the layout "
           "of the source follow them.", 12, "start", fill=MUTED)
    return f.svg("Mem and its neighbours",
                 "Three layers: the slot map uses Mem; Mem, this file's subject, is an Array Nat "
                 "at run time; beside each, the document and the source that explain it")


def _cells(f, x0, y, cells, cw=44, ch=34):
    """A row of array cells. Each cell is (kind, text): "old" is a stored word, "new" a word
    this step writes (thick outline), "zero" a stored zero padding, "past" past the end (dashed,
    reads 0), "bad" a word that differs."""
    for i, (kind, s) in enumerate(cells):
        x = x0 + i * cw
        if kind == "old":
            f.rect(x, y, cw, ch, sw=1.2, rx=0)
            f.text(x + cw / 2, y + 22, s, 14, mono=True)
        elif kind == "new":
            f.rect(x, y, cw, ch, sw=3, rx=0)
            f.text(x + cw / 2, y + 22, s, 13, weight="bold", mono=True)
        elif kind == "zero":
            f.rect(x, y, cw, ch, col=GREY, sw=1.2, rx=0)
            f.text(x + cw / 2, y + 22, s, 14, mono=True, fill=MUTED)
        elif kind == "past":
            f.rect(x, y, cw, ch, col=GREY, sw=1.2, rx=0, dash="3,3", fill=PAPER)
            f.text(x + cw / 2, y + 22, s, 14, mono=True, fill=GREY[0])
        elif kind == "bad":
            f.rect(x, y, cw, ch, col=BAD, sw=2.5, rx=0)
            f.text(x + cw / 2, y + 22, s, 14, mono=True, weight="bold", fill=BAD[0])


def mem_same():
    f = Fig(700, 330)
    f.text(20, 30, "Three arrays, one memory: what counts is what each address reads", 16,
           "start", "bold")
    X0, cw = 160, 44
    for i in range(8):
        f.text(X0 + i * cw + cw / 2, 62, str(i), 12, fill=MUTED, mono=True)
    f.text(X0 + 8 * cw + 14, 62, "address", 12, "start", fill=MUTED)

    def row(y, lit, size, stored):
        f.text(20, y + 16, lit, 14, "start", "bold", mono=True)
        f.text(20, y + 31, f"size {size}", 12, "start", fill=MUTED)
        cells = stored + [("past", "0")] * (8 - len(stored))
        _cells(f, X0, y, cells, cw)
        f.text(X0 + 8 * cw + 14, y + 22, "…", 15, "start", fill=GREY[0])

    S = [("old", "5"), ("old", "7")]
    row(74, "#[5, 7]", 2, S)
    row(118, "#[5, 7, 0]", 3, S + [("old", "0")])
    row(162, "#[5, 7, 0, 0]", 4, S + [("old", "0")] * 2)
    bx = X0 + 8 * cw + 40
    f.path(f"M {bx} 76 L {bx + 8} 76 L {bx + 8} 194 L {bx} 194", OK, 2, arrow=False)
    f.text(bx + 16, 120, "every address", 13, "start", fill=OK, weight="bold")
    f.text(bx + 16, 138, "reads the same:", 13, "start", fill=OK, weight="bold")
    f.text(bx + 16, 156, "one memory", 13, "start", fill=OK, weight="bold")
    f.line(20, 212, 680, 212, GREY[0], 1, dash="4,4")
    row(226, "#[5, 7, 1]", 3, S + [("bad", "1")])
    f.text(bx + 16, 242, "address 2 reads 1:", 13, "start", fill=BAD[0], weight="bold")
    f.text(bx + 16, 260, "another memory", 13, "start", fill=BAD[0], weight="bold")
    _cells(f, 20, 286, [("old", "5")], 30, 26)
    f.text(58, 304, "stored in the array", 12, "start", fill=MUTED)
    _cells(f, 220, 286, [("past", "")], 30, 26)
    f.text(258, 304, "past the end: a read answers 0", 12, "start", fill=MUTED)
    return f.svg("Three arrays, one memory",
                 "#[5, 7], #[5, 7, 0] and #[5, 7, 0, 0] read 5, 7 and then 0 at every address, so "
                 "they are one memory; #[5, 7, 1] reads 1 at address 2 and is another")


def mem_values():
    f = Fig(700, 306)
    f.text(20, 30, "A value below 2^63 sits in the array; a larger one is a big number", 16,
           "start", "bold")
    X0, cw, y, ch = 150, 160, 74, 46
    f.text(20, y + 20, "the array", 14, "start", "bold")
    f.text(20, y + 38, "one word per cell", 12, "start", fill=MUTED)
    for i in range(3):
        f.text(X0 + i * cw + cw / 2, y - 10, f"word {i}", 12, fill=MUTED, mono=True)
        f.rect(X0 + i * cw, y, cw, ch, sw=1.3, rx=0)
    f.text(X0 + cw / 2, y + 29, "7", 15, mono=True, weight="bold")
    f.text(X0 + cw + cw / 2, y + 29, "2^63 − 1", 15, mono=True, weight="bold")
    f.dot(X0 + 2 * cw + cw / 2, y + ch / 2, 5, PTR[0])
    for i in range(2):
        f.text(X0 + i * cw + cw / 2, y + ch + 20, "tagged scalar", 12, fill=OK, weight="bold")
        f.text(X0 + i * cw + cw / 2, y + ch + 36, "no allocation", 12, fill=OK)
    f.text(X0 + 2 * cw + cw / 2 + 10, y + ch + 20, "a pointer", 12, "start", fill=PTR[0],
           weight="bold")
    hy = 200
    f.text(20, hy + 20, "the heap", 14, "start", "bold")
    hx = X0 + 2 * cw + 10
    f.line(X0 + 2 * cw + cw / 2, y + ch / 2 + 5, X0 + 2 * cw + cw / 2, hy - 2, PTR[0], 2,
           arrow=True)
    f.rect(hx, hy, cw - 20, 46, col=PTR, sw=1.5, rx=4)
    f.text(hx + (cw - 20) / 2, hy + 20, "2^63", 15, mono=True, weight="bold")
    f.text(hx + (cw - 20) / 2, hy + 38, "a big number", 12)
    f.text(hx - 12, hy + 20, "writing it allocates;", 13, "end", fill=PTR[0])
    f.text(hx - 12, hy + 38, "reading it as a word unpacks it", 13, "end", fill=PTR[0])
    f.text(20, 290, "Both are correct. The big number is slower: the bignum path.", 13, "start")
    return f.svg("Small values and big numbers",
                 "Words 0 and 1 hold 7 and 2^63 - 1 as tagged scalars, in the array itself, with "
                 "no allocation; word 2 holds a pointer to a big number 2^63 on the heap, which "
                 "writing allocates: the bignum path")


def write_batch():
    f = Fig(700, 450)
    f.text(20, 30, "Mem.writeBatch: three words, at base 6", 16, "start", "bold")
    X0, cw = 160, 40
    for i in range(10):
        f.text(X0 + i * cw + cw / 2, 62, str(i), 12, fill=MUTED, mono=True)
    old = [("old", "·")] * 6
    new = [("new", "a"), ("new", "b"), ("new", "c")]
    y = 74
    f.text(20, y + 15, "6 = size", 13, "start", "bold", mono=True)
    f.text(20, y + 31, "one test, 3 pushes", 12, "start", fill=MUTED)
    _cells(f, X0, y, old + new, cw)
    for j, s in enumerate(["size 7", "size 8", "size 9"]):
        f.text(X0 + (6 + j) * cw + cw / 2, y + 50, s, 11, fill=MUTED)
    y = 146
    f.text(20, y + 15, "6 ≠ size", 13, "start", "bold", mono=True)
    f.text(20, y + 31, "wr: 3 writes,", 12, "start", fill=MUTED)
    f.text(20, y + 45, "a test each", 12, "start", fill=MUTED)
    _cells(f, X0, y, old + new + [("old", "·")], cw)
    f.text(X0 + 10 * cw + 10, y + 15, "e.g. size 10:", 12, "start", fill=MUTED)
    f.text(X0 + 10 * cw + 10, y + 31, "an overwrite", 12, "start", fill=MUTED)

    # the proof: two arrays of one memory take different branches
    f.line(20, 214, 680, 214, GREY[0], 1, dash="4,4")
    f.text(20, 240, "Two arrays of one memory take different branches:", 14, "start", "bold")
    X1, cw1 = 160, 34
    ya, yb = 258, 312
    f.text(20, ya + 20, "size 6", 13, "start", "bold")
    _cells(f, X1, ya, old, cw1, 30)
    f.text(20, yb + 20, "size 7", 13, "start", "bold")
    _cells(f, X1, yb, old + [("old", "0")], cw1, 30)
    bx = X1 + 7 * cw1 + 14
    f.line(X1 + 6 * cw1 + 4, ya + 15, bx + 2, ya + 15, INK, 1.3, arrow=True)
    f.line(X1 + 7 * cw1 + 4, yb + 15, bx + 2, yb + 15, INK, 1.3, arrow=True)
    f.text(bx + 6, ya + 20, "push branch", 13, "start")
    f.text(bx + 6, yb + 20, "wr branch", 13, "start")
    rx_ = 560
    f.line(bx + 96, ya + 15, rx_ - 2, ya + 34, OK, 1.8, arrow=True)
    f.line(bx + 96, yb + 15, rx_ - 2, yb - 4, OK, 1.8, arrow=True)
    f.rect(rx_, ya + 6, 120, 58, col=(OK, PAPER), sw=2, rx=5)
    f.text(rx_ + 60, ya + 28, "one memory", 13, weight="bold", fill=OK)
    f.text(rx_ + 60, ya + 48, "wr m 6", 13, mono=True, weight="bold")
    f.text(20, 384, "writeBatch takes a proof h: pushing agrees with wr at the end of every", 13,
           "start")
    f.text(20, 404, "array. With h, both branches give the same memory, and writeBatch_eq says", 13,
           "start")
    f.rich(20, 424, [("writeBatch m base push wr h = wr m base", {"mono": True, "weight": "bold"}),
                     (" for every memory.", {})], 13)
    return f.svg("Mem.writeBatch",
                 "When the base 6 equals the array's size, the three words a, b and c are pushed "
                 "after one test; otherwise the ordinary writer wr writes them, testing each "
                 "address. Arrays of size 6 and 7 can be one memory and take different branches; "
                 "the proof h makes both give wr m 6")


def mem_write():
    f = Fig(700, 370)
    f.text(20, 30, "Three kinds of write on an array of size 6", 16, "start", "bold")
    X0, cw, ch = 190, 44, 34
    for i in range(10):
        f.text(X0 + i * cw + cw / 2, 62, str(i), 12, fill=MUTED, mono=True)

    def row(y, label, sub, cells):
        f.text(20, y + 15, label, 13, "start", "bold")
        if sub:
            f.text(20, y + 31, sub, 12, "start", fill=MUTED)
        for i, kind in enumerate(cells):
            x = X0 + i * cw
            if kind == "old":
                f.rect(x, y, cw, ch, col=(INK, "#ffffff"), sw=1.2, rx=0)
                f.text(x + cw / 2, y + 22, "·", 15)
            elif kind == "new":
                f.rect(x, y, cw, ch, col=(INK, "#ffffff"), sw=3, rx=0)
                f.text(x + cw / 2, y + 22, "v", 15, weight="bold", mono=True)
            elif kind == "zero":
                f.rect(x, y, cw, ch, col=GREY, sw=1.2, rx=0)
                f.text(x + cw / 2, y + 22, "0", 14, mono=True, fill=MUTED)
            elif kind == "past":
                f.rect(x, y, cw, ch, col=GREY, sw=1.2, rx=0, dash="3,3", fill="#ffffff")
                f.text(x + cw / 2, y + 22, "0", 14, mono=True, fill=GREY[0])

    row(76, "size 6", "", ["old"] * 6 + ["past"] * 4)
    f.text(X0 + 8 * cw, 128, "not stored: read answers 0", 12, fill=MUTED)
    f.line(20, 144, 680, 144, GREY[0], 1, dash="4,4")
    row(160, "write word 5", "set: in place", ["old"] * 5 + ["new"])
    row(220, "write word 6", "push: size 7", ["old"] * 6 + ["new"])
    row(280, "write word 8", "putGap: size 9", ["old"] * 6 + ["zero", "zero", "new"])
    f.text(X0 + 6 * cw + 8, 214, "growth path", 12, "start", fill=MUTED)
    f.line(X0 + 6 * cw - 6, 206, X0 + 6 * cw - 6, 318, GREY[0], 1, dash="2,3")
    f.text(20, 340, "Mem.put tests in this order: word = size (push), word < size (set), "
           "else grow with zeros.", 12, "start", fill=MUTED)
    f.text(20, 358, "Each one is in place only while the array has one reference; "
           "otherwise it copies first.", 12, "start", fill=MUTED)
    return f.svg("Three kinds of write",
                 "A memory of size 6: a write to word 5 overwrites in place, a write to word 6 "
                 "pushes, a write to word 8 grows the array with zeros first; a read past the "
                 "end answers 0")


def codec_trip():
    f = Fig(700, 322)
    f.text(20, 30, "A codec: a value to n words and back, with nothing lost", 16, "start", "bold")
    xv, xw, xb, cw = 20, 250, 520, 56
    f.text(xw + cw, 62, "the field's words", 12, fill=MUTED)

    def row(y, val, words, ty, n):
        f.rect(xv, y, 170, 40, sw=1.3, rx=5)
        f.text(xv + 85, y + 25, val, 14, mono=True, weight="bold")
        f.text(xv + 85, y + 58, ty, 12, fill=MUTED, mono=True)
        f.line(xv + 172, y + 20, xw - 4, y + 20, INK, 1.5, arrow=True)
        f.text((xv + 170 + xw) / 2, y + 14, "encW", 12, mono=True)
        for i, w in enumerate(words):
            f.rect(xw + i * cw, y, cw, 40, col=FLD, sw=1.3, rx=0)
            f.text(xw + i * cw + cw / 2, y + 25, w, 14, mono=True)
        f.text(xw + n * cw / 2, y + 58, f"n = {n}", 12, fill=MUTED, mono=True)
        x1 = xw + n * cw
        f.line(x1 + 2, y + 20, xb - 4, y + 20, INK, 1.5, arrow=True)
        f.text((x1 + xb) / 2, y + 14, "decW", 12, mono=True)
        f.rect(xb, y, 160, 40, sw=1.3, rx=5)
        f.text(xb + 80, y + 25, val, 14, mono=True, weight="bold", fill=OK)

    row(74, "7", ["7"], "UInt32", 1)
    row(156, "⟨3, 4⟩", ["3", "4"], "Pair", 2)
    y = 240
    f.rect(xv, y, 170, 40, col=BAD, sw=1.5, rx=5)
    f.text(xv + 85, y + 25, "Nat", 14, mono=True, weight="bold", fill=BAD[0])
    f.text(xw - 40, y + 17, "no Codec: no fixed number of words holds every Nat.", 13,
           "start", fill=BAD[0])
    f.text(xw - 40, y + 35, "slot_schema rejects the field and names the type.", 13, "start",
           fill=BAD[0])
    f.text(20, 314, "decW_encW: decW (encW a) = a. Words come from encW; decW gets back the "
           "value that went in.", 12, "start", fill=MUTED)
    return f.svg("A codec's round trip",
                 "A UInt32 7 is encoded to one word and decoded back to 7; a Pair ⟨3, 4⟩ to two "
                 "words 3 and 4 and back; a Nat has no codec, and a schema with a Nat field is "
                 "rejected with a message naming the type")


def field_codec():
    f = Fig(700, 408)
    f.text(20, 30, "What a schema asks for: a FieldCodec, made only by the library", 16,
           "start", "bold")
    lx, lw, dx, dw, rx_, rw = 20, 200, 268, 116, 432, 248

    def box(x, y, w, col, lines, sw=1.3, dash=None):
        f.rect(x, y, w, 20 + 18 * len(lines), col=col, sw=sw, rx=5, dash=dash)
        for i, (s, o) in enumerate(lines):
            f.text(x + 10, y + 22 + 18 * i, s, o.get("size", 12), "start",
                   o.get("weight", "normal"), fill=o.get("fill", INK), mono=o.get("mono", False))

    # left: what comes in
    y1, y2, y3 = 100, 204, 308
    box(lx, y1, lw, None, [("Codec α n", {"mono": True, "weight": "bold", "size": 13}),
                           ("a user's instance:", {"fill": MUTED}),
                           ("UInt64 words, round trip", {"fill": MUTED})])
    box(lx, y2, lw, PTR, [("Ptr k, Ptr? k", {"mono": True, "weight": "bold", "size": 13}),
                          ("the library's instances:", {"fill": MUTED}),
                          ("one Nat word, raw", {"fill": MUTED})])
    box(lx, y3, lw, BAD, [("instance : FieldCodec α", {"mono": True, "weight": "bold",
                                                        "size": 12, "fill": BAD[0]}),
                          ("written by a user", {"fill": BAD[0]})], dash="4,3")
    # middle: the door, the only way in
    f.rect(dx, 56, dw, 314, sw=2.5, rx=4)
    f.text(dx + dw / 2, 80, "FieldCodec.mk", 12, mono=True, weight="bold")
    f.text(dx + dw / 2, 98, "private", 12, fill=MUTED)
    f.line(lx + lw + 2, y1 + 37, rx_ - 4, y1 + 37, INK, 1.8, arrow=True)
    f.line(lx + lw + 2, y2 + 37, rx_ - 4, y2 + 37, PTR[0], 1.8, arrow=True)
    f.line(lx + lw + 2, y3 + 28, dx - 4, y3 + 28, BAD[0], 1.8, arrow=True)
    f.text(dx + 12, y3 + 33, "✗ refused", 13, "start", "bold", fill=BAD[0])
    # right: what the store gets
    box(rx_, y1 - 9, rw, None, [("wide = false", {"mono": True, "weight": "bold", "size": 13}),
                                ("Nat word = UInt64 word, < 2^64", {}),
                                ("read with readU64,", {"fill": MUTED}),
                                ("written with writeU64", {"fill": MUTED})])
    box(rx_, y2 - 9, rw, PTR, [("wide = true", {"mono": True, "weight": "bold", "size": 13}),
                               ("Nat word = raw, no bound", {}),
                               ("read with read,", {"fill": MUTED}),
                               ("written with write", {"fill": MUTED})])
    f.text(20, 398, "Only a handle is wide: its Nat word can reach 2^64. "
           "Every other field is read and written as UInt64 words.", 12, "start", fill=MUTED)
    return f.svg("How a field type gets its FieldCodec",
                 "A user's Codec and the library's handle instances pass through the private "
                 "constructor FieldCodec.mk; a user's codec gives wide = false, read and written "
                 "as UInt64 words, and a handle gives wide = true, an unbounded Nat word; a "
                 "FieldCodec written by a user is refused")

def macro_flow():
    f = Fig(780, 345)
    f.text(20, 30, "How slot_schema works: text, a tree, then Lean code it writes", 16, "start",
           "bold")
    # 1. the text
    f.text(20, 62, "1. you write", 14, "start", "bold")
    f.rect(20, 72, 230, 112, sw=1.5, rx=4)
    for i, s in enumerate(["slot_schema Shapes where", "  circle where", "    radius : UInt64",
                           "  square where", "    side : UInt64"]):
        f.rich(32, 94 + i * 19, [(s, {"mono": True})], 12)
    f.line(254, 128, 316, 128, INK, 1.5, arrow=True)
    f.text(285, 118, "parse", 12, fill=MUTED)
    f.text(285, 146, "3 syntax", 11, fill=MUTED)
    f.text(285, 160, "rules", 11, fill=MUTED)
    # 2. the tree
    f.text(330, 62, "2. the parser makes a tree of syntax", 14, "start", "bold")
    f.rect(320, 72, 440, 150, col=GREY, sw=1, rx=6, dash="4,3", fill=PAPER)
    root = (540, 96)
    f.rect(root[0] - 80, root[1] - 16, 160, 26, sw=1.5, rx=4)
    f.rich(root[0], root[1] + 2, [("slot_schema ", {"mono": True}),
                                  ("Shapes", {"mono": True, "weight": "bold"})], 12, "middle")
    for cx, kind, fld, ty in [(440, "circle", "radius", "UInt64"), (640, "square", "side", "UInt64")]:
        f.line(root[0], root[1] + 10, cx, 128, INK, 1.2)
        f.rect(cx - 50, 130, 100, 24, sw=1.5, rx=4)
        f.rich(cx, 147, [("kind ", {"fill": MUTED}), (kind, {"mono": True, "weight": "bold"})],
               12, "middle")
        f.line(cx, 154, cx, 170, INK, 1.2)
        f.rect(cx - 80, 172, 160, 24, sw=1.5, rx=4)
        f.rich(cx, 189, [("field ", {"fill": MUTED}), (fld, {"mono": True, "weight": "bold"}),
                         (" : ", {"mono": True}), (ty, {"mono": True, "fill": PTR[0]})], 12,
               "middle")
    f.rich(330, 214, [("UInt64", {"mono": True, "fill": PTR[0]}),
                      (" is only a word here, not yet a type", {"fill": MUTED})], 11)
    # arrow down
    f.line(540, 224, 540, 268, INK, 1.5, arrow=True)
    f.rich(552, 240, [("elab_rules", {"mono": True, "weight": "bold"}),
                      (" reads the tree,", {"fill": MUTED})], 12)
    f.text(552, 256, "and builds ordinary Lean commands", 12, "start", fill=MUTED)
    # 3. what it does with the tree
    y = 270
    f.rect(320, y, 440, 58, col=FLD, sw=1.5, rx=6)
    f.text(334, y + 22, "3. ordinary Lean commands: inductive, instance,", 13, "start", "bold")
    f.rich(334, y + 44, [("def, theorem. ", {"weight": "bold"}),
                         ("elabCommand", {"mono": True, "weight": "bold"}),
                         (" checks each as if typed.", {})], 13)
    return f.svg("How slot_schema works",
                 "The schema text is parsed into a tree of kinds and fields; elab_rules reads the "
                 "tree and builds ordinary Lean commands; Lean checks each one as if it were "
                 "typed")


FIGS = {
    "codec-trip": (codec_trip, "img/codec-trip.svg"),
    "field-codec": (field_codec, "img/field-codec.svg"),
    "slot-map": (slot_map, "slotmap/img/slot-map.svg"),
    "handle-bits": (handle_bits, "slotmap/img/handle-bits.svg"),
    "store-map": (store_map, "slotmap/img/store-map.svg"),
    "two-memories": (two_memories, "slotmap/img/two-memories.svg"),
    "header-words": (header_words, "slotmap/img/header-words.svg"),
    "read-and-new": (read_and_new, "slotmap/img/read-and-new.svg"),
    "laws": (laws, "slotmap/img/laws.svg"),
    "own-ops": (own_ops, "slotmap/img/own-ops.svg"),
    "own-push": (own_push, "slotmap/img/own-push.svg"),
    "why-check": (why_check, "slotmap/img/why-check.svg"),
    "unchecked-walk": (unchecked_walk, "slotmap/img/unchecked-walk.svg"),
    "macro-flow": (macro_flow, "slotmap/img/macro-flow.svg"),
    "ctor-bug": (ctor_bug, "slotmap/img/constructor-bug.svg"),
    "ctor-law": (ctor_law, "slotmap/img/constructor-law.svg"),
    "free-owned": (free_owned, "slotmap/img/free-owned.svg"),
    "mem-write": (mem_write, "img/mem-write.svg"),
    "mem-flow": (mem_flow, "img/mem-flow.svg"),
    "design-map": (design_map, "img/design-map.svg"),
    "mem-same": (mem_same, "img/mem-same.svg"),
    "mem-values": (mem_values, "img/mem-values.svg"),
    "write-batch": (write_batch, "img/write-batch.svg"),
}

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGS:
        fn, rel = FIGS[name]
        p = os.path.join(REPO, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "w").write(fn())
        print(p)
