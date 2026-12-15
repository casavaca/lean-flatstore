"""Tiny SVG helper with one shared palette for the FlatStore doc figures.

A colour is passed around as its light-theme hex (`HDR[0]`, `INK`, ...), and written out as a CSS
class, so each figure has a light and a dark theme (`prefers-color-scheme`) and no background of
its own: it sits on the page's background, white or dark."""
from xml.sax.saxutils import escape

SANS = "Arial, 'Liberation Sans', 'DejaVu Sans', sans-serif"
MONO = "Menlo, Consolas, 'DejaVu Sans Mono', monospace"

# one concept, one colour, in every figure: (stroke, fill)
HDR = ("#1d4ed8", "#dbeafe")     # header memory `hdr`
FLD = ("#15803d", "#dcfce7")     # field memory `fld`
PAR = ("#7e22ce", "#f3e8ff")     # back-pointer memory `par`
PTR = ("#c2410c", "#ffedd5")     # a handle / pointer, and arrows that follow one
GEN = ("#a16207", "#fef08a")     # the generation bits
BAD = ("#b91c1c", "#fee2e2")     # refused, mismatch, error
GREY = ("#9ca3af", "#f3f4f6")    # unused, retired, not involved
INK = "#111827"                  # text, and the thick outline of the write that matters
MUTED = "#4b5563"
OK = "#15803d"
PAPER = "#ffffff"                # a plain box: the page's own colour

# class name: (light, dark). The light value is the one the figures pass in.
COLOURS = {
    "ink": (INK, "#e6edf3"),
    "muted": (MUTED, "#9198a1"),
    "paper": (PAPER, "#161b22"),
    "hdr": (HDR[0], "#4493f8"), "hdr-bg": (HDR[1], "#0c2d6b"),
    "fld": (FLD[0], "#3fb950"), "fld-bg": (FLD[1], "#04260f"),
    "par": (PAR[0], "#ab7df8"), "par-bg": (PAR[1], "#2b1a4a"),
    "ptr": (PTR[0], "#f0883e"), "ptr-bg": (PTR[1], "#3d1d00"),
    "gen": (GEN[0], "#d29922"), "gen-bg": (GEN[1], "#4b3a00"),
    "bad": (BAD[0], "#f85149"), "bad-bg": (BAD[1], "#3c0d10"),
    "grey": (GREY[0], "#6e7681"), "grey-bg": (GREY[1], "#21262d"),
}
_BY_HEX = {light: name for name, (light, _) in COLOURS.items()}


def _css():
    light = "\n".join(f"  .f-{n} {{ fill: {l}; }} .s-{n} {{ stroke: {l}; }}"
                      for n, (l, _) in COLOURS.items())
    dark = "\n".join(f"    .f-{n} {{ fill: {d}; }} .s-{n} {{ stroke: {d}; }}"
                     for n, (_, d) in COLOURS.items())
    return (f"<style>\n{light}\n  @media (prefers-color-scheme: dark) {{\n{dark}\n  }}\n"
            f"</style>")


def _paint(fill=None, stroke=None):
    """The attributes that paint an element: a class per palette colour, `fill="none"` as is."""
    cls, attrs = [], []
    for role, c in (("f", fill), ("s", stroke)):
        if c is None:
            continue
        if c == "none":
            attrs.append(f'{"fill" if role == "f" else "stroke"}="none"')
        elif c in _BY_HEX:
            cls.append(f"{role}-{_BY_HEX[c]}")
        else:
            raise ValueError(f"colour {c} is not in the palette; add it to COLOURS")
    out = f' class="{" ".join(cls)}"' if cls else ""
    return out + "".join(" " + a for a in attrs)


class Fig:
    def __init__(self, w, h):
        self.w, self.h = w, h
        self.parts = []
        self.markers = {}

    def _marker(self, color):
        mid = "a-" + _BY_HEX[color]
        if mid not in self.markers:
            self.markers[mid] = (
                f'<marker id="{mid}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="10" '
                f'markerHeight="10" markerUnits="userSpaceOnUse" orient="auto-start-reverse">'
                f'<path d="M0,0 L10,5 L0,10 z"{_paint(fill=color)}/></marker>')
        return mid

    def rect(self, x, y, w, h, col=None, sw=1.5, rx=3, dash=None, fill=None, stroke=None):
        s, f = col if col else (INK, PAPER)
        if fill is not None:
            f = fill
        if stroke is not None:
            s = stroke
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}"'
                          f'{_paint(f, s)} stroke-width="{sw}"{d}/>')

    def text(self, x, y, s, size=14, anchor="middle", weight="normal", fill=INK, mono=False,
             italic=False):
        fam = MONO if mono else SANS
        st = ' font-style="italic"' if italic else ""
        self.parts.append(f'<text x="{x}" y="{y}" font-family="{fam}" font-size="{size}" '
                          f'text-anchor="{anchor}" font-weight="{weight}"{_paint(fill)}{st}>'
                          f'{escape(s)}</text>')

    def rich(self, x, y, runs, size=14, anchor="start"):
        """runs: list of (text, dict(mono=, weight=, fill=))"""
        out = [f'<text xml:space="preserve" x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" '
               f'font-family="{SANS}"{_paint(INK)}>']
        for t, o in runs:
            fam = MONO if o.get("mono") else SANS
            out.append(f'<tspan font-family="{fam}" font-weight="{o.get("weight", "normal")}"'
                       f'{_paint(o.get("fill", INK))}>{escape(t)}</tspan>')
        out.append("</text>")
        self.parts.append("".join(out))

    def line(self, x1, y1, x2, y2, color=INK, sw=1.5, dash=None, arrow=False, start=False):
        d = f' stroke-dasharray="{dash}"' if dash else ""
        m = ""
        if arrow:
            m += f' marker-end="url(#{self._marker(color)})"'
        if start:
            m += f' marker-start="url(#{self._marker(color)})"'
        self.parts.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}"{_paint(stroke=color)} '
                          f'stroke-width="{sw}"{d}{m}/>')

    def path(self, d, color=INK, sw=1.5, dash=None, arrow=True, fill="none"):
        da = f' stroke-dasharray="{dash}"' if dash else ""
        m = f' marker-end="url(#{self._marker(color)})"' if arrow else ""
        self.parts.append(f'<path d="{d}"{_paint(fill, color)} stroke-width="{sw}"{da}{m}/>')

    def dot(self, cx, cy, r, color):
        self.parts.append(f'<circle cx="{cx}" cy="{cy}" r="{r}"{_paint(fill=color)}/>')

    def svg(self, title, desc):
        """The figure as an SVG document: `title` names it, `desc` says what it shows."""
        defs = "<defs>" + "".join(self.markers.values()) + "</defs>"
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" '
                f'viewBox="0 0 {self.w} {self.h}" role="img" aria-labelledby="t d">\n'
                f'<!-- Generated by docs/figures/figures.py; edit that, not this file. -->\n'
                f'<title id="t">{escape(title)}</title>\n<desc id="d">{escape(desc)}</desc>\n'
                f'{_css()}\n{defs}\n' + "\n".join(self.parts) + "\n</svg>\n")
