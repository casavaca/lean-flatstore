"""Tiny SVG helper with one shared palette for the FlatStore doc figures."""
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
INK = "#111827"
MUTED = "#4b5563"
OK = "#15803d"


class Fig:
    def __init__(self, w, h):
        self.w, self.h = w, h
        self.parts = []
        self.markers = {}

    def _marker(self, color):
        mid = "a" + color.lstrip("#")
        if mid not in self.markers:
            self.markers[mid] = (
                f'<marker id="{mid}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="10" '
                f'markerHeight="10" markerUnits="userSpaceOnUse" orient="auto-start-reverse">'
                f'<path d="M0,0 L10,5 L0,10 z" fill="{color}"/></marker>')
        return mid

    def rect(self, x, y, w, h, col=None, sw=1.5, rx=3, dash=None, fill=None, stroke=None):
        s, f = col if col else (INK, "#ffffff")
        if fill is not None:
            f = fill
        if stroke is not None:
            s = stroke
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" '
                          f'fill="{f}" stroke="{s}" stroke-width="{sw}"{d}/>')

    def text(self, x, y, s, size=14, anchor="middle", weight="normal", fill=INK, mono=False,
             italic=False):
        fam = MONO if mono else SANS
        st = ' font-style="italic"' if italic else ""
        self.parts.append(f'<text x="{x}" y="{y}" font-family="{fam}" font-size="{size}" '
                          f'text-anchor="{anchor}" font-weight="{weight}" fill="{fill}"{st}>'
                          f'{escape(s)}</text>')

    def rich(self, x, y, runs, size=14, anchor="start"):
        """runs: list of (text, dict(mono=, weight=, fill=))"""
        out = [f'<text xml:space="preserve" x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" '
               f'font-family="{SANS}" fill="{INK}">']
        for t, o in runs:
            fam = MONO if o.get("mono") else SANS
            out.append(f'<tspan font-family="{fam}" font-weight="{o.get("weight", "normal")}" '
                       f'fill="{o.get("fill", INK)}">{escape(t)}</tspan>')
        out.append("</text>")
        self.parts.append("".join(out))

    def line(self, x1, y1, x2, y2, color=INK, sw=1.5, dash=None, arrow=False, start=False):
        d = f' stroke-dasharray="{dash}"' if dash else ""
        m = ""
        if arrow:
            m += f' marker-end="url(#{self._marker(color)})"'
        if start:
            m += f' marker-start="url(#{self._marker(color)})"'
        self.parts.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{color}" '
                          f'stroke-width="{sw}"{d}{m}/>')

    def path(self, d, color=INK, sw=1.5, dash=None, arrow=True, fill="none"):
        da = f' stroke-dasharray="{dash}"' if dash else ""
        m = f' marker-end="url(#{self._marker(color)})"' if arrow else ""
        self.parts.append(f'<path d="{d}" fill="{fill}" stroke="{color}" stroke-width="{sw}"'
                          f'{da}{m}/>')

    def raw(self, s):
        self.parts.append(s)

    def svg(self, title):
        defs = "<defs>" + "".join(self.markers.values()) + "</defs>"
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}" height="{self.h}" '
                f'viewBox="0 0 {self.w} {self.h}" role="img">\n<title>{escape(title)}</title>\n'
                f'{defs}\n<rect x="0" y="0" width="{self.w}" height="{self.h}" rx="8" '
                f'fill="#ffffff"/>\n' + "\n".join(self.parts) + "\n</svg>\n")
