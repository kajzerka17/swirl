#!/usr/bin/env python3
"""
swirl.py - a full-window ASCII colour pulse / swirl for your terminal.

Every cell of the window is filled with a dense, constantly changing
character. By default soft pastel rings (yellow, peach, pink, lilac,
periwinkle, sky blue, mint) throb out from the centre like a heartbeat.
Resizing the window re-fits it instantly. Pure Python 3, no installs.

Run:
    python3 swirl.py                          # pastel pulse, normal speed
    python3 swirl.py -m swirl                 # pastel swirl
    python3 swirl.py -p rainbow               # rainbow colours
    python3 swirl.py -s 2                     # twice as fast
    python3 swirl.py -d ccw -p neon           # counter-clockwise, neon colours
    python3 swirl.py -m pulse -f in           # rings, colour flowing inward
    python3 swirl.py --style text             # animated characters instead
    python3 swirl.py --help                   # every option

Live keys while it runs:
    q / Esc            quit                space      pause
    + / - / up / down  speed               r          reverse spin
    m / M / right/left mode                p / P      palette
    f                  colour flow         < / >      colour speed
    [ / ]              fewer / more arms   { / }      less / more density
    s                  hd / text style     c          character set
    h                  pin / unpin status bar
"""

import argparse
import math
import os
import platform
import select
import shutil
import signal
import sys
import time

try:
    import termios
    import tty
except ImportError:  # not a Unix-like system
    termios = tty = None

TAU = 2.0 * math.pi
OFFSET = 4096.0      # keeps field values positive so int() acts like floor()
SHAPE_RATE = 1.0     # pattern cycles per second at speed 1.0
COLOR_RATE = 0.32    # palette cycles per second at speed 1.0
NH = 256             # hue steps around the palette
NS = 128             # steps in one cycle of the pattern
NL = 16              # brightness / glyph levels
RIPPLES = 3          # glyph ripples per rainbow cycle
# A cell is only re-sent once its colour has moved by a set amount:
# (hue steps of NH, brightness levels as a bit shift). Finest first; the
# animation picks the finest level the terminal can keep up with.
QUALITY = [(2, 0), (3, 1), (4, 1), (6, 2), (8, 2), (12, 3)]


# ------------------------------------------------------------- colour maths
# Palettes are blended in OKLCh, a perceptual colour space, so gradients
# stay vivid and even instead of going muddy or flashing pure RGB primaries.

def _to_lin(c):
    c /= 255.0
    return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4


def _to_srgb(c):
    c = min(1.0, max(0.0, c))
    v = 12.92 * c if c <= 0.0031308 else 1.055 * c ** (1 / 2.4) - 0.055
    return v * 255.0


def rgb_to_oklch(r, g, b):
    r, g, b = _to_lin(r), _to_lin(g), _to_lin(b)
    l = (0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b) ** (1 / 3)
    m = (0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b) ** (1 / 3)
    s = (0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b) ** (1 / 3)
    L = 0.2104542553 * l + 0.7936177850 * m - 0.0040720468 * s
    A = 1.9779984951 * l - 2.4285922050 * m + 0.4505937099 * s
    B = 0.0259040371 * l + 0.7827717662 * m - 0.8086757660 * s
    return L, math.hypot(A, B), math.atan2(B, A)


def oklch_to_rgb(L, C, h):
    A, B = C * math.cos(h), C * math.sin(h)
    l = (L + 0.3963377774 * A + 0.2158037573 * B) ** 3
    m = (L - 0.1055613458 * A - 0.0638541728 * B) ** 3
    s = (L - 0.0894841775 * A - 1.2914855480 * B) ** 3
    return (_to_srgb(4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s),
            _to_srgb(-1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s),
            _to_srgb(-0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s))


def hex_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


# Each palette is a loop of colour stops. A stop is "#rrggbb" or
# ("#rrggbb", position); unpositioned stops are spread evenly.
PALETTES = {
    # A real rainbow, there and back: red-orange-yellow-green-blue-indigo-
    # violet, then the same way back, so there is never an RGB magenta band.
    "rainbow": [("#ff1f2d", 0.02), ("#ff7a00", 0.09), ("#ffd400", 0.16),
                ("#3ddc4a", 0.24), ("#0aa3ff", 0.32), ("#3c4bff", 0.39),
                ("#8f3dff", 0.46), ("#8f3dff", 0.54), ("#3c4bff", 0.61),
                ("#0aa3ff", 0.68), ("#3ddc4a", 0.76), ("#ffd400", 0.84),
                ("#ff7a00", 0.91), ("#ff1f2d", 0.98)],
    # The same rainbow as a one-way loop (short violet-to-red bridge).
    "spectrum": [("#ff1f2d", 0.00), ("#ff7a00", 0.13), ("#ffd400", 0.26),
                 ("#3ddc4a", 0.42), ("#0aa3ff", 0.58), ("#3c4bff", 0.71),
                 ("#8f3dff", 0.84)],
    "fire":    ["#ff1a00", "#ff6a00", "#ffb000", "#ffe866", "#ff8c1a", "#e02000"],
    "ocean":   ["#003cff", "#0096ff", "#00e0ff", "#7dfff0", "#00b4d8", "#1a4dff"],
    "neon":    ["#ff00ff", "#00ffff", "#ff0080", "#7a00ff", "#00ff88"],
    "sunset":  ["#ff4e50", "#ff8c42", "#ffd166", "#ef6fa3", "#8e6bd8", "#ff5e7e"],
    "vapor":   ["#ff71ce", "#01cdfe", "#05ffa1", "#b967ff", "#fffb96"],
    # Soft candy pastels: butter yellow, peach, pink, lilac, periwinkle,
    # sky blue, mint - saturated enough to glow on a dark background.
    "pastel":  ["#ffe680", "#ffb98a", "#ff9fcf", "#d9a6ff", "#a3b4ff",
                "#8fd3ff", "#9cefd0"],
    "forest":  ["#1f7a1f", "#3cb371", "#a8e05f", "#d4c46a", "#6b8e23", "#2e8b57"],
    "ice":     ["#ffffff", "#bff6ff", "#5fd4ff", "#3a7bff", "#9ab8ff", "#e6f9ff"],
    "matrix":  ["#00ff41", "#008f11", "#9dff9d", "#00cc33", "#00661a"],
    "candy":   ["#ff3cac", "#784ba0", "#2b86c5", "#ff3cac", "#ffd700"],
    "mono":    ["#ffffff", "#9a9a9a", "#5a5a5a", "#c8c8c8"],
    "hsv":     ["#ff0000", "#ffff00", "#00ff00", "#00ffff", "#0000ff", "#ff00ff"],
}


def palette_table(name):
    """NH colours around the palette loop, blended in OKLCh."""
    raw = PALETTES[name]
    n = len(raw)
    stops = []
    for i, s in enumerate(raw):
        hx, pos = s if isinstance(s, tuple) else (s, i / n)
        stops.append((pos, rgb_to_oklch(*hex_rgb(hx))))
    stops.sort(key=lambda t: t[0])
    stops.append((stops[0][0] + 1.0, stops[0][1]))  # close the loop
    table = []
    for k in range(NH):
        x = k / NH
        if x < stops[0][0]:
            x += 1.0
        j = 0
        while stops[j + 1][0] <= x:
            j += 1
        (p0, c0), (p1, c1) = stops[j], stops[j + 1]
        t = (x - p0) / (p1 - p0)
        (L0, C0, h0), (L1, C1, h1) = c0, c1
        if C0 < 0.02:            # greys have no meaningful hue
            h0 = h1
        if C1 < 0.02:
            h1 = h0
        dh = (h1 - h0 + math.pi) % TAU - math.pi   # shortest way round
        table.append(oklch_to_rgb(L0 + (L1 - L0) * t, C0 + (C1 - C0) * t, h0 + dh * t))
    return table


_CUBE = (0, 95, 135, 175, 215, 255)


def rgb_to_256(r, g, b):
    """Nearest xterm-256 colour (cube or grey ramp), weighted for the eye."""
    r, g, b = int(round(r)), int(round(g)), int(round(b))

    def ci(v):
        return 0 if v < 48 else 1 if v < 115 else (v - 35) // 40

    def dist(r2, g2, b2):
        return 2 * (r2 - r) ** 2 + 4 * (g2 - g) ** 2 + 3 * (b2 - b) ** 2

    ir, ig, ib = ci(r), ci(g), ci(b)
    d_cube = dist(_CUBE[ir], _CUBE[ig], _CUBE[ib])
    avg = (r + g + b) / 3
    gi = 23 if avg > 238 else max(0, int((avg - 3) / 10))
    gv = 8 + 10 * gi
    if dist(gv, gv, gv) < d_cube:
        return 232 + gi
    return 16 + 36 * ir + 6 * ig + ib


def detect_color_mode():
    ct = os.environ.get("COLORTERM", "").lower()
    prog = os.environ.get("TERM_PROGRAM", "")
    if ct in ("truecolor", "24bit"):
        return "truecolor"
    if prog in ("iTerm.app", "WezTerm", "ghostty", "vscode", "Hyper", "kitty",
                "Tabby", "rio", "WarpTerminal"):
        return "truecolor"
    if prog == "Apple_Terminal":
        # Terminal.app gained 24-bit colour in macOS 26 (Tahoe).
        try:
            major = int(platform.mac_ver()[0].split(".")[0])
        except (ValueError, IndexError):
            major = 0
        return "truecolor" if major >= 26 else "256"
    return "256"


# ----------------------------------------------------------- glyph sets
# Every set starts with a visible glyph, so there are no empty cells.

CHARSETS = {
    "ascii":   "%#&8$BWM@",
    "mixed":   "=+*x#%&@",
    "classic": ":-=+*#%@",
    "dense":   ":;~-=+!?|/()[]{}1tfjrxnuvczXYUJCLQ0OZmwqpdbkhao*#MW&8%B@$",
    "letters": "ilvcxszoaeumwqpdbkhXZUCLQOMW",
    "blocks":  "░▒▓█",
    "braille": "⠂⠆⠖⠶⡶⣶⣷⣿",
    "dots":    "·∙•●",
    "lines":   "-~=≡",
    "binary":  "01",
}


# ------------------------------------------------------------------ modes
# For one cell at radius r (1 = edge of the shorter screen side) and angle
# a (in turns, -0.5..0.5) each mode returns (shape, twist_term, own_hue):
#   shape      - phase of the glyph pattern, which moves over time
#   twist_term - extra shape term scaled by a time-varying factor
#   own_hue    - colour phase used by the "follow" colour flow
# rh(arms, density) is the follow-flow colour speed relative to the shape.

def _log(r):
    return math.log(r + 0.03)


MODES = {
    "pulse": dict(
        help="rings pulsing out from the centre with a heartbeat (default)",
        arms=1, density=3.0, shape="soft", beat=0.6,
        f=lambda r, a, n, d: (d * r, 0.0, 0.6 * r),
        rh=lambda n, d: 0.6 / d),
    "swirl": dict(
        help="classic swirl", arms=3, density=1.4, shape="soft",
        f=lambda r, a, n, d: (n * a + d * r, 0.0, a + d * r / n),
        rh=lambda n, d: 1.0 / n),
    "spiral": dict(
        help="tight logarithmic galaxy spiral", arms=2, density=1.6, shape="soft",
        f=lambda r, a, n, d: (n * a + d * _log(r), 0.0, a + d * _log(r) / n),
        rh=lambda n, d: 1.0 / n),
    "vortex": dict(
        help="whirlpool that tightens toward the middle", arms=4, density=1.5,
        shape="soft",
        f=lambda r, a, n, d: (n * a + d * 0.3 / (r + 0.06), 0.0,
                              a + d * 0.3 / (r + 0.06) / n),
        rh=lambda n, d: 1.0 / n),
    "tunnel": dict(
        help="flying through a tunnel (arms add spiral stripes)", arms=0,
        density=1.0, shape="stripe",
        f=lambda r, a, n, d: (-d * 1.2 / (r + 0.1) + n * a, 0.0, a),
        rh=lambda n, d: 0.08),
    "bloom": dict(
        help="flower petals blooming outward", arms=6, density=3.0, shape="soft",
        f=lambda r, a, n, d: (d * r + 0.3 * math.cos(n * a * TAU), 0.0,
                              0.5 * r + 0.15 * a),
        rh=lambda n, d: 0.5 / d),
    "hypno": dict(
        help="hypnotic striped spiral", arms=1, density=4.0, shape="stripe",
        f=lambda r, a, n, d: (d * r + n * a, 0.0, 0.4 * r),
        rh=lambda n, d: 0.4 / d),
    "twister": dict(
        help="swirl whose twist winds and unwinds", arms=3, density=3.0,
        shape="soft",
        f=lambda r, a, n, d: (n * a, d * r, a),
        rh=lambda n, d: 1.0 / n,
        k=lambda p: math.sin(p * 0.3)),
}

SHAPES = {
    "soft":   lambda u: 0.5 + 0.5 * math.cos(TAU * u),
    "sharp":  lambda u: (0.5 + 0.5 * math.cos(TAU * u)) ** 3,
    "stripe": lambda u: min(1.0, max(0.0, 0.5 + 1.6 * math.cos(TAU * u))),
}

DIRECTIONS = {"cw": 1, "out": 1, "ccw": -1, "in": -1}

FLOWS = {
    "auto":   "out when moving cw/out, in when moving ccw/in (default)",
    "out":    "rainbow rings born in the centre, flowing to the edges",
    "in":     "rainbow rings flowing from the edges into the centre",
    "spin":   "rainbow wheel turning with the swirl",
    "follow": "colours locked to the pattern itself",
}


# ----------------------------------------------------------------- engine

class Swirl:
    def __init__(self, args):
        self.mode = args.mode
        self.palette = args.palette
        self.chars = args.chars
        self.flow = args.flow
        self.speed = args.speed
        self.color_speed = args.color_speed
        self.bands = args.bands
        self.ripple = args.ripple
        self.style = args.style
        self.contrast_arg = args.contrast
        self.sign = DIRECTIONS[args.direction]
        self.arms_override = args.arms
        self.density_override = args.density
        self.aspect = args.aspect
        self.color_mode = detect_color_mode() if args.color == "auto" else args.color
        self.paused = False
        self.phase = 0.0     # signed: drives the glyph pattern
        self.clock = 0.0     # unsigned: drives the colour flow
        self.size = None
        self.hud_enabled = not args.no_hud
        self.hud_pinned = False
        self.hud_until = time.time() + 4.0 if self.hud_enabled else 0.0
        self.dirty = True
        self.prev = None     # what each cell on screen currently shows
        self.quality_floor = 2
        self.set_quality(self.quality_floor)
        self.cost_avg = 0.0
        self.quality_changed = 0.0
        self.build_colors()
        self.build_levels()

    @property
    def arms(self):
        n = self.arms_override if self.arms_override is not None else MODES[self.mode]["arms"]
        return n if self.mode == "tunnel" else max(1, n)

    @property
    def density(self):
        if self.density_override is not None:
            return self.density_override
        return MODES[self.mode]["density"]

    def charset(self):
        return CHARSETS.get(self.chars, self.chars)

    # -- lookup tables, rebuilt only when a setting changes
    def build_colors(self):
        """Colour tables indexed by hue * NL + level.

        esc  - full foreground escape (text style)
        fgc  - bare foreground code, bgc - bare background code (hd style)
        """
        if self.contrast_arg is not None:
            contrast = self.contrast_arg
        else:
            contrast = 0.15 if self.style == "text" else 0.18
        floor = 1.0 - contrast
        glow = 0.2 if self.style == "text" else 0.38   # whitening on the crests
        truecolor = self.color_mode == "truecolor"
        esc, fgc, bgc = [], [], []
        for r, g, b in palette_table(self.palette):
            for lvl in range(NL):
                x = lvl / (NL - 1)
                k = floor + (1.0 - floor) * x
                w = glow * x ** 3
                rr = (r * (1 - w) + 255 * w) * k
                gg = (g * (1 - w) + 255 * w) * k
                bb = (b * (1 - w) + 255 * w) * k
                if truecolor:
                    rgb = "2;%d;%d;%d" % (rr + 0.5, gg + 0.5, bb + 0.5)
                else:
                    rgb = "5;%d" % rgb_to_256(rr, gg, bb)
                fgc.append("38;" + rgb)
                bgc.append("48;" + rgb)
                esc.append("\x1b[38;" + rgb + "m")
        self.esc, self.fgc, self.bgc = esc, fgc, bgc
        # ready-made pieces for half-block cells (fewer string joins per cell)
        self.hd_fg_open = ["\x1b[" + c + ";" for c in fgc]          # + hd_bg_close
        self.hd_bg_close = [c + "m▀" for c in bgc]
        self.hd_fg_only = ["\x1b[" + c + "m▀" for c in fgc]
        self.hd_bg_only = ["\x1b[" + c + "m▀" for c in bgc]
        self.prev = None

    def build_levels(self):
        """Glyph level = pattern part (shape) + ripple part (rides the colour)."""
        top = NL - 1
        rip_max = int(round(self.ripple * top))
        shp_max = top - rip_max
        fn = SHAPES[MODES[self.mode]["shape"]]
        self.shape_lv = [int(fn((q + 0.5) / NS) * shp_max + 0.5) for q in range(NS)]
        self.ripple_lv = [
            int((0.5 + 0.5 * math.cos(TAU * ((h + 0.5) * RIPPLES / NH))) * rip_max + 0.5)
            for h in range(NH)]
        cs = self.charset()
        self.glyph = [cs[int(lv * (len(cs) - 1) / top + 0.5)] for lv in range(NL)]
        self.prev = None

    def build_fields(self, cols, rows):
        m = MODES[self.mode]
        n, d = self.arms, self.density
        f = m["f"]
        aspect = self.aspect
        if self.style == "hd":           # every cell = top pixel + bottom pixel
            rows *= 2
            aspect *= 2.0
        cx, cy = (cols - 1) / 2.0, (rows - 1) / 2.0
        norm = max(0.5, min(cy, cx * aspect))
        rmax = max(1e-6, math.hypot(cx * aspect, cy) / norm)  # corner radius
        flow, bands = self.flow_kind(), self.bands
        Ar, Br, Hr = [], [], []           # one list per pixel row
        self.twisting = "k" in m
        for y in range(rows):
            dy = (y - cy) / norm
            A, B, H = [], [], []
            Ar.append(A)
            Br.append(B)
            Hr.append(H)
            for x in range(cols):
                dx = (x - cx) * aspect / norm
                r = math.hypot(dx, dy)
                a = math.atan2(dy, dx) / TAU
                s, t, own = f(r, a, n, d)
                if flow in ("out", "in"):
                    h = -bands * r / rmax      # violet inside, red outside
                elif flow == "spin":
                    h = a + 0.25 * bands * r / rmax
                else:
                    h = own
                A.append((s + OFFSET) * NS)       # pre-scaled to table steps
                B.append(t * NS)
                H.append((h + OFFSET) * NH)
        self.Ar, self.Br, self.Hr = Ar, Br, Hr
        # Mirror symmetry (true for the pulse and other round patterns) lets a
        # frame compute one quarter of the pixels and mirror the rest.
        self.sym_y = all(Ar[y] == Ar[rows - 1 - y] and Br[y] == Br[rows - 1 - y]
                         and Hr[y] == Hr[rows - 1 - y] for y in range(rows // 2))
        self.sym_x = all(R == R[::-1] for F in (Ar, Br, Hr) for R in F)
        half = (cols + 1) // 2
        self.half = half
        if self.sym_x:
            self.Ar = [R[:half] for R in Ar]
            self.Br = [R[:half] for R in Br]
            self.Hr = [R[:half] for R in Hr]
        self.pixel_rows = rows
        self.cols = cols
        self.rate_h = m["rh"](n, d)
        self.kfun = m.get("k")
        self.beat = m.get("beat", 0.0)
        self.built_flow = flow
        self.prev = None
        self.dirty = False

    def flow_kind(self):
        if self.flow == "auto":
            return "out" if self.sign > 0 else "in"
        return self.flow

    def hue_phase(self, phase, beat_offset):
        # beat_offset (in pattern cycles) makes the colour surge with the rings
        c = (self.clock + self.sign * beat_offset / SHAPE_RATE) * COLOR_RATE * self.color_speed
        kind = self.flow_kind()
        if kind == "out":
            return (-c) % 1.0
        if kind == "in":
            return c % 1.0
        if kind == "spin":
            return (self.sign * c) % 1.0
        return (phase * self.rate_h) % 1.0

    # -- one frame
    # Only cells whose colour has moved by a visible amount since they were
    # last drawn are sent to the terminal; the rest are skipped with a cursor
    # jump. Work is done a whole row at a time with list comprehensions, which
    # are several times faster than per-pixel Python loops.
    def render(self, cols, rows, show_hud):
        p = self.phase
        e = self.beat * math.sin(TAU * p) / TAU if self.beat else 0.0  # heartbeat
        pe = p + e
        psn = (pe % 1.0) * NS
        phn = self.hue_phase(pe, e) * NH
        k = self.kfun(pe) if self.twisting else 0.0
        prev = self.prev
        if prev is None or len(prev) != rows or (rows and len(prev[0]) != cols):
            prev = self.prev = [[-1] * cols for _ in range(rows)]   # -1 = redraw
        draw_rows = rows - 1 if show_hud else rows
        if show_hud:                      # the bar covers the last row
            prev[rows - 1] = [-1] * cols
        out = []
        self.row_cache = {}
        if self.style == "hd":
            self.rows_hd(out, cols, draw_rows, psn, phn, k)
        else:
            self.rows_text(out, cols, draw_rows, psn, phn, k)
        out.append("\x1b[0m")
        if show_hud:
            out.append("\x1b[%d;1H" % rows)
            out.append(self.hud(cols))
        return "".join(out)

    def _pixel_row(self, y, psn, phn, k):
        """Hue index and brightness level for every pixel of pixel-row y."""
        if self.sym_y:
            y = min(y, self.pixel_rows - 1 - y)
        hit = self.row_cache.get(y)
        if hit is not None:
            return hit
        slv, rlv = self.shape_lv, self.ripple_lv
        hue = [int(h - phn) % NH for h in self.Hr[y]]
        if k:
            lvl = [slv[int(a + k * b - psn) % NS] + rlv[h]
                   for a, b, h in zip(self.Ar[y], self.Br[y], hue)]
        else:
            lvl = [slv[int(a - psn) % NS] + rlv[h] for a, h in zip(self.Ar[y], hue)]
        if self.sym_x:                    # mirror the left half
            rest = self.cols - self.half
            hue = hue + hue[:rest][::-1]
            lvl = lvl + lvl[:rest][::-1]
        hit = self.row_cache[y] = (hue, lvl)
        return hit

    def rows_hd(self, out, cols, draw_rows, psn, phn, k):
        """Half-block cells: '▀' coloured with the top pixel as foreground
        and the bottom pixel as background - double vertical resolution."""
        prev = self.prev
        fo, bc, fonly, bonly = self.hd_fg_open, self.hd_bg_close, self.hd_fg_only, self.hd_bg_only
        dh, dl, dlv, dhn = self.dh, self.dl, self.dlv, self.dhn
        add = out.append
        lf = lb = -1                      # colours the terminal currently has set
        for y in range(draw_rows):
            ht, vt = self._pixel_row(2 * y, psn, phn, k)
            hb, vb = self._pixel_row(2 * y + 1, psn, phn, k)
            keys = [(((a // dh) * dlv + (b >> dl)) * dhn + c // dh) * dlv + (d >> dl)
                    for a, b, c, d in zip(ht, vt, hb, vb)]
            old = prev[y]
            prev[y] = keys
            cur = -1                      # terminal cursor column, -1 = unknown
            for x in [x for x, n, o in zip(range(cols), keys, old) if n != o]:
                if cur != x:
                    if cur < 0:
                        add("\x1b[%d;%dH" % (y + 1, x + 1))
                    else:
                        add("\x1b[%dC" % (x - cur))
                ct = ht[x] * NL + vt[x]
                cb = hb[x] * NL + vb[x]
                if ct != lf:
                    if cb != lb:
                        add(fo[ct] + bc[cb])
                        lb = cb
                    else:
                        add(fonly[ct])
                    lf = ct
                elif cb != lb:
                    add(bonly[cb])
                    lb = cb
                else:
                    add("▀")
                cur = x + 1

    def rows_text(self, out, cols, draw_rows, psn, phn, k):
        """One animated character per cell, coloured in the foreground."""
        prev, glyph, esc = self.prev, self.glyph, self.esc
        dh = self.dh
        add = out.append
        last = -1
        for y in range(draw_rows):
            hue, lvl = self._pixel_row(y, psn, phn, k)
            keys = [(h // dh) * NL + v for h, v in zip(hue, lvl)]   # glyph exact
            old = prev[y]
            prev[y] = keys
            cur = -1
            for x in [x for x, n, o in zip(range(cols), keys, old) if n != o]:
                if cur != x:
                    if cur < 0:
                        add("\x1b[%d;%dH" % (y + 1, x + 1))
                    else:
                        add("\x1b[%dC" % (x - cur))
                col = hue[x] * NL + lvl[x]
                if col != last:
                    add(esc[col])
                    last = col
                add(glyph[lvl[x]])
                cur = x + 1

    # -- automatic quality: keep frames inside the time budget
    def set_quality(self, q):
        q = max(0, min(len(QUALITY) - 1, q))
        if q != getattr(self, "quality", None):
            self.quality = q
            self.dh, self.dl = QUALITY[q]
            self.dhn = NH // self.dh + 1
            self.dlv = (NL >> self.dl) + 1
            self.prev = None              # thresholds changed: redraw once

    def adapt(self, cost, budget, now):
        """cost = seconds the last frame took including the terminal accepting
        it. Coarsen thresholds when over budget, refine when there is room."""
        self.cost_avg = 0.7 * self.cost_avg + 0.3 * cost
        if now - self.quality_changed < 0.5:
            return
        if self.cost_avg > budget * 1.15 and self.quality < len(QUALITY) - 1:
            step = 2 if self.cost_avg > budget * 2.0 else 1
            self.set_quality(self.quality + step)
            self.cost_avg = budget       # judge the new level on fresh frames
            self.quality_changed = now
        elif (self.cost_avg < budget * 0.55 and self.quality > self.quality_floor
              and now - self.quality_changed > 3.0):
            self.set_quality(self.quality - 1)
            self.quality_changed = now

    def hud(self, cols):
        info = (" %s | %s | %s colour | speed %.2f | %s | arms %d | density %.1f | %s%s "
                % (self.mode, self.palette, self.flow_kind(), self.speed,
                   "cw" if self.sign > 0 else "ccw", self.arms, self.density,
                   "hd" if self.style == "hd" else
                   (self.chars if self.chars in CHARSETS else "custom"),
                   " | PAUSED" if self.paused else ""))
        keys = (" q quit  space pause  +/- speed  r reverse  m mode  p palette"
                "  f flow  </> colour speed  s hd/text  c chars  [ ] arms  { } density  h pin ")
        text = (info + "|" + keys)[:cols].ljust(cols)
        return "\x1b[0;7m" + text + "\x1b[0m"

    # -- keyboard
    ARROWS = {b"\x1b[A": "+", b"\x1b[B": "-", b"\x1b[C": "m", b"\x1b[D": "M",
              b"\x1bOA": "+", b"\x1bOB": "-", b"\x1bOC": "m", b"\x1bOD": "M"}

    def key(self, data):
        if data == b"\x1b":
            return False
        i = 0
        while i < len(data):
            for seq, ch in self.ARROWS.items():
                if data.startswith(seq, i):
                    i += len(seq)
                    break
            else:
                ch = data[i:i + 1].decode("ascii", "ignore")
                i += 1
            if not self.apply(ch):
                return False
        return True

    @staticmethod
    def cycle(names, cur, step):
        names = list(names)
        return names[(names.index(cur) + step) % len(names)] if cur in names else names[0]

    def apply(self, ch):
        if ch in ("q", "Q", "\x03"):
            return False
        if ch in ("+", "="):
            self.speed = min(20.0, self.speed * 1.25)
        elif ch in ("-", "_"):
            self.speed = max(0.05, self.speed / 1.25)
        elif ch == " ":
            self.paused = not self.paused
        elif ch in ("r", "R"):
            self.sign = -self.sign
            self.dirty = self.dirty or self.flow == "auto"
        elif ch in ("m", "M"):
            self.mode = self.cycle(MODES, self.mode, 1 if ch == "m" else -1)
            self.arms_override = self.density_override = None
            self.build_levels()
            self.dirty = True
        elif ch in ("p", "P"):
            self.palette = self.cycle(PALETTES, self.palette, 1 if ch == "p" else -1)
            self.build_colors()
        elif ch in ("f", "F"):
            self.flow = self.cycle(FLOWS, self.flow, 1 if ch == "f" else -1)
            self.dirty = True
        elif ch in (">", "."):
            self.color_speed = min(20.0, self.color_speed * 1.25)
        elif ch in ("<", ","):
            self.color_speed = max(0.05, self.color_speed / 1.25)
        elif ch in ("s", "S"):
            self.style = "text" if self.style == "hd" else "hd"
            self.build_colors()
            self.dirty = True
            self.size = None            # forces a clean redraw
        elif ch in ("c", "C"):
            self.chars = self.cycle(CHARSETS, self.chars, 1 if ch == "c" else -1)
            self.build_levels()
        elif ch == "]":
            self.arms_override = min(24, self.arms + 1)
            self.dirty = True
        elif ch == "[":
            self.arms_override = max(0 if self.mode == "tunnel" else 1, self.arms - 1)
            self.dirty = True
        elif ch == "}":
            self.density_override = min(20.0, round(self.density * 1.2, 2))
            self.dirty = True
        elif ch == "{":
            self.density_override = max(0.1, round(self.density / 1.2, 2))
            self.dirty = True
        elif ch in ("h", "H"):
            self.hud_enabled = True
            self.hud_pinned = not self.hud_pinned
        else:
            return True          # unknown key: ignore, don't flash the bar
        if self.hud_enabled:
            self.hud_until = time.time() + 3.0
        return True


# ------------------------------------------------------------------- main

def parse_args():
    epilog = "modes:\n" + "\n".join("  %-8s %s" % (k, v["help"]) for k, v in MODES.items())
    epilog += "\n\ncolour flows:\n" + "\n".join("  %-8s %s" % kv for kv in FLOWS.items())
    epilog += "\n\npalettes: " + ", ".join(PALETTES)
    epilog += "\ncharsets: " + ", ".join(CHARSETS) + " (or any string, lightest first)"
    epilog += ("\n\nkeys: q quit, space pause, +/- speed, r reverse, m/M mode, p/P palette,"
               "\n      f flow, </> colour speed, s hd/text, c chars, [ ] arms, { } density,"
               "\n      h status bar")
    ap = argparse.ArgumentParser(
        description="Full-window ASCII rainbow swirl for the terminal.",
        epilog=epilog, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-s", "--speed", type=float, default=1.0,
                    help="overall speed multiplier (default 1.0; 0.5 = half, 2 = double)")
    ap.add_argument("-d", "--direction", choices=list(DIRECTIONS), default="cw",
                    help="pattern motion: cw/ccw for spinning modes, out/in for pulsing "
                         "ones (cw = out, ccw = in). default: cw")
    ap.add_argument("-m", "--mode", choices=list(MODES), default="pulse",
                    help="pattern (default pulse)")
    ap.add_argument("-p", "--palette", choices=list(PALETTES), default="pastel",
                    help="colour palette (default pastel)")
    ap.add_argument("-f", "--flow", choices=list(FLOWS), default="auto",
                    help="how the colours move (default auto: with the pattern)")
    ap.add_argument("--style", choices=["hd", "text"], default="hd",
                    help="hd = solid colour at double vertical resolution (default); "
                         "text = animated characters")
    ap.add_argument("-c", "--chars", default="ascii",
                    help="character set for --style text: a name, or your own string "
                         "lightest-first (default ascii)")
    ap.add_argument("-a", "--arms", type=int, default=None,
                    help="number of arms / petals (mode default if omitted)")
    ap.add_argument("-t", "--density", "--twist", type=float, default=None,
                    help="how tightly it winds / how many rings (mode default if omitted)")
    ap.add_argument("--color-speed", type=float, default=1.0,
                    help="colour flow speed relative to --speed (default 1.0)")
    ap.add_argument("--bands", type=float, default=1.0,
                    help="rainbows visible from centre to corner (default 1.0)")
    ap.add_argument("--ripple", type=float, default=0.25,
                    help="0-1, how much the glyphs ripple outward with the colour "
                         "(default 0.25; 0 = only the swirl shapes the glyphs)")
    ap.add_argument("--contrast", type=float, default=None,
                    help="0-1, how much darker the troughs are than the crests "
                         "(default 0.18 hd / 0.15 text; 0 = flat, 1 = black troughs)")
    ap.add_argument("--fps", type=float, default=60.0, help="frames per second (default 60)")
    ap.add_argument("--color", choices=["auto", "truecolor", "256"], default="auto",
                    help="colour depth (default auto)")
    ap.add_argument("--aspect", type=float, default=0.5,
                    help="character width/height ratio; tweak if the swirl looks "
                         "squashed or stretched (default 0.5)")
    ap.add_argument("--duration", type=float, default=0.0,
                    help="stop after this many seconds (default: run until q)")
    ap.add_argument("--no-hud", action="store_true", help="never show the status bar")
    args = ap.parse_args()
    if args.arms is not None and args.arms < 0:
        ap.error("--arms must be 0 or more")
    for name in ("speed", "color_speed", "fps", "aspect"):
        if getattr(args, name) <= 0:
            ap.error("--%s must be positive" % name.replace("_", "-"))
    if args.density is not None and args.density <= 0:
        ap.error("--density must be positive")
    if not 0.0 <= args.ripple <= 1.0:
        ap.error("--ripple must be between 0 and 1")
    if args.contrast is not None and not 0.0 <= args.contrast <= 1.0:
        ap.error("--contrast must be between 0 and 1")
    if args.bands < 0:
        ap.error("--bands must be 0 or more")
    if not args.chars:
        ap.error("--chars cannot be empty")
    return args


class _Out:
    """Writes UTF-8 bytes straight to the terminal, whatever the locale."""
    def __init__(self):
        self.buf = sys.stdout.buffer

    def write(self, text):
        self.buf.write(text.encode("utf-8"))

    def flush(self):
        self.buf.flush()


def main():
    args = parse_args()
    sw = Swirl(args)
    out = _Out()
    fd_in = sys.stdin.fileno() if sys.stdin.isatty() else None
    old_attrs = None
    if fd_in is not None and termios:
        old_attrs = termios.tcgetattr(fd_in)
        tty.setcbreak(fd_in)

    def on_term(*_):
        raise SystemExit
    signal.signal(signal.SIGTERM, on_term)

    # alternate screen, hide cursor, no line wrap, clear
    out.write("\x1b[?1049h\x1b[?25l\x1b[?7l\x1b[2J")
    out.flush()
    frame_time = 1.0 / args.fps
    start = last = time.perf_counter()
    try:
        while True:
            now = time.perf_counter()
            dt = min(0.25, now - last)
            last = now
            if args.duration and now - start >= args.duration:
                break
            if not sw.paused:
                sw.phase += sw.sign * sw.speed * SHAPE_RATE * dt
                sw.clock += sw.speed * dt

            size = shutil.get_terminal_size((80, 24))
            cols, rows = max(1, size.columns), max(1, size.lines)
            rebuilt = False
            if (cols, rows) != sw.size or sw.dirty:
                if (cols, rows) != sw.size:
                    out.write("\x1b[0m\x1b[2J")
                sw.size = (cols, rows)
                sw.build_fields(cols, rows)
                rebuilt = True
            full = sw.prev is None or rebuilt

            show_hud = sw.hud_enabled and (sw.hud_pinned or time.time() < sw.hud_until)
            out.write("\x1b[?2026h" + sw.render(cols, rows, show_hud) + "\x1b[?2026l")
            out.flush()           # blocks while the terminal is still catching up

            done = time.perf_counter()
            if not full and not sw.paused:   # full redraws are one-off spikes
                sw.adapt(done - now, frame_time, done)
            wait = max(0.0, frame_time - (done - now))
            if fd_in is not None:
                ready, _, _ = select.select([fd_in], [], [], wait)
                if ready:
                    data = os.read(fd_in, 64)
                    if not data or not sw.key(data):
                        break
            else:
                time.sleep(wait)
    except (KeyboardInterrupt, SystemExit, BrokenPipeError):
        pass
    finally:
        try:
            out.write("\x1b[0m\x1b[?7h\x1b[?25h\x1b[?1049l")
            out.flush()
        except (BrokenPipeError, OSError):
            pass
        if old_attrs is not None:
            termios.tcsetattr(fd_in, termios.TCSADRAIN, old_attrs)


if __name__ == "__main__":
    main()
