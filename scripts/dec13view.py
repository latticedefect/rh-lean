#!/usr/bin/env python3
"""scripts/dec13view.py — write dag/viewer/dec13.html: the new Lean of 13 December 2026, read off Lean's own output, with pictures.

Tom 2026-12-13: "all of todays new math in the viewer with pictures".

Every statement card, count and badge on the page is read from dag/intake_graph.jsonl (scripts/intake_graph.py over the tree
modules moved or filed on 13 December: Vendor/Whole/Dec12, Vendor/Whole/Dec13, Vendor/Whole/Nov20/KerrOfRH, and units 64-67's
Vendor/Dec12, Vendor/Dec13) and dag/routes.jsonl, through scripts/receiptlib.py. A unit-64 node appears under its vendored
name (`<name>_vendored`, the Vendor module's copy of the statement filed in Theorems/). The pictures draw definitions with
numbers Lean states (the tau(p) theorems, gap16, photonCount, the neighbour tables) or that a named receipt records; each
caption names its source. No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3."""
import html, json, math, os, re, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as L  # noqa: E402

TREE = ('Vendor/Whole/Dec12/', 'Vendor/Whole/Dec13/', 'Vendor/Whole/Nov20/KerrOfRH/', 'Vendor/Dec12/', 'Vendor/Dec13/')


def esc(s):
    return html.escape(str(s))


# ---------------------------------------------------------------- Lean data

def rows():
    out = []
    with open(L.P('dag', 'intake_graph.jsonl'), encoding='utf-8') as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                if r['source'].startswith(TREE):
                    out.append(r)
    return out


def name_of(n):
    """the name as it is in Lean's data: itself, or the unit's vendored copy"""
    Ld = L.lean()
    for m in (n, n + '_vendored'):
        if m in Ld['R'] or m in Ld['I']:
            return m
    return n


def card(names):
    return L.lean_card([name_of(n) for n in names])


def concl(n):
    Ld = L.lean()
    r = Ld['R'].get(name_of(n)) or Ld['I'].get(name_of(n))
    return r['concl'] if r else None


def tau_values():
    """tau(p) for the primes below 20, each read from the conclusion of its Lean theorem (`tau p = v`)"""
    out = {}
    for n in ['RH.Rank16Holonomy.tau_two', 'RH.Rank16Holonomy.tau_three'] + [f'RH.PhaseIndependence.tau_{w}' for w in
                                                                          ('five', 'seven', 'eleven', 'thirteen', 'seventeen', 'nineteen')]:
        c = concl(n)
        m = re.search(r'tau (\d+) = (-?\d+)', c or '')
        if m:
            out[int(m.group(1))] = int(m.group(2))
    return dict(sorted(out.items()))


# ---------------------------------------------------------------- SVG helpers

def svg(W, H, body, label):
    return (f'<svg width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-label="{esc(label)}" style="max-width:100%;height:auto;display:block">'
            '<defs><marker id="ah" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto">'
            '<path d="M0,0 L8,4 L0,8 z" fill="var(--muted)"/></marker></defs>' + ''.join(body) + '</svg>')


def T(x, y, s, size=12, anchor='middle', col='var(--ink)', extra=''):
    return f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" fill="{col}" {extra}>{s}</text>'


def line(x1, y1, x2, y2, col='var(--muted)', w=1.0, dash='', arrow=False, op=1.0):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    a = ' marker-end="url(#ah)"' if arrow else ''
    return f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{col}" stroke-width="{w}"{d}{a} opacity="{op}"/>'


def dot(x, y, r=4, col='var(--accent)', title=''):
    t = f'<title>{esc(title)}</title>' if title else ''
    return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{col}">{t}</circle>'


def box(x, y, w, h, txt, col='var(--sealed)', sub='', fill='var(--panel)', size=12):
    s = [f'<rect x="{x:.1f}" y="{y:.1f}" width="{w}" height="{h}" rx="7" fill="{fill}" stroke="{col}" stroke-width="1.6"/>',
         T(x + w / 2, y + (h / 2 + 4 if not sub else h / 2 - 3), txt, size)]
    if sub:
        s.append(T(x + w / 2, y + h / 2 + 12, sub, 10.5, col='var(--muted)'))
    return ''.join(s)


# ---------------------------------------------------------------- pictures: phase independence

def pic_delta_angles(tau):
    """e^{±iθ_p} on the unit circle, cos θ_p = τ(p)/(2 p^{11/2}), for the primes below 20"""
    W, H, cx, cy, R = 700, 420, 210, 210, 160
    b = [f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="var(--line)" stroke-width="1.4"/>',
         line(cx - R - 20, cy, cx + R + 20, cy), line(cx, cy - R - 20, cx, cy + R + 20),
         T(cx + R + 26, cy + 4, 'Re', 11, 'start', 'var(--muted)'), T(cx + 4, cy - R - 24, 'Im', 11, 'start', 'var(--muted)'),
         T(cx + R + 4, cy + 16, '1', 11, 'start', 'var(--muted)'), T(cx - R - 4, cy + 16, '−1', 11, 'end', 'var(--muted)')]
    hue = lambda i: 215 - 190 * i / max(1, len(tau) - 1)
    rows_, last = [], []
    for i, (p, t) in enumerate(tau.items()):
        c = t / (2 * p ** 5.5)
        th = math.acos(c)
        col = f'hsl({hue(i):.0f},65%,45%)'
        for s_ in (1, -1):
            x, y = cx + R * math.cos(th), cy - s_ * R * math.sin(th)
            b.append(line(cx, cy, x, y, col, 1.0, op=0.45))
            b.append(dot(x, y, 4.5 if s_ > 0 else 3, col, f'p = {p}: e^({"" if s_ > 0 else "−"}iθ), cos θ = τ({p})/(2·{p}^(11/2)) = {c:.6f}'))
        near = sum(abs(th - a) < math.radians(7) for a in last)
        last.append(th)
        rr = R + 16 + 15 * near
        b.append(T(cx + rr * math.cos(th), cy - rr * math.sin(th) + 4, str(p), 11.5, col=col, extra='font-weight="600"'))
        rows_.append((p, t, c, math.degrees(th), col))
    b.append(T(cx, cy + R + 44, 'e^{±iθ_p}, with 2√(p¹¹)·cos θ_p = τ(p)', 12, col='var(--muted)'))
    c1, c2, c3 = 450, 570, 680
    b += [T(c1, 40, 'p', 12, 'end', 'var(--muted)'), T(c2, 40, 'τ(p)', 12, 'end', 'var(--muted)'), T(c3, 40, 'θ_p in degrees', 12, 'end', 'var(--muted)')]
    for k, (p, t, c, deg, col) in enumerate(rows_):
        y = 64 + 24 * k
        b += [T(c1, y, str(p), 12.5, 'end', col, 'font-weight="600"'), T(c2, y, f'{t:,}'.replace(',', ' '), 12.5, 'end'), T(c3, y, f'{deg:.3f}', 12.5, 'end')]
    return svg(W, H, b, 'the angles of Delta at the primes below 20')


def pic_golden():
    """euler_bridge: φ = e^{iπ/5} + e^{−iπ/5} on the circle, and (cosh log φ, sinh log φ) = (√5/2, ½) on the hyperbola"""
    W, H = 640, 300
    phi = (1 + 5 ** 0.5) / 2
    b = []
    # circle panel
    cx, cy, R = 150, 150, 100
    a = math.pi / 5
    b += [f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="var(--line)" stroke-width="1.4"/>', line(cx - 125, cy, cx + 190, cy), line(cx, cy - 125, cx, cy + 125)]
    for s in (1, -1):
        x, y = cx + R * math.cos(a), cy - s * R * math.sin(a)
        b += [line(cx, cy, x, y, 'var(--accent)', 1.6), dot(x, y, 4.5, 'var(--accent)', f'e^({"" if s > 0 else "−"}iπ/5)')]
    xs = cx + R * phi
    b += [dot(xs, cy, 5, 'var(--open)', 'φ = e^(iπ/5) + e^(−iπ/5) = 2 cos(π/5)'), T(xs, cy + 20, 'φ = 2cos(π/5)', 12, col='var(--open)'),
          T(cx + R * math.cos(a) + 8, cy - R * math.sin(a) - 8, 'e^{iπ/5}', 11.5, 'start', 'var(--accent)'),
          T(cx + R * math.cos(a) + 8, cy + R * math.sin(a) + 16, 'e^{−iπ/5}', 11.5, 'start', 'var(--accent)'),
          T(cx, 290, 'the circle angle π/5', 12, col='var(--muted)')]
    # hyperbola panel
    ox, oy, S = 400, 220, 90
    b += [line(ox - 20, oy, ox + 220, oy), line(ox, oy + 20, ox, oy - 170)]
    pts = []
    for k in range(0, 61):
        u = -1.2 + 2.4 * k / 60
        X, Y = math.cosh(u), math.sinh(u)
        if Y >= -0.15:
            pts.append(f'{ox + S * X:.1f},{oy - S * Y:.1f}')
    b.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="var(--line)" stroke-width="1.6"/>')
    lp = math.log(phi)
    X, Y = math.cosh(lp), math.sinh(lp)
    b += [line(ox, oy, ox + S * X, oy - S * Y, 'var(--equiv)', 1.6), dot(ox + S * X, oy - S * Y, 5, 'var(--equiv)', '(cosh log φ, sinh log φ) = (√5/2, 1/2)'),
          line(ox + S * X, oy - S * Y, ox + S * X, oy, 'var(--equiv)', 1, '3 3'),
          T(ox + S * X + 8, oy - S * Y - 6, '(√5/2, ½)', 12, 'start', 'var(--equiv)'),
          T(ox + S * X, oy + 16, 'cosh log φ = √5/2', 11, col='var(--muted)'), T(ox + 120, 290, 'the hyperbolic angle log φ (the golden touch)', 12, col='var(--muted)')]
    return svg(W, H, b, 'phi where the circle angle pi/5 and the hyperbolic angle log phi meet')


# ---------------------------------------------------------------- pictures: the shtuka

def pic_family():
    """the photon of the member k: R_{8k} = ⊕_{j<8k−1} ε^j ⊕ ε^{4k−1}; compression R_{n+8} = R_n ⊗ ε⁴ ⊕ (four modes at each end)"""
    pc = lambda n, p: sum(p ** j for j in range(n - 1)) + p ** (n // 2 - 1)
    W, H, x0, dx = 930, 250, 70, 29
    b = [T(x0 + dx * 11, 22, 'exponents j of the photon R_n = ⊕ εʲ (one dot per mode; the centre n/2 − 1 carries two)', 12, col='var(--muted)')]
    for k, n in enumerate((8, 16, 24)):
        y = 70 + 70 * k
        b.append(T(x0 - 14, y + 4, f'n = {n}', 12.5, 'end', extra='font-weight="600"'))
        for j in range(n - 1):
            b.append(dot(x0 + dx * j, y, 5, 'var(--sealed)', f'ε^{j}'))
        c = n // 2 - 1
        b.append(dot(x0 + dx * c, y - 11, 5, 'var(--open)', f'ε^{c}, the centre (doubled)'))
        b.append(T(x0 + dx * (n - 2) + 16, y + 4, f'photonCount {n} 2 = {pc(n, 2):,}'.replace(',', ' '), 11.5, 'start', 'var(--muted)'))
        if k < 2:
            yy = y + 14
            b.append(line(x0 + dx * c, yy, x0 + dx * (c + 4), yy + 42, 'var(--equiv)', 1.3, arrow=True))
            b.append(T(x0 + dx * (c + 2) + 8, yy + 24, '⊗ ε⁴', 11.5, 'start', 'var(--equiv)'))
    for j in range(23):
        b.append(T(x0 + dx * j, 235, str(j), 10, col='var(--muted)'))
    return svg(W, H, b, 'the photon of the shtuka at dimensions 8, 16, 24')


def pic_rank8():
    """rank8_rung_touch: p³(2 + 2cosh 2τ + 2cosh 4τ + 2cosh 6τ), τ = touch(p+1) = ½ log p; the modes pⁱ pair around p³"""
    W, H, x0, dx, y = 640, 250, 80, 76, 175
    b = [T(W / 2, 22, 'the eight Frobenius roots of the rank-8 photon at p: 1, p, …, p⁶ and p³ again', 12, col='var(--muted)')]
    for j in range(7):
        b.append(dot(x0 + dx * j, y, 6, 'var(--sealed)', f'p^{j}'))
        b.append(T(x0 + dx * j, y + 26, f'p{"⁰¹²³⁴⁵⁶"[j]}', 13))
    b.append(dot(x0 + dx * 3, y - 16, 6, 'var(--open)', 'p³, the centre (doubled)'))
    for k, lab in ((1, '2cosh 2τ'), (2, '2cosh 4τ'), (3, '2cosh 6τ')):
        xa, xb = x0 + dx * (3 - k), x0 + dx * (3 + k)
        r = (xb - xa) / 2
        b.append(f'<path d="M{xa:.1f},{y - 8} A{r:.1f},{r * 0.36:.1f} 0 0 1 {xb:.1f},{y - 8}" fill="none" stroke="var(--equiv)" stroke-width="1.3"/>')
        b.append(T(x0 + dx * 3, y - 8 - r * 0.36 - 5, f'p³·{lab}', 11, col='var(--equiv)'))
    b.append(T(W / 2, 236, 'a boost: pʲ = p³·e^{2(j−3)τ}, τ = touch(p + 1) = ½ log p; the rung-8 ladder pair [7] ⊕ [1] centred at rotationPlanes 8 = 3', 11.5, col='var(--muted)'))
    return svg(W, H, b, 'the rank-8 photon as boosts at multiples of the touch')


def pic_spin_circle(tau, p=2):
    """delta_on_spin_circle: the roots p^{11/2}e^{±iθ_p} of X² − τ(p)X + p¹¹ on the circle of radius p^{11/2} = 2·rungSpin(p¹¹+1)"""
    W, H, cx, cy, R = 700, 340, 200, 165, 120
    t = tau[p]
    rad = p ** 5.5
    c = t / (2 * rad)
    th = math.acos(c)
    b = [f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="var(--equiv)" stroke-width="1.6"/>',
         line(cx - R - 30, cy, cx + R + 40, cy), line(cx, cy - R - 20, cx, cy + R + 20),
         T(cx + R + 44, cy + 4, 'Re', 11, 'start', 'var(--muted)')]
    xa = cx + R * c
    for s in (1, -1):
        y = cy - s * R * math.sin(th)
        b += [line(cx, cy, xa, y, 'var(--open)', 1.4), dot(xa, y, 5.5, 'var(--open)', f'{"α" if s > 0 else "ᾱ"} = {p}^(11/2)·e^({"" if s > 0 else "−"}iθ_{p})')]
    b += [line(xa, cy - R - 6, xa, cy + R + 6, 'var(--open)', 1, '4 4'),
          T(xa - 8, cy - R * math.sin(th) - 6, 'α', 13, 'end', 'var(--open)'), T(xa - 8, cy + R * math.sin(th) + 14, 'ᾱ = p¹¹/α', 12, 'end', 'var(--open)'),
          T(xa - 8, cy + R + 30, f'Re α = τ({p})/2 = {t // 2}', 11.5, 'end', 'var(--open)'),
          T(cx + R * 0.72, cy - R * 0.80, f'|z| = {p}^(11/2) ≈ {rad:.2f}', 11.5, 'start', 'var(--equiv)'),
          T(cx + R * 0.72, cy - R * 0.80 + 15, '= 2·rungSpin(p¹¹ + 1)', 11.5, 'start', 'var(--equiv)')]
    # the exponent strip: α = (p¹¹)^s with Re s = ½
    sx, sy, sw, sh = 410, 40, 120, 250
    b += [f'<rect x="{sx}" y="{sy}" width="{sw}" height="{sh}" fill="var(--band)" stroke="var(--line)"/>',
          line(sx + sw / 2, sy, sx + sw / 2, sy + sh, 'var(--sealed)', 2), T(sx, sy + sh + 16, '0', 11, col='var(--muted)'),
          T(sx + sw / 2, sy + sh + 16, '½', 12, col='var(--sealed)'), T(sx + sw, sy + sh + 16, '1', 11, col='var(--muted)'),
          T(sx + sw / 2, sy - 10, 'Re s, with α = (p¹¹)^s', 11.5, col='var(--muted)')]
    pts = []
    for q, tq in tau.items():
        im = math.acos(tq / (2 * q ** 5.5)) / (11 * math.log(q))
        pts.append((sy + sh - 18 - im * 820, q, im))
    ly = -1e9
    for y, q, im in sorted(pts):
        lab_y = max(y, ly + 15)
        ly = lab_y
        b.append(dot(sx + sw / 2, y, 4, 'var(--open)', f'p = {q}: s = ½ + i·θ_{q}/(11 log {q}) = ½ + {im:.4f}i'))
        b.append(line(sx + sw / 2 + 4, y, sx + sw / 2 + 34, lab_y - 4, 'var(--muted)', 0.8, op=0.7))
        b.append(T(sx + sw / 2 + 38, lab_y, f'p = {q}: Im s = {im:.4f}', 10.5, 'start', 'var(--muted)'))
    return svg(W, H, b, 'the roots of Delta on the spin circle, and their exponents on Re s = 1/2')


def pic_gap(tau):
    """gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p)) against the touch bound (1 + p + p² + p³)(p^{11/2} − 1)²"""
    W, H, l, r, t, bm = 640, 300, 70, 30, 30, 50
    ps = list(tau)
    g = {p: (1 + p + p * p + p ** 3) * (1 + p ** 11 - tau[p]) for p in ps}
    bd = {p: (1 + p + p * p + p ** 3) * (p ** 5.5 - 1) ** 2 for p in ps}
    lo, hi = math.log10(min(bd.values())) - 0.3, math.log10(max(g.values())) + 0.3
    X = lambda i: l + (W - l - r) * (i + 0.5) / len(ps)
    Y = lambda v: H - bm - (H - t - bm) * (math.log10(v) - lo) / (hi - lo)
    b = [line(l, H - bm, W - r, H - bm), line(l, t, l, H - bm)]
    for e in range(math.ceil(lo), math.floor(hi) + 1, 2):
        b += [line(l, Y(10 ** e), W - r, Y(10 ** e), 'var(--grid)'), T(l - 6, Y(10 ** e) + 4, f'10^{e}', 10.5, 'end', 'var(--muted)')]
    for i, p in enumerate(ps):
        x = X(i)
        b += [f'<rect x="{x - 13:.1f}" y="{Y(g[p]):.1f}" width="12" height="{H - bm - Y(g[p]):.1f}" fill="var(--sealed)" opacity="0.85">'
              f'<title>gap16 {p} = {g[p]:,}</title></rect>',
              f'<rect x="{x + 1:.1f}" y="{Y(bd[p]):.1f}" width="12" height="{H - bm - Y(bd[p]):.1f}" fill="var(--equiv)" opacity="0.6">'
              f'<title>(1+p+p²+p³)(p^(11/2) − 1)² = {bd[p]:,.1f}; ratio {g[p] / bd[p]:.5f}</title></rect>',
              T(x, H - bm + 16, str(p), 11.5), T(x, Y(g[p]) - 5, f'{g[p] / bd[p]:.4f}', 9.5, col='var(--muted)')]
    b += [T((l + W - r) / 2, H - 10, 'p (above each pair: gap / bound)', 11.5, col='var(--muted)'),
          T(l + 10, t + 4, '■ gap16 p', 11.5, 'start', 'var(--sealed)'), T(l + 100, t + 4, '■ (1 + p + p² + p³)(p^{11/2} − 1)²', 11.5, 'start', 'var(--equiv)')]
    return svg(W, H, b, 'the rank-16 gap against the touch bound')


def pic_picture():
    """ShtukaPicture: its 16 fields and the open node each one takes (shtuka_picture_of)"""
    nodes = [('none', 'no hypothesis', 'var(--sealed)'), ('WC', 'WardBalanced16, CountCL', 'var(--accent)'),
             ('woven', 'DeligneDelta ℓ, or the 5040 mend', 'var(--accent)'), ('DB', 'DeligneBound (Ramanujan for Δ)', 'var(--live)'),
             ('L', 'LehmerTau (τ(p) ≠ 0)', 'var(--live)'), ('ERH', 'ERH: CriticalLine (Alpöge or GainLowerBound)', 'var(--equiv)'),
             ('GRH', 'the GRH root', 'var(--open)')]
    fields = [('woven8', ['none']), ('photon8', ['none']), ('rung8', ['none']), ('photonWoven16', ['WC']), ('spectrum16', ['WC']),
              ('photonSide16', ['WC']), ('woven16', ['WC', 'woven']), ('massGap16', ['DB']), ('matterTouch16', ['DB']),
              ('spinCircle16', ['DB']), ('phases16', ['DB', 'L']), ('criticalLine', ['ERH']), ('zerosTouch', ['ERH']),
              ('zeroLines', ['ERH']), ('strips', ['ERH']), ('twists', ['GRH'])]
    W, H = 760, 30 + 26 * len(fields)
    ny = {k: 40 + i * (H - 70) / (len(nodes) - 1) for i, (k, _, _) in enumerate(nodes)}
    col = {k: c for k, _, c in nodes}
    b = []
    for i, (f, need) in enumerate(fields):
        y = 26 + 26 * i
        for k in need:
            b.append(f'<path d="M300,{ny[k]:.1f} C420,{ny[k]:.1f} 420,{y:.1f} 520,{y:.1f}" fill="none" stroke="{col[k]}" stroke-width="1.4" opacity="0.55"/>')
        b.append(dot(524, y, 4, col[need[-1]]))
        b.append(T(534, y + 4, f, 12, 'start', extra='font-family="var(--mono)"'))
    for k, lab, c in nodes:
        b.append(f'<rect x="10" y="{ny[k] - 13:.1f}" width="290" height="26" rx="6" fill="var(--panel)" stroke="{c}" stroke-width="1.5"/>')
        b.append(T(155, ny[k] + 4, lab, 11.5))
    return svg(W, H, b, 'the fields of ShtukaPicture and the open node each takes')


# ---------------------------------------------------------------- pictures: the other lanes

def pic_walk():
    """the rank-16 gluing walk at p = 2: nbr16Two read from its Lean definition, and the gap of H_2"""
    src = open(L.P('Definitions', 'Def_U64_GluedGenus.lean'), encoding='utf-8').read()
    m = re.search(r'def nbr16Two[^=]*:= !\[!\[(\d+), (\d+)\], !\[(\d+), (\d+)\]\]', src)
    a, b_, c, d = (int(x) for x in m.groups())
    N = a + b_
    m2 = re.search(r'aut := !\[2 \* (\d+) \^ 2, 2 \^ (\d+) \* Nat\.factorial (\d+)\]', src)
    autE, autD = 2 * int(m2.group(1)) ** 2, 2 ** int(m2.group(2)) * math.factorial(int(m2.group(3)))
    K = math.gcd(autE, autD)
    assert (autE // K, autD // K) == (405, 286)
    W, H = 760, 320
    b = []
    ax, bx, y = 150, 400, 150
    b += [f'<circle cx="{ax}" cy="{y}" r="46" fill="var(--panel)" stroke="var(--sealed)" stroke-width="2"/>', T(ax, y - 2, 'E8 ⊕ E8', 13), T(ax, y + 15, '|Aut| = 405·K', 10.5, col='var(--muted)'),
          f'<circle cx="{bx}" cy="{y}" r="46" fill="var(--panel)" stroke="var(--sealed)" stroke-width="2"/>', T(bx, y - 2, 'D16⁺', 13), T(bx, y + 15, '|Aut| = 286·K', 10.5, col='var(--muted)'),
          f'<path d="M{ax - 30},{y - 36} C{ax - 90},{y - 120} {ax + 30},{y - 120} {ax + 10},{y - 46}" fill="none" stroke="var(--muted)" stroke-width="1.4" marker-end="url(#ah)"/>',
          T(ax - 30, y - 104, f'{a}', 12), f'<path d="M{bx - 10},{y - 46} C{bx - 30},{y - 120} {bx + 90},{y - 120} {bx + 30},{y - 36}" fill="none" stroke="var(--muted)" stroke-width="1.4" marker-end="url(#ah)"/>',
          T(bx + 30, y - 104, f'{d}', 12),
          f'<path d="M{ax + 44},{y - 14} C{(ax + bx) / 2},{y - 60} {(ax + bx) / 2},{y - 60} {bx - 44},{y - 14}" fill="none" stroke="var(--accent)" stroke-width="1.6" marker-end="url(#ah)"/>',
          T((ax + bx) / 2, y - 52, f'{b_}', 12, col='var(--accent)'),
          f'<path d="M{bx - 44},{y + 14} C{(ax + bx) / 2},{y + 60} {(ax + bx) / 2},{y + 60} {ax + 44},{y + 14}" fill="none" stroke="var(--accent)" stroke-width="1.6" marker-end="url(#ah)"/>',
          T((ax + bx) / 2, y + 64, f'{c}', 12, col='var(--accent)'),
          T((ax + bx) / 2, 262, f'every class has {N} two-neighbours', 11.5, col='var(--muted)'),
          T((ax + bx) / 2, 280, f'{b_}·|Aut D16⁺| = {c}·|Aut E8⊕E8| (reciprocity), K = {K}', 11, col='var(--muted)')]
    ex, top, bot = 620, 40, 240
    # eigenvalues of [[a,b],[c,d]] on (1,1) and (405,−286): N and a − b·286/405
    lam = a - b_ * 286 / 405
    gap = N - lam
    b += [line(ex, bot, ex, top, 'var(--line)', 1.4), line(ex - 8, bot, ex + 8, bot, 'var(--sealed)', 3), T(ex + 14, bot + 4, 'vacuum (1, 1): energy 0', 11.5, 'start', 'var(--sealed)'),
          line(ex - 8, top + 20, ex + 8, top + 20, 'var(--open)', 3), T(ex + 14, top + 24, f'(405, −286): {gap:.0f}', 11.5, 'start', 'var(--open)'),
          line(ex - 20, bot, ex - 20, top + 20, 'var(--muted)', 1, '3 3'), T(ex - 26, (bot + top) / 2, 'gap', 11, 'end', 'var(--muted)'),
          T(ex, 300, f'H₂ = {N}·1 − T₂: spectrum {{0, {gap:.0f}}}, {gap:.0f} = 45·691', 11.5, col='var(--muted)')]
    return svg(W, H, b, 'the rank-16 gluing walk at p = 2 and its gap')


def pic_tear(tau):
    """rho_delta's tear: ρ_Δ and its twist by χ₋₃ have traces τ(p) and −τ(p) at p ≡ 2 mod 3, and agree over Q(ζ_N), 3 | N"""
    ps = [p for p in tau if p % 3 == 2]
    W, H, l, mid, sc = 700, 310, 120, 145, 16
    b = [line(l - 10, mid, W - 20, mid, 'var(--line)', 1.2)]
    for i, p in enumerate(ps):
        x = l + 30 + i * (W - l - 60) / len(ps)
        v = math.log10(abs(tau[p]))
        for k, (sgn, col, lab) in enumerate(((1 if tau[p] > 0 else -1, 'var(--accent)', 'ρ_Δ'), (-1 if tau[p] > 0 else 1, 'var(--open)', 'ρ_Δ ⊗ χ₋₃'))):
            h = sc * v * sgn
            xx = x + k * 18
            y0, y1 = (mid - h, mid) if h > 0 else (mid, mid - h)
            b.append(f'<rect x="{xx:.1f}" y="{y0:.1f}" width="15" height="{abs(h):.1f}" fill="{col}" opacity="0.8"><title>p = {p}, {lab}: trace {sgn * abs(tau[p]):,}</title></rect>')
        b.append(T(x + 16, H - 14, f'p = {p}', 11.5))
    b += [T(16, 30, '■ ρ_Δ: trace τ(p)', 11.5, 'start', 'var(--accent)'), T(16, 48, '■ ρ_Δ ⊗ χ₋₃: −τ(p)', 11.5, 'start', 'var(--open)'),
          T(16, mid - 6, 'sign · log₁₀|trace|', 10.5, 'start', 'var(--muted)')]
    return svg(W, H, b, 'the tear: rho_Delta and its twist by chi_-3')


def pic_boost():
    """BoostRotation at q = 2: the vacuum 2√q cosh η, the matter 2√q cos θ (here the golden value φ), the gap between"""
    q = 2
    eta = math.log(q) / 2
    phi = (1 + 5 ** 0.5) / 2
    W, H, l, r, t, bm = 700, 300, 60, 40, 24, 30
    Y = lambda v: t + (H - t - bm) * (1.25 - v) / 2.5
    b = [f'<rect x="{l}" y="{Y(1):.1f}" width="{W - l - r - 330}" height="{Y(-1) - Y(1):.1f}" fill="var(--band)"/>',
         line(l, Y(0), W - r - 330, Y(0), 'var(--line)'), T(l - 6, Y(1) + 4, '1', 11, 'end', 'var(--muted)'), T(l - 6, Y(-1) + 4, '−1', 11, 'end', 'var(--muted)'),
         T(l - 6, Y(0) + 4, '0', 11, 'end', 'var(--muted)'), T(l + 6, Y(-1) - 6, 'matter: λ/(2√q) = cos θ, a rotation (Ramanujan)', 11, 'start', 'var(--muted)')]
    xm = l + 150
    ch, cth = math.cosh(eta), phi / (2 * math.sqrt(q))
    b += [line(l, Y(ch), W - r - 330, Y(ch), 'var(--sealed)', 2), T(l + 6, Y(ch) - 6, f'vacuum: cosh η = 3/(2√2) ≈ {ch:.4f}, η = ½ log 2', 11, 'start', 'var(--sealed)'),
          dot(xm, Y(cth), 5.5, 'var(--open)', f'φ = 2√2 cos θ, cos θ = {cth:.5f}'), T(xm + 10, Y(cth) + 4, f'φ = 2√2·cos θ (θ ≈ {math.degrees(math.acos(cth)):.1f}°)', 11, 'start', 'var(--open)'),
          line(xm, Y(cth) - 6, xm, Y(ch) + 4, 'var(--equiv)', 1.6, arrow=True),
          T(xm + 10, (Y(cth) + Y(ch)) / 2 + 2, f'gap = 2√2(cosh η − cos θ) = 3 − φ ≈ {3 - phi:.4f}', 10.5, 'start', 'var(--equiv)')]
    # right: velocities tanh η = (q − 1)/(q + 1)
    rx, rw = W - 310, 280
    X = lambda e: rx + rw * e / 15
    V = lambda v: t + (H - t - bm) * (1.05 - v) / 1.1
    b += [line(rx, V(0), rx + rw, V(0), 'var(--line)'), line(rx, V(1), rx + rw, V(1), 'var(--open)', 1, '4 3'), T(rx + rw, V(1) - 6, 'light: v = 1', 11, 'end', 'var(--open)')]
    pts = ' '.join(f'{X(e):.1f},{V((2 ** e - 1) / (2 ** e + 1)):.1f}' for e in [k / 10 for k in range(0, 151)])
    b.append(f'<polyline points="{pts}" fill="none" stroke="var(--accent)" stroke-width="1.6"/>')
    for e, lab, dy in ((1, 'q = 2: 1/3', -8), (6, 'rank 8: 63/65', 18), (11, 'Δ: 2047/2049', 36), (14, 'rank 16: 16383/16385', 54)):
        v = (2 ** e - 1) / (2 ** e + 1)
        b += [dot(X(e), V(v), 4, 'var(--accent)', lab), line(X(e), V(v), X(e) - 2, V(v) + dy - 10, 'var(--muted)', 0.7, op=0.6) if dy > 0 else '',
              T(X(e) - 4, V(v) + dy, lab, 10, 'end' if e > 3 else 'start', 'var(--muted)')]
    b.append(T(rx + rw / 2, H - 8, 'velocity tanh η = (q − 1)/(q + 1) against log₂ q', 11, col='var(--muted)'))
    return svg(W, H, b, 'boost against rotation')


def pic_rh_chain():
    """the closing chain: OpenAI's CriticalLine to RH.riemann_hypothesis and the Kerr picture; GRH waits on HeckeOfDirichlet"""
    W, H, bw, bh = 900, 470, 290, 40
    st = axioms_of('dag/STATE.md')
    ok = lambda n: st.get(n) is not None and 'sorryAx' not in st[n]
    col_root = 'var(--sealed)' if ok('RH.riemann_hypothesis') else 'var(--open)'
    col_grh = 'var(--sealed)' if ok('RH.generalized_riemann_hypothesis') else 'var(--open)'
    chain = [('OAI … dedekindZeta_criticalLine', 'CriticalLine: four port theorems', 'var(--sealed)'),
             ('RH.OpenAIERH.riemannHypothesis', 'CriticalLine.riemannHypothesis (ζ_ℚ = ζ)', 'var(--sealed)'),
             ('widen_core_ge_three', 'widen_core_iff_riemannHypothesis.mpr (was by sorry)', 'var(--sealed)'),
             ('widen_core', 'with widen_core_two at n = 2', 'var(--sealed)'),
             ('RH.zeta_ne_zero_of_half_lt_re', 'riemannHypothesis_of_widen_core', 'var(--sealed)'),
             ('RH.riemann_hypothesis', 'FinalCheck: ' + ('[' + ', '.join(st['RH.riemann_hypothesis']) + ']' if 'RH.riemann_hypothesis' in st else 'not recorded'), col_root)]
    b = []
    x = 40
    for i, (t, sub, col) in enumerate(chain):
        y = H - 60 - i * 72
        b.append(box(x, y, bw, bh, esc(t), col, esc(sub), size=12))
        if i:
            b.append(line(x + bw / 2, y + 72, x + bw / 2, y + bh + 2, 'var(--muted)', 1.4, arrow=True))
    yk = H - 60 - 5 * 72
    b += [box(x + bw + 90, yk, 250, bh, 'RH.KerrOfRH.kerrPicture', 'var(--sealed)', 'kerrPicture_of_rh: twenty readings'),
          line(x + bw, yk + bh / 2, x + bw + 88, yk + bh / 2, 'var(--muted)', 1.4, arrow=True)]
    y0 = H - 60
    gx = x + bw + 90
    g = [('HeckeCriticalStrip', 'heckeCriticalStrip_of_criticalLine', 'var(--sealed)'), ('DirichletCriticalLine', 'needs HeckeOfDirichlet (by sorry in intake)', 'var(--open)'),
         ('RH.generalized_riemann_hypothesis', 'FinalCheck: ' + ('[' + ', '.join(st['RH.generalized_riemann_hypothesis']) + ']' if 'RH.generalized_riemann_hypothesis' in st else 'not recorded'), col_grh)]
    b.append(line(x + bw, y0 + bh / 2, gx - 2, y0 - 72 + bh / 2, 'var(--muted)', 1.4, arrow=True))
    for i, (t, sub, col) in enumerate(g):
        y = y0 - 72 * (i + 1)
        b.append(box(gx, y, 330, bh, esc(t), col, esc(sub), size=11.5))
        if i:
            b.append(line(gx + 165, y + 72, gx + 165, y + bh + 2, 'var(--open)' if i == 1 else 'var(--muted)', 1.4, '5 4' if i == 1 else '', arrow=True))
    return svg(W, H, b, 'the RH root closed through the port; the GRH root waits on one node')


def receipt_log(rid):
    return open(L.P('compute', 'receipts', rid, 'log.txt'), encoding='utf-8').read()


def pic_coupling():
    """the one-way exchange flux of the rank-16 walk at each prime (receipt log), its limit 115830/691², and the measured bands"""
    log = receipt_log('2026-12-13_neighbour_exchange_coupling')
    pts = [(int(m.group(1)), float(m.group(2))) for m in re.finditer(r'p =\s*(\d+): gap = \d+, N = \d+, one-way flux = ([\d.]+)', log)]
    meas = re.search(r'low energy ([\d.]+) \+- ([\d.]+); Z pole \(MS-bar\) ([\d.]+) \+- ([\d.]+)', log)
    lo, lo_e, z, z_e = (float(x) for x in meas.groups())
    lim = 115830 / 691 ** 2
    W, H, l, r, t, bm = 700, 300, 70, 30, 20, 40
    vmin, vmax = 0.226, 0.2445
    X = lambda i: l + (W - l - r) * (i + 0.5) / (len(pts) + 1)
    Y = lambda v: t + (H - t - bm) * (vmax - v) / (vmax - vmin)
    b = [line(l, H - bm, W - r, H - bm), line(l, t, l, H - bm)]
    for v in (0.228, 0.232, 0.236, 0.240, 0.244):
        b += [line(l, Y(v), W - r, Y(v), 'var(--grid)'), T(l - 6, Y(v) + 4, f'{v:.3f}', 10, 'end', 'var(--muted)')]
    zs, zes, los, loes = meas.group(3), meas.group(4), meas.group(1), meas.group(2)
    for v, e, lab, col in ((z, z_e, f'Z pole {zs} ± {zes}', 'var(--sealed)'), (lo, lo_e, f'low energy {los} ± {loes}', 'var(--accent)')):
        b += [f'<rect x="{l}" y="{Y(v + 3 * e):.1f}" width="{W - l - r}" height="{max(1.5, Y(v - 3 * e) - Y(v + 3 * e)):.1f}" fill="{col}" opacity="0.25"/>',
              T(W - r - 4, Y(v) - 5, lab + ' (band ±3σ)', 10.5, 'end', col)]
    b += [line(l, Y(lim), W - r, Y(lim), 'var(--equiv)', 1.2, '5 4'), T(l + 6, Y(lim) - 5, f'limit π_E π_D = 115830/691² ≈ {lim:.6f}', 10.5, 'start', 'var(--equiv)')]
    for i, (p, v) in enumerate(pts):
        b += [dot(X(i), Y(v), 5, 'var(--open)', f'p = {p}: {v}'), T(X(i), H - bm + 16, str(p), 11.5)]
    b.append(T((l + W - r) / 2, H - 6, 'p (one-way flux of the gluing walk; receipt 2026-12-13_neighbour_exchange_coupling, VERDICT negative)', 10.5, col='var(--muted)'))
    return svg(W, H, b, 'the neighbour-exchange coupling by prime against the measured weak mixing angle')


def pic_gauge():
    """r1(β) from the receipt log, and β*(q) where r1 = sech(½ log q)"""
    log = receipt_log('2026-12-13_class_gauge_bridge')
    pts = [(float(m.group(1)), float(m.group(2))) for m in re.finditer(r'beta =\s*([\d.]+): r1 = (-?[\d.]+)', log)]
    stars = [(m.group(1).strip(), float(m.group(2)), float(m.group(3))) for m in re.finditer(r'q = (\d+)\s+sech = ([\d.]+)\s+beta\* = ([\d.]+)', log)]
    W, H, l, r, t, bm = 700, 300, 50, 20, 16, 36
    bmax = 16
    X = lambda v: l + (W - l - r) * min(v, bmax) / bmax
    Y = lambda v: t + (H - t - bm) * (1.02 - v) / 1.04
    b = [line(l, Y(0), W - r, Y(0)), line(l, Y(0), l, Y(1.02))]
    for v in (0, 0.25, 0.5, 0.75, 1):
        b += [line(l, Y(v), W - r, Y(v), 'var(--grid)'), T(l - 6, Y(v) + 4, f'{v}', 10, 'end', 'var(--muted)')]
    for v in (0, 4, 8, 12, 16):
        b.append(T(X(v), Y(0) + 16, str(v), 10, col='var(--muted)'))
    b.append(f'<polyline points="{" ".join(f"{X(x):.1f},{Y(y):.1f}" for x, y in pts if x <= bmax)}" fill="none" stroke="var(--accent)" stroke-width="2"/>')
    for x, y in pts:
        if x <= bmax:
            b.append(dot(X(x), Y(y), 2.6, 'var(--accent)', f'β = {x}: r1 = {y:.6f}'))
    for q, sech, bs in stars:
        if bs <= bmax:
            b += [line(l, Y(sech), X(bs), Y(sech), 'var(--equiv)', 1, '3 3', op=0.7), line(X(bs), Y(sech), X(bs), Y(0), 'var(--equiv)', 1, '3 3', op=0.7),
                  dot(X(bs), Y(sech), 4, 'var(--equiv)', f'q = {q}: β* = {bs}'), T(X(bs) + 5, Y(sech) + 14, f'q = {q}: β* ≈ {bs:.2f}', 10, 'start', 'var(--equiv)')]
    b.append(T((l + W - r) / 2, H - 4, 'β; the spin-½ ratio r1(β) of the one-link SU(2) class law (receipt 2026-12-13_class_gauge_bridge log)', 10.5, col='var(--muted)'))
    return svg(W, H, b, 'the class-gauge bridge: r1 and beta*(q)')


# ---------------------------------------------------------------- the map

STD = {'propext', 'Classical.choice', 'Quot.sound'}


def axioms_of(path):
    txt = open(L.P(*path.split('/')), encoding='utf-8', errors='replace').read()
    out = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.S):
        out.setdefault(m.group(1), [a.strip() for a in m.group(2).replace('\n', ' ').split(',') if a.strip()])
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", txt):
        out.setdefault(m.group(1), [])
    return out


def names_in(paths):
    out = set()
    for p in paths:
        src = open(L.P(*p.split('/')), encoding='utf-8').read()
        out |= set(re.findall(r'^(?:theorem|lemma)\s+([^\s(:{\[]+)', src, re.M))
    return out


def expand(globs):
    import glob
    out = []
    for g in globs:
        out += sorted(glob.glob(L.P(*g.split('/')), recursive=True))
    return [os.path.relpath(f, L.P()) for f in out]


PI = 'intake/raw/plans_2026-12-13/phase_independence/'
NODES = [
    # lane, col, row, id, title, sub, axiom sources [(file, include, exclude)], files, inputs [(name, kind)], what
    dict(lane='rh', col=1, row=0, id='erh', title='OpenAI\'s ERH, ported', sub='CriticalLine for every number field',
         ax=[('intake/raw/plans_2026-12-12/openai_erh/port/axioms.out', '', ''), ('intake/raw/plans_2026-12-12/openai_erh/AxiomsTree.out', r'^RH\.(OpenAIERH\.(?!Tensor)|AlpoSkeleton)', '')],
         files=['Ports/OpenaiErh/**/*.lean', 'Vendor/Whole/Dec12/OpenaiErh/ERH*.lean', 'Vendor/Whole/Dec12/OpenaiErh/RootCheck.lean', 'Vendor/Whole/Dec12/OpenaiErh/GoldenDoor.lean',
                'Vendor/Whole/Dec12/OpenaiErh/*Join.lean', 'Vendor/Whole/Dec12/OpenaiErh/*Price*.lean', 'Vendor/Whole/Dec12/OpenaiErh/ManySiteLevelZ.lean', 'Vendor/Whole/Dec12/OpenaiErh/AlpoLevel.lean'],
         inputs=[], what='OpenAI\'s proof of ERH (openai/math@0a7d702b) builds in the tree as the lean_lib OAIPort: its four inputs (PrimeTarget, '
         'HasDigitPrimes, ArithmeticBound, GainLowerBound) are theorems, and critical_line_of_comparison gives CriticalLine: for every number '
         'field the pole-removed Dedekind zeta function has its strip zeros on Re s = ½. The record\'s side (RH.OpenAIERH) states the nodes as the '
         'port\'s theorems and the doors from them.'),
    dict(lane='rh', col=2, row=0, id='root', title='RH root closed', sub='RH.riemann_hypothesis', ax=[('dag/STATE.md', r'^RH\.riemann_hypothesis$', '')],
         files=['Solutions/S_RH_Stitch_TransferStep_widen_core_ge_three.lean', 'Theorems/Thm_RH_riemann_hypothesis.lean', 'Vendor/Dec13/TieOut*.lean'], inputs=[],
         what='The live path\'s last open statement, widen_core_ge_three, is widen_core_iff_riemannHypothesis applied to the port\'s '
         'RiemannHypothesis; the compositions above it close unchanged, up to RH.riemann_hypothesis. Its axiom line is FinalCheck\'s, as recorded in '
         'dag/STATE.md. Units 65 and 66 tie out every statement the record proves equivalent to RH.'),
    dict(lane='rh', col=3, row=0, id='kerr', title='Kerr picture, unconditional', sub='RH.KerrOfRH.kerrPicture', ax=[('intake/raw/plans_2026-11-20/kerr_of_rh/axioms.out', '', '')],
         files=['Vendor/Whole/Nov20/KerrOfRH/KerrOfRH.lean'], inputs=[],
         what='KerrPicture: twenty readings of the zeros of ζ as horizon, light-cone, heat and scattering data, each the right side of a record '
         'equivalence with RH. kerrPicture is kerrPicture_of_rh applied to the root, so it now holds outright.'),
    dict(lane='rh', col=2, row=1, id='grh', title='GRH root', sub='one node left: heckeOfDirichlet', ax=[('dag/STATE.md', r'^RH\.generalized_riemann_hypothesis$', '')],
         files=['intake/raw/plans_2026-12-12/openai_erh/HeckeOfDirichletNode.lean', 'Theorems/Thm_RH_generalized_riemann_hypothesis.lean'], inputs=[('HeckeOfDirichlet', 'open')],
         what='From the port\'s Hecke critical strip, GRH for Dirichlet L-functions needs one more node, HeckeOfDirichlet (a Dirichlet L-function as a '
         'Hecke L-function); it is stated by sorry in intake, so the GRH root still rests on sorryAx.'),
    dict(lane='rh', col=0, row=0, id='alpoge', title='Alpöge\'s 41 statements', sub='ERH ⇔ CriticalLine ∧ no zero right of 1',
         ax=[('intake/raw/plans_2026-12-13/alpoge_statements/Axioms.out', '', '')], files=['Vendor/Whole/Dec13/AlpogeStatements/*.lean'],
         inputs=[('Alpoge.ExtendedRiemannHypothesis.Statement', 'outside')],
         what='Levent Alpöge\'s released statements (41 files, a height programme with Vojta\'s inequality at its hub), each a Prop used only as a '
         'hypothesis. alpoge_iff: his ERH is exactly OpenAI\'s CriticalLine plus no zero on Re s ≥ 1; it gives RiemannHypothesis and the Kerr picture.'),
    dict(lane='rh', col=0, row=1, id='codes', title='Codes, E8, rank 32', sub='the doubling chain (no route)',
         ax=[('intake/raw/plans_2026-12-12/openai_erh/AxiomsTree.out', r'^RH\.OpenAIERH\.Tensor\.', '')],
         files=['Vendor/Whole/Dec12/OpenaiErh/CodeTensor.lean', 'Vendor/Whole/Dec12/OpenaiErh/DoublingChain.lean', 'Vendor/Whole/Dec12/OpenaiErh/ConstructionA.lean',
                'Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean', 'Vendor/Whole/Dec12/OpenaiErh/Rung32.lean', 'Vendor/Whole/Dec12/OpenaiErh/Split32.lean',
                'Vendor/Whole/Dec12/OpenaiErh/Isometry32.lean', 'Vendor/Whole/Dec12/OpenaiErh/FrobTorus.lean'], inputs=[],
         what='The Reed–Muller code as the tensor power of the hole, E8 by Construction A, two rank-32 lattices (RM(2,5) and the quadratic-residue code '
         'on P¹(F₃₁)) that are not isometric, the Kerr rungs and the Frobenius torus that doubles at the Mersenne primes.'),
    dict(lane='rh', col=1, row=1, id='nf', title='von Koch for every number field', sub='in intake: two open nodes', ax=[('intake/raw/plans_2026-12-13/nf_explicit/Axioms.out', '', '')],
         files=['intake/raw/plans_2026-12-13/nf_explicit/NFExplicit.lean', 'intake/raw/plans_2026-12-13/nf_explicit/NFGolden.lean'], inputs=[('OpenAICriticalLine', 'outside')],
         what='A skeleton from OpenAI\'s critical line to von Koch\'s bound |log N(lcm_x) − x| ≤ C√x log²x for every number field, through two nodes '
         'stated by sorry (zero_density, explicit_formula); Hecke\'s functional equation closed at ℚ(√5) (Gauss sum √5, root number 1). Still in intake.'),
    dict(lane='shtuka', col=0, row=2, id='genus', title='The glued genus', sub='units 64, 67: GlobalHolonomy, rank 8, descent',
         ax=[('intake/raw/plans_2026-12-12/glued_genus/axioms_units64_65.out', '', r'^RH\.(PhaseIndependence|Rank16Holonomy)\.')],
         files=['Vendor/Dec12/*.lean'], inputs=[],
         what='A genus of even unimodular lattices as data, glued at every prime by Kneser\'s neighbours; its one open field is GlobalHolonomy (every '
         'eigen-system is a Galois representation). Proved for rank 8; for rank 16 the 691 congruence from |Aut| ratio 405 : 286, and the descent '
         'chain; the Brandt and supersingular genera, the octonion genus, the ladders. Two statements of HeckeMatch are open by sorry.'),
    dict(lane='shtuka', col=1, row=2, id='family', title='Every dimension 8k', sub='photon, compression, mass gap', ax=[('intake/raw/plans_2026-12-13/shtuka_rungs/Axioms.out', '', '')],
         files=['Vendor/Whole/Dec13/ShtukaRungs/*.lean'], inputs=[],
         what='The shtuka as one object across dimensions: a genus of rank 8k with photonCount(8k, p) neighbours per class. Its photon is a Galois '
         'representation at every dimension, moving up a dimension is the boost by ε⁴, every eigenvalue is at most the photon\'s, and the rank-16 gap '
         'is bounded below by the touch. The rungs: the photon\'s Hecke polynomial factors through the horizons of rung ℓ + 1. Matter at every dimension '
         '(globalHolonomy_of_5040) takes the one node Twist5040, drawn in the ρ_Δ box.'),
    dict(lane='shtuka', col=2, row=2, id='rank16', title='Rank 16: holonomy, mass gap', sub='massGap_rank16_lattice',
         ax=[('intake/raw/plans_2026-12-13/rank16_holonomy/Axioms.out', '', ''), ('intake/raw/plans_2026-12-12/glued_genus/axioms_units64_65.out', r'^RH\.Rank16Holonomy\.', '')],
         files=['Vendor/Dec13/Rank16*.lean', 'Vendor/Dec13/Cyclotomic16.lean', 'Vendor/Whole/Dec13/Rank16Holonomy/*.lean'], inputs=[('CLSpectrum', 'open'), ('DeligneDelta', 'open')],
         what='The rank-16 holonomy reduced to two nodes: the Chenevier–Lannes spectrum and Deligne\'s ρ_Δ. The mass gap from the lattice alone: the '
         'vacuum is unique, the spectrum is {0, gap16 p} with gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p)), 691 divides it, and τ(p) ≤ 1 + p¹¹.'),
    dict(lane='shtuka', col=3, row=2, id='rho', title='ρ_Δ and the 5040 tear', sub='Fabric, AdmissibleFields', ax=[('intake/raw/plans_2026-12-13/rho_delta/axioms.out', '', '')],
         files=['Vendor/Whole/Dec13/RhoDelta/*.lean'], inputs=[('DeligneDelta', 'open'), ('WovenAt5040', 'open'), ('Mend', 'open')],
         what='Why grh-compact does not give Deligne\'s ρ_Δ: its fields contain ζ₅₀₄₀, whose Frobenius elements lie over 2, 3, 5, 7 or p ≡ 1 (mod '
         '5040), so ρ_Δ is fixed only up to a twist (the tear, by χ₋₃). The fabric: a gluing eigenvalue as a Kerr hole whose horizons meet iff '
         'λ² ≤ 4q; DeligneDelta ⇔ WovenAt5040 ∧ Mend.'),
    dict(lane='shtuka', col=3, row=3, id='grhc', title='grh-compact ported', sub='sphericalCompat_std (504/504)', ax=[('intake/raw/plans_2026-12-13/rho_delta/axioms_port.out', '', '')],
         files=['Ports/GrhCompact/**/*.lean'], inputs=[],
         what='The import cone of grh-compact\'s SphericalAllRanks (lsernau/grh-lean, a rewriting of Alpöge\'s proof) builds in the tree: for a CM '
         'field E with Weil data, every eigenform on the definite U(n) has an attached ℓ-adic representation, compatible at spherical places.'),
    dict(lane='shtuka', col=4, row=2, id='wire', title='The whole picture', sub='ShtukaPicture: the open nodes named',
         ax=[(PI + 'axioms.out', r'^RH\.PhaseIndependence\.Shtuka\.', '')], files=['Vendor/Whole/Dec13/PhaseIndependence/ShtukaWire.lean'],
         inputs=[('WardBalanced16', 'open'), ('CountCL', 'open'), ('DeligneDelta', 'open'), ('LehmerTau', 'open'), ('DeligneBound', 'outside'), ('GRHRoot', 'open')],
         what='Ranks 8 and 16 in one statement: rank 8 pure photon (its trace the rung-8 ladders as boosts at the touch), rank 16 woven through ρ_Δ or '
         'the 5040 mend, the gap from Deligne\'s touch, Δ\'s roots on the spin circle of rung p¹¹ + 1 at Re s = ½, the phases independent; ERH '
         '(Alpöge\'s or OpenAI\'s) does the work only for the zeros, the strips and the line.'),
    dict(lane='light', col=0, row=4, id='boost', title='Boost and rotation', sub='the gap = 2√q (cosh η − cos θ)', ax=[('intake/raw/plans_2026-12-13/boost_rotation/axioms.out', '', '')],
         files=['Vendor/Whole/Dec13/BoostRotation/*.lean'], inputs=[],
         what='A step of degree q + 1 with Ramanujan matter read as special relativity at rapidity η = ½ log q: the vacuum is a boost (q + 1 = 2√q '
         'cosh η), matter a rotation (λ = 2√q cos θ), the gap their difference, at least (√q − 1)². Rapidities add across dimensions, velocities stay '
         'below light and tend to it; the Hecke harmonics are the spin-k/2 characters.'),
    dict(lane='light', col=1, row=4, id='coupling', title='Neighbour-exchange coupling', sub='π_E π_D = 115830/691²', ax=[('intake/raw/plans_2026-12-13/exchange_coupling/axioms.out', '', '')],
         files=['Vendor/Whole/Dec13/ExchangeCoupling/*.lean'], inputs=[],
         what='The equilibrium exchange of a two-class genus as a coupling: π_E π_D (1 − matter/vacuum). For rank 16 it tends to π_E π_D = 115830/691², '
         'because the two masses add to Siegel\'s mass 691/277667181515243520000; 18225 + 12870 = 691·45. Tested against sin²θ_W: negative.',
         receipts=['2026-12-13_neighbour_exchange_coupling']),
    dict(lane='light', col=2, row=4, id='gauge', title='Class–gauge bridge', sub='β*(q): r1(β*) = sech η', ax=[('intake/raw/plans_2026-12-13/class_gauge_bridge/axioms.out', '', '')],
         files=['Vendor/Whole/Dec13/ClassGaugeBridge/*.lean'], inputs=[],
         what='Hecke is Clebsch–Gordan; for the one-link SU(2) class law e^{2β cos θ} sin²θ the spin-½ ratio r1 rises from 0 to 1, and for each q > 1 one '
         'β*(q) matches sech(½ log q): above it the gauge step decays more slowly than every Ramanujan step at q. Reading β*(2) as the SU(2) '
         'crossover is refuted.', receipts=['2026-12-13_class_gauge_bridge']),
    dict(lane='light', col=3, row=4, id='weak', title='Weak coupling', sub='open: not a Lean statement', ax=[], files=[], inputs=[], manual='open',
         what='Whether a four-dimensional class model exists at weak coupling (ym_gap\'s ClassDefect) is not decided, and no Lean statement here '
         'asserts it (class_gauge_bridge NOTES).'),
    dict(lane='phase', col=0, row=5, id='oai', title='OpenAI\'s four Props', sub='transcendence, as hypotheses', ax=[],
         files=['Vendor/Dec13/OAIStatements.lean', 'Definitions/Def_U64_OAIStatements.lean'], inputs=[('OAILogIndependence', 'outside')],
         what='Logarithms of algebraic numbers, π with the prime logarithms, e and π, Schanuel (openai/math@0a7d702b), stated verbatim as Props; '
         'the doors take them as hypotheses.'),
    dict(lane='phase', col=1, row=5, id='phase', title='Phases under them', sub='touch, golden twist, φ^e',
         ax=[('intake/raw/plans_2026-12-12/glued_genus/axioms_units64_65.out', r'^RH\.PhaseIndependence\.', ''), (PI + 'axioms.out', 'PHASEFILES', '')],
         files=['Vendor/Dec13/PhaseIndependence.lean', 'Vendor/Whole/Dec13/PhaseIndependence/PrimeTouch.lean', 'Vendor/Whole/Dec13/PhaseIndependence/GoldenWick.lean',
                'Vendor/Whole/Dec13/PhaseIndependence/PhaseJoins.lean'], inputs=[('OAILogIndependence', 'outside')],
         what='φ = 2cos(π/5) = e^{iπ/5} + e^{−iπ/5} with sinh(log φ) = ½, proved; the golden Kerr touch is the regulator of ℚ(√5). Under OpenAI\'s '
         'statements: the prime touches, log φ with π, the golden residue with π, φ^e with e, π and log φ are algebraically independent.'),
    dict(lane='phase', col=2, row=5, id='delta', title='Δ\'s angles', sub='π, θ₂ … θ₁₉ independent over ℚ', ax=[(PI + 'axioms.out', 'DELTAFILES', '')],
         files=['Vendor/Whole/Dec13/PhaseIndependence/AngleValuation.lean', 'Vendor/Whole/Dec13/PhaseIndependence/DeltaAngles.lean'], inputs=[],
         what='The valuation lemma: Hecke angles at distinct prime powers with pᵐ ∤ t² are linearly independent over ℚ with π (the p-adic norm of '
         'PadicAlgCl p does the work). Applied to Δ: π, θ₂, …, θ₁₉ unconditionally; at every finite set of primes given Deligne and Lehmer.'),
]
LANES = [('rh', 'RH', (0, 1)), ('shtuka', 'The shtuka', (2, 3)), ('light', 'Light, matter', (4, 4)), ('phase', 'Phases', (5, 5)), ('tested', 'Tested today', (6, 7))]
COLOR = {'proved': 'var(--sealed)', 'open': 'var(--open)', 'outside': 'var(--equiv)'}
LABEL = {'proved': 'proved', 'open': 'open node', 'outside': 'outside input'}


def node_data():
    files_of = {n['id']: expand(n['files']) for n in NODES}
    phasefiles = [f for f in files_of['phase'] if f.startswith('Vendor/Whole/')]
    pnames = {'RH.PhaseIndependence.' + x for x in names_in(phasefiles)}
    dnames = {'RH.PhaseIndependence.' + x for x in names_in(files_of['delta'])}
    out, warn = {}, []
    for n in NODES:
        th = {}
        for f, inc, exc in n['ax']:
            A = axioms_of(f)
            for k, v in A.items():
                if inc == 'PHASEFILES' and k not in pnames:
                    continue
                if inc == 'DELTAFILES' and k not in dnames:
                    continue
                if inc not in ('', 'PHASEFILES', 'DELTAFILES') and not re.search(inc, k):
                    continue
                if exc and re.search(exc, k):
                    continue
                th.setdefault(k, v)
        text = ''.join(open(L.P(*f.split('/')), encoding='utf-8', errors='replace').read() for f in files_of[n['id']] if not f.startswith('Ports/'))
        if n['id'] == 'erh':
            text += ''.join(open(L.P(*f.split('/')), encoding='utf-8', errors='replace').read() for f in files_of['erh'] if 'Comparison/CriticalLine' in f or f.endswith('Main.lean'))
        inputs = []
        for name, kind in n['inputs']:
            if name.split('.')[-1] in text or name in text:
                inputs.append((name, kind))
            else:
                warn.append(f'{n["id"]}: input {name} not found in its files')
        sorry = sorted(k for k, v in th.items() if 'sorryAx' in v)
        if n.get('manual'):
            st = n['manual']
        elif sorry or any(k == 'open' for _, k in inputs):
            st = 'open'
        elif any(k == 'outside' for _, k in inputs):
            st = 'outside'
        else:
            st = 'proved'
        ax_count = Counter('[' + ', '.join(v) + ']' if v else 'no axioms' for v in th.values())
        mods = files_of[n['id']]
        ports = sorted({'/'.join(f.split('/')[:2]) for f in mods if f.startswith('Ports/')})
        listed = [f for f in mods if not f.startswith('Ports/')]
        out[n['id']] = dict(title=n['title'], sub=n['sub'], status=st, label=LABEL[st], what=n['what'], sorry=sorry,
                            inputs=[f'{a} ({"open node" if k == "open" else "outside input"})' for a, k in inputs],
                            ports=[f'{p} ({sum(f.startswith(p) for f in mods)} files)' for p in ports], files=listed,
                            ax=sorted(ax_count.items(), key=lambda kv: -kv[1]), src=[f for f, _, _ in n['ax']],
                            thms=sorted([k, ', '.join(v) if v else 'none'] for k, v in th.items()), receipts=n.get('receipts', []))
    return out, files_of, warn


def import_edges(files_of):
    """an edge B → A when a file of node A imports a module of node B"""
    node_of = {}
    for nid, fs in files_of.items():
        for f in fs:
            node_of[f] = nid
    def mod_file(m):
        parts = m.split('.')
        if parts[0] == 'OAI':
            return 'Ports/OpenaiErh/' + '/'.join(parts) + '.lean'
        if parts[0] == 'Lib':
            return 'Ports/GrhCompact/' + '/'.join(parts) + '.lean'
        return '/'.join(parts) + '.lean'
    def node_of_mod(m):
        f = mod_file(m)
        if f in node_of:
            return node_of[f]
        if m.startswith('Theorems.Thm_RH_GluedGenus_'):
            return 'genus'
        if m.startswith('Theorems.Thm_RH_Rank16Holonomy_'):
            return 'rank16'
        if m.startswith('Theorems.Thm_RH_PhaseIndependence_'):
            return 'phase'
        if m.startswith('Definitions.Def_U64_') or m.startswith('Definitions.Def_U67_'):
            stem = m.split('_', 2)[2]
            for d in ('Vendor/Dec12/', 'Vendor/Dec13/'):
                if d + stem + '.lean' in node_of:
                    return node_of[d + stem + '.lean']
        return None
    E = Counter()
    for nid, fs in files_of.items():
        for f in fs:
            try:
                src = open(L.P(*f.split('/')), encoding='utf-8', errors='replace').read()
            except OSError:
                continue
            for m in re.findall(r'^import\s+(\S+)', src, re.M):
                b = node_of_mod(m)
                if b and b != nid:
                    E[(b, nid)] += 1
    return E


def receipts_today():
    rows_ = []
    for line_ in open(L.P('compute', 'INDEX.md'), encoding='utf-8'):
        c = [x.strip() for x in line_.split('|')]
        if len(c) > 4 and c[1] == '2026-12-13':
            rid = f'2026-12-13_{c[2]}'
            res = L.P('compute', 'receipts', rid, 'RESULTS.md')
            v = ''
            if os.path.exists(res):
                m = re.search(r'^VERDICT:\s*(\S+)', open(res, encoding='utf-8').read(), re.M)
                v = m.group(1) if m else ''
            rows_.append(dict(id=rid, name=c[2], q=re.sub(r'<[^>]+>', '', c[3]), v=v))
    return rows_


def map_svg(data, E, recs):
    W, bw, bh, x0, dx, y0, dy = 1330, 214, 60, 150, 236, 30, 88
    pos = {n['id']: (x0 + n['col'] * dx, y0 + n['row'] * dy) for n in NODES}
    for i, r in enumerate(recs):
        pos['r:' + r['name']] = (x0 + (i % 5) * dx, y0 + (6 + i // 5) * dy)
    H = y0 + (6 + (len(recs) - 1) // 5 + 1) * dy + 10
    b = []
    for k, (lid, lab, (r0, r1)) in enumerate(LANES):
        ytop, ybot = y0 + r0 * dy - 14, y0 + r1 * dy + bh + 14
        b.append(f'<rect x="6" y="{ytop}" width="{W - 12}" height="{ybot - ytop}" rx="10" fill="{"var(--soft)" if k % 2 == 0 else "var(--panel)"}" stroke="var(--line)"/>')
        b.append(T(16, (ytop + ybot) / 2 + 4, esc(lab), 13, 'start', extra='font-weight="700"'))
    vio = {('gauge', 'weak')}
    for (a, c), k in sorted(E.items()):
        if a in pos and c in pos:
            (xa, ya), (xc, yc) = pos[a], pos[c]
            x1, y1, x2, y2 = xa + bw / 2, ya + bh / 2, xc + bw / 2, yc + bh / 2
            # leave and enter by the box sides facing each other
            if abs(xc - xa) >= abs(yc - ya):
                x1, x2 = (xa + bw, xc) if xc > xa else (xa, xc + bw)
            else:
                y1, y2 = (ya + bh, yc) if yc > ya else (ya, yc + bh)
            mx, my = (x1 + x2) / 2, (y1 + y2) / 2
            b.append(f'<path d="M{x1:.1f},{y1:.1f} Q{mx + (y2 - y1) * 0.12:.1f},{my - (x2 - x1) * 0.12:.1f} {x2:.1f},{y2:.1f}" fill="none" stroke="var(--accent)" '
                     f'stroke-width="{1.1 + min(2.5, math.log2(1 + k) / 2):.1f}" opacity="0.45" marker-end="url(#ah)"><title>{esc(data[c]["title"])} imports '
                     f'{esc(data[a]["title"])} ({k} import lines)</title></path>')
    for a, c in vio:
        (xa, ya), (xc, yc) = pos[a], pos[c]
        b.append(line(xa + bw, ya + bh / 2, xc, yc + bh / 2, 'var(--open)', 1.3, '5 4', arrow=True, op=0.7))
    for nid, d in data.items():
        x, y = pos[nid]
        col = COLOR[d['status']]
        dash = ' stroke-dasharray="6 4"' if nid == 'weak' else ''
        b.append(f'<g class="mnode" data-id="{nid}" tabindex="0" role="button" style="cursor:pointer"><rect x="{x}" y="{y}" width="{bw}" height="{bh}" rx="9" '
                 f'fill="var(--panel)" stroke="{col}" stroke-width="2.4"{dash}/><rect x="{x}" y="{y}" width="7" height="{bh}" rx="3" fill="{col}"/>'
                 + T(x + bw / 2 + 3, y + 22, esc(d['title']), 12.5, extra='font-weight="600"') + T(x + bw / 2 + 3, y + 40, esc(d['sub']), 10.2, col='var(--muted)')
                 + T(x + bw / 2 + 3, y + 54, f'{len(d["thms"])} theorems · {d["label"]}' if d['thms'] else d['label'], 9.8, col=col) + '</g>')
    vcol = lambda v: 'var(--open)' if v.lower().startswith('neg') else 'var(--live)' if v.lower() in ('mixed', 'partial') else 'var(--sealed)'
    for r in recs:
        x, y = pos['r:' + r['name']]
        b.append(f'<g class="mnode" data-id="r:{esc(r["name"])}" tabindex="0" role="button" style="cursor:pointer"><rect x="{x}" y="{y}" width="{bw}" height="{bh}" rx="9" '
                 f'fill="var(--panel)" stroke="{vcol(r["v"])}" stroke-width="2" stroke-dasharray="3 3"/>' + T(x + bw / 2, y + 24, esc(r['name']), 11.5, extra='font-weight="600"')
                 + T(x + bw / 2, y + 44, f'receipt · VERDICT {esc(r["v"])}', 10.5, col=vcol(r['v'])) + '</g>')
    return svg(W, H, b, 'the new Lean of 13 December as a map')


MAP_JS = r'''
function hx(s){ return String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c])); }
function show(id){
  const n = D.nodes[id], R = D.receipts[id];
  const el = document.getElementById('mpanel');
  document.querySelectorAll('.mnode').forEach(g => g.classList.toggle('sel', g.dataset.id === id));
  if (R){ el.innerHTML = `<h3>${hx(R.name)}</h3><p><span class="badge">${hx('receipt · VERDICT ' + R.v)}</span></p><p class="lede">${hx(R.q)}</p>
      <p class="note">Folder: <a class="mono" href="../../compute/receipts/${hx(R.id)}/RESULTS.md">compute/receipts/${hx(R.id)}/</a> (RESULTS.md, RUN.md, log.txt)</p>`; return; }
  const ax = n.ax.map(([k, c]) => `<li><b>${c}</b> on <span class="mono">${hx(k)}</span></li>`).join('');
  const th = n.thms.map(([t, a]) => `<tr><td class="mono"><a href="index.html#/search/${hx(t.split('.').pop())}">${hx(t)}</a></td><td class="mono">${hx(a)}</td></tr>`).join('');
  const fl = n.files.map(f => `<li><a class="mono" href="../../${hx(f)}">${hx(f)}</a></li>`).join('') + n.ports.map(p => `<li class="mono">${hx(p)}</li>`).join('');
  const rc = n.receipts.map(r => `<li><a class="mono" href="../../compute/receipts/${hx(r)}/RESULTS.md">${hx(r)}</a></li>`).join('');
  el.innerHTML = `<h3>${hx(n.title)}</h3>
    <p><span class="badge" style="border-color:var(${n.status === 'proved' ? '--sealed' : n.status === 'open' ? '--open' : '--equiv'})">${hx(n.label)}</span>
      ${n.inputs.length ? ' takes: ' + n.inputs.map(esc).join('; ') : ''}${n.sorry.length ? ' · on sorryAx: ' + n.sorry.map(s => `<span class="mono">${hx(s)}</span>`).join(', ') : ''}</p>
    <p class="lede">${hx(n.what)}</p>
    ${ax ? `<h4>Axiom lines (${n.thms.length} theorems, read from ${n.src.map(s => `<span class="mono">${hx(s)}</span>`).join(', ')})</h4><ul class="note">${ax}</ul>` : '<p class="note">No theorems: definitions only, or not a Lean statement.</p>'}
    ${rc ? `<h4>Receipts</h4><ul class="note">${rc}</ul>` : ''}
    <details class="wr"><summary>Tree files (${n.files.length}${n.ports.length ? ' + ports' : ''})</summary><ul class="note">${fl}</ul></details>
    ${th ? `<details class="wr"><summary>Every theorem with its axiom line</summary><div class="tbl"><table><thead><tr><th>theorem</th><th>axioms</th></tr></thead><tbody>${th}</tbody></table></div></details>` : ''}`;
}
document.querySelectorAll('.mnode').forEach(g => { g.addEventListener('click', () => show(g.dataset.id)); g.addEventListener('keydown', e => { if (e.key === 'Enter') show(g.dataset.id); }); });
show('root');
'''

MAP_CSS = '<style>.mnode:hover rect:first-child,.mnode.sel rect:first-child{filter:drop-shadow(0 0 4px var(--accent))}.mnode.sel rect:first-child{stroke-width:3.4}#mpanel{min-height:240px}#mpanel table{font-size:12px}</style>'


def main():
    rs = rows()
    tau = tau_values()
    data, files_of, warn = node_data()
    E = import_edges(files_of)
    recs = receipts_today()
    msvg = map_svg(data, E, recs)
    nthm = sum(len(d['thms']) for d in data.values())
    nsorry = sum(len(d['sorry']) for d in data.values())
    st = Counter(d['status'] for d in data.values())
    legend = ''.join(f'<span><b style="color:{COLOR[k]}">■</b> {LABEL[k]} ({st[k]})</span>' for k in ('proved', 'open', 'outside')) + \
        '<span><b style="color:var(--open)">┅</b> receipt (dashed; colour: its verdict)</span><span><b style="color:var(--accent)">→</b> imports (B → A: a file of A imports a module of B)</span>'
    pics = {
        'rh': [(pic_rh_chain(), 'The RH root, closed through the port', 'the theorems on the path (Ports/OpenaiErh, Vendor/Whole/Dec12/OpenaiErh/ERHDoors.lean, Theorems/); the root lines as FinalCheck printed them in dag/STATE.md')],
        'shtuka': [(pic_walk(), 'The rank-16 gluing walk at p = 2', 'nbr16Two as defined in Lean (Definitions/Def_U64_GluedGenus.lean); hecke_rank16_two_const, _cusp: eigenvalues 32895 and 1800; gap16_two: 31095 = 45·691'),
                   (pic_family(), 'The photon at dimensions 8, 16, 24', 'photonCount n p = Σ_{j<n−1} pʲ + p^{n/2−1} at p = 2; photon_compress_character: R_{n+8} = R_n ⊗ ε⁴ ⊕ (four modes at each end)'),
                   (pic_rank8(), 'Rank 8: every root a boost at a multiple of the touch', 'rank8_photon, rank8_rung_touch'),
                   (pic_gap(tau), 'The rank-16 gap and the touch bound', 'gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p)) with the Lean τ(p); gap16_of_deligne: at least (1 + p + p² + p³)(p^{11/2} − 1)²'),
                   (pic_tear(tau), 'The 5040 tear', 'deligneDelta_twist, tear: a second representation with trace −τ(p) at p ≡ 2 (mod 3) agrees with ρ_Δ on every Gal(ℚ̄/ℚ(ζ_N)), 3 | N; τ(p) from the Lean theorems'),
                   (pic_spin_circle(tau), 'Δ on the spin circle of rung p¹¹ + 1 (p = 2)', 'delta_on_spin_circle: under DeligneBound, |α| = 2·rungSpin(p¹¹ + 1), α = (p¹¹)^s with Re s = ½; right: the s for the primes below 20'),
                   (pic_picture(), 'The whole picture: what each part needs', 'ShtukaPicture\'s 16 fields and the open node each takes (shtuka_picture_of)')],
        'light': [(pic_boost(), 'Boost against rotation (q = 2)', 'vacuum_eq, gap_eq, level23_golden, tanh_rapidity, velocity_rank8, velocity_delta, velocity_rank16'),
                  (pic_coupling(), 'The neighbour-exchange coupling by prime', 'one-way flux from the receipt log; the limit is piEpiD_eq_691; bands: the measured values the receipt uses'),
                  (pic_gauge(), 'The class–gauge bridge', 'r1(β) and β*(q) from the receipt log; r1_couplingStar, couplingStar_bounds in Lean')],
        'phase': [(pic_delta_angles(tau), 'Δ\'s angles at the primes below 20', 'cos θ_p = τ(p)/(2·p^{11/2}) from the Lean τ(p); deltaAngles_lt_twenty_linearIndependent'),
                  (pic_golden(), 'φ where a circle angle and a hyperbolic angle meet', 'euler_bridge')],
    }
    sec_title = {'rh': 'RH, in pictures', 'shtuka': 'The shtuka, in pictures', 'light': 'Light, matter and coupling, in pictures', 'phase': 'Phases, in pictures'}
    secs = ''.join(f'<section id="p-{k}"><h2>{esc(sec_title[k])}</h2>' + ''.join(
        f'<div class="chart"><h4>{esc(h)}</h4><div class="cap">{esc(c)}</div>{s}</div>' for s, h, c in v) + '</section>' for k, v in pics.items() if v)
    body = f'''{MAP_CSS}
<section id="map">
  <h2>13 December, as a map</h2>
  <p class="lede">Every box is a piece of today\'s Lean in the tree; click one for its modules, theorems and axiom lines, read from the folders\'
  axioms outputs (the root\'s from FinalCheck as recorded in <span class="mono">dag/STATE.md</span>). Colour: <b style="color:var(--sealed)">proved</b>
  (no sorryAx and no open input), <b style="color:var(--open)">open node</b> (sorryAx, or a named record node taken as hypothesis),
  <b style="color:var(--equiv)">outside input</b> (a published statement taken as hypothesis). Arrows are import lines.</p>
  <div class="legend">{legend}</div>
  <div class="chart">{msvg}</div>
  <div class="card" id="mpanel"></div>
  <p class="note">{nthm} theorems across the boxes, {nsorry} on sorryAx. The main map (<a href="index.html#/live">statement graph</a>) still shows the root
  open: its statements come from <span class="mono">dag/graph.jsonl</span>, which the full rebuild regenerates.</p>
</section>
{secs}
'''
    blob = {'nodes': data, 'receipts': {'r:' + r['name']: r for r in recs}}
    footer = ('Generated by <span class="mono">scripts/dec13view.py</span>. Boxes, colours and panels: the folders\' axioms outputs (each panel names its files), '
              'the hypotheses named in each box\'s files, and import lines between them; the RH and GRH roots\' axiom lines as FinalCheck printed them in '
              '<span class="mono">dag/STATE.md</span>. Receipts: <span class="mono">compute/INDEX.md</span> and each RESULTS.md. The pictures draw definitions with '
              'the numbers each caption names (Lean theorems and definitions, or a receipt log); they are pictures, not statuses.')
    anchors = [('map', 'Map'), ('p-rh', 'RH'), ('p-shtuka', 'Shtuka'), ('p-light', 'Light and coupling'), ('p-phase', 'Phases')]
    out = L.P('dag', 'viewer', 'dec13.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(L.page('dec13.html', 'New in Lean: 13 December', anchors, body, footer, blob, MAP_JS))
    print(f'dec13view: {len(NODES)} boxes ({dict(st)}), {nthm} theorems ({nsorry} on sorryAx), {len(E)} import arrows, {len(recs)} receipts; '
          f'warnings: {warn or "none"}; wrote dag/viewer/dec13.html ({os.path.getsize(out) // 1024} KB)')


if __name__ == '__main__':
    main()
