"""Quick test (not a receipt): the jitterbug's Miller planes read as the Hartnoll-Yang billiard, and Turok's family on it.

Tom, 2026-11-18: "I know what the sheet swap is", "the colour sheet swaps is the miller planes during the jitterbug we have a ton of the
4 corners and hardnold and what is going on ..", "and turok".

The record's pieces (read, not recomputed): the jitterbug's 12 points (0, ±x, ±y) and cyclic shifts with x² − xy + y² = 1
(d_motion/NOTES.md, sheet_swap.py), colour c = the {100} plane holding 4 of them (red yz, green zx, blue xy); the thesis's chapter 4
(04_substrate/chapter.md, receipts 83, 86): the Hartnoll-Yang billiard is the PGL2(Z) domain with walls Re τ = 0 (curvature,
β1 = 0), |τ| = 1 (β2 = β3) and Re τ = 1/2 (β1 = β2); its corners τ = i (β1 = 0, β2 = β3; Turok's flat universe x = 0, and x = 9/2)
and τ = ρ (β1 = β2 = β3, isotropic, j = 0; Turok x = 3), its cusp (Turok x = 4, Einstein static); Turok's modulus
j(X) = 256 (X − 3)³ / (X − 4); on Re τ = 0, β2 / β3 = 1 / (Im τ)² (Hartnoll-Yang eq. (3)).

Checked here:
  1. exactly (sympy): at the icosahedron, √5 ↦ −√5 applied to the 12 points, times φ, is every axis transposition (a {110} mirror,
     a Hartnoll wall reflection βi ↔ βj) applied to them; the icosahedron is not fixed by any of them.
  2. along the jitterbug (x = 1 − twist from 1 to 0, y = y₊): the {111} triangles are equilateral at every stage (τ = ρ, j = 0);
     each colour's 4-corner rectangle 2x × 2y has modulus τ = i y/x on the curvature wall Re τ = 0, with j(τ), Hartnoll's
     β2 : β3 = (x/y)², and the real roots X of Turok's 256 (X − 3)³ = j (X − 4).
  3. the {110} mirror (x, y) ↦ (y, x) acts on the rectangle modulus as τ ↦ −1/τ (fixed point τ = i, the cuboctahedron); the record's
     sheet swap s(x, y) = (x, x − y) does so only where y/x = φ (solved exactly).
Run (repo root): sage -python intake/raw/plans_2026-11-18/d_motion/scratch/colour_corners.py
"""
import itertools
import os
import mpmath as mp
import sympy as sp

mp.mp.dps = 30
here = os.path.dirname(os.path.abspath(__file__))
L = []
P = L.append

# 1. exact: Galois swap at the icosahedron = every axis transposition, up to the scale φ
r5 = sp.sqrt(5)
phi = (1 + r5) / 2
def config(a, b):
    pts = set()
    for sa, sb in itertools.product((1, -1), repeat=2):
        v = (0, sa * a, sb * b)
        for k in range(3):
            pts.add(tuple(sp.nsimplify(sp.expand(c)) for c in v[k:] + v[:k]))
    return pts
V = config(1, phi)
sigma = lambda e: sp.expand(e.subs(r5, -r5))
sV = {tuple(sp.expand(phi * sigma(c)) for c in v) for v in V}
sV = {tuple(sp.nsimplify(c) for c in v) for v in sV}
P("1. icosahedron (0, ±1, ±φ) and cyclic shifts: %d points" % len(V))
for (i, j) in ((0, 1), (1, 2), (0, 2)):
    tV = set()
    for v in V:
        w = list(v); w[i], w[j] = w[j], w[i]; tV.add(tuple(w))
    P("   axis transposition %d<->%d: phi * sigma(V) == t(V): %s;  t(V) == V: %s" % (i + 1, j + 1, sV == tV, tV == V))
P("   sigma(V) == V: %s;  phi * sigma(V) == V: %s" % ({tuple(sp.nsimplify(sigma(c)) for c in v) for v in V} == V, sV == V))

# 2. along the jitterbug
def j_of(tau):
    return 1728 * mp.kleinj(tau)
def turok_roots(j):
    X = sp.symbols('X')
    poly = sp.Poly(256 * (X - 3) ** 3 - sp.Float(str(j), 30) * (X - 4), X)
    rts = [complex(rt) for rt in sp.Poly(poly).nroots(n=25, maxsteps=200)]
    return sorted(r.real for r in rts if abs(r.imag) < 1e-12)
def yplus(xv):
    return (xv + mp.sqrt(4 - 3 * xv ** 2)) / 2
P("")
P("2. along the jitterbug: x = 1 - twist, y = y+ ; triangle sides (the {111} faces); colour rectangle 2x * 2y with tau = i y/x")
P("   | stage | x | y | y/x | 3 triangle sides | j(tau) of the rectangle | Hartnoll beta2:beta3 = (x/y)^2 | Turok real roots X of 256(X-3)^3 = j(X-4) |")
stages = [("cuboctahedron", mp.mpf(1)), ("twist 0.1", mp.mpf("0.9")), ("twist 0.2", mp.mpf("0.8")),
          ("icosahedron", 1 / mp.sqrt(2)), ("twist 0.5", mp.mpf("0.5")), ("twist 0.8", mp.mpf("0.2")),
          ("twist 0.95", mp.mpf("0.05")), ("twist 0.99", mp.mpf("0.01"))]
for name, xv in stages:
    yv = yplus(xv)
    a = mp.matrix([0, xv, yv]); b = mp.matrix([yv, 0, xv]); c = mp.matrix([xv, yv, 0])   # one rigid triangle (+,+,+)
    sides = [mp.norm(a - b), mp.norm(b - c), mp.norm(c - a)]
    tau = 1j * yv / xv
    jv = j_of(tau)
    roots = turok_roots(jv.real) if abs(jv) < 1e25 else ["j too large to solve"]
    P("   | %s | %s | %s | %s | %s | %s | %s | %s |" % (name, mp.nstr(xv, 8), mp.nstr(yv, 8), mp.nstr(yv / xv, 10),
      ", ".join(mp.nstr(s, 12) for s in sides), mp.nstr(jv.real, 12) + (" + %si" % mp.nstr(jv.imag, 3) if abs(jv.imag) > 1e-10 else ""),
      mp.nstr((xv / yv) ** 2, 10), ", ".join(("%.9f" % r) if isinstance(r, float) else r for r in roots)))
P("   octahedron (x = 0): the rectangle degenerates to the segment 2y, tau -> i*infinity, the cusp (Turok X = 4, Einstein static)")
P("   the other twist direction (x and y exchanged) gives tau = i x/y = -1/tau, the same j")

# 3. which swap is S on the rectangle modulus
t = sp.symbols('t', positive=True)   # t = y/x
P("")
P("3. on the rectangle modulus tau = i t (t = y/x):")
P("   {110} mirror (x, y) -> (y, x): t -> 1/t, i.e. tau -> -1/tau for every t; fixed point t = 1 (tau = i, the cuboctahedron)")
sol = sp.solve(sp.Eq(t - 1, 1 / t), t)   # s: (x, y) -> (x, x - y), y > x, so |x - y|/x = t - 1
P("   sheet swap s(x, y) = (x, x - y): t -> |t - 1|; equal to 1/t only at t = %s (= phi: %s)" % (sol, [sp.simplify(z - phi) == 0 for z in sol]))
jphi = j_of(1j * mp.phi)
P("   j(i phi) = %s;  j(i/phi) = %s" % (mp.nstr(jphi.real, 15), mp.nstr(j_of(1j / mp.phi).real, 15)))

out = "\n".join(L)
print(out)
with open(os.path.join(here, "colour_corners.out"), "w") as f:
    f.write(out + "\n")
