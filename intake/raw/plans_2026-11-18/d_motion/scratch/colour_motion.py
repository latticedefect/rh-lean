"""Quick test (not a receipt): one object, its states, and the motion between them.

Tom, 2026-11-18: "but we've given it motion and action now", "and geometry as it transitions", "yeah well that are measuring different
phases", "or states of the object" (after colour_corners.py: Hartnoll-Yang's corners and Turok's cosmologies read on the jitterbug).

The jitterbug's 12 points are (0, ±x, ±y) and cyclic shifts with x² − xy + y² = 1, i.e. z = x + yω on the unit circle of Z[ω]
(|x + yω|² = x² − xy + y², ω = e^{2πi/3}); t = y/x.  Checked here:
  1. motion, exactly (sympy): the thesis's face twist (04_substrate/chapter.md, script 67: cos²θ(t) = (1 + t)²/(4(t² − t + 1)),
     reference the cuboctahedron; cos²θ₀(t) = (2 − t)²/(4(t² − t + 1)), reference the octahedron) is the angle of z = 1 + tω on the
     Eisenstein unit circle from the unit 1 + ω = e^{iπ/3} (resp. from the unit 1).  So the jitterbug is the rotation z ↦ e^{iα} z,
     α the face twist, and the six units are its cuboctahedra (arg 60° + 120°k) and octahedra (arg 120°k).
  2. along α from −60° to 60°: the symmetry order of the 12 points (distance-preserving permutations), their distance spectrum and
     radius; the colour rectangle's modulus τ = i t on Re τ = 0, the hyperbolic length S = log t of its path from τ = i (the
     geodesic action), j(τ), Hartnoll's β2 : β3 = 1/t², and Turok's real roots X of 256 (X − 3)³ = j (X − 4).
Run (repo root): sage -python intake/raw/plans_2026-11-18/d_motion/scratch/colour_motion.py
"""
import itertools
import os
import mpmath as mp
import sympy as sp

mp.mp.dps = 30
here = os.path.dirname(os.path.abspath(__file__))
L = []
P = L.append

# 1. exact: face twist = Eisenstein argument
t = sp.symbols('t', positive=True)
w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
z = 1 + t * w
def cos2_between(a, b):   # cos² of the angle between complex a and b
    num = sp.re(sp.expand(a * sp.conjugate(b)))
    return sp.simplify(num ** 2 / (sp.expand(a * sp.conjugate(a)) * sp.expand(b * sp.conjugate(b))))
c_cub = cos2_between(z, 1 + w)
c_oct = cos2_between(z, sp.Integer(1))
P("1. z = 1 + t*omega, |z|^2 = %s" % sp.simplify(sp.expand(z * sp.conjugate(z))))
P("   cos^2(angle from 1 + omega) - (1 + t)^2/(4(t^2 - t + 1)) = %s  (the thesis's face twist, cuboctahedron reference)"
  % sp.simplify(c_cub - (1 + t) ** 2 / (4 * (t ** 2 - t + 1))))
P("   cos^2(angle from 1) - (2 - t)^2/(4(t^2 - t + 1)) = %s  (the thesis's theta_0, octahedron reference)"
  % sp.simplify(c_oct - (2 - t) ** 2 / (4 * (t ** 2 - t + 1))))
phi = (1 + sp.sqrt(5)) / 2
P("   at t = phi: cos^2 = %s (thesis: (7 + 3 sqrt5)/16);  at t = 1/phi from the octahedron: %s (thesis: 5/8)"
  % (sp.nsimplify(sp.simplify(c_cub.subs(t, phi))), sp.nsimplify(sp.simplify(c_oct.subs(t, 1 / phi)))))
units = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
P("   the six units x + y*omega: " + ", ".join("(%d,%d) arg %d deg -> %s" % (a, b, round(float(sp.arg(a + b * w)) * 180 / float(sp.pi)),
  "cuboctahedron" if a * b != 0 else "octahedron") for a, b in units))

# 2. along the motion
def pts(xv, yv):
    out = []
    for sa, sb in itertools.product((1, -1), repeat=2):
        v = [0, sa * xv, sb * yv]
        for k in range(3):
            out.append(v[k:] + v[:k])
    return out
def dist(p, q):
    return mp.sqrt(sum((p[i] - q[i]) ** 2 for i in range(3)))
def sym_order(X, tol=mp.mpf("1e-12")):
    n = len(X)
    D = [[dist(X[i], X[j]) for j in range(n)] for i in range(n)]
    count = 0
    def extend(img):
        nonlocal count
        k = len(img)
        if k == n:
            count += 1
            return
        for c in range(n):
            if c in img:
                continue
            if all(abs(D[k][m] - D[c][img[m]]) < tol for m in range(k)):
                extend(img + [c])
    extend([])
    return count
def spectrum(X):
    ds = sorted(dist(X[i], X[j]) for i in range(len(X)) for j in range(i + 1, len(X)))
    classes = []
    for d in ds:
        if classes and abs(d - classes[-1][0]) < 1e-12:
            classes[-1][1] += 1
        else:
            classes.append([d, 1])
    return classes
def turok(j):
    Xs = sp.symbols('X')
    rts = sp.Poly(256 * (Xs - 3) ** 3 - sp.Float(str(j), 30) * (Xs - 4), Xs).nroots(n=25, maxsteps=200)
    return sorted(float(sp.re(r)) for r in rts if abs(complex(r).imag) < 1e-12)
P("")
P("2. along the motion (alpha = face twist from the cuboctahedron; z = e^{i(60 + alpha) deg}; t = y/x; S = log t)")
P("   | alpha deg | x | y | t | symmetry order | distances (count) | radius | S = log t | j(i t) | beta2:beta3 | Turok X |")
golden = float(mp.degrees(mp.acos(mp.sqrt((7 + 3 * mp.sqrt(5)) / 16))))
for a in [-60, -45, -golden, -10, 0, 10, golden, 30, 45, 55, 60]:
    ang = mp.radians(60 + a)
    zc = mp.expjpi(0) * mp.e ** (1j * ang)
    yv = mp.im(zc) * 2 / mp.sqrt(3)
    xv = mp.re(zc) + yv / 2
    X = pts(xv, yv)
    so = sym_order(X)
    sp_ = spectrum(X)
    rad = mp.sqrt(xv ** 2 + yv ** 2)
    if abs(xv) < 1e-20 or abs(yv) < 1e-20:
        tt, S, jtxt, btxt, ttxt = (mp.inf if abs(xv) < 1e-20 else mp.mpf(0)), "inf", "cusp", "0 or inf", "X -> 4 (Einstein static)"
        S = "+inf" if abs(xv) < 1e-20 else "-inf"
    else:
        tt = yv / xv
        S = mp.nstr(mp.log(tt), 10)
        jv = (1728 * mp.kleinj(1j * tt)).real
        jtxt = mp.nstr(jv, 10)
        btxt = mp.nstr(1 / tt ** 2, 8)
        ttxt = ", ".join("%.6f" % r for r in turok(jv)) if jv < 1e25 else "j too large"
    P("   | %s | %s | %s | %s | %d | %s | %s | %s | %s | %s | %s |" % (mp.nstr(a, 6), mp.nstr(xv, 7), mp.nstr(yv, 7),
      mp.nstr(tt, 8) if tt != mp.inf else "inf", so, "; ".join("%s (%d)" % (mp.nstr(d, 7), c) for d, c in sp_),
      mp.nstr(rad, 8), S, jtxt, btxt, ttxt))
P("   golden twist = %s deg (cos^2 = (7 + 3 sqrt5)/16);  log phi = %s" % (mp.nstr(golden, 12), mp.nstr(mp.log(mp.phi), 12)))

out = "\n".join(L)
print(out)
with open(os.path.join(here, "colour_motion.out"), "w") as f:
    f.write(out + "\n")
