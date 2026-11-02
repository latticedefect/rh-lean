#!/usr/bin/env python3
"""hM margin analysis (Tom: "deploy the sonnets" / "in the proof the digamma should have been used there").

Standard library only (math, cmath, fractions).  Double precision for the pencil; exact Fractions for the rational
LDL^T witness test.  Reproduces the band_sweep receipt (lambda_min(T=45,J=45) = 2.487e-8) independently, and answers:
  (1) how much slack does lam = 2437/10^11 leave,  (2) what accuracy must the entry enclosures have,
  (3) what does the LDL^T witness look like (pivots, digits), (4) how accurate must a = log(2.99)/2 be.

Pencil (thesis MatrixBlock.blockMat_eq, in the Legendre basis phi_j(w) = P_{2j}(w/a), G diagonal = 2a/(4j+1)):
  M_jk = 2 M0_j M0_k + mu G_jk + (1/pi) int_0^T chat_j chat_k (m - mu) dtau,
  M0_j = int_I phi_j cosh(w/2), chat_j(tau) = int_I phi_j cos(tau w), m - mu = (k(tau) - k(T)) + 2S(1 - cos(tau log 2)),
  k(tau) = Re psi(1/4 + i tau/2) - log pi, mu = k(T) - 2S, S = log 2 / sqrt 2   (combMass(2.99) = S).
Normalised: Mt_jk = M_jk / sqrt(G_jj G_kk).  hM  <=>  Mt - lam I >= 0 (J x J).
"""
import math, cmath, sys, time
from fractions import Fraction

T = 45.0
LAM = 2437e-11
X0 = 2.99
BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510]

def re_digamma(z):
    """Re psi(z), Re z > 0: recurrence up to |w| >= 40, then Stirling (error < 1e-20)."""
    acc = 0j
    w = z
    while abs(w) < 40:
        acc -= 1 / w
        w += 1
    s = cmath.log(w) - 1 / (2 * w)
    w2 = w * w
    p = w2
    for k, b in enumerate(BERN, start=1):
        s -= b / (2 * k * p)
        p *= w2
    return (s + acc).real

def kfun(tau):
    return re_digamma(0.25 + 0.5j * tau) - math.log(math.pi)

EULER = 0.57721566490153286061
K0 = -EULER - math.pi / 2 - 3 * math.log(2) - math.log(math.pi)   # Gauss: psi(1/4)

def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        p0, p1 = 1.0, x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        xs.append(x); ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws

def build(a, J=45, ntau_panel=24, panel=0.5, nw=120):
    """Return normalised Mt (J x J) for half-width a (double)."""
    sx, sw = gauss_legendre(nw)
    # even Legendre P_{2j}(s_i)
    P = []
    for s in sx:
        row = [1.0, s]
        for n in range(1, 2 * J):
            row.append(((2 * n + 1) * s * row[n] - n * row[n - 1]) / (n + 1))
        P.append([row[2 * j] for j in range(J)])
    G = [2 * a / (4 * j + 1) for j in range(J)]
    # M0_j = a int_{-1}^1 P_2j(s) cosh(a s/2) ds
    M0 = [a * sum(sw[i] * P[i][j] * math.cosh(a * sx[i] / 2) for i in range(nw)) for j in range(J)]
    kT = kfun(T)
    S = math.log(2) / math.sqrt(2)
    mu = kT - 2 * S
    gx, gw = gauss_legendre(ntau_panel)
    npan = int(round(T / panel))
    B = [[0.0] * J for _ in range(J)]
    for q in range(npan):
        lo = q * panel
        for x, w in zip(gx, gw):
            tau = lo + (x + 1) * panel / 2
            wt = w * panel / 2
            f = (kfun(tau) - kT) + 2 * S * (1 - math.cos(tau * math.log(2)))
            c = [a * sum(sw[i] * P[i][j] * math.cos(a * tau * sx[i]) for i in range(nw)) for j in range(J)]
            fw = wt * f / math.pi
            for i in range(J):
                ci = c[i] * fw
                Bi = B[i]
                for j in range(i, J):
                    Bi[j] += ci * c[j]
    Mt = [[0.0] * J for _ in range(J)]
    for i in range(J):
        for j in range(i, J):
            v = 2 * M0[i] * M0[j] + (mu * G[i] if i == j else 0.0) + B[i][j]
            v /= math.sqrt(G[i] * G[j])
            Mt[i][j] = Mt[j][i] = v
    return Mt, mu, kT, S

def jacobi_eigs(A, tol=1e-30):
    n = len(A)
    A = [r[:] for r in A]
    for sweep in range(60):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(i + 1, n))
        if off < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p] = c * akp - s * akq
                    A[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k] = c * apk - s * aqk
                    A[q][k] = s * apk + c * aqk
    return sorted(A[i][i] for i in range(n))

def ldl_pivots(Mfrac):
    """exact LDL^T over Q; returns pivots, or None-at-failure index"""
    n = len(Mfrac)
    A = [r[:] for r in Mfrac]
    piv = []
    for k in range(n):
        d = A[k][k]
        piv.append(d)
        if d <= 0:
            return piv, k
        for i in range(k + 1, n):
            f = A[i][k] / d
            for j in range(k + 1, n):
                A[i][j] -= f * A[k][j]
    return piv, None

def main():
    t0 = time.time()
    a = math.log(X0) / 2
    print(f"a = log(2.99)/2 = {a:.16f}   T = {T}   lam = {LAM:.4e}")
    print(f"k(0) check: closed form {K0:.12f}  series {kfun(0.0):.12f}")
    Mt, mu, kT, S = build(a)
    print(f"k(45) = {kT:.15f}  S = log2/sqrt2 = {S:.15f}  mu = k(45) - 2S = {mu:.15f}")
    print(f"[build {time.time()-t0:.1f}s]")
    # leading sections
    print("\nlambda_min of the leading J x J section of the normalised pencil (span of 1, w^2, ..., w^{2(J-1)}):")
    lm = {}
    for J in list(range(1, 13)) + [15, 20, 25, 30, 35, 40, 45]:
        e = jacobi_eigs([r[:J] for r in Mt[:J]])
        lm[J] = e[0]
        print(f"  J={J:2d}  lambda_min = {e[0]:.6e}   2nd = {(e[1] if len(e)>1 else float('nan')):.4e}  max = {e[-1]:.4f}")
    lmin = lm[45]
    print(f"\nlam = {LAM:.4e};  lambda_min(45) = {lmin:.6e};  slack lambda_min - lam = {lmin-LAM:.3e}  ({(lmin-LAM)/lmin*100:.1f}% of lambda_min)")
    print(f"=> entry tolerance in the normalised basis: max-norm r <= slack/J = {(lmin-LAM)/45:.2e}  (Weyl, worst case)")
    print(f"=> function tolerance: any minorant l(tau) <= m - mu on (0,T] with sup(m-mu-l) <= eta costs <= eta*||p||^2 "
          f"(Plancherel (1/pi) int_0^inf p^2 = ||p||^2); eta <= {lmin-LAM:.2e}, no J loss")

    # rational LDL^T witness: round (Mt - lam I) to multiples of 10^-d, test exact positivity of all pivots
    J = 45
    print("\nrational LDL^T witness test: entries of Mt - lam I rounded to 10^-d, exact Fraction LDL^T, all pivots > 0 ?")
    for d in (8, 9, 10, 11, 12, 13, 14, 16):
        sc = 10 ** d
        R = [[Fraction(round((Mt[i][j] - (LAM if i == j else 0.0)) * sc), sc) for j in range(J)] for i in range(J)]
        piv, bad = ldl_pivots(R)
        mp = min(piv)
        print(f"  d={d:2d}: {'PSD witness ok ' if bad is None else 'FAILS at pivot %d' % bad}  min pivot = {float(mp):.3e}  "
              f"(a double-precision caveat: Mt itself is only good to ~1e-14)")
    # pivot profile at d = 14
    sc = 10 ** 14
    R = [[Fraction(round((Mt[i][j] - (LAM if i == j else 0.0)) * sc), sc) for j in range(J)] for i in range(J)]
    piv, bad = ldl_pivots(R)
    print("  pivot profile (d=14), D_1..D_45:")
    print("   " + " ".join(f"{float(p):.2e}" for p in piv))
    # sensitivity to a
    print("\nsensitivity of lambda_min(45) to the half-width a (relative shift da/a):")
    for rel in (1e-3, 1e-5, 1e-7, 1e-9):
        Mp, _, _, _ = build(a * (1 + rel), ntau_panel=24)
        e = jacobi_eigs(Mp)[0]
        print(f"  da/a = {rel:.0e}: lambda_min = {e:.6e}  (shift {e-lmin:+.2e})")
    # reference: quadrature self-check
    Mt2, *_ = build(a, ntau_panel=32, panel=0.375, nw=140)
    e2 = jacobi_eigs(Mt2)[0]
    print(f"\nquadrature self-check (32 nodes x 0.375 panels, 140 w-nodes): lambda_min = {e2:.6e}  (|diff| = {abs(e2-lmin):.1e})")
    print(f"[total {time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
