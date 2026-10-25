#!/usr/bin/env sage
# =============================================================================
# 068: THE NULL-IDENTITY ATTACK — the direct assault on A_lambda >= 0.
#
# THE OBSERVATION NOBODY WEAPONIZED: 033 measured bottom(A_lambda) = 0 at
# 1e-13 from the third flip on — an EXACT zero mode, not a small margin.
# THE ATTACK CHAIN (registered):
#  S1 (the null identity): the zero mode is ANALYTIC — candidate
#     f0 = cosh(y/2) (the crease-even pole direction; 042d: soft direction
#     99.97% cosh channel; 033: obstruction ~70% pole plane). If
#     A_lambda f0 = 0 is an identity, it is the explicit formula's own
#     balance (boundary = primes + arch — 028d measured it at 1e-5 on the
#     soft mode) on ONE analytic direction: the photon's DC mode, the
#     Goldstone identity B*1 = (q+1)*1 transplanted to the window.
#  S2 (the det collapse): an exact null with nonzero pole-plane component
#     + strict off-pole positivity  =>  the pole 2x2 Schur complement S
#     has det S = 0 IDENTICALLY (the cone-riding of 036 as a THEOREM,
#     not an asymptote).
#  S3 (the scalar reduction): then S >= 0 <=> tr S >= 0 — windowed RH
#     collapses to ONE SCALAR per window. MEASURE ITS SLACK: if tr S is
#     O(1)-positive with coarse margin, the inequality is Chebyshev-grade
#     (Rosser–Schoenfeld: psi(x) < 1.03883x unconditionally) — NOT
#     von-Koch-grade. The fine structure is the identity (S1/S2); only
#     the coarse remainder needs an inequality.
# KILL BRANCHES: bottom(A) not at machine zero (then 033 was class-noise);
# null vector not analytic/coherent across windows; det S floor-limited
# but tr S slack THIN (~the soft scale) => the scalar is fine-tuned and
# the collapse buys nothing. Each informative.
# Engine: the 062/033 conventions verbatim (25-mode class, identity rails).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12
NM = 2*KTRIG + 1

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell))
        out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

def ppow(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X:
            out.append((int(n), float(np.log(p)))); n *= p
    return sorted(out)

def build_A(lam2):
    ell = float(np.log(np.sqrt(lam2)))
    NG = 16001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    M0 = modes_on(y, ell)
    Mg = M0*np.exp(0.5*y)[None, :]
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = 1 << int(np.ceil(np.log2(2*NG))); FT = rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
        CORR[i] = cci[:, :NG]
    upos = np.arange(NG)*dy
    spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    fh0 = (Mg*wtr) @ np.exp(-0.5*y); fh1 = (Mg*wtr) @ np.exp(+0.5*y)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
    MP = np.zeros((NM, NM))
    for (n, ln) in ppow(lam2*(1-1e-12)):
        u = np.log(n)
        if u >= 2*ell - 1e-14: continue
        Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MP += ln*(n**-0.5)*(Cu + Cu.T)
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1)
    m = (e[1:]+e[:-1])/2; h = (e[1:]-e[:-1])/2
    xn = (m[:, None] + h[:, None]*GLN[None, :]).ravel()
    wn = (h[:, None]*GLW[None, :]).ravel()
    den = 1.0 - np.exp(-2*xn); e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn) + spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs - 2*e1*G[i, j])/den))
            MA[i, j] += v
            if j > i: MA[j, i] += v
    MA = (MA+MA.T)/2
    A = MB - MP - MA
    # class-projection helper: coefficients of an arbitrary f(y) profile
    def proj(profile):
        fv = profile(y)
        # least-squares coefficients in the UNDRESSED mode basis
        Gm = (M0*wtr) @ M0.T
        b = (M0*wtr) @ fv
        return np.linalg.lstsq(Gm, b, rcond=None)[0]
    return dict(A=A, G=G, ell=ell, fh0=fh0, fh1=fh1, MB=MB, MP=MP, MA=MA,
                proj=proj, y=y, M0=M0)

print("="*74)
print("068: THE NULL-IDENTITY ATTACK")
print("="*74)

WINDOWS = [4.5, 6.5, 9.5, 16.0, 25.0, 36.0]
DATA = {}
prev_fn = None
print("\nS1 — the exact zero mode and its identification:")
print("  lam^2 |  bottom(A)/scale |  <v0, cosh(y/2)>  |  <v0, e^{-y/2}> | shape-match prev")
for lam2 in WINDOWS:
    D = build_A(lam2)
    A, G = D["A"], D["G"]
    sc = float(np.max(np.abs(A)))
    # generalized eigenproblem A v = mu G v (the class metric is G)
    Gi = np.linalg.cholesky(G + 1e-14*np.eye(NM)*np.max(np.diag(G)))
    Aw = np.linalg.solve(Gi, np.linalg.solve(Gi, A.T).T)
    mu, U = np.linalg.eigh((Aw + Aw.T)/2)
    v0w = U[:, 0]
    v0 = np.linalg.solve(Gi.T, v0w)        # back to mode coefficients
    v0 = v0/np.sqrt(v0 @ G @ v0)
    # candidates projected onto the class, G-normalized
    c_cosh = D["proj"](lambda yy: np.cosh(0.5*yy))
    c_em = D["proj"](lambda yy: np.exp(-0.5*yy))
    for c in (c_cosh, c_em):
        pass
    def gdot(a, b): return float(a @ G @ b)
    c_cosh = c_cosh/np.sqrt(gdot(c_cosh, c_cosh))
    c_em = c_em/np.sqrt(gdot(c_em, c_em))
    ov_cosh = abs(gdot(v0, c_cosh)); ov_em = abs(gdot(v0, c_em))
    # window-coherence: reconstruct f0(y) on a common grid section
    ys = np.linspace(-1.0, 1.0, 41)
    fn = (modes_on(ys*D["ell"], D["ell"]).T @ v0)
    fn = fn/np.sqrt(np.mean(fn**2))
    shm = (abs(float(np.mean(fn*prev_fn))) if prev_fn is not None else float('nan'))
    prev_fn = fn
    DATA[lam2] = dict(D=D, v0=v0, mu0=float(mu[0]), sc=sc,
                      ov_cosh=ov_cosh, ov_em=ov_em)
    print("  %5.1f |   %+10.2e    |      %.6f     |     %.6f    |  %.6f"
          % (lam2, mu[0]/sc, ov_cosh, ov_em, shm))

print("\nS1b — the balance identity on the zero mode (the budget at exact zero):")
print("  lam^2 |  <v0|MB|v0>   <v0|MP|v0>   <v0|MA|v0>  |  balance residual")
for lam2 in WINDOWS:
    E = DATA[lam2]
    v0 = E["v0"]; D = E["D"]
    b = float(v0 @ D["MB"] @ v0); p = float(v0 @ D["MP"] @ v0)
    a = float(v0 @ D["MA"] @ v0)
    print("  %5.1f |  %+9.5f   %+9.5f   %+9.5f  |  %+9.2e"
          % (lam2, b, p, a, b - p - a))

print("\nS2 — the pole 2x2 Schur complement: det collapse test")
print("  lam^2 |  det(S)/scale^2  |  tr(S)    | soft eig | hard eig | slack ratio")
for lam2 in WINDOWS:
    E = DATA[lam2]; D = E["D"]; A = D["A"]
    Qp, _ = np.linalg.qr(np.stack([D["fh0"], D["fh1"]], axis=1))
    Pc = np.eye(NM) - Qp @ Qp.T
    # block decomposition in the (pole, complement) split
    App = Qp.T @ A @ Qp
    Apc = Qp.T @ A @ Pc
    Acc = Pc @ A @ Pc
    # complement pseudo-inverse on its support
    w, V = np.linalg.eigh(Acc)
    keep = w > 1e-10*np.max(np.abs(w))
    Acc_pinv = (V[:, keep]/w[keep]) @ V[:, keep].T
    S = App - Apc @ Acc_pinv @ Apc.T
    ev = np.linalg.eigvalsh(S)
    sc = E["sc"]
    print("  %5.1f |   %+10.2e   | %+9.5f | %+9.2e | %+9.5f | %9.1f"
          % (lam2, np.linalg.det(S)/sc**2, np.trace(S), ev[0], ev[1],
             ev[1]/max(abs(ev[0]), 1e-300)))

print("\nS3 — the scalar's anatomy: tr(S) vs the coarse Chebyshev budget")
print("  (if tr S is O(1)-positive with wide slack while the soft eig rides")
print("   zero, windowed RH = [the null identity] + [det >= 0 from S2's")
print("   mechanism] + [ONE coarse scalar] — the fine structure is identity,")
print("   the inequality is Rosser-Schoenfeld-grade. Read the columns.)")
print("""
READING (registered): S1 passes iff bottom(A) ~ 1e-12*scale AND the zero
mode is analytic (cosh-overlap -> 1 or another single named profile,
shape-coherent across windows). S1b: the balance residual must equal
bottom*norm (machine zero) — the explicit formula balancing EXACTLY on
one direction. S2: det(S) at the noise floor at every window with the
soft eig riding zero and the hard eig O(1). S3: slack ratio >> 1 means
the remaining inequality is coarse. Kill branches as in the header.""")
json.dump({str(k): {"mu0_over_scale": DATA[k]["mu0"]/DATA[k]["sc"],
                    "ov_cosh": DATA[k]["ov_cosh"],
                    "ov_em": DATA[k]["ov_em"]} for k in DATA},
          open(os.path.join(OUT, "068_null_identity.json"), "w"), indent=1)
print("[JSON -> _out/068_null_identity.json]")
