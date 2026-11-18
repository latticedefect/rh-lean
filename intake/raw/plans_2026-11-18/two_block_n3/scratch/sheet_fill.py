"""sheet_fill (quick test; Tom: "we have the sheet swap", "this should be obvious now"): the Dedekind form zeta * L(chi_D)
is the sum of two sheets, W_K = W_zeta + W_chi; the sheet-swapping primes (chi(p) = -1) cancel between them and the kept
ones double.  Where does zeta hide?  On zeta's photon-free low eigenvectors v_k (unit L2), the other sheet's value W_chi(v_k).
Forms by kfamily.matrices' Levy quadrature (zeta part and chi part separately); chi_5 (golden, the sheets parExp/perpExp of
RH.Plans.SheetSwap), chi_{-4} (Q(i)), chi_{-23} (the quadratic-residue character of the Golay code), chi_{-43}.
Usage: sage -python sheet_fill.py <J> <x,x,...>"""
import sys
import numpy as np
import mpmath as mp
import kfamily as kf
from scipy.special import eval_legendre

def parts(x, J, D):
    a = np.log(x) / 2
    gx, gw = np.polynomial.legendre.leggauss(160); ux, uw = np.polynomial.legendre.leggauss(240)
    def basis(w):
        w = np.asarray(w, float); out = np.zeros((J, w.size)); m = np.abs(w) <= a
        for j in range(J): out[j, m] = eval_legendre(2 * j, w[m] / a)
        return out
    def Fmat(u):
        lo, hi = -a, a - u
        if hi <= lo: return np.zeros((J, J))
        x_, w_ = (hi - lo) / 2 * gx + (hi + lo) / 2, (hi - lo) / 2 * gw
        F = (basis(x_) * w_) @ basis(x_ + u).T
        return (F + F.T) / 2
    N = abs(D); odd = D < 0; bc = 1.5 if odd else 0.5
    k0 = float(mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi))
    k0c = float(mp.re(mp.digamma(mp.mpf(3) / 4 if odd else mp.mpf(1) / 4)) + mp.log(N) - mp.log(mp.pi))
    rz = lambda u: 2 * np.exp(-u / 2) / (-np.expm1(-2 * u)); rc = lambda u: 2 * np.exp(-bc * u) / (-np.expm1(-2 * u))
    tz = sum(2 * np.exp(-(2 * j + 0.5) * 2 * a) / (2 * j + 0.5) for j in range(400))
    tc = sum(2 * np.exp(-(2 * j + bc) * 2 * a) / (2 * j + bc) for j in range(400))
    F0 = Fmat(0.0); Az = (k0 + tz) * F0; Ac = (k0c + tc) * F0
    for u, wq in zip(a * ux + a, a * uw):
        Fu = F0 - Fmat(u); Az += wq * rz(u) * Fu; Ac += wq * rc(u) * Fu
    for m in range(2, int(np.ceil(x))):
        if m < x and kf.mangoldt(m):
            L = np.log(kf.mangoldt(m)) / np.sqrt(m); Fm = Fmat(np.log(m))
            Az -= 2 * L * Fm; Ac -= 2 * L * kf.chiD(D, m) * Fm
    c = (basis(a * gx) * (a * gw)) @ np.cosh(a * gx / 2)
    d = np.sqrt(np.diag(F0))
    return Az / np.outer(d, d), Ac / np.outer(d, d), c / d

if __name__ == "__main__":
    J = int(sys.argv[1]); xs = [float(t) for t in sys.argv[2].split(",")]
    print("| x | D | zeta's photon-free low states mu_k (k = 0, 1, 2) | W_chi on them | W_K = W_zeta + W_chi on them | K-form photon-free min |")
    for x in xs:
        for D in (5, -4, -23, -43):
            Az, Ac, c = parts(x, J, D)
            n = len(c); Z, _ = np.linalg.qr(np.column_stack([c, np.eye(n)])); Z = Z[:, 1:n]
            mz, V = np.linalg.eigh(Z.T @ Az @ Z)
            Wc = [float(V[:, k] @ (Z.T @ Ac @ Z) @ V[:, k]) for k in range(3)]
            kmin = np.linalg.eigvalsh(Z.T @ (Az + Ac) @ Z)[0]
            print(f"| {x:g} | {D} | {', '.join(f'{m:.3e}' for m in mz[:3])} | {', '.join(f'{w:.3f}' for w in Wc)} | "
                  f"{', '.join(f'{m + w:.3f}' for m, w in zip(mz[:3], Wc))} | {kmin:.4e} |", flush=True)
