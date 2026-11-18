"""sheet_identity (quick test; Tom: "it is pretty importat to chase this"): the exact relation between the two sheets of a
Dedekind form for an odd quadratic character chi (conductor N), on level-x windows:
  W_chi(g) - (W_zeta(g) - 2 M0^2) = log N ||g||^2 + (2/pi) int g^2 flipKernel + 4 sum_{n<x, chi(n)=-1} Lambda(n) n^{-1/2} A_g(log n)
                                     + 2 sum_{n<x, chi(n)=0} Lambda(n) n^{-1/2} A_g(log n),
flipKernel = (pi/2) sech(pi tau) (RH.HornWick.Wick), because archKernel = contKernel - flipKernel (weilForm_wick) and
Re psi(3/4 + i tau/2) - log pi = contKernel + flipKernel (duplication).  In Levy form the flip part is int_0^inf sech(u/2) A_g(u) du.
Checked on the matrices of sheet_fill.parts: residual = A_chi - A_zeta - log N I - S - (swap and ramified prime terms).
Usage: sage -python sheet_identity.py <J> <x,x,...> <D,D,...>"""
import sys
import numpy as np
import sheet_fill as sf
import kfamily as kf
from scipy.special import eval_legendre

J = int(sys.argv[1]); xs = [float(t) for t in sys.argv[2].split(",")]; Ds = [int(t) for t in sys.argv[3].split(",")]
for D in Ds:
    for x in xs:
        Az, Ac, c = sf.parts(x, J, D)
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
        F0 = Fmat(0.0); d = np.sqrt(np.diag(F0))
        S = np.zeros((J, J))
        for u, wq in zip(a * ux + a, a * uw): S += wq / np.cosh(u / 2) * Fmat(u)
        P = np.zeros((J, J)); terms = []
        for m in range(2, int(np.ceil(x))):
            if m < x and kf.mangoldt(m):
                ch = kf.chiD(D, m)
                if ch != 1:
                    wgt = (4 if ch == -1 else 2) * np.log(kf.mangoldt(m)) / np.sqrt(m)
                    P += wgt * Fmat(np.log(m)); terms.append((m, ch))
        R = Ac - Az - np.log(abs(D)) * np.eye(J) - (S + P) / np.outer(d, d)
        print(f"D={D} x={x:g}: swapped/ramified prime powers below x {terms}; ||residual||_max {np.abs(R).max():.2e} "
              f"(against ||A_chi - A_zeta||_max {np.abs(Ac - Az).max():.2f})", flush=True)
