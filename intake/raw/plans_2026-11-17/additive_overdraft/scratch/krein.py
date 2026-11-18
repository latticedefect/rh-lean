"""Quick test (scratch). Two follow-ups of residual_map.py, run from the repository root with `sage -python`.

T: the one-prime threshold. R_perp = bottom of (Ar - D_2) on the pole complement, per sector, by bisection on (5/2, 3)
   (only n = 2 is below x there); J = 30 and 40.

K: the photon weight a far completion of the sections kernel can carry. The door `pfLevel_of_grass_completion` asks for
   Ex + sum_j d_j cos(tau s_j) + kappa * photonK(log x) >= 0 (tau > 0), s_j > log x. On a level-x window g of either
   parity, (1/pi) int |ghat|^2 cos(tau s) dtau = f(s) = 0 for s > log x, and (1/pi) int |ghat|^2 photonK = M+ M- =
   c^2 - s^2 (even: c^2, odd: -s^2). So the completion forces A0(g) + kappa (c_g^2 - s_g^2) >= 0 on EVERY level-x
   window: kappa >= kappa_min (even sector: A0_e + kappa c c^T >= 0) and kappa <= kappa_max (odd sector:
   A0_o - kappa s s^T >= 0). With A0_e of exactly one negative direction, kappa_min = -1/(c^T A0_e^{-1} c); with
   A0_o > 0, kappa_max = 1/(s^T A0_o^{-1} s). The natural weight is 2 (weilS). Conversely, by Krein's extension theorem
   (cited, not checked here), kappa_min <= kappa <= kappa_max is enough for a positive (measure) completion.
"""
import sys, os, json
from fractions import Fraction
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import residual_map as rm

def eigs_wrt(M, G):
    Lc = mp.cholesky(G); Li = mp.inverse(Lc); B = Li * M * Li.T; B = (B + B.T) / 2
    return sorted(mp.eigsy(B, eigvals_only=True))

def rperp_one_prime(L):
    """bottom of Ar - D_2 + pole on {p^T v = 0}: the pole term vanishes there."""
    import numpy as np
    R = L["Ar"].copy()
    for M in L["D"].values(): R -= M
    G, p = rm.tonp(L["G"]), np.array([float(t) for t in L["p"]])
    return rm.perp_eig(rm.tonp(R), G, p)[0][0]

def main(mode, caches, Js, xs, dps):
    mp.mp.dps = dps
    nodes = rm.gl_nodes(mp, 300)
    out = []
    for J in Js:
        data = {par: rm.load(mp, caches[par], J)[1] for par in (0, 1)}
        if mode == "T":
            for par in (0, 1):
                lo, hi = mp.mpf(5) / 2, mp.mpf(3)
                vlo = rperp_one_prime(rm.level(mp, par, data[par], nodes, lo, J))
                vhi = rperp_one_prime(rm.level(mp, par, data[par], nodes, hi, J))
                for _ in range(30):
                    mid = (lo + hi) / 2
                    v = rperp_one_prime(rm.level(mp, par, data[par], nodes, mid, J))
                    if v >= 0: lo = mid
                    else: hi = mid
                    if hi - lo < mp.mpf(10) ** -7: break
                print(f"T J={J} parity={par}: R_perp(5/2) = {vlo:+.5f}, R_perp(3) = {vhi:+.5f}; changes sign at x* = {mp.nstr(lo, 8)}", flush=True)
                out.append({"mode": "T", "J": J, "parity": par, "xstar": float(lo)})
        else:
            for xs_ in xs:
                x = mp.mpf(Fraction(xs_))
                Le = rm.level(mp, 0, data[0], nodes, x, J); Lo = rm.level(mp, 1, data[1], nodes, x, J)
                A0e = Le["Ar"].copy(); A0o = Lo["Ar"].copy()
                for M in Le["Pr"].values(): A0e += M
                for M in Lo["Pr"].values(): A0o += M
                ee, eo = eigs_wrt(A0e, Le["G"]), eigs_wrt(A0o, Lo["G"])
                c, s = Le["p"], Lo["p"]
                Re = (c.T * mp.lu_solve(A0e, c))[0]; Ro = (s.T * mp.lu_solve(A0o, s))[0]
                kmin = -1 / Re if (ee[0] < 0 < ee[1] and Re < 0) else None
                kmax = 1 / Ro if (eo[0] > 0) else None
                full_e = eigs_wrt(A0e + 2 * (c * c.T), Le["G"])[0]
                full_o = eigs_wrt(A0o - 2 * (s * s.T), Lo["G"])[0]
                row = {"mode": "K", "J": J, "x": xs_, "A0e_neg": int(sum(1 for t in ee if t < 0)), "A0e_mu0": float(ee[0]),
                       "A0e_mu1": float(ee[1]), "A0o_mu0": float(eo[0]),
                       "kappa_min": mp.nstr(kmin, 12) if kmin is not None else None,
                       "kappa_max": mp.nstr(kmax, 12) if kmax is not None else None,
                       "two_minus_kmin": mp.nstr(2 - kmin, 4) if kmin is not None else None,
                       "kmax_minus_two": mp.nstr(kmax - 2, 4) if kmax is not None else None,
                       "full_even_bottom": mp.nstr(full_e, 4), "full_odd_bottom": mp.nstr(full_o, 4)}
                print(json.dumps(row), flush=True); out.append(row)
    return out

if __name__ == "__main__":
    mode = sys.argv[1]
    caches = {0: sys.argv[2], 1: sys.argv[3]}
    Js = [int(t) for t in sys.argv[4].split(",")]
    xs = sys.argv[5].split(",") if len(sys.argv) > 5 else []
    dps = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    res = main(mode, caches, Js, xs, dps)
    with open(os.path.join(HERE, f"krein_{mode}.jsonl"), "a") as f:
        for r in res: f.write(json.dumps(r) + "\n")
