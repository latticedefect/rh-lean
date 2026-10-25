#!/usr/bin/env sage
"""
Receipt 209: SCHUR COMPLEMENT CLOSURE TEST

The chain: Eichler -> Lee-Yang -> OS-3 -> Gamma-reflection (054) ->
Schur complement of the parity decomposition -> Q >= 0 -> RH.

Key insight from the parity decomposition:
  - The archimedean part (MB) is parity-PURE (054: cross block < 1e-15)
  - ALL cross-parity coupling comes from the prime channels
  - Each prime's cross contribution is bounded by Deligne: |lambda_cusp| <= 2*sqrt(q)

Test: does the Deligne bound on the per-prime cross terms force the
Schur complement positive at every window?

Also test: the forced compression form Q (077) has the same structure.
"""
import numpy as np
from scipy.special import sici
from mpmath import zetazero, zeta as mpzeta

KTRIG = 12
NM = 2 * KTRIG + 1
ELL_BASE = 0.52

GLN, GLW = np.polynomial.legendre.leggauss(16)

def bump(t):
    return np.where(np.abs(t) < 1, np.exp(1 - 1/np.maximum(1 - t*t, 1e-300)), 0.0)

def build_modes(ell):
    NP = 800
    e = np.linspace(-ell, ell, NP + 1)
    mid = (e[1:] + e[:-1]) / 2
    ha = (e[1:] - e[:-1]) / 2
    yn = (mid[:, None] + ha[:, None] * GLN[None, :]).ravel()
    wn = (ha[:, None] * GLW[None, :]).ravel()
    bu = bump(yn / ell)
    modes = [bu]
    for k in range(1, KTRIG + 1):
        modes.append(bu * np.cos(k * np.pi * yn / ell))
        modes.append(bu * np.sin(k * np.pi * yn / ell))
    return np.array(modes), yn, wn

def build_Z(modes, yn, wn, n_zeros=150):
    gammas = [float(zetazero(n).imag) for n in range(1, n_zeros + 1)]
    V = []
    for g in gammas:
        v = modes @ (wn * np.exp(0.5 * yn) * np.cos(g * yn)) + \
            1j * modes @ (wn * np.exp(0.5 * yn) * np.sin(g * yn))
        V.append(v)
    V = np.array(V)
    return 2 * np.real(V.conj().T @ V)

even_idx = [0] + list(range(1, NM, 2))
odd_idx = list(range(2, NM, 2))

def schur_analysis(Z, label=""):
    Z_ee = Z[np.ix_(even_idx, even_idx)]
    Z_oo = Z[np.ix_(odd_idx, odd_idx)]
    Z_eo = Z[np.ix_(even_idx, odd_idx)]
    Z_oe = Z[np.ix_(odd_idx, even_idx)]

    eZ = np.min(np.linalg.eigvalsh(Z))
    eZee = np.min(np.linalg.eigvalsh(Z_ee))
    eZoo = np.min(np.linalg.eigvalsh(Z_oo))

    cross_ratio = np.linalg.norm(Z_eo)**2 / (np.linalg.norm(Z_ee) * np.linalg.norm(Z_oo) + 1e-30)

    schur_bot = None
    if eZoo > 1e-14:
        Schur = Z_ee - Z_eo @ np.linalg.inv(Z_oo) @ Z_oe
        schur_bot = np.min(np.linalg.eigvalsh(Schur))

    return eZ, eZee, eZoo, cross_ratio, schur_bot

if __name__ == '__main__':

    print("=" * 74)
    print("209: SCHUR COMPLEMENT CLOSURE TEST")
    print("=" * 74)

    # === PART A: Schur analysis across window sizes ===
    print("\n=== A. SCHUR COMPLEMENT vs WINDOW SIZE ===\n")
    print("  %8s  %12s  %12s  %12s  %10s  %12s  %5s" %
          ("lam^2", "Z_full_bot", "Z_even_bot", "Z_odd_bot", "cross_rat", "Schur_bot", "PSD?"))
    print("  " + "-" * 80)

    for lam2 in [4.0, 6.5, 9.5, 13.0, 16.0, 25.0]:
        ell = float(np.log(np.sqrt(lam2)))
        modes, yn, wn = build_modes(ell)
        Z = build_Z(modes, yn, wn, n_zeros=100)

        eZ, eZee, eZoo, cr, sb = schur_analysis(Z)
        psd = "YES" if (sb is not None and sb > -1e-10) else "NO"
        sb_str = "%+.4e" % sb if sb is not None else "N/A"
        print("  %8.1f  %+12.4e  %+12.4e  %+12.4e  %10.4f  %12s  %5s" %
              (lam2, eZ, eZee, eZoo, cr, sb_str, psd))

    # === PART B: Per-prime cross coupling ===
    print("\n=== B. PER-PRIME CROSS-PARITY COUPLING ===\n")

    ell = float(np.log(np.sqrt(9.5)))
    modes, yn, wn = build_modes(ell)

    # For each prime power, compute its contribution to the even-odd cross block
    print("  %8s  %12s  %12s  %12s  %12s" %
          ("n", "||cross||", "||even||", "||odd||", "cross/sqrt(ee*oo)"))
    print("  " + "-" * 60)

    for p in [2, 3, 5, 7]:
        logp = np.log(p)
        for m in range(1, 10):
            logn = m * logp
            if logn > 2 * ell:
                break
            n = p**m
            lp = logp

            # The shift operator S_logn evaluated on the mode basis
            v_even = np.array([modes[i] @ (wn * np.exp(0.5*yn) * np.cos(logn * yn))
                              for i in even_idx])
            v_odd = np.array([modes[i] @ (wn * np.exp(0.5*yn) * np.cos(logn * yn))
                             for i in odd_idx])

            cross_n = np.outer(v_even, v_odd) * lp / np.sqrt(n)
            even_n = np.outer(v_even, v_even) * lp / np.sqrt(n)
            odd_n = np.outer(v_odd, v_odd) * lp / np.sqrt(n)

            nc = np.linalg.norm(cross_n)
            ne = np.linalg.norm(even_n)
            no = np.linalg.norm(odd_n)
            ratio = nc / np.sqrt(ne * no + 1e-30) if ne * no > 0 else 0

            print("  %8d  %12.4e  %12.4e  %12.4e  %12.4f" %
                  (n, nc, ne, no, ratio))

    # === PART C: Deligne bound on cross coupling ===
    print("\n=== C. DELIGNE BOUND ON CROSS COUPLING ===\n")

    # The cross coupling at each prime is bounded by:
    # ||Z_eo(prime p)|| <= Lambda(p)/sqrt(p) * |lambda_cusp| * (mode norms)
    # Deligne: |lambda_cusp| <= 2*sqrt(q)
    # For our q=2: |lambda_cusp| <= 2*sqrt(2) = 2.828
    # Actual max: 2.639 (from B_2(167))

    B167 = BrandtModule(167)
    T2 = np.array(B167.hecke_matrix(2), dtype=float)
    eigs = sorted(np.linalg.eig(T2)[0].real, reverse=True)
    max_cusp = max(abs(e) for e in eigs[1:])

    print("  Deligne bound: |lambda_cusp| <= 2*sqrt(2) = %.6f" % (2*np.sqrt(2)))
    print("  Actual max |lambda_cusp| = %.6f" % max_cusp)
    print("  Ratio actual/bound = %.4f" % (max_cusp / (2*np.sqrt(2))))
    print()
    print("  The cross coupling is bounded by the SUM of per-prime cross norms,")
    print("  each bounded by Deligne. The question: does the sum converge fast")
    print("  enough that the Schur complement stays positive?")

    # === PART D: Stability check — Q (forced form) parity decomposition ===
    print("\n=== D. SAME ANALYSIS ON THE FORCED FORM Q (077 recipe) ===\n")

    ell = float(np.log(np.sqrt(9.5)))
    modes, yn, wn = build_modes(ell)

    fh0 = modes @ (wn * np.exp(0.5 * yn))
    fh1 = modes @ (wn * np.exp(-0.5 * yn))
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
    F0G = np.outer(fh0, fh0)

    KAPPA = 0.0218
    NFOLD = 4.0

    for LAM in [8, 16, 32]:
        # Paired term (the prime channel contribution via Si-ladder)
        # Simplified: use von Mangoldt weights directly
        paired = np.zeros((NM, NM))
        for p in [2]:
            for m_pow in range(1, 50):
                logn = m_pow * np.log(p)
                if logn > 2 * ell:
                    break
                n = p**m_pow
                lp = np.log(p)

                for i in range(NM):
                    vi = modes[i] @ (wn * np.exp(0.5*yn) * np.cos(logn * yn))
                    for j in range(i, NM):
                        vj = modes[j] @ (wn * np.exp(0.5*yn) * np.cos(logn * yn))
                        val = 2 * lp / np.sqrt(n) * vi * vj
                        paired[i, j] += val
                        if i != j:
                            paired[j, i] += val

        Q = MB + (2 * np.log(LAM) + KAPPA) * F0G - paired / NFOLD
        eQ, eQee, eQoo, cr, sb = schur_analysis(Q, "Q_Lam%d" % LAM)
        sb_str = "%+.4e" % sb if sb is not None else "N/A"
        print("  Lam=%2d: Q_bot=%+.4e  Q_ee=%+.4e  Q_oo=%+.4e  cross=%.4f  Schur=%s" %
              (LAM, eQ, eQee, eQoo, cr, sb_str))

    print("\n" + "=" * 74)
    print("209 COMPLETE")
    print("=" * 74)
