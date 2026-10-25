#!/usr/bin/env sage
"""
Receipt 190: TOKURA ON THE POLE PLANE — fine spacing + 2×2 decomposition

Two tests:
  1. CS ratio vs margin at fine λ² spacing (3.0..4.5, step 0.1)
     Does CS = 1.0 correspond to the margin transition?
  2. Tokura decomposition on the 2×2 POLE PLANE Schur complement
     Does the pole-plane trace → 0 (scalar-flat)?
     Does identity (10) constrain the 2×2 margin?

Uses 036's full infrastructure.
"""

import numpy as np, json, os
from scipy.linalg import null_space

OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
KTRIG = 12
NM = 2 * KTRIG + 1
GLN, GLW = np.polynomial.legendre.leggauss(12)
zs = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))

def modes_on(y, ell):
    t = y / ell
    bu = np.where(np.abs(t) < 1.0,
                  np.exp(1.0 - 1.0 / np.maximum(1.0 - t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG + 1):
        out.append(bu * np.cos(k * np.pi * y / ell))
        out.append(bu * np.sin(k * np.pi * y / ell))
    return np.array(out)

def ppow(X):
    out = []
    for p in prime_range(2, int(X) + 1):
        n = p
        while n <= X:
            out.append((int(n), float(np.log(p))))
            n *= p
    return out

def build_A_and_schur(lam2):
    """Build A = B-T_P-A_arch and return full decomposition."""
    ell = float(np.log(np.sqrt(float(lam2))))
    NG = 24001
    y = np.linspace(-ell, ell, NG)
    dy = y[1] - y[0]
    Mf = modes_on(y, ell)
    Mg = Mf * np.exp(0.5 * y)[None, :]
    wtr = np.full(NG, dy)
    wtr[0] = wtr[-1] = dy / 2
    G = (Mg * wtr) @ Mg.T
    G = (G + G.T) / 2

    NF = int(2**np.ceil(np.log2(2 * NG)))
    FT = np.fft.rfft(Mg, NF)
    upos = np.arange(NG) * dy
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cc = np.fft.irfft(np.conj(FT[i])[None, :] * FT, NF, axis=1) * dy
        CORR[i] = cc[:, :NG]
    from scipy.interpolate import CubicSpline
    spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)]
           for i in range(NM)]

    fh0 = (Mg * wtr) @ np.exp(-0.5 * y)
    fh1 = (Mg * wtr) @ np.exp(0.5 * y)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)

    MP = np.zeros((NM, NM))
    for (n, ln) in ppow(lam2 * (1 - 1e-12)):
        u = np.log(n)
        if u >= 2 * ell - 1e-14:
            continue
        Cu = np.array([[spl[i][j](u) for j in range(NM)]
                       for i in range(NM)])
        MP += ln * (n**-0.5) * (Cu + Cu.T)

    MA = (np.log(4 * np.pi) + EULER_GAMMA) * G - \
         2 * np.arctanh(np.exp(-2 * ell)) * G
    NPAN = max(40, int(np.ceil(2 * ell / 0.05)))
    e_pan = np.linspace(0.0, 2 * ell, NPAN + 1)
    mid = (e_pan[1:] + e_pan[:-1]) / 2
    ha = (e_pan[1:] - e_pan[:-1]) / 2
    xn = (mid[:, None] + ha[:, None] * GLN[None, :]).ravel()
    wn = (ha[:, None] * GLW[None, :]).ravel()
    den = 1.0 - np.exp(-2 * xn)
    e2 = np.exp(-0.5 * xn)
    e1 = np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs_vals = np.array([spl[i][j](x) + spl[j][i](x) for x in xn])
            v = float(np.sum(wn * (e2 * cs_vals - 2 * e1 * G[i, j]) / den))
            MA[i, j] += v
            if j > i:
                MA[j, i] += v
    MA = (MA + MA.T) / 2
    A = MB - MP - MA

    # Schur complement onto pole plane
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    H = Lc @ A @ Lc.T
    H = (H + H.T) / 2
    c0 = Lc @ fh0
    c1 = Lc @ fh1
    Qp, _ = np.linalg.qr(np.vstack([c0, c1]).T)
    Bc = null_space(np.vstack([c0, c1]))
    Hpp = Qp.T @ H @ Qp
    Hpc = Qp.T @ H @ Bc
    Hcc = Bc.T @ H @ Bc
    Hcc = (Hcc + Hcc.T) / 2
    S_schur = Hpp - Hpc @ np.linalg.pinv(Hcc, rcond=1e-10) @ Hpc.T
    S_schur = (S_schur + S_schur.T) / 2
    evS = np.linalg.eigvalsh(S_schur)

    # Full space decomposition
    S_trace = np.trace(A)
    Rc = A - (S_trace / NM) * np.eye(NM)
    Rc2 = np.trace(Rc @ Rc)
    CS = Rc2 / (S_trace**2 / NM) if abs(S_trace) > 1e-30 else 0

    # Pole plane decomposition
    S_pp_trace = np.trace(S_schur)
    Rc_pp = S_schur - (S_pp_trace / 2) * np.eye(2)
    Rc_pp2 = np.trace(Rc_pp @ Rc_pp)

    return {
        'lam2': float(lam2),
        'margin': float(evS[0]),
        'S_trace': float(S_trace),
        'CS_ratio': float(CS),
        'Rc2': float(Rc2),
        'S_pp_trace': float(S_pp_trace),
        'S_pp_eigs': [float(evS[0]), float(evS[1])],
        'Rc_pp2': float(Rc_pp2),
        'botA': float(np.linalg.eigvalsh(H)[0]),
    }

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 190 — TOKURA ON THE POLE PLANE")
    print("=" * 74)

    # === 1. FINE SPACING: CS ratio vs margin ===
    print("\n=== 1. CS RATIO vs MARGIN AT FINE SPACING ===\n")

    print("  %5s  %12s  %10s  %12s  %12s  %12s" %
          ("lam2", "margin", "CS_ratio", "Tr(S_pp)", "S_pp eig1", "S_pp eig2"))
    print("  " + "-" * 68)

    lam2_fine = [2.5, 2.8, 3.0, 3.1, 3.2, 3.3, 3.4, 3.5,
                 3.6, 3.7, 3.8, 3.9, 4.0, 4.2, 4.5]

    results = []
    for lam2 in lam2_fine:
        r = build_A_and_schur(lam2)
        results.append(r)
        print("  %5.1f  %12.4e  %10.4f  %12.4e  %12.4e  %12.4e" %
              (r['lam2'], r['margin'], r['CS_ratio'],
               r['S_pp_trace'], r['S_pp_eigs'][0], r['S_pp_eigs'][1]),
              flush=True)

    # === 2. THE CORRELATION ===
    print("\n=== 2. CS=1.0 CROSSING vs MARGIN PLUNGE ===\n")

    # Find where CS crosses 1.0
    cs_cross = None
    for i in range(len(results) - 1):
        if results[i]['CS_ratio'] < 1.0 and results[i+1]['CS_ratio'] >= 1.0:
            # Linear interpolation
            r1 = results[i]['CS_ratio']
            r2 = results[i+1]['CS_ratio']
            l1 = results[i]['lam2']
            l2 = results[i+1]['lam2']
            cs_cross = l1 + (1.0 - r1) / (r2 - r1) * (l2 - l1)
            break

    if cs_cross:
        print("  CS ratio = 1.0 at λ² ≈ %.3f" % cs_cross)
    else:
        print("  CS ratio crossing not found in range")

    # Find where margin drops below 1e-6
    margin_drop = None
    for r in results:
        if r['margin'] < 1e-6 and margin_drop is None:
            margin_drop = r['lam2']

    if margin_drop:
        print("  Margin < 1e-6 at λ² = %.1f" % margin_drop)

    if cs_cross and margin_drop:
        print("  Gap: %.2f units of λ²" % (margin_drop - cs_cross))

    # === 3. POLE-PLANE SCALAR FLATNESS ===
    print("\n=== 3. POLE-PLANE TRACE Tr(S_pp) TRAJECTORY ===\n")

    print("  %5s  %12s  %12s  %12s" %
          ("lam2", "Tr(S_pp)", "Tr(S_pp)/Tr(A)", "|Rc_pp|²"))
    print("  " + "-" * 45)

    for r in results:
        ratio = r['S_pp_trace'] / r['S_trace'] if abs(r['S_trace']) > 1e-30 else 0
        print("  %5.1f  %12.4e  %12.6f  %12.4e" %
              (r['lam2'], r['S_pp_trace'], ratio, r['Rc_pp2']))

    print("\nDONE")
