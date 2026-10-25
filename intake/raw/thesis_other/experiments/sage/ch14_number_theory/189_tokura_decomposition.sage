#!/usr/bin/env sage
"""
Receipt 189: TOKURA DECOMPOSITION OF THE WEIL MATRIX

The Tokura route (link 8, route i) narrowed to:
  Identity (10): transport + λS + S²/(2(n-1)) - |Rc|² = 0
  Cauchy-Schwarz: |Rc|² ≥ S²/n (equality ⟺ Einstein ⟺ on-line)

If steady (λ=0) + scalar-flat (S=0) then |Rc|²=0 ⟹ flat ⟹ RH.

This receipt: build A = B - T_P - A_arch (036's construction),
decompose into trace S = Tr(A) and trace-free Rc = A - (S/n)I,
check the Cauchy-Schwarz and the Tokura balance.

Uses 036's EXACT infrastructure (KTRIG=12, NG=24001, etc.).
Saves the full decomposition at each λ².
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

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 189 — TOKURA DECOMPOSITION OF THE WEIL MATRIX")
    print("=" * 74)

    print("\n  %6s  %12s  %12s  %12s  %12s  %12s  %8s" %
          ("lam2", "Tr(A)=S", "|Rc|²=Tr(Rc²)", "S²/n", "CS ratio",
           "bottom(A)", "Einstein?"))
    print("  " + "-" * 82)

    for lam2 in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 6.5, 9.5, 16, 36]:
        ell = float(np.log(np.sqrt(float(lam2))))
        NG = 24001
        y = np.linspace(-ell, ell, NG)
        dy = y[1] - y[0]
        Mf = modes_on(y, ell)
        Mg = Mf * np.exp(0.5 * y)[None, :]
        wtr = np.full(NG, dy)
        wtr[0] = wtr[-1] = dy / 2

        # Gram
        G = (Mg * wtr) @ Mg.T
        G = (G + G.T) / 2

        # Correlations via FFT
        NF = int(2**np.ceil(np.log2(2 * NG)))
        FT = np.fft.rfft(Mg, NF)
        upos = np.arange(NG) * dy

        from scipy.interpolate import CubicSpline
        CORR = np.empty((NM, NM, NG))
        for i in range(NM):
            cc = np.fft.irfft(np.conj(FT[i])[None, :] * FT, NF, axis=1) * dy
            CORR[i] = cc[:, :NG]
        spl = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)]
               for i in range(NM)]

        # Pole projections
        fh0 = (Mg * wtr) @ np.exp(-0.5 * y)
        fh1 = (Mg * wtr) @ np.exp(0.5 * y)

        # Background B
        MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)

        # Prime part T_P
        MP = np.zeros((NM, NM))
        for (n, ln) in ppow(lam2 * (1 - 1e-12)):
            u = np.log(n)
            if u >= 2 * ell - 1e-14:
                continue
            Cu = np.array([[spl[i][j](u) for j in range(NM)]
                           for i in range(NM)])
            MP += ln * (n**-0.5) * (Cu + Cu.T)

        # Archimedean part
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

        # A = B - P - Arch
        A = MB - MP - MA

        # Identity check
        Agram = np.zeros((NM, NM))
        scaleA = max(1.0, np.max(np.abs(A)))
        quiet = 0
        for k in range(len(zs)):
            gam = zs[k]
            om = gam + KTRIG * np.pi / ell + 2.0
            NP = max(8, int(np.ceil(2 * ell * om / np.pi)))
            e_v = np.linspace(-ell, ell, NP + 1)
            mid_v = (e_v[1:] + e_v[:-1]) / 2
            ha_v = (e_v[1:] - e_v[:-1]) / 2
            yn = (mid_v[:, None] + ha_v[:, None] * GLN[None, :]).ravel()
            wn_v = (ha_v[:, None] * GLW[None, :]).ravel()
            M_v = modes_on(yn, ell)
            base = wn_v * np.exp(0.5 * yn)
            Vk = (M_v @ (base * np.cos(gam * yn))) + \
                 1j * (M_v @ (base * np.sin(gam * yn)))
            Tk = 2.0 * np.real(np.outer(np.conj(Vk), Vk))
            Agram += Tk
            quiet = quiet + 1 if np.max(np.abs(Tk)) < 1e-13 * scaleA else 0
            if quiet >= 8:
                break
        dev = np.max(np.abs(A - Agram))

        # === TOKURA DECOMPOSITION ===
        n_dim = NM  # dimension of the mode space

        # Trace (scalar curvature)
        S = np.trace(A)

        # Trace-free part (Ricci minus trace)
        Rc = A - (S / n_dim) * np.eye(n_dim)

        # |Rc|² = Tr(Rc²) = Frobenius norm squared of trace-free part
        Rc2 = np.trace(Rc @ Rc)

        # Cauchy-Schwarz: |Rc|² ≥ S²/n
        CS_bound = S**2 / n_dim
        CS_ratio = Rc2 / CS_bound if abs(CS_bound) > 1e-30 else float('inf')

        # Einstein check: is Rc ≈ 0? (i.e. A ≈ (S/n)I)
        einstein = np.max(np.abs(Rc)) / max(1e-30, np.max(np.abs(A)))

        # Eigenvalues
        eigA = np.sort(np.linalg.eigvalsh(A))

        print("  %6.1f  %12.4e  %12.4e  %12.4e  %12.4f  %12.4e  %8.4f" %
              (lam2, S, Rc2, CS_bound, CS_ratio, eigA[0], einstein))

    # === DETAILED ANALYSIS AT KEY λ² VALUES ===
    print("\n=== DETAILED: eigenvalue spread at each λ² ===\n")
    print("  %6s  %12s  %12s  %12s  %12s  %12s" %
          ("lam2", "eig_min", "eig_max", "S/n", "spread/S", "id_check"))
    print("  " + "-" * 68)

    for lam2 in [1.5, 2.5, 4.5, 9.5]:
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

        Agram = np.zeros((NM, NM))
        scaleA = max(1.0, np.max(np.abs(A)))
        quiet = 0
        for k in range(len(zs)):
            gam = zs[k]
            om = gam + KTRIG * np.pi / ell + 2.0
            NP = max(8, int(np.ceil(2 * ell * om / np.pi)))
            e_v = np.linspace(-ell, ell, NP + 1)
            mid_v = (e_v[1:] + e_v[:-1]) / 2
            ha_v = (e_v[1:] - e_v[:-1]) / 2
            yn = (mid_v[:, None] + ha_v[:, None] * GLN[None, :]).ravel()
            wn_v = (ha_v[:, None] * GLW[None, :]).ravel()
            M_v = modes_on(yn, ell)
            base = wn_v * np.exp(0.5 * yn)
            Vk = (M_v @ (base * np.cos(gam * yn))) + \
                 1j * (M_v @ (base * np.sin(gam * yn)))
            Tk = 2.0 * np.real(np.outer(np.conj(Vk), Vk))
            Agram += Tk
            quiet = quiet + 1 if np.max(np.abs(Tk)) < 1e-13 * scaleA else 0
            if quiet >= 8:
                break
        dev = np.max(np.abs(A - Agram))

        eigA = np.sort(np.linalg.eigvalsh(A))
        S = np.trace(A)
        print("  %6.1f  %12.4e  %12.4e  %12.4e  %12.4e  %12.2e" %
              (lam2, eigA[0], eigA[-1], S / NM,
               (eigA[-1] - eigA[0]) / abs(S) if abs(S) > 1e-30 else 0,
               dev))

    print("\nDONE")
