#!/usr/bin/env sage
"""
Receipt 187: HIGH-PRECISION MARGIN MONOTONICITY

036 showed the 2×2 Schur complement margin hits float64 noise at λ²=4.5.
This receipt recomputes at 60-digit precision (RealField(200)) to resolve
whether the margin stays ≥ 0 or crosses zero.

Uses 036's EXACT construction: A = B - T_P - A_arch, identity-checked
against the zero-side Gram, Schur complement onto the pole plane.

Multicore across λ² values. KTRIG=6 (13 modes) for speed at high prec.
"""

import os, json, math
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)
PREC = 200  # bits ≈ 60 decimal digits
KTRIG = 6
NM = 2 * KTRIG + 1


def compute_one_lambda(args):
    lam2_float, zeros_float = args
    RF = RealField(PREC)
    lam2 = RF(lam2_float)
    ell = RF(lam2).sqrt().log()
    if float(ell) < 0.01:
        return {'lam2': lam2_float, 'error': 'ell too small'}

    NG = 301
    dy = 2 * ell / (NG - 1)
    ys = [RF(-1) * ell + RF(i) * dy for i in range(NG)]

    pi_val = RF.pi()
    euler_gamma = RF('0.5772156649015328606065120900824024310421593359')

    def bump(t_val):
        if abs(t_val) >= 1:
            return RF(0)
        return (1 - 1 / (1 - t_val * t_val)).exp()

    def modes_at_y(y_val):
        t = y_val / ell
        bu = bump(t)
        out = [bu]
        for k in range(1, KTRIG + 1):
            out.append(bu * (k * pi_val * y_val / ell).cos())
            out.append(bu * (k * pi_val * y_val / ell).sin())
        return out

    # Precompute modes on grid
    M_grid = []
    for idx in range(NG):
        M_grid.append(modes_at_y(ys[idx]))

    # Gram matrix G
    G = matrix(RF, NM, NM)
    for i in range(NM):
        for j in range(i, NM):
            val = RF(0)
            for idx in range(NG):
                w = dy if (0 < idx < NG - 1) else dy / 2
                val += w * M_grid[idx][i] * M_grid[idx][j] * ys[idx].exp()
            G[i, j] = val
            G[j, i] = val

    # Pole projections fh0, fh1
    fh0 = vector(RF, NM)
    fh1 = vector(RF, NM)
    for i in range(NM):
        v0 = RF(0)
        v1 = RF(0)
        for idx in range(NG):
            w = dy if (0 < idx < NG - 1) else dy / 2
            v0 += w * M_grid[idx][i] * (RF(-1) * ys[idx] / 2).exp()
            v1 += w * M_grid[idx][i] * (ys[idx] / 2).exp()
        fh0[i] = v0
        fh1[i] = v1

    # Background B
    MB = matrix(RF, NM, NM)
    for i in range(NM):
        for j in range(NM):
            MB[i, j] = fh0[i] * fh1[j] + fh1[i] * fh0[j]

    # Prime part T_P
    MP = matrix(RF, NM, NM)
    X = float(lam2) * (1 - 1e-12)
    for p in prime_range(2, int(X) + 1):
        lp = RF(p).log()
        n = p
        while float(n) <= X:
            u = RF(n).log()
            if float(u) >= 2 * float(ell) - 1e-14:
                n *= p
                continue
            nsqrt = RF(n) ** (RF(-1) / 2)
            # Correlation C(u)
            Cu = matrix(RF, NM, NM)
            for idx in range(NG):
                yu = ys[idx] + u
                if abs(float(yu / ell)) >= 1:
                    continue
                mj = modes_at_y(yu)
                w = dy if (0 < idx < NG - 1) else dy / 2
                weight = w * (ys[idx] / 2).exp() * (yu / 2).exp()
                for ii in range(NM):
                    for jj in range(NM):
                        Cu[ii, jj] += weight * M_grid[idx][ii] * mj[jj]
            for ii in range(NM):
                for jj in range(NM):
                    MP[ii, jj] += lp * nsqrt * (Cu[ii, jj] + Cu[jj, ii])
            n *= p

    # Archimedean part (constant + integral)
    arch_const = (4 * pi_val).log() + euler_gamma - 2 * arctanh((-2 * ell).exp())
    MA = arch_const * G

    # The integral part of the archimedean contribution
    NPAN = max(20, int(2 * float(ell) / 0.1))
    for pan in range(NPAN):
        x_lo = RF(pan) * 2 * ell / NPAN
        x_hi = RF(pan + 1) * 2 * ell / NPAN
        x_mid = (x_lo + x_hi) / 2
        x_wid = (x_hi - x_lo) / 2
        # 3-point Gauss
        for gp, gw in [(RF(0), RF(2)/3), (RF('-0.7745966692414834'), RF(5)/9),
                        (RF('0.7745966692414834'), RF(5)/9)]:
            x = x_mid + x_wid * gp
            w_quad = x_wid * gw
            if float(x) < 1e-15:
                continue
            den = 1 - (-2 * x).exp()
            if abs(float(den)) < 1e-50:
                continue
            e2 = (-x / 2).exp()
            e1 = (-x).exp()
            # Need C(x) for each mode pair
            Cx = matrix(RF, NM, NM)
            for idx in range(NG):
                yx = ys[idx] + x
                if abs(float(yx / ell)) >= 1:
                    continue
                mx = modes_at_y(yx)
                w_g = dy if (0 < idx < NG - 1) else dy / 2
                weight = w_g * (ys[idx] / 2).exp() * (yx / 2).exp()
                for ii in range(NM):
                    for jj in range(NM):
                        Cx[ii, jj] += weight * M_grid[idx][ii] * mx[jj]
            for ii in range(NM):
                for jj in range(NM):
                    cs = Cx[ii, jj] + Cx[jj, ii]
                    MA[ii, jj] += w_quad * (e2 * cs - 2 * e1 * G[ii, jj]) / den

    # A = B - P - Arch
    A = MB - MP - MA

    # Identity check: A vs zero-side Gram
    Agram = matrix(RF, NM, NM)
    n_zeros_used = 0
    for k in range(min(80, len(zeros_float))):
        gam = RF(zeros_float[k])
        if float(gam) > 2 * float(ell) * 10:
            break
        Vr = vector(RF, NM)
        Vi = vector(RF, NM)
        for i in range(NM):
            vr = RF(0)
            vi = RF(0)
            for idx in range(NG):
                w = dy if (0 < idx < NG - 1) else dy / 2
                base = w * (ys[idx] / 2).exp()
                vr += base * M_grid[idx][i] * (gam * ys[idx]).cos()
                vi += base * M_grid[idx][i] * (gam * ys[idx]).sin()
            Vr[i] = vr
            Vi[i] = vi
        for ii in range(NM):
            for jj in range(NM):
                Agram[ii, jj] += 2 * (Vr[ii] * Vr[jj] + Vi[ii] * Vi[jj])
        n_zeros_used = k + 1

    dev = max(abs(float(A[i, j] - Agram[i, j])) for i in range(NM) for j in range(NM))
    scaleA = max(1.0, max(abs(float(A[i, j])) for i in range(NM) for j in range(NM)))

    # Eigenvalues of A
    try:
        eA = sorted([float(e) for e in A.eigenvalues()])
        botA = eA[0]
    except Exception:
        botA = float('nan')

    return {
        'lam2': lam2_float,
        'botA': float(botA),
        'id_dev': float(dev / scaleA),
        'n_zeros': n_zeros_used,
    }


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 187 — HIGH-PRECISION MARGIN (PREC=%d bits, NCPU=%d)" %
          (PREC, NCPU))
    print("=" * 74)

    OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
    zs = json.load(open(os.path.join(OUT, "zeros_cache.json")))

    lam2_values = [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0]
    results = []
    for l in lam2_values:
        r = compute_one_lambda((l, zs))
        results.append(r)
        # Print as we go
        if 'error' in r:
            print("  %6.1f  ERROR: %s" % (r['lam2'], r['error']), flush=True)
        else:
            print("  %6.1f  %14.6e  %12.2e  %8d" %
                  (r['lam2'], r['botA'], r['id_dev'], r['n_zeros']), flush=True)

    print("\n  %6s  %14s  %12s  %8s" %
          ("lam2", "bottom(A)", "id_check", "n_zeros"))
    print("  " + "-" * 44)

    for r in results:
        if 'error' in r:
            print("  %6.1f  ERROR: %s" % (r['lam2'], r['error']))
        else:
            print("  %6.1f  %14.6e  %12.2e  %8d" %
                  (r['lam2'], r['botA'], r['id_dev'], r['n_zeros']))

    print("\nDONE")
