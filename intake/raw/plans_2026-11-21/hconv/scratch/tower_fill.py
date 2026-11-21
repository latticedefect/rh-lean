"""Quick test (not a receipt): do the icosian tower's pages fill the Ramanujan interval?

Tom, 2026-11-21: "well test it now to see if it fill". The Iwasawa hconv (RH.IwasawaHconv) can fill a measure on [-2 sqrt q, 2 sqrt q]
only if the pages' cusp Hecke spectra spread over that interval up the tower. The pages: the Eichler orders I cap pi^n I pi^-n of
the icosian ring at level l^n, l = 3 inert in Z[phi] (norm 9), pi of reduced norm 3 with reduced trace 2 (a unit mod 3, so pi^n is
primitive and the order has level 3^n); classes by (2)-neighbours, as compute/sage/icosian_167/ic_core.py and
plans_2026-11-21/amplified_weights/scratch/icosian_amplified.py (classes_at, with pi^n in place of pi; imported functions
unchanged). Mass check: sum 1/e_i = (9^n + 9^(n-1))/60. Hecke primes: (2) (inert, N = 4) and 11a (split, N = 11, generator 3 + phi).
Eigenvalues of E^-1/2 B E^1/2, the photon N + 1 removed, x = lambda / (2 sqrt N). Reported per page: classes, cusp eigenvalues,
max |x|, the largest gap of the spectrum in [-1, 1] (endpoints included), and the Kolmogorov distance to Kesten-McKay(N).
Run (repository root): sage -python intake/raw/plans_2026-11-21/hconv/scratch/tower_fill.py [nmax]
"""
import os, sys, time
import numpy as np
ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'icosian_167'))
TINV = 40


def classes_at_power(l, n):
    from ic_core import (icosian_units, coords, hnf, is_order, Ideal, A, qi, qj, qk, intersect, is_sub, elt, invariant,
                         equivalent, left_order_units, PrimeData, neighbours)
    from sage.all import QQ, matrix
    MI = hnf(matrix(QQ, [coords(u) for u in icosian_units()]))
    r = int(l ** 0.5) + 1
    cands = sorted([(a, b, c, -b - c) for a in range(0, r) for b in range(-r, r + 1) for c in range(-r, r + 1)
                    if a * a + b * b + c * c + (b + c) ** 2 == l], key=lambda t: (-t[0], t))
    a, b, c, d = cands[0]
    pi = A(a) + b * qi + c * qj + d * qk
    assert pi.reduced_norm() == l and (2 * a) % l != 0
    pin = pi ** n
    pinv = pin ** -1
    Mconj = hnf(matrix(QQ, [coords(pin * elt(rr) * pinv) for rr in MI.rows()]))
    MO = intersect(MI, Mconj)
    assert is_order(MO) and is_sub(l ** n * MI, MO)
    O = Ideal(MO, 1)
    P2 = PrimeData(O, 2, 2, True)
    classes, bucket, rows = [O], {}, []
    bucket.setdefault(invariant(O, TINV), []).append(0)
    i = 0
    while i < len(classes):
        row = {}
        for J in neighbours(classes[i], P2):
            inv = invariant(J, TINV)
            hit = next((cc for cc in bucket.get(inv, []) if equivalent(classes[cc], J)), None)
            if hit is None:
                classes.append(J); bucket.setdefault(inv, []).append(len(classes) - 1)
                hit = len(classes) - 1
            row[hit] = row.get(hit, 0) + 1
        rows.append(row)
        i += 1
    e = [left_order_units(I) // 2 for I in classes]
    N = l * l
    mass_ok = sum(QQ(1) / x for x in e) == QQ(N ** n + N ** (n - 1)) / 60
    return O, classes, bucket, rows, e, bool(mass_ok)


def rows_at(O, classes, bucket, x, y, ell, inert):
    from ic_core import PrimeData, neighbours, invariant, equivalent, K, phi
    from sage.all import QQ
    piP = QQ(x) + QQ(y) * phi
    Pd = PrimeData(O, piP, ell, inert)
    rows = []
    for I in classes:
        row = {}
        for J in neighbours(I, Pd):
            inv = invariant(J, TINV)
            hit = next((cc for cc in bucket.get(inv, []) if equivalent(classes[cc], J)), None)
            assert hit is not None
            row[hit] = row.get(hit, 0) + 1
        rows.append(row)
    return rows, Pd.norm


def spectrum(rows, e, N):
    h = len(rows)
    B = np.zeros((h, h))
    for i, row in enumerate(rows):
        for j, c in row.items():
            B[i, j] = c
    w = np.array(e, dtype=float)
    S = np.diag(w ** -0.5) @ B @ np.diag(w ** 0.5)
    ev = np.sort(np.linalg.eigvals(S).real)
    k = int(np.argmin(np.abs(ev - (N + 1))))
    assert abs(ev[k] - (N + 1)) < 1e-6, ev[k]
    return np.delete(ev, k) / (2 * np.sqrt(N)), float(np.abs(S - S.T).max())


def km_cdf(N):
    t = np.linspace(-2 * np.sqrt(N), 2 * np.sqrt(N), 200001)
    f = (N + 1) * np.sqrt(np.maximum(4 * N - t ** 2, 0)) / (2 * np.pi * ((N + 1) ** 2 - t ** 2))
    F = np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(t))])
    return t / (2 * np.sqrt(N)), F / F[-1]


def stats(x, N):
    if len(x) == 0:
        return dict(n=0, maxabs=float('nan'), gap=2.0, ks=float('nan'))
    xs = np.sort(np.clip(x, -1, 1))
    gaps = np.diff(np.concatenate([[-1.0], xs, [1.0]]))
    grid, F = km_cdf(N)
    emp = np.searchsorted(xs, grid, side='right') / len(xs)
    return dict(n=len(x), maxabs=float(np.abs(x).max()), gap=float(gaps.max()), ks=float(np.abs(emp - F).max()))


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    print(f'{"page":>4} {"level":>6} {"classes":>7} {"mass":>5} {"secs":>6} | (2), N=4: {"eig":>4} {"max|x|":>7} {"gap":>6} {"KS":>6}'
          f' | 11a, N=11: {"eig":>4} {"max|x|":>7} {"gap":>6} {"KS":>6}', flush=True)
    for n in range(1, nmax + 1):
        t0 = time.time()
        O, classes, bucket, rows2, e, mass_ok = classes_at_power(3, n)
        x2, asym2 = spectrum(rows2, e, 4)
        rows11, N11 = rows_at(O, classes, bucket, 3, 1, 11, False)
        assert N11 == 11
        x11, asym11 = spectrum(rows11, e, 11)
        s2, s11 = stats(x2, 4), stats(x11, 11)
        print(f'{n:>4} {3 ** n:>6} {len(classes):>7} {str(mass_ok):>5} {time.time() - t0:>6.0f} | '
              f'{s2["n"]:>13} {s2["maxabs"]:>7.4f} {s2["gap"]:>6.3f} {s2["ks"]:>6.3f} | '
              f'{s11["n"]:>15} {s11["maxabs"]:>7.4f} {s11["gap"]:>6.3f} {s11["ks"]:>6.3f}', flush=True)
        np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'tower_fill_spec_{n}.npy'),
                np.array([x2, x11], dtype=object), allow_pickle=True)


if __name__ == '__main__':
    main()
