"""brandt_curves (quick test, 2026-11-18; Tom: "the golay kerr and the prime talking to each other the they are curves of holmony
and give the zeta function", "look at our brandt towers", "the connections of the primes via brandt towers"): what the record's
Brandt levels say, read as curves, as Kerr modes and against the codes.

Data: the 58 prime levels `c<q> : BrandtCert n` of Definitions/Def_RH_Tower_FillM8.lean (T_2 on the n supersingular classes mod q,
masses, Fricke permutation), parsed by scripts/cuspview.levels with its integer re-checks; Fricke sectors and eigenvalues by
scripts/brandtview.sectors.  For each level q (n classes, genus g = n - 1 of X_0(q)):
  - the curve: the cusp eigenvalues lam of T_2 (all but the photon 3) give the zeta of X_0(q) over F_2 through Eichler-Shimura,
    Z(t) = prod (1 - lam t + 2 t^2) / ((1 - t)(1 - 2t)); point counts N_r = 2^r + 1 - sum (a^r + abar^r), a abar = 2, a + abar = lam;
    Hasse-Weil |N_1 - 3| <= 2 g sqrt 2 and |lam| <= 2 sqrt 2 (the record's ram<q> / Good certificates);
  - Kerr: the sealed mode map RH.KerrModeMap.hecke_eq_cos, 2^rho + 2^(1-rho) = 2 sqrt 2 cos(omega(rho) log 2), so each lam has
    omega = arccos(lam / 2 sqrt 2) / log 2, real iff |lam| <= 2 sqrt 2 (omega_real_iff: iff Re rho = 1/2); the photon lam = 3 is
    rho = 1, omega = -i/2 (omega_photon);
  - codes: whether q = -1 mod 8 (the extended binary QR code of length q + 1 is doubly-even self-dual, as at 7, 23, 31 on the
    levels page), and whether q is in the record's monsterPrimes (Definitions/Def_RH_Lattice_MassFormula.lean).
Pure Python, a quick test, not a receipt.  Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/brandt_primes/scratch/brandt_curves.py
"""
import cmath
import json
import math
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[os.pardir] * 5))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
os.chdir(ROOT)
from cuspview import levels  # noqa: E402
from brandtview import sectors, jacobi  # noqa: E402

MONSTER = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}
R2 = 2 * math.sqrt(2)


def counts(lams, rmax=6):
    out = []
    for r in range(1, rmax + 1):
        s = 0.0
        for lam in lams:
            a = (lam + cmath.sqrt(lam * lam - 8)) / 2
            s += (a ** r + (2 / a) ** r).real
        out.append(2 ** r + 1 - s)
    return out


if __name__ == '__main__':
    L, bad, primes = levels()
    rows, worst_ratio, worst_int = [], 0.0, 0.0
    for lv in L:
        q, n = lv['q'], lv['n']
        sm = [math.sqrt(x) for x in lv['m']]
        S = [[sm[i] * lv['B'][i][j] / sm[j] for j in range(n)] for i in range(n)]
        ev = sorted(jacobi(S), reverse=True)
        assert abs(ev[0] - 3) < 1e-9
        cusp = ev[1:]
        sec = sectors(lv)
        fricke_trivial = all(lv['fr'][i] == i for i in range(n))
        N = counts(cusp)
        worst_int = max([worst_int] + [abs(x - round(x)) for x in N])
        ratio = max([abs(x) / R2 for x in cusp] or [0.0])
        worst_ratio = max(worst_ratio, ratio)
        omegas = [math.acos(max(-1.0, min(1.0, x / R2))) / math.log(2) for x in cusp]
        rows.append({'q': q, 'genus': n - 1, 'trace_cusp': round(sum(cusp)), 'N': [round(x) for x in N],
                     'hasse_weil_margin': round(2 * (n - 1) * math.sqrt(2) - abs(round(N[0]) - 3), 4),
                     'max_lam_over_2sqrt2': round(ratio, 4), 'omega_min': round(min(omegas), 4) if omegas else None,
                     'fricke_trivial': fricke_trivial, 'monster': q in MONSTER, 'qr_code': q % 8 == 7,
                     'even_poly': sec[1]['poly'], 'odd_poly': sec[-1]['poly']})
    print(f"{len(rows)} prime levels parsed ({len(bad)} failed the integer checks); levels {rows[0]['q']} .. {rows[-1]['q']}")
    print(f"largest |cusp eigenvalue| / 2 sqrt 2 over all levels: {worst_ratio:.4f} (Ramanujan at 2, so every Kerr mode omega is real)")
    print(f"point counts N_r of X_0(q) over F_(2^r), r = 1..6, are integers to within {worst_int:.1e}; "
          f"all >= 0: {all(min(r['N']) >= 0 for r in rows)}; N_1 | N_r grows: {all(r['N'][1] >= r['N'][0] for r in rows)}")
    ft = sorted(r['q'] for r in rows if r['fricke_trivial'])
    mo = sorted(r['q'] for r in rows if r['monster'])
    print(f"Fricke fixes every class at {ft}; record's monsterPrimes among the levels: {mo}; equal: {ft == mo}")
    print("\n| q | genus | q = -1 mod 8 (QR code) | Monster | N_1..N_6 of X_0(q) over F_2^r | tr T_2 on cusp forms | max |lam|/2 sqrt 2 | T_2 Fricke-even / Fricke-odd polynomial |")
    for r in rows:
        if r['q'] in (11, 17, 19, 23, 31, 37, 41, 47, 59, 67, 71, 83, 107, 113, 167, 191, 199, 211, 251):
            print(f"| {r['q']} | {r['genus']} | {'yes' if r['qr_code'] else ''} | {'yes' if r['monster'] else ''} | {r['N']} | "
                  f"{r['trace_cusp']} | {r['max_lam_over_2sqrt2']} | {r['even_poly']} / {r['odd_poly']} |")
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'brandt_curves.json'), 'w') as f:
        json.dump(rows, f)
    print("\nwrote brandt_curves.json")
