"""
77_pinning_lemma_margins.sage
The pinning lemma's margins along a ladder of support endpoints
x in {3, 4, 5, 6, 8, 10, 13}: high-precision (mpmath dps 30) even/odd minuscule
ladders of the truncated Weil form QW_x (machinery of 76), testing the Slepian
fingerprint (the reduction, proof.md):

  (a) INTERLACING: the merged minuscule ladder, sorted ascending, alternates
      parity e, o, e, o, ... at every resolved rung (Slepian-Pollak parity
      alternation inherited by the Weil form);
  (b) MARGINS: eps_n(odd)/eps_n(even) > 1 at every resolved rung (the even
      ladder strictly below), the pinning lemma's inequality with room;
  (c) LADDER SHAPE: rung ratios eps_{n+1}/eps_n per parity (geometric growth,
      prolate 8c/(n+1)-type shape).
Instrument floor ~1e-9 (tau-tail at TCUT = 1500); rungs below the floor are
reported as bounds and excluded from verdicts.
OUTPUT: data only. Date 2026-07-01.
"""
from sage.all import prime_powers, Integer
import numpy as np
import json, os
import mpmath as mp

mp.mp.dps = 30

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

NB = int(12)
TCUT = float(1500.0)
FLOOR = float(1e-9)


def a_k(k, L):
    return mp.pi * k / L


def M01(k, L, c):
    a = a_k(k, L)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr(i, j, t, L):
    ai, aj = a_k(i, L), a_k(j, L)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-25'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def G_cl(k, L, tau):
    a = a_k(k, L)
    den = a * a - tau * tau
    if abs(den) < mp.mpf('1e-20'):
        f = lambda sg: mp.sin(a * sg) * mp.e**(1j * tau * sg)
        val = mp.quad(f, [int(0), L])
    else:
        val = a * (1 - (-1)**k * mp.e**(1j * tau * L)) / den
    return mp.sqrt(2 / L) * mp.e**(-1j * tau * L / 2) * val


GXf, GWf = np.polynomial.legendre.leggauss(8)
GX = [mp.mpf(str(v)) for v in GXf]
GW = [mp.mpf(str(v)) for v in GWf]


def build_form_hp(x):
    L = mp.log(x)
    M0 = [M01(k, L, mp.mpf(-1) / 2) for k in range(1, NB + 1)]
    M1 = [M01(k, L, mp.mpf(1) / 2) for k in range(1, NB + 1)]
    M = mp.zeros(NB, NB)
    for i in range(NB):
        for j in range(NB):
            M[i, j] = M0[i] * M1[j] + M1[i] * M0[j]
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2:
            continue
        ln = mp.log(n)
        if ln >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = 2 * lam / mp.sqrt(n)
        for i in range(NB):
            for j in range(i, NB):
                c = (corr(i + 1, j + 1, ln, L) + corr(j + 1, i + 1, ln, L)) / 2
                M[i, j] -= wgt * c
                if i != j:
                    M[j, i] -= wgt * c
    Lf = float(L)
    width = min(0.5, np.pi / Lf / 2.5)
    edges = np.arange(0.0, TCUT + width, width)
    nodes, kvals, wall = [], [], []
    for m in range(len(edges) - 1):
        aa, bb = mp.mpf(str(edges[m])), mp.mpf(str(edges[m + 1]))
        hw, mid = (bb - aa) / 2, (bb + aa) / 2
        for q in range(len(GX)):
            t = mid + hw * GX[q]
            nodes.append(t)
            wall.append(hw * GW[q])
            kvals.append(mp.re(mp.psi(int(0), mp.mpc(0.25, t / 2))) - mp.log(mp.pi))
    Gn = [[G_cl(k, L, t) for t in nodes] for k in range(1, NB + 1)]
    for i in range(NB):
        for j in range(i, NB):
            acc = mp.mpf(0)
            for q in range(len(nodes)):
                acc += mp.re(Gn[i][q] * mp.conj(Gn[j][q])) * kvals[q] * wall[q]
            val = acc / mp.pi
            M[i, j] += val
            if i != j:
                M[j, i] += val
    return M


ladder = [3, 4, 5, 6, 8, 10, 13]
rows = []
for x in ladder:
    M = build_form_hp(x)
    even_idx = [k for k in range(NB) if (k + 1) % 2 == 1]
    odd_idx = [k for k in range(NB) if (k + 1) % 2 == 0]
    Me = mp.matrix([[M[i, j] for j in even_idx] for i in even_idx])
    Mo = mp.matrix([[M[i, j] for j in odd_idx] for i in odd_idx])
    Ee, _ = mp.eigsy(Me)
    Eo, _ = mp.eigsy(Mo)
    ee = sorted([float(Ee[i]) for i in range(len(even_idx))])[:4]
    eo = sorted([float(Eo[i]) for i in range(len(odd_idx))])[:4]
    merged = sorted([(v, 'e') for v in ee] + [(v, 'o') for v in eo])
    resolved = [(v, p) for v, p in merged if v > FLOOR]
    pattern = "".join(p for v, p in resolved)
    # interlacing verdict on resolved rungs: strict alternation
    alternates = all(pattern[i] != pattern[i + 1] for i in range(len(pattern) - 1))
    starts_even = bool(pattern.startswith('e')) if pattern else None
    # margins at matched rungs (both resolved)
    margins = []
    for n in range(min(len(ee), len(eo))):
        if ee[n] > FLOOR and eo[n] > FLOOR:
            margins.append(eo[n] / ee[n])
    # rung ratios (ladder shape) on resolved even rungs
    ratios_e = [ee[n + 1] / ee[n] for n in range(len(ee) - 1)
                if ee[n] > FLOOR and ee[n + 1] > FLOOR]
    rows.append({'x': int(x),
                 'eps_even': ee, 'eps_odd': eo,
                 'pattern_resolved': pattern,
                 'alternates': bool(alternates),
                 'starts_even': starts_even,
                 'margins_odd_over_even': [float(m) for m in margins],
                 'even_rung_ratios': [float(r) for r in ratios_e],
                 'n_resolved': len(resolved)})

data['ladder'] = rows
data['floor'] = FLOOR
rows_ok = [r for r in rows if r['n_resolved'] >= 3]
checks['at least 3 rungs resolved at >= 5 ladder points'] = bool(len(rows_ok) >= 5)
checks['INTERLACING: merged ladder alternates parity at every resolved rung, all x'] = bool(
    all(r['alternates'] for r in rows_ok))
checks['ladder starts EVEN (the minimum is even) wherever resolved'] = bool(
    all(r['starts_even'] for r in rows_ok if r['starts_even'] is not None))
checks['MARGINS: eps_odd/eps_even > 1 at every matched resolved rung, all x'] = bool(
    all(m > 1 for r in rows_ok for m in r['margins_odd_over_even']))
checks['margins > 5 (room, not grazing) at every matched resolved rung'] = bool(
    all(m > 5 for r in rows_ok for m in r['margins_odd_over_even']))
checks['ladder shape geometric: even rung ratios within x10 of each other per x'] = bool(
    all((max(r['even_rung_ratios']) / min(r['even_rung_ratios']) < 10)
        for r in rows_ok if len(r['even_rung_ratios']) >= 2))

print("=" * 78)
print(" 77_pinning_lemma_margins  --  dps 30, N = %d, x-ladder %s" % (NB, ladder))
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  x   pattern    margins (odd/even per rung)         even rung ratios")
for r in rows:
    print("  %2d  %-8s  %-34s  %s" % (
        r['x'], r['pattern_resolved'],
        ["%.1f" % m for m in r['margins_odd_over_even']],
        ["%.0f" % q for q in r['even_rung_ratios']]))
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "77_pinning_lemma_margins.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=float)
print("saved -> _out/77_pinning_lemma_margins.json")
