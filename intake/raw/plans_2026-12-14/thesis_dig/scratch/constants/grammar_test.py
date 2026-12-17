"""
Look-elsewhere test of physical constants against the proved boost/horizon/gauge objects.

Grammar FIXED BEFORE ANY COMPARISON (written 2026-12-14, before the first run):

  Objects, functions of q (eta = 1/2 log q):
    V   = q + 1                  (vacuum / Perron)
    E   = 2 sqrt q               (Ramanujan edge)
    CH  = cosh eta = (q+1)/(2 sqrt q)
    SH  = sinh eta = (q-1)/(2 sqrt q)
    TH  = tanh eta = (q-1)/(q+1)          (velocity)
    SE  = sech eta = 2 sqrt q/(q+1)       (time dilation)
    GF  = (sqrt q - 1)^2                  (gap floor)
    PC  = 1/(q+1)                         (photon cost per flip)
    SE2 = sech 2eta = 2q/(q^2+1)          (gravity decay)
    ETA = 1/2 log q                       (rapidity)
    M1  = e^{-eta} = q^{-1/2}             (Hecke angle law moment, k=1 harmonic weight)
    BS  = beta*(q): I_2(2b)/I_1(2b) = sech eta  (class-gauge Wilson coupling)
  q-independent constants:
    X16a = 115830/691^2, X16b = 115830*45/(691*32895), X167a = 38/83, X167b = 75/166, X167c = 3204/83^2

  G1 (the brief's grammar): q in {2,3,5,7}.
  G2 (extended): q in {2,3,5,7, phi^2} U {d/(d-2): d = 5..11}  (d=3,4 give q=3,2 already).
  Expressions: a, a*b, a/b for atoms a, b (a=b allowed in the product, a/a excluded). Two objects at most,
  q may differ between the two. Values compared in absolute value.

  Hit: |v - T| <= 2 sigma (measured targets), or relative 1e-10 (exact theory targets).
  Chance: N_loc = number of DISTINCT grammar values in [T/1.25, 1.25 T]; local density per unit log
  = N_loc/(2 log 1.25); expected chance count E = density * (4 sigma / T). Family-wise: E summed over targets.

Measured values are from memory (CODATA 2022 / PDG 2024 / Planck 2018), marked as such in the report.
"""
import mpmath as mp
import itertools, json, math

mp.mp.dps = 40
phi = (1 + mp.sqrt(5)) / 2


def beta_star(q):
    s = 2 * mp.sqrt(q) / (q + 1)
    f = lambda b: mp.besseli(2, 2 * b) / mp.besseli(1, 2 * b) - s
    # bracket: r1 increasing from 0 to 1
    lo, hi = mp.mpf('1e-6'), mp.mpf(1)
    while f(hi) < 0:
        hi *= 2
    return mp.findroot(f, (lo, hi), solver='bisect' if False else 'anderson')


def objects(q):
    q = mp.mpf(q)
    r = mp.sqrt(q)
    eta = mp.log(q) / 2
    return {
        'V': q + 1, 'E': 2 * r, 'CH': (q + 1) / (2 * r), 'SH': (q - 1) / (2 * r), 'TH': (q - 1) / (q + 1),
        'SE': 2 * r / (q + 1), 'GF': (r - 1) ** 2, 'PC': 1 / (q + 1), 'SE2': 2 * q / (q ** 2 + 1),
        'ETA': eta, 'M1': 1 / r, 'BS': beta_star(q),
    }


CONSTS = {
    'X16a': mp.mpf(115830) / 691 ** 2,
    'X16b': mp.mpf(115830) * 45 / (691 * 32895),
    'X167a': mp.mpf(38) / 83, 'X167b': mp.mpf(75) / 166, 'X167c': mp.mpf(3204) / 83 ** 2,
}

Q_G1 = [('2', 2), ('3', 3), ('5', 5), ('7', 7)]
Q_G2 = Q_G1 + [('phi^2', phi ** 2)] + [(f'{d}/{d-2}', mp.mpf(d) / (d - 2)) for d in range(5, 12)]


def atoms(qlist):
    out = []
    for name, q in qlist:
        for k, v in objects(q).items():
            if v != 0:
                out.append((f'{k}({name})', abs(v)))
    for k, v in CONSTS.items():
        out.append((k, v))
    return out


def grammar(qlist):
    A = atoms(qlist)
    vals = []
    for n, v in A:
        vals.append((n, v))
    for (n1, v1), (n2, v2) in itertools.combinations_with_replacement(A, 2):
        vals.append((f'{n1}*{n2}', v1 * v2))
    for (n1, v1), (n2, v2) in itertools.permutations(A, 2):
        vals.append((f'{n1}/{n2}', v1 / v2))
    return A, vals


# ---- targets (from memory; value, sigma, kind) ----
me = mp.mpf('0.51099895069'); mmu = mp.mpf('105.6583755'); mtau = mp.mpf('1776.93'); smtau = mp.mpf('0.09')
mW = mp.mpf('80.3692'); smW = mp.mpf('0.0133'); mZ = mp.mpf('91.1876'); smZ = mp.mpf('0.0021')
mH = mp.mpf('125.20'); smH = mp.mpf('0.11'); mt = mp.mpf('172.57'); smt = mp.mpf('0.29'); v = mp.mpf('246.21965')


def koide(mtau_):
    return (me + mmu + mtau_) / (mp.sqrt(me) + mp.sqrt(mmu) + mp.sqrt(mtau_)) ** 2


K0 = koide(mtau)
sK = abs(koide(mtau + smtau) - K0)
TARGETS = [
    ('alpha (CODATA22)', 1 / mp.mpf('137.035999177'), mp.mpf('0.000000021') / mp.mpf('137.035999177') ** 2, 'meas'),
    ('alpha^-1 (CODATA22)', mp.mpf('137.035999177'), mp.mpf('0.000000021'), 'meas'),
    ('alpha_s(MZ)', mp.mpf('0.1180'), mp.mpf('0.0009'), 'meas'),
    ('alpha^-1(MZ) MSbar', mp.mpf('127.951'), mp.mpf('0.009'), 'meas'),
    ('m_mu/m_e', mp.mpf('206.7682827'), mp.mpf('0.0000046'), 'meas'),
    ('m_tau/m_e', mtau / me, smtau / me, 'meas'),
    ('m_tau/m_mu', mtau / mmu, smtau / mmu, 'meas'),
    ('m_p/m_e', mp.mpf('1836.152673426'), mp.mpf('0.000000032'), 'meas'),
    ('(m_n-m_p)/m_p', mp.mpf('1.29333251') / mp.mpf('938.27208943'), mp.mpf('0.0000005') / mp.mpf('938.27'), 'meas'),
    ('m_pi+/m_p', mp.mpf('139.57039') / mp.mpf('938.27208943'), mp.mpf('0.00018') / mp.mpf('938.27'), 'meas'),
    ('m_W/m_Z (cos thW on-shell)', mW / mZ, mp.sqrt((smW / mZ) ** 2 + (mW * smZ / mZ ** 2) ** 2), 'meas'),
    ('m_H/m_Z', mH / mZ, smH / mZ, 'meas'),
    ('m_t/m_Z', mt / mZ, smt / mZ, 'meas'),
    ('Higgs quartic m_H^2/2v^2', mH ** 2 / (2 * v ** 2), 2 * mH * smH / (2 * v ** 2), 'meas'),
    ('top Yukawa sqrt2 m_t/v', mp.sqrt(2) * mt / v, mp.sqrt(2) * smt / v, 'meas'),
    ('Koide K', K0, sK, 'meas'),
    ('sin^2 th12 PMNS', mp.mpf('0.307'), mp.mpf('0.013'), 'meas'),
    ('sin^2 th23 PMNS', mp.mpf('0.546'), mp.mpf('0.021'), 'meas'),
    ('sin^2 th13 PMNS', mp.mpf('0.0220'), mp.mpf('0.0007'), 'meas'),
    ('Dm31^2/Dm21^2', mp.mpf('33.9'), mp.mpf('0.9'), 'meas'),
    ('Wolfenstein lambda', mp.mpf('0.22501'), mp.mpf('0.00068'), 'meas'),
    ('|V_cb|', mp.mpf('0.0408'), mp.mpf('0.0014'), 'meas'),
    ('|V_ub|', mp.mpf('0.00382'), mp.mpf('0.00020'), 'meas'),
    ('a_e', mp.mpf('0.00115965218059'), mp.mpf('0.00000000000013'), 'meas'),
    ('a_mu', mp.mpf('0.001165920715'), mp.mpf('0.000000000145'), 'meas'),
    ('Omega_Lambda', mp.mpf('0.6847'), mp.mpf('0.0073'), 'meas'),
    ('Omega_m', mp.mpf('0.3153'), mp.mpf('0.0073'), 'meas'),
    ('n_s', mp.mpf('0.9649'), mp.mpf('0.0042'), 'meas'),
    ('Omega_b/Omega_m', mp.mpf('0.02237') / mp.mpf('0.1430'), mp.mpf('0.0015'), 'meas'),
    ('|C2| QED', mp.mpf('0.328478965579193'), None, 'exact'),
    ('C3 QED', mp.mpf('1.181241456587'), None, 'exact'),
    ('|C4| QED', mp.mpf('1.9122457649'), None, 'exact'),
    ('|C4/C3|', mp.mpf('1.9122457649') / mp.mpf('1.181241456587'), None, 'exact'),
]


def run(qlist, label):
    A, vals = grammar(qlist)
    # distinct values (rounded to 1e-14 relative)
    keyed = {}
    for n, x in vals:
        if x <= 0:
            continue
        k = mp.nstr(x, 15)
        keyed.setdefault(k, (x, n))
    distinct = sorted(keyed.values(), key=lambda t: t[0])
    xs = [float(t[0]) for t in distinct]
    import bisect
    res = {'grammar': label, 'n_atoms': len(A), 'n_expressions': len(vals), 'n_distinct': len(distinct), 'targets': []}
    E_total = 0.0
    for name, T, s, kind in TARGETS:
        T = abs(T)
        if kind == 'exact':
            half = float(T) * 1e-10
        else:
            half = 2 * float(s)
        lo, hi = float(T) / 1.25, float(T) * 1.25
        nloc = bisect.bisect_right(xs, hi) - bisect.bisect_left(xs, lo)
        dens = nloc / (2 * math.log(1.25))
        E = dens * (2 * half / float(T))
        E_total += E
        i0, i1 = bisect.bisect_left(xs, float(T) - half), bisect.bisect_right(xs, float(T) + half)
        hits = []
        for x, n in distinct[i0:i1]:
            # all expression names giving this value
            hits.append((n, float(x)))
        # nearest value
        j = bisect.bisect_left(xs, float(T))
        cand = [distinct[k] for k in (j - 1, j) if 0 <= k < len(distinct)]
        near = min(cand, key=lambda t: abs(t[0] - T))
        pull = (float(near[0]) - float(T)) / (half / 2) if kind == 'meas' else (float(near[0]) - float(T)) / float(T)
        res['targets'].append({'target': name, 'value': float(T), 'half_window': half, 'n_local': nloc,
                               'expected_chance_hits': E, 'n_hits': len(hits), 'hits': hits[:8],
                               'nearest': near[1], 'nearest_value': float(near[0]),
                               'nearest_pull': pull})
    res['family_expected'] = E_total
    return res, keyed


if __name__ == '__main__':
    bs = {n: float(beta_star(q)) for n, q in Q_G1}
    print('beta* check:', bs)
    out = {}
    for qlist, label in ((Q_G1, 'G1'), (Q_G2, 'G2')):
        res, keyed = run(qlist, label)
        out[label] = res
        print(f"\n=== {label}: atoms {res['n_atoms']}, expressions {res['n_expressions']}, distinct {res['n_distinct']}, "
              f"family expected chance hits {res['family_expected']:.3f}")
        for t in res['targets']:
            flag = 'HIT ' if t['n_hits'] else '    '
            print(f"{flag}{t['target']:<30} T={t['value']:.10g}  E={t['expected_chance_hits']:.3g}  hits={t['n_hits']}  "
                  f"nearest {t['nearest']} = {t['nearest_value']:.10g} (pull {t['nearest_pull']:.3g})")
            for h in t['hits'][:6]:
                print(f"        {h[0]} = {h[1]:.12g}")
    json.dump(out, open('/private/tmp/claude-501/s/824713970963/scratchpad/dig2/constants/grammar_test_out.json', 'w'), indent=1)
