# golden_tower.sage -- coordinator change to items (2)-(3) (2026-10-24): the weight tower on the golden levels and controls.
# Per level p: primality, p mod 3; golden test = S_2(Gamma0(p)) has a 2-dim Hecke orbit (new, sign +1 modular symbols) whose
# T_2 charpoly is x^2 + x - 1 or x^2 - x - 1 (a_2 = -phi, 1/phi or phi, -1/phi); all 2-dim orbits' T_2 charpolys recorded.
# Traces Tr T_n on S_k(Gamma0(p)) for n = 1 and prime powers < 185, k = 2..12 (es_lib, verified in es_identity.sage), new/old
# dims, level-1 traces for the k = 12 old part. For p = 2 mod 3: the D = -108 CM cells (as ../brandt_rows/rows_data.sage),
# their units, and S(n) = P^* M(n) P for n < max(N, 2), N = p // 108 (the eta-row pairing).
# Usage: sage golden_tower.sage NCPU  -> golden_tower.json
import json, time, os, sys
sys.stdout.reconfigure(line_buffering=True)
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(HERE, 'es_lib.sage'))
NCPU = int(sys.argv[1]) if len(sys.argv) > 1 else 8
GOLD = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]
CTRL = [29, 71, 101, 173, 197, 257, 389, 467, 503]
NW = 185; KS = list(range(2, 13, 2))
ppow = [n for n in range(2, NW) if ZZ(n).is_prime_power()]
x = polygen(QQ)

@parallel(ncpus=NCPU)
def level(p):
    t0 = time.time()
    rec = {'p': int(p), 'prime': bool(is_prime(p)), 'p mod 3': int(p % 3)}
    M = ModularSymbols(Gamma0(p), 2, sign=1).cuspidal_subspace().new_subspace()
    orbs = []
    for A in M.decomposition():
        cp = A.hecke_matrix(2).charpoly()
        orbs.append((int(A.dimension()), str(cp.factor())))
    two = [o for o in orbs if o[0] == 2]
    rec['orbit dims'] = sorted(o[0] for o in orbs)
    rec['2-dim orbits T2 charpoly'] = [o[1] for o in two]
    rec['golden (2-dim orbit with a2 root of x^2 +- x - 1)'] = any(o[1] in (str(x ** 2 + x - 1), str(x ** 2 - x - 1)) for o in two)
    tr = {}
    for k in KS:
        d1 = CuspForms(1, k).dimension()
        t = {n: trace_ES(p, k, n)[0] for n in [1] + ppow}
        t1 = {n: (ZZ(CuspForms(1, k).hecke_matrix(n).trace()) if d1 else 0) for n in [1] + ppow}
        tr[str(k)] = {'dim': int(t[1]), 'dim_old': int(2 * d1), 'trace_full': {str(n): str(v) for n, v in t.items()},
                      'trace_level1': {str(n): str(v) for n, v in t1.items()}}
    rec['traces'] = tr
    if p % 3 == 2:
        N = p // 108
        Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
        xs = []; units = []
        for i in range(H):
            O = orders[i]; b = O.basis()
            Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
            sv = Q.short_vector_list_up_to_length(37)
            m = 0
            for v in sv[36]:
                y = sum(ZZ(v[kk]) * b[kk] for kk in range(4))
                if y.reduced_trace() == -6 and not any((y / dd) in O for dd in (2, 3)): m += 1
            u = len(sv[1]); units.append(int(u))
            xs += [i] * (m // max(1, u))
        xs.sort()
        rec['H'] = int(H); rec['N = p//108'] = int(N); rec['CM cells (with multiplicity)'] = [int(a) for a in xs]
        rec['units at cells'] = [units[a] for a in xs]
        if len(xs) == 3:
            w = CyclotomicField(3).gen()
            nmax = max(N, 2)
            S = []
            for n in range(0, nmax + 1):
                tot = 0
                for ka, a in enumerate(xs):
                    for kb, bb in enumerate(xs):
                        th = Lid[a].multiply_by_conjugate(Lid[bb]).theta_series_vector(nmax + 1)
                        tot += w ** (-ka) * w ** kb * th[n]
                S.append(str(tot))
            rec['S(n) = P^* M(n) P, n = 0..max(N,2)'] = S
    rec['sec'] = time.time() - t0
    return rec

out = {'golden_list': GOLD, 'control_list': CTRL, 'NW': NW, 'ks': KS, 'prime_powers': ppow, 'levels': {}}
for (args, kw), rec in level(GOLD + CTRL):
    p = args[0]
    if not isinstance(rec, dict):
        print('p=%d ERROR %s' % (p, rec)); continue
    out['levels'][str(p)] = rec
    print('p=%3d prime %s mod3 %d golden %s  2-dim orbits %s  dims %s  %s  [%.1fs]' % (
        p, rec['prime'], rec['p mod 3'], rec['golden (2-dim orbit with a2 root of x^2 +- x - 1)'], rec['2-dim orbits T2 charpoly'],
        [rec['traces'][str(k)]['dim'] for k in KS],
        ('H %d N %d cells %s units %s S %s' % (rec['H'], rec['N = p//108'], rec['CM cells (with multiplicity)'], rec['units at cells'],
                                             rec.get('S(n) = P^* M(n) P, n = 0..max(N,2)'))) if 'H' in rec else '', rec['sec']))
json.dump(out, open(os.path.join(HERE, 'golden_tower.json'), 'w'), indent=1, default=str)
print('wrote golden_tower.json')
