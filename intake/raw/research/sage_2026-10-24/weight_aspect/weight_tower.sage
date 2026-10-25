# weight_tower.sage -- item (3) of K3, the data side: the weight tower S_k(Gamma0(p)), k = 2..12, p in {23, 167} (2026-10-24).
# For every prime power n = q^m < NW (= 185, the larger window) and every k: Tr T_n on S_k(Gamma0(p)) by the Eichler-Selberg
# formula (es_lib.sage, verified in es_identity.sage), cross-checked against Sage (ModularSymbols sign +1, cuspidal) at a
# few n beyond 20 (including n = p); new/old dimensions (old = 2 dim S_k(1)), Tr T_n on the old part = 2 Tr T_n|S_k(1)
# for p !| n; numerical T_2 eigenvalues on the new part (Ramanujan check, mean = Tr/d).
# Usage: sage weight_tower.sage   -> weight_tower.json
import json, time, os, sys
sys.stdout.reconfigure(line_buffering=True)
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(HERE, 'es_lib.sage'))
t0 = time.time()
NW = 185
KS = list(range(2, 13, 2))
ppow = [n for n in range(2, NW) if ZZ(n).is_prime_power()]
out = {'NW': NW, 'ks': KS, 'prime_powers': ppow, 'levels': {}}
for p in (23, 167):
    rec = {}
    for k in KS:
        te = time.time()
        d = CuspForms(Gamma0(p), k).dimension()
        d1 = CuspForms(1, k).dimension()
        dnew = d - 2 * d1
        tr = {n: trace_ES(p, k, n)[0] for n in [1] + ppow}
        assert tr[1] == d
        # old part for p !| n: 2 x trace on level 1 (Sage, level 1 is cheap)
        tr1 = {}
        if d1 > 0:
            S1 = CuspForms(1, k)
            for n in [1] + ppow:
                tr1[n] = ZZ(S1.hecke_matrix(n).trace())
        trnew = {n: (tr[n] - 2 * tr1.get(n, 0)) for n in [1] + ppow if n % p != 0}
        # Sage cross-check at a few n (sign +1 cuspidal modular symbols; trace on S_k)
        chk = {}
        if p == 167 and k in (2, 4, 6):
            M = ModularSymbols(Gamma0(p), k, sign=1).cuspidal_subspace()
            for n in (37, 43, 167, 181):
                chk[str(n)] = [int(M.hecke_matrix(n).trace()), str(tr.get(n, trace_ES(p, k, n)[0]))]
        # T_2 eigenvalues on the new part (numerical), normalised by 2^{(k-1)/2}
        Mn = ModularSymbols(Gamma0(p), k, sign=1).cuspidal_subspace().new_subspace()
        T2 = Mn.hecke_matrix(2)
        ev = sorted([float(z.real()) for z, mult in T2.charpoly().roots(ComplexField(300)) for _ in range(mult)]) if Mn.dimension() > 0 else []
        lam2 = [e / 2 ** ((k - 1) / 2) for e in ev]
        rec[str(k)] = {'dim': int(d), 'dim_new': int(dnew), 'dim_old': int(2 * d1),
                       'trace_full': {str(n): str(v) for n, v in tr.items()},
                       'trace_new (p !| n)': {str(n): str(v) for n, v in trnew.items()},
                       'trace_new T_p (U_p on new = full minus old U_p; old U_p trace = 0 when d1 = 0)': str(tr.get(p, 0)) if d1 == 0 else None,
                       'sage_check {n: [sage, ES]}': chk,
                       'T2 normalised eigenvalues on new: min, max, mean, Tr/d_new/2^{(k-1)/2}':
                           [min(lam2), max(lam2), sum(lam2) / len(lam2), float(trnew[2]) / dnew / 2 ** ((k - 1) / 2)] if lam2 else None,
                       'max |lambda_f(2)|/2 (Ramanujan <= 1)': max(abs(x) for x in lam2) / 2 if lam2 else None,
                       'sec': time.time() - te}
        print('p=%3d k=%2d dim %3d (new %3d, old %d)  sage checks %s  |lambda(2)|max/2 = %.4f  mean lambda(2) %.4f vs Tr/d %.4f  [%.1fs]' % (
            p, k, d, dnew, 2 * d1, chk, rec[str(k)]['max |lambda_f(2)|/2 (Ramanujan <= 1)'],
            rec[str(k)]['T2 normalised eigenvalues on new: min, max, mean, Tr/d_new/2^{(k-1)/2}'][2],
            rec[str(k)]['T2 normalised eigenvalues on new: min, max, mean, Tr/d_new/2^{(k-1)/2}'][3], time.time() - te))
    out['levels'][str(p)] = rec
json.dump(out, open(os.path.join(HERE, 'weight_tower.json'), 'w'), indent=1, default=str)
print('wrote weight_tower.json (%.1fs)' % (time.time() - t0))
