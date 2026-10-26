"""gate_ef.py -- explicit-formula gate on span T (and 0): Q (+Pole) vs zero side sum_{Im rho>0} 2 Re ghat_i ghat_j."""
import sys, json, time, mpmath as mp
sys.path.insert(0, '.')
import core, forms
mp.mp.dps = 30
Z = json.load(open('data/zeros_gate.json'))
zz = [mp.mpf(x) for x in Z['zeta']]; ze = [mp.mpf(x) for x in Z['eta']]
D = json.load(open('/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-25_dh_control/zeros_DH.json'))
zdh = [(mp.mpf('0.5'), mp.mpf(g)) for g in D['line_zeros']]
for b, g, m in D['offline_right_halfplane']:
    zdh += [(mp.mpf(b), mp.mpf(g)), (1 - mp.mpf(b), mp.mpf(g))]
lam = {'zeta': core.lam_zeta(1100), 'eta': core.lam_eta(1100), 'DH': core.lam_DH(1100)}
for spn in sys.argv[1].split(','):
    Bd = forms.Builder(spn, 240)
    M = Bd.span.M
    for Lf in (2.5, 4.0, 6.0):
        L = mp.mpf(Lf)
        tab = Bd.trig_table(L, 1100)
        M0 = Bd.M0(L)
        for F, zeros, haspole in (('zeta', [(mp.mpf('0.5'), g) for g in zz], True), ('eta', [(mp.mpf('0.5'), g) for g in ze], False), ('DH', zdh, False)):
            t0 = time.time()
            K, A0 = Bd.arch(L, F)
            C = Bd.comb(L, tab, forms.vdict(lam[F]))
            Q = forms.msub(K, C)
            if haspole: Q = forms.madd(Q, forms.pole(M0))
            S = [[mp.mpf(0)] * M for _ in range(M)]
            Soff = 0
            for (b, g) in zeros:
                tau = g - 1j * (b - mp.mpf('0.5')) if b != mp.mpf('0.5') else g
                gh = Bd.span.ghat(L, tau)
                for i in range(M):
                    for j in range(M):
                        S[i][j] += 2 * mp.re(gh[i] * gh[j])
            mx = max(abs(Q[i][j]) for i in range(M) for j in range(M))
            dif = max(abs(Q[i][j] - S[i][j]) for i in range(M) for j in range(M))
            # last-zero term size as truncation scale
            ghl = Bd.span.ghat(L, zeros[-1][1])
            tail = max(abs(2 * ghl[i] * ghl[j]) for i in range(M) for j in range(M))
            print('span %s L=%.1f %-5s: max|Q%s - zero side| = %.3e (max|Q| %.3e, rel %.2e); last-zero term %.1e; %d zeros to %.0f  [%.1fs]' % (
                spn, Lf, F, '+Pole' if haspole else '', float(dif), float(mx), float(dif / mx), float(tail), len(zeros), float(zeros[-1][1]), time.time() - t0), flush=True)
