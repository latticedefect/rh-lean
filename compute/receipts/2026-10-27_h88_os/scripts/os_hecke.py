# os_hecke.py: part (iv) -- per-eigenform OS pieces in the joint Hecke eigenbasis at 5003 (exp_hecke_generator cache,
# Brandt matrices B_q, q <= 43; read in place). Q_f = Weil form of L(f, s) (weight 2, centre 1/2):
#   arch_f (two-sided kernel -e^{-|t|}/(1 - e^{-|t|}); local terms vanish on OS blocks) - sum_{q^k < e^{2a}} s_k(a_f(q)) log q q^{-k/2} (delta(t -+ k log q)),
#   s_k = alpha^k + beta^k, alpha + beta = a_f(q) = lambda_f(q)/sqrt q, alpha beta = 1.
# Weights w_f = |<f, U^{1/2} P_eta>|^2 (ss_eigen.py / ga_orbits5003b.py recipe), photon row P_0 too; eps_f = f^T W f.
import sys, os, json, math
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oscore import *
OUT = os.environ.get('OS_OUT', '.')
p = 5003
Lv = np.load(SCR + "/exp_hecke_generator/level_%d.npz" % p)
u = Lv["u"]; H = len(u); CMc = [int(a) for a in Lv["CM"]]; Wp = [int(a) for a in Lv["Wperm"]]; qs = [int(q) for q in Lv["primes"]]
Dh = np.sqrt(u)
Sq = {q: (Lv["B%d" % q] / Dh[:, None]) * Dh[None, :] for q in qs}
Wm = np.zeros((H, H))
for a_ in range(H): Wm[Wp[a_], a_] = 1
rng = np.random.default_rng(7)
C = sum(rng.normal() * Sq[q] / math.sqrt(q) for q in qs)
ev, F = np.linalg.eigh((C + C.T) / 2)
lam = {q: np.einsum('ij,ik,kj->j', F, Sq[q], F) for q in qs}
off = max(np.max(np.abs(F.T @ Sq[q] @ F - np.diag(lam[q]))) for q in qs)
eps = np.einsum('ij,ik,kj->j', F, Wm, F)
w3 = np.exp(2j * np.pi / 3); P = np.zeros(H, complex)
for k, a_ in enumerate(CMc): P[a_] += w3 ** k
weta = np.abs(F.T @ (P * Dh)) ** 2
P0 = np.zeros(H); P0[CMc] = 1; w0 = np.abs(F.T @ (P0 * Dh)) ** 2
eis = int(np.argmin(np.abs(lam[2] - 3)))
cusp = [j for j in range(H) if j != eis]
# orbit degree class by T2 factor: cubic roots of x^3 + x^2 - 2x - 1 (ga_orbits5003b), else 194 (W = -1) / 220 (W = +1)
cub = set(int(np.argmin(np.abs(lam[2] - r) + 10 * (np.abs(eps - 1) > 0.5))) for r in np.roots([1, 1, -2, -1]))
def orbit(j): return 'Eis' if j == eis else ('cubic(3)' if j in cub else ('194' if eps[j] < 0 else '220'))
S, D = rows(p)
lin = {q: (float(S[q] / S[1]), float(np.sum(weta[cusp] * lam[q][cusp]) / np.sum(weta[cusp]))) for q in qs}
print("p=%d H=%d offdiag %.2e eis lambda2 %.6f w_eta(eis) %.2e sum w_eta %.6f sum w0 %.6f (eis %.4f)" % (p, H, off, lam[2][eis], weta[eis], weta.sum(), w0.sum(), w0[eis]))
print("row S(q)/S(1) vs w-average of lambda_f(q):", {q: ('%.4f' % a, '%.4f' % b) for q, (a, b) in list(lin.items())[:6]})
out = dict(p=p, offdiag=off, sum_weta=float(weta.sum()), lin=lin, res={})
SUP = {'f8': math.log(46) / 8, 'f4': math.log(46) / 4, 'f2': math.log(46) / 2}
for tag, a in SUP.items():
    sp = OSSpan(a); Pc = pieces(sp, p); G1 = sp.A0[:M, :M]; L2 = 2 * a
    tg, wg = gl(600, 0.0, L2)
    archf = np.zeros((NF, NF))
    for ti, wi in zip(tg, wg): archf += -2 * wi * math.exp(-ti) / (1 - math.exp(-ti)) * sp.corr_sym(ti)
    archf_os = os_block(tterm(archf))
    J = {}; pp = []
    for q in qs:
        k = 1
        while k * math.log(q) < L2:
            n = q ** k; J[n] = os_block(tterm(2 * sp.corr_sym(math.log(n)))); pp.append((q, k, n)); k += 1
    def sk(aq, k):
        s0, s1 = 2.0, aq
        if k == 0: return s0
        for _ in range(k - 1): s0, s1 = s1, aq * s1 - s0
        return s1
    cS = comb_S(sp, S)
    R = dict(a=a, prime_powers=[n for (_, _, n) in pp])
    for spn, idx in OSSPANS.items():
        cond = float(np.linalg.cond(G1[np.ix_(idx, idx)]))
        def eg(Mx): return geneig(Mx, G1, idx)
        def inr(e): return inertia(e, max(1e-12, 1e-14 * cond) * max(np.max(np.abs(e)), 1e-300))
        per = []; Wsum = np.zeros((M, M)); Wsum0 = np.zeros((M, M)); combsum = np.zeros((M, M))
        for j in cusp:
            comb = np.zeros((M, M)); gapT = np.zeros((M, M))
            for (q, k, n) in pp:
                aq = lam[q][j] / math.sqrt(q)
                comb += sk(aq, k) * math.log(q) / q ** (k / 2) * J[n]
                if k == 1: gapT += ((q + 1) - lam[q][j]) * math.log(q) / q * J[n]
            Qf = archf_os - comb
            e = eg(Qf); eg_gap = eg(gapT) if np.any(gapT) else np.zeros(len(idx))
            per.append(dict(j=j, eps=float(eps[j]), orbit=orbit(j), w=float(weta[j]), w0=float(w0[j]), inertia=inr(e), lmin=float(e[0]), lmax=float(e[-1]),
                            neg_mass=float(-np.sum(e[e < 0])), gap_inertia=inr(eg_gap) if np.any(gapT) else (0, len(idx), 0),
                            gap_lmin=float(eg_gap[0]), gap_lmax=float(eg_gap[-1]), hmin=float(min((q + 1) - lam[q][j] for q in qs))))
            Wsum += weta[j] * Qf; Wsum0 += w0[j] * Qf; combsum += weta[j] * comb
        sw = float(np.sum(weta[cusp])); sw0 = float(np.sum(w0[cusp]))
        avg = Wsum / sw; avg0 = Wsum0 / sw0
        QOS_t = os_block(Pc['arch108'] + Pc['Gamma'] - cS)   # Q^(2.5)_OS minus its dual term -I_X (I_X OS norms: os_5003.json)
        rr = dict(gram_cond=cond,
                  n_indef=sum(1 for x in per if x['inertia'][0] > 0 and x['inertia'][2] > 0), n_psd=sum(1 for x in per if x['inertia'][2] == 0),
                  n_nsd=sum(1 for x in per if x['inertia'][0] == 0), n_cusp=len(per),
                  indef_by_sector={s: sum(1 for x in per if x['inertia'][0] > 0 and x['inertia'][2] > 0 and (x['eps'] > 0) == (s == '+1')) for s in ('+1', '-1')},
                  indef_by_orbit={o: sum(1 for x in per if x['inertia'][0] > 0 and x['inertia'][2] > 0 and x['orbit'] == o) for o in ('cubic(3)', '194', '220')},
                  gap_term_indef=sum(1 for x in per if x['gap_inertia'][0] > 0 and x['gap_inertia'][2] > 0),
                  gap_term_psd=sum(1 for x in per if x['gap_inertia'][2] == 0 and x['gap_inertia'][0] > 0),
                  weighted_avg_eta=dict(inertia=inr(eg(avg)), lmin=float(eg(avg)[0]), lmax=float(eg(avg)[-1])),
                  weighted_avg_P0=dict(inertia=inr(eg(avg0)), lmin=float(eg(avg0)[0]), lmax=float(eg(avg0)[-1])),
                  check_b=dict(norm_avg_minus_QOS_tterms=float(np.max(np.abs(eg(avg - QOS_t)))), norm_QOS_tterms=float(np.max(np.abs(eg(QOS_t)))),
                               norm_comb_avg_minus_combS=float(np.max(np.abs(eg(combsum / sw - os_block(cS))))), norm_combS=float(np.max(np.abs(eg(os_block(cS))))),
                               norm_arch_f_minus_level_arch=float(np.max(np.abs(eg(archf_os - os_block(Pc['arch108'] + Pc['Gamma'])))))),
                  worst=sorted(per, key=lambda x: x['lmin'])[:3], per=per)
        R[spn] = rr
        print("%s a=%.4f %-7s | cusp %d: indefinite %d (W+ %d, W- %d; cubic %d, 194 %d, 220 %d), PSD %d, NSD %d | gap terms indefinite %d, PSD %d | sum w_f Q_f/sum w: %s lmin %.3g lmax %.3g | P0: %s | (b) |avg - Q_OS(t-terms)| %.3g of %.3g; comb %.3g of %.3g; arch %.3g"
              % (tag, a, spn, len(per), rr['n_indef'], rr['indef_by_sector']['+1'], rr['indef_by_sector']['-1'], rr['indef_by_orbit']['cubic(3)'], rr['indef_by_orbit']['194'], rr['indef_by_orbit']['220'],
                 rr['n_psd'], rr['n_nsd'], rr['gap_term_indef'], rr['gap_term_psd'], rr['weighted_avg_eta']['inertia'], rr['weighted_avg_eta']['lmin'], rr['weighted_avg_eta']['lmax'],
                 rr['weighted_avg_P0']['inertia'], rr['check_b']['norm_avg_minus_QOS_tterms'], rr['check_b']['norm_QOS_tterms'], rr['check_b']['norm_comb_avg_minus_combS'], rr['check_b']['norm_combS'], rr['check_b']['norm_arch_f_minus_level_arch']))
    out['res'][tag] = R
    json.dump(out, open(os.path.join(OUT, "os_hecke_%d.json" % p), "w"))
