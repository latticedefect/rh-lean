"""
pentagonal_weil.py -- the joint Weil window form with the pentagonal rows added (2026-10-24).

Base (../joint_weil): W_joint = W_0 + W_eta + W_etabar, the Brandt rows of D = -108 (conductor 108, Gamma_C(s); the
trivial row has the pole). Added, one at a time and all together:
  (a) golden pair: L(f6, s + 1/2), L(f6^sigma, s + 1/2), f6 in S_2(Gamma0(167)) with Hecke field Q(sqrt5).
      Shift stated: arithmetic L(f, s) has critical line Re s = 1 and Gamma_C(s); the joint form uses L(f, s + 1/2),
      Gamma_C(s + 1/2) = Gamma_R(s + 1/2) Gamma_R(s + 3/2) (up to a constant), conductor 167, normalized coefficients
      a_n / sqrt n, Lambda(p^k) = (alpha^k + beta^k) log p with |alpha| = |beta| = 1 (p != 167), alpha = a_167/sqrt 167.
      No pole; root number -1 (one central zero each).
  (b) icosian photon line: zeta_{Q(sqrt5)} = zeta L(chi_5): conductor 5, Gamma_R(s)^2, one simple pole (2 M0^2).
  (c) golden-census CM rows (receipt 141): D = -15, -43, -120, -163, every character of Cl(D) (all genus characters):
      L(chi_d1) L(chi_d2), conductor |D|, Gamma_C(s); the trivial character (zeta_K = zeta L(chi_D)) has the pole.
      Coefficients from the L-functions directly (the Brandt windows p/|D| are checked separately, pent_brandt.sage).
Normalization as joint_weil.py (thesis): window L = log N, g even supported in [-L/2, L/2], the comb sees n < N.
  W_r(g_i * g~_j) = Pole_r + Arch_r - Comb_r, Pole_r = 2 M0_i M0_j (rows with a pole; all at s = 1, the same rank-one
  matrix), Arch_r = (1/pi) int_0^oo ghat ghat k_r, Comb_r = 2 sum_{n<N} Lambda_r(n) n^{-1/2} A(log n).
  k_r(tau) = log q_r + sum_j [ -log pi + Re psi((1/2 + mu_j)/2 + i tau/2) ]   for Gamma-factor prod_j Gamma_R(s + mu_j).
  Real space: (1/2pi) int hhat(r)[-log pi + Re psi(a + i r/2)] dr = h(0)(-log pi + psi(a)) + 2 int_0^oo (h(0) - h(u))
  e^{-2au}/(1 - e^{-2u}) du,  a = (1/2 + mu)/2.
Splits at tau_s = tau0 = 6.2898 (thesis): B (collapsed) NearB = Pole + Knear - CombNear; A (hpay) NearA = Pole + Knear - Comb.
Usage: python3 pentagonal_weil.py          (checks + all configurations; writes pentagonal_weil.json)
"""
import sys, os, json, math, importlib.util
import numpy as np
from scipy.linalg import eigh, null_space
from scipy.special import psi, digamma
from scipy.integrate import quad

HERE = os.path.dirname(os.path.abspath(__file__))
JW = os.path.join(HERE, '..', 'joint_weil')
spec = importlib.util.spec_from_file_location('joint_weil', os.path.join(JW, 'joint_weil.py'))
jw = importlib.util.module_from_spec(spec); spec.loader.exec_module(jw)
TAU0 = jw.TAU0
LEVELS = (5003, 20021, 50021)
LAMNPZ = np.load(os.path.join(HERE, 'pent_lambda.npz'))
LF = json.load(open(os.path.join(HERE, 'pent_lfun.json')))

# ------------------------------------------------------------------ the objects
CMROWS = {-15: [(-15, 1), (-3, 5)], -43: [(-43, 1)], -120: [(-120, 1), (-3, 40), (-24, 5), (-15, 8)], -163: [(-163, 1)]}


def lam_factor(name, nmax):
    a = LAMNPZ[name]
    assert len(a) > nmax, (name, len(a), nmax)
    return a[:nmax + 1]


def objects():
    """name -> dict(cond, mus, pole, factors (Lambda arrays summed), zero lists, central zeros, group)."""
    O = {}
    for nm in ('f6_s1', 'f6_s2'):
        O[nm] = dict(cond=167.0, mus=[0.5, 1.5], pole=False, factors=[nm], zeros=[nm], central=1, group='a')
    O['zetaQ5'] = dict(cond=5.0, mus=[0.0, 0.0], pole=True, factors=['zeta', 'chi_5'], zeros=['zeta', 'chi_5'], central=0,
                       group='b')
    for D, prs in CMROWS.items():
        for (d1, d2) in prs:
            fs = ['zeta' if d == 1 else 'chi_%d' % d for d in (d1, d2)]
            O['CM%d[%d,%d]' % (D, d1, d2)] = dict(cond=float(abs(D)), mus=[0.0, 1.0], pole=(1 in (d1, d2)), factors=fs,
                                                  zeros=fs, central=0, group='c', D=D)
    return O


OBJ = objects()


def kern(cond, mus):
    def k(tau):
        tau = np.atleast_1d(np.asarray(tau, dtype=float))
        out = np.full(tau.shape, math.log(cond))
        for mu in mus:
            out += -math.log(math.pi) + psi((0.5 + mu) / 2 + 0.5j * tau).real
        return out
    return k


def arch_general(win, cond, mus):
    A0, At, tt, wt, L = win.A0, win.At, win.tt, win.wt, win.L
    out = A0 * math.log(cond)
    for mu in mus:
        a = (0.5 + mu) / 2
        f = (A0[None] - At) * (np.exp(-2 * a * tt) / -np.expm1(-2 * tt))[:, None, None]
        integral = np.tensordot(wt, f, axes=1)
        tail = sum(math.exp(-(2 * a + 2 * k) * L) / (2 * a + 2 * k) for k in range(400))
        out = out + A0 * (-math.log(math.pi) + digamma(a)) + 2 * (integral + A0 * tail)
    return out


# ------------------------------------------------------------------ explicit-formula check (Gaussian)
def ef_check(name, o, sigmas=(0.25, 0.5, 1.0), nmax=20000):
    lam = sum(lam_factor(f, nmax) for f in o['factors'])
    ns = np.arange(2, nmax + 1)
    zs = []
    for z in o['zeros']:
        zs += LF['zeros'][z]
    T = LF['TMAX']
    res = {}
    for s in sigmas:
        h = lambda t: math.exp(-t * t / (2 * s * s))
        hh = lambda g: s * math.sqrt(2 * math.pi) * math.exp(-s * s * g * g / 2)
        arch = math.log(o['cond'])
        for mu in o['mus']:
            a = (0.5 + mu) / 2
            I = quad(lambda u: (1 - h(u)) * math.exp(-2 * a * u) / -math.expm1(-2 * u), 0, np.inf, limit=500,
                     epsabs=1e-15, epsrel=1e-13)[0]
            arch += -math.log(math.pi) + digamma(a) + 2 * I
        hv = np.exp(-np.log(ns) ** 2 / (2 * s * s)) / np.sqrt(ns)
        comb = 2 * np.sum(lam[2:] * hv)
        pole = 2 * s * math.sqrt(2 * math.pi) * math.exp(s * s / 8) if o['pole'] else 0.0
        zside = 2 * sum(hh(g) for g in zs) + o['central'] * hh(0.0)
        prime_side = pole + arch - comb
        res['sigma=%g' % s] = {'zero side': zside, 'pole + arch - comb': prime_side, 'diff': zside - prime_side,
                               'zero truncation (count x hhat(T))': 2 * len(zs) * hh(T) / max(1, T) * 10,
                               'comb truncation scale': 2 * math.log(nmax) ** 2 * math.exp(-math.log(nmax) ** 2 / (2 * s * s))}
    return res, len(zs)


# ------------------------------------------------------------------ linear algebra helpers
def geig(W, Nm):
    W = 0.5 * (W + W.T)
    return eigh(W, Nm)


def compress_min(B, Nm, u):
    Z = null_space(u[None, :])
    Bz = Z.T @ B @ Z
    return float(eigh(0.5 * (Bz + Bz.T), Z.T @ Nm @ Z)[0][0])


def pole_multiple(B, P, Nm, M0, tol):
    """least c >= 0 with B + c P PSD (P = the total rank-one pole); inf if B < 0 on M0-perp."""
    if geig(B, Nm)[0][0] >= -tol:
        return 0.0
    if compress_min(B, Nm, M0) < -tol:
        return float('inf')
    lo, hi = 0.0, 1.0
    while geig(B + hi * P, Nm)[0][0] < -tol:
        lo, hi = hi, 2 * hi
        if hi > 1e8:
            return float('inf')
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if geig(B + mid * P, Nm)[0][0] < -tol: lo = mid
        else: hi = mid
    return hi


def sig(ev, tol):
    return (int(np.sum(ev > tol)), int(np.sum(ev < -tol)))


CONFIGS = {
    'base (W_0 + W_eta + W_etabar)': [],
    '+ (a) golden pair': ['a'],
    '+ (b) icosian photon line': ['b'],
    '+ (c) golden-census CM rows': ['c'],
    '+ (a)+(b)+(c)': ['a', 'b', 'c'],
}
for D in CMROWS:
    CONFIGS['+ (c) D=%d only' % D] = ['c%d' % D]


def rows_of(groups):
    rows = ['0', 'eta', 'etabar']
    for nm, o in OBJ.items():
        if o['group'] in groups or ('D' in o and 'c%d' % o['D'] in groups):
            rows.append(nm)
    return rows


def analyse(p, kind):
    N, ns, lam0, _ = jw.load_lambda(p)
    L = math.log(N)
    win = jw.Window(L, kind)
    Nm, M0 = win.Nm, win.M0
    Pole = win.pole
    x, wtg = np.polynomial.legendre.leggauss(jw.NTAU_GL)
    tau = 0.5 * TAU0 * (x + 1); wtg = 0.5 * TAU0 * wtg
    gh = win.ghat(tau)
    cosm = np.cos(np.outer(np.log(ns), tau))
    R = {}
    # base rows
    K108 = win.arch108()
    spec_rows = {'0': dict(cond=108.0, mus=[0.0, 1.0], pole=True, lam=lam0['0']),
                 'eta': dict(cond=108.0, mus=[0.0, 1.0], pole=False, lam=lam0['1']),
                 'etabar': dict(cond=108.0, mus=[0.0, 1.0], pole=False, lam=lam0['2'])}
    for nm, o in OBJ.items():
        lam = sum(lam_factor(f, N) for f in o['factors'])[2:N]
        spec_rows[nm] = dict(cond=o['cond'], mus=o['mus'], pole=o['pole'], lam=lam)
    for nm, s in spec_rows.items():
        K = K108 if s['cond'] == 108.0 else arch_general(win, s['cond'], s['mus'])
        C = win.comb(ns, s['lam'])
        kv = kern(s['cond'], s['mus'])(tau)
        Kn = (gh * (wtg * kv)) @ gh.T / np.pi
        Dv = (s['lam'] / np.sqrt(ns)) @ cosm
        Cn = (gh * (wtg * 2 * Dv)) @ gh.T / np.pi
        P = Pole if s['pole'] else 0 * Pole
        R[nm] = dict(W=P + K - C, NearB=P + Kn - Cn, NearA=P + Kn - C, FarB=(K - Kn) - (C - Cn), pole=s['pole'])
    gate = float(np.max(np.abs(arch_general(win, 108.0, [0.0, 1.0]) - K108)) / np.max(np.abs(K108)))
    res = {'p': p, 'N': N, 'L': L, 'kind': kind, 'M': win.M, 'pole_rayleigh_max (one pole)': float(geig(Pole, Nm)[0][-1]),
           'gate arch_general(108,[0,1]) vs arch108 (rel)': gate, 'per_row': {}, 'configs': {}}
    # per-row minima
    for nm, r in R.items():
        res['per_row'][nm] = {'W min': float(geig(r['W'], Nm)[0][0]), 'NearB min': float(geig(r['NearB'], Nm)[0][0]),
                              'NearA min': float(geig(r['NearA'], Nm)[0][0]), 'pole': r['pole']}
    # basis-free multiplier profile (collapsed m_r = k_r - 2 D_r on [0, tau0])
    tgrid = np.linspace(0, TAU0, 20001)
    cg = np.cos(np.outer(np.log(ns), tgrid))
    mprof = {nm: kern(s['cond'], s['mus'])(tgrid) - 2 * (s['lam'] / np.sqrt(ns)) @ cg for nm, s in spec_rows.items()}
    # deficit directions of the base: lowest eigenvectors of the base joint NearB and of 2 NearB_eta (Nm-normalized)
    base_rows = ['0', 'eta', 'etabar']
    vB = geig(sum(R[nm]['NearB'] for nm in base_rows), Nm)[1][:, 0]
    vE = geig(R['eta']['NearB'] + R['etabar']['NearB'], Nm)[1][:, 0]
    res['base deficit directions'] = {'base joint NearB lowest: value': float(vB @ sum(R[nm]['NearB'] for nm in base_rows) @ vB),
                                      'base joint NearB lowest: one pole 2(M0.v)^2': float(2 * (M0 @ vB) ** 2),
                                      '2NearB_eta lowest: value': float(vE @ (R['eta']['NearB'] + R['etabar']['NearB']) @ vE),
                                      '2NearB_eta lowest: one pole 2(M0.v)^2': float(2 * (M0 @ vE) ** 2)}
    res['row NearB on base deficit directions'] = {nm: {'on base joint lowest': float(vB @ R[nm]['NearB'] @ vB),
                                                        'on eta lowest': float(vE @ R[nm]['NearB'] @ vE),
                                                        'pole part on base joint lowest': float(2 * (M0 @ vB) ** 2) if R[nm]['pole'] else 0.0,
                                                        'pole part on eta lowest': float(2 * (M0 @ vE) ** 2) if R[nm]['pole'] else 0.0}
                                                   for nm in R}
    for cname, groups in CONFIGS.items():
        rows = rows_of(groups)
        tol = 3e-8 * max(1.0, len(rows) / 3.0)
        npole = sum(1 for nm in rows if R[nm]['pole'])
        Ptot = npole * Pole
        pf = [nm for nm in rows if not R[nm]['pole']]
        added_pf = [nm for nm in pf if nm not in ('eta', 'etabar')]
        Wj = sum(R[nm]['W'] for nm in rows)
        JB = sum(R[nm]['NearB'] for nm in rows)
        JA = sum(R[nm]['NearA'] for nm in rows)
        PFB = sum(R[nm]['NearB'] for nm in pf)
        PFA = sum(R[nm]['NearA'] for nm in pf)
        etaB = R['eta']['NearB'] + R['etabar']['NearB']
        c = {'rows': rows, 'n_rows': len(rows), 'n_pole_rows': npole,
             'total pole sup over span = npole * 2 M0^T N^-1 M0': npole * res['pole_rayleigh_max (one pole)']}
        ev = geig(Wj, Nm)[0]
        c['W_joint min'] = float(ev[0]); c['W_joint sig (+,-)'] = sig(ev, tol)
        c['W_joint pole-blind min (M0-perp)'] = compress_min(Wj, Nm, M0)
        for split, PF, J in (('B', PFB, JB), ('A', PFA, JA)):
            ev, V = geig(PF, Nm)
            v = V[:, 0]
            c['%s: pole-free near block min' % split] = float(ev[0])
            c['%s: pole-free near block #neg' % split] = int(np.sum(ev < -tol))
            c['%s: total pole on its lowest direction npole*2(M0.v)^2' % split] = float(npole * 2 * (M0 @ v) ** 2)
            c['%s: pole-free near + total pole, min' % split] = float(geig(PF + Ptot, Nm)[0][0])
            c['%s: pole multiple (of the total pole) needed for the pole-free block' % split] = pole_multiple(PF, Pole if npole == 0 else Ptot, Nm, M0, tol) if npole else pole_multiple(PF, Pole, Nm, M0, tol)
            if added_pf:
                APF = sum(R[nm]['Near' + split] for nm in added_pf)
                ev2 = geig(APF, Nm)[0]
                c['%s: added pole-free rows alone, near min [#neg]' % split] = [float(ev2[0]), int(np.sum(ev2 < -tol))]
            ev, V = geig(J, Nm)
            c['%s: joint near min' % split] = float(ev[0])
            c['%s: joint near #neg' % split] = int(np.sum(ev < -tol))
            c['%s: joint near pole-blind min (M0-perp)' % split] = compress_min(J, Nm, M0)
            c['%s: joint near without poles, min' % split] = float(geig(J - Ptot, Nm)[0][0])
            c['%s: total-pole multiple needed for the joint near block (actual = 1)' % split] = pole_multiple(J - Ptot, Ptot, Nm, M0, tol) if npole else None
        # reference: the eta near deficit alone against the total pole (split B)
        ev, V = geig(etaB, Nm)
        v = V[:, 0]
        c['ref B: 2NearB_eta min'] = float(ev[0])
        c['ref B: 2NearB_eta + total pole, min'] = float(geig(etaB + Ptot, Nm)[0][0])
        c['ref B: total pole on eta lowest direction'] = float(npole * 2 * (M0 @ v) ** 2)
        c['ref B: total-pole multiple needed for 2NearB_eta'] = pole_multiple(etaB, Ptot, Nm, M0, tol)
        mj = sum(mprof[nm] for nm in rows)
        neg = mj < 0
        dt = tgrid[1] - tgrid[0]
        c['multiplier joint: min, argmin'] = [float(mj.min()), float(tgrid[np.argmin(mj)])]
        c['multiplier joint: L|{m<0}|/(2pi) cells'] = float(L * np.sum(neg) * dt / (2 * np.pi))
        mpf = sum(mprof[nm] for nm in pf)
        c['multiplier pole-free: min, L|{m<0}|/(2pi)'] = [float(mpf.min()), float(L * np.sum(mpf < 0) * dt / (2 * np.pi))]
        added = [nm for nm in rows if nm not in base_rows]
        c['added rows NearB on base joint lowest dir (total, of which poles)'] = [
            float(sum(vB @ R[nm]['NearB'] @ vB for nm in added)) if added else 0.0,
            float(sum(2 * (M0 @ vB) ** 2 for nm in added if R[nm]['pole']))]
        c['added rows NearB on eta lowest dir (total, of which poles)'] = [
            float(sum(vE @ R[nm]['NearB'] @ vE for nm in added)) if added else 0.0,
            float(sum(2 * (M0 @ vE) ** 2 for nm in added if R[nm]['pole']))]
        res['configs'][cname] = c
    return res


def zero_side_gram(p, kind, name):
    o = OBJ[name]
    N, ns, _, _ = jw.load_lambda(p)
    win = jw.Window(math.log(N), kind)
    lam = sum(lam_factor(f, N) for f in o['factors'])[2:N]
    W = (win.pole if o['pole'] else 0) + arch_general(win, o['cond'], o['mus']) - win.comb(ns, lam)
    zs = []
    for z in o['zeros']:
        zs += LF['zeros'][z]
    gh = win.ghat(np.array(zs))
    Zs = 2 * gh @ gh.T + o['central'] * np.outer(win.ghat(np.array([0.0]))[:, 0], win.ghat(np.array([0.0]))[:, 0])
    return {'max|W - zero sum(<=T)|/max|W|': float(np.max(np.abs(W - Zs)) / np.max(np.abs(W))),
            'min eig zero-sum Gram': float(geig(Zs, win.Nm)[0][0]), 'min eig W': float(geig(W, win.Nm)[0][0]),
            'ghat max at T': float(np.max(np.abs(win.ghat(np.array([LF['TMAX']])))))}


if __name__ == '__main__':
    out = {'tau0': TAU0, 'objects': {k: {kk: vv for kk, vv in v.items()} for k, v in OBJ.items()}}
    # gates: generalized arch against joint_weil's arch108 / archzeta
    g = {}
    for p in LEVELS:
        N = jw.load_lambda(p)[0]
        win = jw.Window(math.log(N), 'thesis')
        g['arch108 N=%d' % N] = float(np.max(np.abs(arch_general(win, 108.0, [0.0, 1.0]) - win.arch108())) / np.max(np.abs(win.arch108())))
        g['archzeta N=%d' % N] = float(np.max(np.abs(arch_general(win, 1.0, [0.0]) - win.archzeta())) / np.max(np.abs(win.archzeta())))
    out['gate_arch'] = g
    print('gate arch_general vs joint_weil:', g)
    # explicit formula per object
    EF = {}
    for nm, o in OBJ.items():
        r, nz = ef_check(nm, o)
        EF[nm] = r
        print('EF %-18s zeros used %3d (+%d central): ' % (nm, nz, o['central']) +
              '  '.join('s=%s: %.12f vs %.12f diff %+.1e' % (k[6:], v['zero side'], v['pole + arch - comb'], v['diff']) for k, v in r.items()))
    out['explicit_formula'] = EF
    out['explicit_formula_max_abs_diff'] = max(abs(v['diff']) for r in EF.values() for v in r.values())
    print('max |EF diff| over objects and sigmas: %.2e' % out['explicit_formula_max_abs_diff'])
    ZG = {}
    for nm in OBJ:
        ZG[nm] = zero_side_gram(50021, 'thesis', nm)
    out['zero_side_gram_N463_thesis'] = ZG
    for nm, v in ZG.items():
        print('zero-side Gram N=463 %-18s %s' % (nm, v))
    out['levels'] = {}
    for kind in ('thesis', 'cosine'):
        for p in LEVELS:
            r = analyse(p, kind)
            out['levels']['%s_%d' % (kind, p)] = r
            print('=== p=%d N=%d L=%.4f basis=%s M=%d  pole (one) %.3f  gate %.1e' % (
                p, r['N'], r['L'], kind, r['M'], r['pole_rayleigh_max (one pole)'], r['gate arch_general(108,[0,1]) vs arch108 (rel)']))
            for nm, v in r['per_row'].items():
                print('   row %-18s W min %+.3e  NearB min %+.3e  NearA min %+.3e  pole %s' % (nm, v['W min'], v['NearB min'], v['NearA min'], v['pole']))
            for cn, c in r['configs'].items():
                print('  [%s]' % cn)
                for k, v in c.items():
                    if k != 'rows':
                        print('     %-75s %s' % (k, v))
    json.dump(out, open(os.path.join(HERE, 'pentagonal_weil.json'), 'w'), indent=1, default=float)
    print('saved pentagonal_weil.json')
