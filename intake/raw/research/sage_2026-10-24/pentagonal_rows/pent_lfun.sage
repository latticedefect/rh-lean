# pent_lfun.sage -- the L-function inputs of the pentagonal-row test (2026-10-24)
# For every object added to the joint Weil window form:
#  (a) the golden pair f6, f6^sigma in S_2(Gamma0(167)), Hecke field Q(sqrt5) (a_2 a root of x^2 + x - 1):
#      Sage Newforms(167, 2), the 2-dimensional orbit; both real embeddings; arithmetic normalization
#      Lambda(s) = 167^{s/2} Gamma_C(s) L(f, s) = eps Lambda(2 - s); the joint form uses L(f, s + 1/2)
#      (critical line Re s = 1/2, Gamma_C(s + 1/2) = Gamma_R(s + 1/2) Gamma_R(s + 3/2), conductor 167).
#  (b) the icosian photon line zeta_{Q(sqrt5)} = zeta * L(chi_5): conductor 5, Gamma_R(s)^2, simple pole at s = 1.
#  (c) the golden-census CM discriminants of receipt 141 (11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census:
#      Heegner D for level 167, one per rung class: -15 (phi), -43 (phi^-1), -120 (sqrt5), -163 (2)).
#      Cl(D) is 2-torsion for all four, so every class-group character is a genus character and
#      L(s, chi) = L(chi_{d1}, s) L(chi_{d2}, s), D = d1 d2 (d1 = 1: the trivial character, zeta_K, with the pole).
#      Checked: class-group-character coefficients (1/w) sum_Q chi(Q) r_Q(n) over the reduced forms = the product's.
# Checks: Dokchitser functional-equation residual of every object (target <= 1e-12); zeros 1/2 + i gamma (resp. 1 + i gamma
# for f) of every primitive factor up to TMAX (Hardy Z / Im Lambda sign changes + 45 bisections at PREC bits).
# Output: pent_lfun.json (checks, zeros), pent_lambda.npz (normalized von Mangoldt arrays Lambda(n), n <= NL, per factor).
# Usage: sage pent_lfun.sage [TMAX=40]
import sys, os, json, time
import numpy as np
import mpmath
TMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 40.0
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
NC = 30000      # q-expansion / Dirichlet coefficients
NL = 20000      # von Mangoldt arrays saved
PREC = 192
STEP = 0.02
t0 = time.time()
def is_fundamental_discriminant(d):
    d = ZZ(d)
    return d != 1 and d != 0 and fundamental_discriminant(d) == d
def say(*a):
    print('[%6.1fs]' % (time.time() - t0), *a, flush=True)
out = {'TMAX': TMAX, 'NL': NL, 'PREC': PREC, 'STEP': STEP}
LAM = {}

# ------------------------------------------------------------------ (a) the golden pair
NF = Newforms(Gamma0(167), 2, names='a')
gold = [g for g in NF if g.hecke_eigenvalue_field().degree() == 2]
assert len(gold) == 1
f6 = gold[0]
Kf = f6.hecke_eigenvalue_field()
xx = polygen(QQ, 'x')
out['f6'] = {'hecke_field_poly': str(Kf.defining_polynomial()), 'a2': str(f6[2]),
             'a2_root_of_x^2+x-1': bool((xx ** 2 + xx - 1)(f6[2]) == 0),
             'orbit_dims': [int(g.hecke_eigenvalue_field().degree()) for g in NF],
             'a_167': str(f6[167])}
qe = f6.q_expansion(NC + 1)
RF = RealField(PREC)
embs = sorted(Kf.embeddings(RR), key=lambda e: e(Kf.gen()))
embsH = sorted(Kf.embeddings(RF), key=lambda e: e(Kf.gen()))
names_f = ['f6_s1', 'f6_s2']
an_f = {}
for nm, e in zip(names_f, embs):
    an_f[nm] = [0.0] + [float(e(qe[n])) for n in range(1, NC + 1)]
an_fH = {nm: [RF(0)] + [e(qe[n]) for n in range(1, 4000)] for nm, e in zip(names_f, embsH)}
out['f6']['embeddings_a2'] = [float(e(Kf.gen())) for e in embs]
out['f6']['first_coeffs'] = {nm: an_f[nm][1:12] for nm in names_f}
say('f6: field', Kf.defining_polynomial(), 'a2 ->', out['f6']['embeddings_a2'], 'a167 =', f6[167])

def lam_modular(an, N, level):
    """normalized von Mangoldt of L(f, s + 1/2): Lambda(p^k) = (alpha^k + beta^k) log p, alpha + beta = a_p / sqrt p,
    alpha beta = 1 (p not dividing level), = 0 (p | level: alpha = a_p / sqrt p)."""
    L = np.zeros(N + 1)
    for p in prime_range(2, N + 1):
        t = an[p] / float(sqrt(p)); lp = float(log(p))
        if level % p == 0:
            k = 1
            while p ** k <= N:
                L[p ** k] = t ** k * lp; k += 1
        else:
            s0, s1 = 2.0, t; k = 1
            while p ** k <= N:
                L[p ** k] = s1 * lp
                s0, s1 = s1, t * s1 - s0; k += 1
    return L
for nm in names_f:
    LAM[nm] = lam_modular(an_f[nm], NL, 167)
# check: Lambda from the Dirichlet series directly (log-derivative recursion) for n <= 3000
def lam_from_series(a, N):
    """-L'/L = sum Lambda(n) n^-s from a(n) (a(1) = 1): Lambda * a = a log  (Dirichlet convolution)."""
    Lm = [0.0] * (N + 1)
    for n in range(2, N + 1):
        s = a[n] * float(log(n))
        for d in divisors(n)[:-1]:
            if d > 1:
                s -= Lm[d] * a[n // d]
        Lm[n] = s
    return np.array(Lm)
for nm in names_f:
    anorm = [0.0] + [an_f[nm][n] / float(sqrt(n)) for n in range(1, 3001)]
    out['f6']['Lambda recursion vs Satake, max|dev| n<=3000 ' + nm] = float(np.max(np.abs(lam_from_series(anorm, 3000) - LAM[nm][:3001])))

# ------------------------------------------------------------------ Dirichlet characters
def chi_list(d, N):
    return [0] + [kronecker_symbol(d, n) for n in range(1, N + 1)]
def lam_dirichlet(d, N):
    L = np.zeros(N + 1)
    for p in prime_range(2, N + 1):
        c = kronecker_symbol(d, p); lp = float(log(p)); k = 1
        while p ** k <= N:
            L[p ** k] = (c ** k) * lp; k += 1
    return L
DS = [5, -3, -15, 40, -24, 8, -120, -43, -163]
for d in DS:
    assert is_fundamental_discriminant(d)
    LAM['chi_%d' % d] = lam_dirichlet(d, NL)
LAM['zeta'] = lam_dirichlet(1, NL)

# ------------------------------------------------------------------ (c) genus characters
CM = {}
for D in [-15, -43, -120, -163]:
    Kq = QuadraticField(D)
    inv = Kq.class_group().invariants()
    h = Kq.class_number()
    forms = BinaryQF_reduced_representatives(D, primitive_only=True)
    # factorizations D = d1 d2 into fundamental discriminants (unordered, d1 = 1 included), as genus characters
    pr = []
    for d1 in divisors(abs(D)):
        for s1 in (1, -1):
            dd1 = s1 * d1
            if dd1 == 1 or is_fundamental_discriminant(dd1):
                if D % dd1 == 0:
                    dd2 = D // dd1
                    if dd2 == 1 or is_fundamental_discriminant(dd2):
                        key = tuple(sorted((dd1, dd2)))
                        if key not in pr:
                            pr.append(key)
    w = 2
    NCH = 1500
    # r_Q(n) for each reduced form
    def rQ(Q, N):
        a, b, c = int(Q[0]), int(Q[1]), int(Q[2])
        r = [0] * (N + 1)
        Y = int(sqrt(4.0 * a * N / abs(D))) + 1
        for y in range(-Y, Y + 1):
            X = int(sqrt(float(N) / a)) + abs(b * y) // (2 * a) + 2
            for x in range(-X, X + 1):
                v = a * x * x + b * x * y + c * y * y
                if 0 < v <= N:
                    r[v] += 1
        return r
    rq = [rQ(Q, NCH) for Q in forms]
    rows = []
    for (d1, d2) in pr:
        # genus character value on a form: chi_{d1}(m) for m represented, coprime to d1 (or chi_{d2} for m coprime to d2)
        vals = []
        for Q, r in zip(forms, rq):
            v = None
            for m in range(1, NCH + 1):
                if r[m] > 0:
                    if gcd(m, d1) == 1:
                        v = kronecker_symbol(d1, m); break
                    if gcd(m, d2) == 1:
                        v = kronecker_symbol(d2, m); break
            vals.append(v)
        acl = [0] + [sum(vals[i] * rq[i][n] for i in range(len(forms))) / w for n in range(1, NCH + 1)]
        c1 = chi_list(d1, NCH); c2 = chi_list(d2, NCH)
        aprod = [0] + [sum(c1[dd] * c2[n // dd] for dd in divisors(n)) for n in range(1, NCH + 1)]
        rows.append({'d1': int(d1), 'd2': int(d2), 'chi_on_forms': [int(v) for v in vals],
                     'classgroup_char_L == L(chi_d1)L(chi_d2), n<=%d' % NCH: bool(acl == aprod),
                     'pole': bool(d1 == 1 or d2 == 1)})
    CM[str(D)] = {'h': int(h), 'Cl_invariants': [int(i) for i in inv], 'forms': [str(Q) for Q in forms], 'rows': rows,
                  'every_character_genus': bool(all(i == 2 for i in inv))}
    say('D = %d: h = %d, Cl = %s, rows %s' % (D, h, inv, [(r['d1'], r['d2'], r['classgroup_char_L == L(chi_d1)L(chi_d2), n<=%d' % NCH]) for r in rows]))
out['CM'] = CM

# ------------------------------------------------------------------ functional equations (Dokchitser)
set_verbose(-2)
def dok(cond, gV, weight, eps, coeffs, poles=None, prec=53):
    L = Dokchitser(conductor=cond, gammaV=gV, weight=weight, eps=eps, poles=poles if poles else [], prec=prec)
    M = L.num_coeffs()
    assert M <= len(coeffs) - 1, (M, len(coeffs))
    L.init_coeffs([coeffs[n] for n in range(1, M + 1)])
    return L, M
def conv(a, b, N):
    return [0] + [sum(a[dd] * b[n // dd] for dd in divisors(n)) for n in range(1, N + 1)]
NDIR = 6000
FE = {}
for nm in names_f:
    for eps in (-1, 1):
        L, M = dok(167, [0, 1], 2, eps, an_f[nm])
        FE['%s cond 167 Gamma_C(s) w2 eps %+d' % (nm, eps)] = float(abs(L.check_functional_equation()))
    L, M = dok(166, [0, 1], 2, -1, an_f[nm])
    FE['%s cond 166 (contrast)' % nm] = float(abs(L.check_functional_equation()))
z1 = [1] * (NDIR + 1)
c5 = chi_list(5, NDIR)
zK5 = conv(z1, c5, NDIR)
L, M = dok(5, [0, 0], 1, 1, zK5, poles=[1]); FE['zeta_Q(sqrt5) cond 5 Gamma_R^2 pole at 1'] = float(abs(L.check_functional_equation()))
L, M = dok(1, [0, 0], 1, 1, zK5, poles=[1]); FE['zeta_Q(sqrt5) cond 1 (contrast)'] = float(abs(L.check_functional_equation()))
for d in DS:
    L, M = dok(abs(d), [0] if d > 0 else [1], 1, 1, chi_list(d, NDIR))
    FE['L(chi_%d) cond %d gammaV %s' % (d, abs(d), [0] if d > 0 else [1])] = float(abs(L.check_functional_equation()))
for D in CM:
    for r in CM[D]['rows']:
        a = conv(chi_list(r['d1'], NDIR), chi_list(r['d2'], NDIR), NDIR)
        L, M = dok(abs(int(D)), [0, 1], 1, 1, a, poles=[1] if r['pole'] else None)
        FE['D=%s row L(chi_%d)L(chi_%d) cond %d Gamma_C(s)%s' % (D, r['d1'], r['d2'], abs(int(D)), ' pole at 1' if r['pole'] else '')] = float(abs(L.check_functional_equation()))
out['functional_equation_residual'] = FE
for k, v in FE.items():
    say('FE %-70s %.2e' % (k, v))

# ------------------------------------------------------------------ zeros
def hardy_zeros(L, cond, gV, tmax, center, eps, step=STEP):
    CF = ComplexField(PREC)
    def Lam(t):
        s = CF(center, t)
        g = CF(cond) ** (s / 2)
        for mu in gV:
            g *= CF(pi) ** (-(s + mu) / 2) * ((s + mu) / 2).gamma()
        return g * CF(L(s))
    part = (lambda z: z.real()) if eps == 1 else (lambda z: z.imag())
    other = (lambda z: z.imag()) if eps == 1 else (lambda z: z.real())
    ts = [step * k for k in range(1, int(tmax / step) + 2)]
    vals = [Lam(t) for t in ts]
    maxim = max(abs(other(v)) / max(abs(v), 1e-300) for v in vals)
    zs = []
    for k in range(len(ts) - 1):
        a, bb = part(vals[k]), part(vals[k + 1])
        if a * bb < 0:
            lo, hi, flo = ts[k], ts[k + 1], a
            for _ in range(45):
                mid = (lo + hi) / 2; fm = part(Lam(mid))
                if fm * flo <= 0: hi = mid
                else: lo, flo = mid, fm
            zs.append(float((lo + hi) / 2))
    return [z for z in zs if z <= tmax], float(maxim), Lam
ZER = {}
ZINFO = {}
for nm in names_f:
    cH = an_fH[nm]
    L = Dokchitser(conductor=167, gammaV=[0, 1], weight=2, eps=-1, prec=PREC)
    M = L.num_coeffs()
    assert M < 4000, M
    L.init_coeffs([cH[n] for n in range(1, M + 1)])
    fe = float(abs(L.check_functional_equation()))
    zs, im, Lam = hardy_zeros(L, 167, [0, 1], TMAX, 1, -1)
    L1 = CDF(L(1)); dL1 = CDF(L.derivative(1, 1))
    ZER[nm] = zs
    ZINFO[nm] = {'FE at prec %d' % PREC: fe, 'num_coeffs': int(M), 'zeros in (0,TMAX]': len(zs), 'max |Re Lambda|/|Lambda| on line': im,
                 'L(f,1)': abs(L1), "L'(f,1)": float(dL1.real()), 'central zero order (L(1)=0, L\'(1)!=0)': 1 if abs(L1) < 1e-30 and abs(dL1) > 1e-3 else None}
    say('%s: FE %.1e, M = %d, %d zeros in (0,%g] (+ central zero), L(1) = %.1e, L\'(1) = %.12f, first %s' % (
        nm, fe, M, len(zs), TMAX, abs(L1), float(dL1.real()), ['%.10f' % z for z in zs[:5]]))
for d in DS:
    gV = [0] if d > 0 else [1]
    L = Dokchitser(conductor=abs(d), gammaV=gV, weight=1, eps=1, prec=PREC)
    M = L.num_coeffs()
    L.init_coeffs(chi_list(d, M)[1:M + 1])
    fe = float(abs(L.check_functional_equation()))
    zs, im, Lam = hardy_zeros(L, abs(d), gV, TMAX, 1 / 2, 1)
    L12 = CDF(L(0.5))
    ZER['chi_%d' % d] = zs
    ZINFO['chi_%d' % d] = {'FE at prec %d' % PREC: fe, 'num_coeffs': int(M), 'zeros in (0,TMAX]': len(zs),
                           'max |Im Lambda|/|Lambda| on line': im, 'L(1/2)': float(L12.real())}
    say('L(chi_%d): FE %.1e, %d zeros, L(1/2) = %.6f, first %s' % (d, fe, len(zs), float(L12.real()), ['%.10f' % z for z in zs[:3]]))
mpmath.mp.dps = 25
zz = []; k = 1
while True:
    g = float(mpmath.zetazero(k).imag)
    if g > TMAX: break
    zz.append(g); k += 1
ZER['zeta'] = zz
out['zeros'] = ZER
out['zero_info'] = ZINFO
json.dump(out, open(os.path.join(HERE, 'pent_lfun.json'), 'w'), indent=1, default=lambda o: float(o))
np.savez_compressed(os.path.join(HERE, 'pent_lambda.npz'), **{k: v for k, v in LAM.items()})
say('saved pent_lfun.json, pent_lambda.npz')
