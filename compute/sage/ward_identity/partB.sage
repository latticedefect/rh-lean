# partB.sage -- (a) Ward centering vs mass shift vs multiplicative centering on a cusp eigenvector (control) and the photon;
# (c) the CM(-108) trivial row vs 6 * coeff(L(eta0) E) on the window, its photon component, E as a cusp local factor?
# Usage: sage partB.sage p
import sys, time, json
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1])
HG = '/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_hecke_generator/'
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
out = {'p': p}
d = np.load(HG + 'level_%d.npz' % p)
H = int(d['H']); u = [ZZ(round(x)) for x in d['u']]; primes = [int(q) for q in d['primes']]
Bq = {q: matrix(ZZ, H, H, [ZZ(round(x)) for x in d['B%d' % q].flatten()]) for q in primes}
W = matrix(ZZ, H, H)
for a, b in enumerate(d['Wperm']): W[int(b), int(a)] = 1
CM = [int(x) for x in d['CM']]
one = vector(ZZ, [1] * H)
mass = sum(QQ(1) / x for x in u); assert mass == QQ(p - 1) / 24
def sig_p(n):
    m = n
    while m % p == 0: m //= p
    return sigma(m, 1)
# ---------------- (a) on a cusp eigenvector: pick an irreducible factor of charpoly(B_2) of smallest degree, multiplicity 1
x = polygen(QQ, 'x')
cp = Bq[2].charpoly(); fac = cp.factor()
log("charpoly B_2 factor degrees:", [(g.degree(), e) for g, e in fac])
cands = sorted([(g.degree(), g) for g, e in fac if e == 1 and g != x - 3], key=lambda t: t[0])
deg, g = cands[0]
if deg == 1:
    K = QQ; a2 = -g[0]
else:
    K = NumberField(g, 'a'); a2 = K.gen()
log("control eigenform: factor", g, "over", K)
out['control factor'] = str(g)
f = (Bq[2].change_ring(K) - a2).right_kernel().basis()[0]
af = {}
for q in primes:
    v = Bq[q].change_ring(K) * f
    i0 = [i for i in range(H) if f[i] != 0][0]; lamq = v[i0] / f[i0]
    assert v == lamq * f, q
    af[q] = lamq
wf = (W.change_ring(K) * f); i0 = [i for i in range(H) if f[i] != 0][0]; eps = wf[i0] / f[i0]; assert wf == eps * f
af[p] = eps
log("a_f(q) for q<=13:", [(q, af[q]) for q in primes[:6]], " W f =", eps, "f")
# Eichler-orthogonality to the photon (it is a cusp vector)
ipf = sum(f[i] / u[i] for i in range(H)); out['<1, f> == 0'] = bool(ipf == 0); log("<1,f>_Eichler = 0:", ipf == 0)
R.<X> = PowerSeriesRing(K, default_prec=8)
def local_coeffs(ser, k): return [ser[i] for i in range(k + 1)]
rows = []
summary = {'additive == mass shift (l+1)': [], 'additive == multiplicative': [], 'mass shift == multiplicative': []}
for l in [q for q in primes if q <= 13]:
    a = af[l]
    sigl = [sigma(l ** k, 1) for k in range(4)]
    loc_f = 1 / (1 - a * X + l * X ** 2)
    add = [loc_f[k] - sigl[k] for k in range(4)]                    # additive centering at the prime powers
    shift = local_coeffs(1 / (1 - (a - (l + 1)) * X + l * X ** 2), 3)  # per-prime mass shift mu = -(l+1)
    shift3 = local_coeffs(1 / (1 - (a - 3) * X + l * X ** 2), 3)       # mu = -3 at every l
    mult = local_coeffs((1 - X) * (1 - l * X) / (1 - a * X + l * X ** 2), 3)  # L(f)/zeta zeta(s-1), local
    rows.append({'l': l, 'a_f(l)': str(a), 'additive [1,l,l^2,l^3]': [str(c) for c in add],
                 'mass shift -(l+1)': [str(c) for c in shift], 'mass shift -3': [str(c) for c in shift3],
                 'multiplicative': [str(c) for c in mult]})
    summary['additive == mass shift (l+1)'].append([bool(add[k] == shift[k]) for k in range(4)])
    summary['additive == multiplicative'].append([bool(add[k] == mult[k]) for k in range(4)])
    summary['mass shift == multiplicative'].append([bool(shift[k] == mult[k]) for k in range(4)])
out['control local table'] = rows; out['agreement by power k=0..3 (rows l=2,3,5,..)'] = summary
log("agreement [k=0,1,2,3] additive vs shift:", summary['additive == mass shift (l+1)'][:3])
log("agreement additive vs multiplicative:", summary['additive == multiplicative'][:3])
log("agreement shift vs multiplicative:", summary['mass shift == multiplicative'][:3])
# multiplicativity of the additive centering on f: c(6) vs c(2)c(3)
def af_n(n):
    r = K(1)
    for (q, e) in factor(n):
        if q == p: r *= af[p] ** e; continue
        a = af[q]; s0, s1 = K(1), a
        for _ in range(e - 1): s0, s1 = s1, a * s1 - q * s0
        r *= (s1 if e >= 1 else s0)
    return r
c = lambda n: af_n(n) - sig_p(n)
out['additive centred c(1)'] = str(c(1)); out['c(6) - c(2)c(3)'] = str(c(6) - c(2) * c(3))
log("additive-centred control: c(1) =", c(1), "; c(6) - c(2)c(3) =", c(6) - c(2) * c(3))
# photon through the same three: additive -> 0 identically; shift -> 1 + l X^2; multiplicative -> 1
ph = []
for l in [2, 3, 5, 7]:
    Rq.<Y> = PowerSeriesRing(QQ, default_prec=6)
    ph.append((l, str((1 - (l + 1 - (l + 1)) * Y + l * Y ** 2)), str(Rq((1 - Y) * (1 - l * Y) / ((1 - Y) * (1 - l * Y))))))
out['photon: (l, shifted pencil, multiplicative)'] = ph
# ---------------- (c) the CM(-108) trivial row
N = p // 108
def rowvec_n(n, xrow):
    for (q, e) in factor(n):
        if q == p:
            for _ in range(e): xrow = xrow * W
            continue
        y0, y1 = xrow, xrow * Bq[q]
        for _ in range(e - 1): y0, y1 = y1, y1 * Bq[q] - q * y0
        xrow = y1
    return xrow
P = vector(ZZ, [1 if i in CM else 0 for i in range(H)])
Ut = vector(ZZ, u)
nmaxE = min(3 * max(N, 1) + 3, 120)
nsE = [n for n in range(1, nmaxE + 1) if all(q in primes or q == p for q, _ in factor(n))] if nmaxE > 1 else [1]
G0 = {}
for n in nsE:
    rv = rowvec_n(n, P) if n > 1 else P
    G0[n] = sum(rv[j] * u[j] * P[j] for j in range(H))
def chi(dd): return kronecker(-3, dd)
def rr(n): return sum(chi(dd) for dd in divisors(n))
Ec = {1: 1, 3: -1, 9: 3, 4: 2, 12: -2, 36: 6}
def bcoef(n): return sum(rr(n // m) * c for m, c in Ec.items() if n % m == 0)
# representation numbers of the three forms of disc -108 (independent check of b)
forms = [(1, 0, 27), (4, 2, 7), (4, -2, 7)]
def rep(Q, n):
    A, Bb, C = Q; cnt = 0; Mx = isqrt(4 * C * n // (4 * A * C - Bb * Bb)) + 2
    for yy in range(-Mx, Mx + 1):
        for xx in range(-isqrt(n) - Mx, isqrt(n) + Mx + 1):
            if A * xx * xx + Bb * xx * yy + C * yy * yy == n: cnt += 1
    return cnt
bchk = all(2 * bcoef(n) == sum(rep(Q, n) for Q in forms) for n in range(1, 60))
out['b(n) == (1/2) sum_c r_c(n), n<60'] = bool(bchk); log("b = coeff of L(eta0)E equals (1/2) sum of rep numbers of disc -108 forms (n<60):", bchk)
wph = QQ(9) / mass
out['w_ph'] = str(wph); out['w_ph == 216/(p-1)'] = bool(wph == QQ(216) / (p - 1))
tabE = []
for n in nsE:
    tabE.append((n, int(G0[n]), int(6 * bcoef(n)), str(wph * sig_p(n)), str(G0[n] - wph * sig_p(n)), n < max(N, 1) + (1 if N == 0 else 0)))
win_ok = all(G0[n] == 6 * bcoef(n) for n in nsE if n < N) if N > 1 else (G0[1] == 6)
first_off = next((n for n in nsE if G0[n] != 6 * bcoef(n)), None)
out['window N = p//108'] = N; out['G0(n) == 6 b(n) for n < N'] = bool(win_ok); out['first n with G0 != 6b'] = first_off
cent_ok = any(G0[n] - wph * sig_p(n) == 6 * bcoef(n) for n in nsE)
out['Ward-centred row G0 - w_ph sigma1 == 6b at any tested n'] = bool(cent_ok)
out['table E (n, G0, 6b, w_ph sigma1, G0 - w_ph sigma1, in window)'] = tabE
log("window N =", N, "; G0 = 6b on window:", win_ok, "; first n with G0 != 6b:", first_off, "; w_ph =", wph,
    "; centred row equals 6b anywhere:", cent_ok)
# is E a cusp local factor here? joint eigenspace of B_2 = 0 and B_3 = 1 (a_f(2)=0, a_f(3)=1)
Jk = (Bq[2].stack(Bq[3] - 1)).right_kernel().dimension()
out['dim{v: B_2 v = 0, B_3 v = v}'] = int(Jk); log("dim of joint eigenspace a(2)=0, a(3)=1 (E_2 E_3 as a cusp local factor):", Jk)
json.dump(out, open('partB_%d.json' % p, 'w'), indent=1, default=str)
log("saved")
