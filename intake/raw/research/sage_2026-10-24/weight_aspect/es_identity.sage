# es_identity.sage -- item (1) of K3 (weight aspect), 2026-10-24.
# (a) Symbolic: the Eichler-Selberg elliptic weight p_k(t, n) = (rho^{k-1} - rhobar^{k-1})/(rho - rhobar),
#     rho + rhobar = t, rho rhobar = n, has generating function  sum_{k>=2} p_k(t,n) x^{k-2} = 1/(1 - t x + n x^2),
#     i.e. 1/pencil with (t, n) = (lambda, q) of WilsonPencil (pencil(l, z) = 1 - l z + 2 z^2 at q = 2).
# (b) Numerical: Cohen's form of the Eichler-Selberg trace formula on S_k(Gamma0(N)), trivial character
#     (Cohen 1977; Cohen-Stromberg, Modular Forms: A Classical Approach, Thm 12.4.11), against
#     CuspForms(Gamma0(p), k).hecke_matrix(n).trace(), p in {11, 23, 167}, k in {2, 4, 6, 8}, 1 <= n <= 20.
# Usage: sage es_identity.sage     -> es_identity.json, stdout (log)
import json, time, os, sys
sys.stdout.reconfigure(line_buffering=True)
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
t0 = time.time()
out = {}

# ---------------------------------------------------------------- (a) symbolic identity
R.<t, n> = QQ[]
KMAX = 60
PS.<x> = PowerSeriesRing(R, default_prec=KMAX + 2)
G = 1 / (1 - t * x + n * x ** 2)
coef = G.padded_list(KMAX)
# p_k by the three-term (Hecke) recursion p_1 = 0, p_2 = 1, p_{k+1} = t p_k - n p_{k-1}
pk = {1: R(0), 2: R(1)}
for k in range(2, KMAX + 1):
    pk[k + 1] = t * pk[k] - n * pk[k - 1]
ok_gen = all(coef[k - 2] == pk[k] for k in range(2, KMAX + 1))
# closed form in Frac(R)[rho]/(rho^2 - t rho + n), rhobar = t - rho
F = R.fraction_field()
S.<r> = F[]
Q.<rho> = S.quotient(r ** 2 - t * r + n)
rhob = t - rho
ok_closed = all(rho ** (k - 1) - rhob ** (k - 1) == pk[k] * (rho - rhob) for k in range(2, KMAX + 1))
# the explicit Gegenbauer sum p_k = sum_j (-1)^j binom(k-2-j, j) t^{k-2-2j} n^j  (= n^{(k-2)/2} U_{k-2}(t / 2 sqrt n))
ok_geg = all(sum((-1) ** j * binomial(k - 2 - j, j) * t ** (k - 2 - 2 * j) * n ** j for j in range((k - 2) // 2 + 1)) == pk[k]
             for k in range(2, KMAX + 1))
# Chebyshev form, symbolic in SR for k <= 24
tt, nn = var('tt nn')
ok_cheb = all(bool((nn ** ((k - 2) / 2) * chebyshev_U(k - 2, tt / (2 * sqrt(nn)))).expand().simplify_full()
                   == pk[k](t=tt, n=nn)) for k in range(2, 25))
# the formal identity for all k: (1 - t x + n x^2) * sum p_k x^{k-2} = p_2 + (p_3 - t p_2) x + sum_k (p_k - t p_{k-1} + n p_{k-2}) x^{k-2}
# = 1, since p_2 = 1, p_3 = t, and the recursion; checked here as a truncated product
prod_trunc = (1 - t * x + n * x ** 2) * sum(pk[k] * x ** (k - 2) for k in range(2, KMAX + 2))
ok_prod = (prod_trunc.truncate(KMAX) == 1)
# WilsonPencil: pencil(l, z) = 1 - l z + 2 z^2 is the denominator at (t, n) = (l, 2)
l, z = var('l z')
pencil = 1 - l * z + 2 * z ** 2
# direct statement: 1/(1 - l z + 2 z^2) series coefficients = p_k(l, 2)
ser = (1 / pencil).series(z, 16)
ok_pencil = all(bool((ser.coefficient(z, k - 2) - pk[k](t=l, n=2)).expand() == 0) for k in range(2, 17))
# metric: det M_l = (4q - l^2)/4 > 0  <=>  t^2 < 4n (the elliptic range) <=> rho, rhobar complex conjugate, |rho| = sqrt n
out['symbolic'] = {
    'KMAX': KMAX,
    'generating function 1/(1 - t x + n x^2) coefficients == p_k (recursion), k <= KMAX': bool(ok_gen),
    'p_k == (rho^{k-1} - rhobar^{k-1})/(rho - rhobar) in Q(t,n)[rho]/(rho^2 - t rho + n), k <= KMAX': bool(ok_closed),
    'p_k == Gegenbauer sum sum_j (-1)^j C(k-2-j, j) t^{k-2-2j} n^j, k <= KMAX': bool(ok_geg),
    'p_k == n^{(k-2)/2} U_{k-2}(t/(2 sqrt n)) (SR), k <= 24': bool(ok_cheb),
    '(1 - t x + n x^2) * sum_{k=2}^{KMAX+1} p_k x^{k-2} == 1 mod x^KMAX': bool(ok_prod),
    '1/pencil(l, z) = 1/(1 - l z + 2 z^2) series coefficient of z^{k-2} == p_k(l, 2), k <= 16': bool(ok_pencil),
    'p_k, k = 2..8': {str(k): str(pk[k]) for k in range(2, 9)},
}
print('(a) symbolic identity:')
for kk, v in out['symbolic'].items():
    print('   %-110s %s' % (kk, v))

# ---------------------------------------------------------------- (b) Eichler-Selberg (Cohen) for Gamma0(N), trivial character
def psiN(N):
    return N * prod(1 + QQ(1) / q for q in prime_divisors(N))

def hw(D):
    """weighted class number h(D)/(w(D)/2) of the order of discriminant D < 0."""
    D = ZZ(D)
    if D == -3: return QQ(1) / 3
    if D == -4: return QQ(1) / 2
    return QQ(BinaryQF_reduced_representatives(D, primitive_only=True).__len__())

def chi0(x, N):
    return 1 if gcd(x, N) == 1 else 0

def pk_num(k, tv, nv):
    a, b = ZZ(0), ZZ(1)     # p_1, p_2
    if k == 2: return b
    for _ in range(k - 2):
        a, b = b, tv * b - nv * a
    return b

def A1(N, k, nv):
    if not ZZ(nv).is_square(): return QQ(0)
    s = ZZ(nv).isqrt()
    return QQ(nv) ** (k // 2 - 1) * chi0(s, N) * QQ(k - 1) / 12 * psiN(N)

def mu(N, tv, f, nv):
    Nf = gcd(N, f)
    cnt = sum(chi0(xv, N) for xv in range(N) if (xv * xv - tv * xv + nv) % (N * Nf) == 0)
    return psiN(N) / psiN(N // Nf) * cnt

def A2(N, k, nv, detail=None):
    tot = QQ(0)
    tmax = ZZ(4 * nv).isqrt()
    for tv in range(-tmax, tmax + 1):
        D = tv * tv - 4 * nv
        if D >= 0: continue
        inner = QQ(0)
        for f in ZZ(abs(D)).divisors():
            if D % (f * f) != 0: continue
            d = D // (f * f)
            if d % 4 not in (0, 1): continue
            inner += hw(d) * mu(N, tv, f, nv)
        tot += pk_num(k, tv, nv) * inner
    return -tot / 2

def A3(N, k, nv):
    tot = QQ(0)
    for d in ZZ(nv).divisors():
        e = nv // d
        s = QQ(0)
        for tau in ZZ(N).divisors():
            g = gcd(tau, N // tau)
            if (e - d) % g != 0: continue
            y = crt([d % tau, e % (N // tau)], [tau, N // tau]) if g == 1 else None
            if y is None:
                # g > 1 (not needed for squarefree N); solve y = d mod tau, y = e mod N/tau
                ys = [yy for yy in range(N) if (yy - d) % tau == 0 and (yy - e) % (N // tau) == 0]
                y = ys[0]
            s += euler_phi(g) * chi0(y, N)
        tot += min(d, e) ** (k - 1) * s
    return -tot / 2

def A4(N, k, nv):
    if k != 2: return QQ(0)
    return QQ(sum(tv for tv in ZZ(nv).divisors() if gcd(N, nv // tv) == 1))

def trace_ES(N, k, nv):
    a1, a2, a3, a4 = A1(N, k, nv), A2(N, k, nv), A3(N, k, nv), A4(N, k, nv)
    return a1 + a2 + a3 + a4, (a1, a2, a3, a4)

rows = []
allok = True
NMAX_ES = 20
for p in (11, 23, 167):
    for k in (2, 4, 6, 8):
        te = time.time()
        Sk = CuspForms(Gamma0(p), k)
        d = Sk.dimension()
        tr_sage = []
        for nv in range(1, NMAX_ES + 1):
            tr_sage.append(ZZ(Sk.hecke_matrix(nv).trace()))
        ts = time.time() - te
        te = time.time()
        tr_es, parts = [], []
        for nv in range(1, NMAX_ES + 1):
            tr, pa = trace_ES(p, k, nv)
            tr_es.append(tr); parts.append([str(v) for v in pa])
        tes = time.time() - te
        mism = [nv for nv in range(1, NMAX_ES + 1) if tr_es[nv - 1] != tr_sage[nv - 1]]
        allok = allok and not mism
        rows.append({'p': p, 'k': k, 'dim': int(d), 'traces_sage': [int(v) for v in tr_sage],
                     'traces_ES': [str(v) for v in tr_es], 'mismatch_n': mism,
                     'parts n=1..20 (A1,A2,A3,A4)': parts, 'sec_sage': ts, 'sec_ES': tes})
        print('(b) p=%3d k=%d dim=%3d  ES == Sage for n=1..%d: %s  (mismatch at %s)  Tr T_2 = %s, Tr T_20 = %s  [%.1fs sage, %.1fs ES]'
              % (p, k, d, NMAX_ES, not mism, mism, tr_sage[1], tr_sage[19], ts, tes))
out['ES_check'] = rows
out['ES_all_agree'] = bool(allok)
out['ES_formula'] = ('Tr T_n | S_k(Gamma0(N)) = A1 + A2 + A3 + A4 (Cohen; trivial character chi0 mod N): '
                     'A1 = n^{k/2-1} chi0(sqrt n) (k-1)/12 psi(N) [n square]; '
                     'A2 = -1/2 sum_{t^2<4n} p_k(t,n) sum_{f^2 | t^2-4n, (t^2-4n)/f^2 = 0,1 mod 4} h_w((t^2-4n)/f^2) mu(t,f,n), '
                     'mu = psi(N)/psi(N/N_f) #{x mod N: (x,N)=1, x^2 - t x + n = 0 mod N N_f}, N_f = gcd(N,f); '
                     'A3 = -1/2 sum_{d|n} min(d,n/d)^{k-1} sum_{tau|N, gcd(tau,N/tau) | n/d - d} phi(gcd(tau,N/tau)) chi0(y_tau), '
                     'y_tau = d mod tau, n/d mod N/tau; A4 = [k=2] sum_{t|n, gcd(N,n/t)=1} t.')
print('(b) all agree:', allok)
json.dump(out, open(os.path.join(HERE, 'es_identity.json'), 'w'), indent=1, default=str)
print('wrote es_identity.json  (%.1fs)' % (time.time() - t0))
