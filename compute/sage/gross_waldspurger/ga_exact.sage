# ga_exact.sage -- exact Brandt data for exp_gross_waldspurger at a prime level p = 2 mod 3.
# Usage: sage ga_exact.sage p QV   -> ga_exact_<p>.json (stdout = log)
# Conventions as sector_split/ss_exact.sage: Sage hecke_matrix(q) acts on COLUMNS, U = diag(|O_a^x|), <x,y> = x^T U^-1 conj(y),
# vectors x = U P.  Rows: P_eta = sum_k omega^k e_{x_k} on the sorted D = -108 CM cells (build_level.sage method), P0 = sum e_{x_k},
# x1 = the j = 0 cell (|R^x| = 6, D = -3).  W = hecke_matrix(p).
import sys, json, time
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); QV = int(sys.argv[2]) if len(sys.argv) > 2 else 61
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
U = diagonal_matrix(QQ, u); Ui = U.inverse()
# CM cells, D = -108 (optimal embeddings of Z[6 omega]: trace -6, norm 36, x/2, x/3 not in O)
def cm_count(i, c, Nn, divs):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(Nn + 1)
    m = 0
    for v in sv[Nn]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -c and not any((x / d) in O for d in divs): m += 1
    return m
xs = []
for i in range(H):
    m = cm_count(i, 6, 36, [2, 3])
    xs += [i] * (m // u[i])
xs.sort()
j0 = [i for i in range(H) if u[i] == 6]
log("H = %d, CM(-108) cells %s units %s; j=0 cell(s) %s; window N = %d" % (H, xs, [u[a] for a in xs], j0, p // 108))
assert len(xs) == 3 and len(set(xs)) == 3 and len(j0) == 1
primes_q = [q for q in prime_range(2, QV + 1) if q != p]
T = {q: Br.hecke_matrix(q) for q in primes_q}
W = Br.hecke_matrix(p)
Wc = {a: int(list(W.column(a)).index(1)) for a in range(H)}
log("W on CM cells:", [(a, Wc[a]) for a in xs], " W on j=0 cell:", Wc[j0[0]], " #W-fixed classes:", sum(1 for a in range(H) if Wc[a] == a))
def Tn(n):
    R = identity_matrix(QQ, H)
    for (q, k) in factor(n):
        if q == p: R = R * W ** k; continue
        a, b = identity_matrix(QQ, H), T[q]
        for _ in range(k - 1): a, b = b, T[q] * b - q * a
        R = R * b
    return R
K3 = CyclotomicField(3); w3 = K3.gen()
Peta = vector(K3, [0] * H)
for k, a in enumerate(xs): Peta[a] += w3 ** k
xeta = U * Peta
P0 = vector(QQ, [0] * H)
for a in xs: P0[a] += 1
x0 = U * P0
x1 = U * vector(QQ, [1 if i == j0[0] else 0 for i in range(H)])
one = vector(QQ, [1] * H)
def ip(a, b): return a * Ui * vector([c.conjugate() for c in b])
chk = {}
chk["<eta,eta>, <x0,x0>, <x1,x1>"] = [str(ip(xeta, xeta)), str(ip(x0, x0)), str(ip(x1, x1))]
chk["photon weights <1,x>: eta, x0, x1"] = [str(ip(xeta, one)), str(ip(x0, one)), str(ip(x1, one))]
WPeta = W * xeta
c = ip(WPeta, xeta.apply_map(lambda z: z.conjugate()))  # <W x_eta, conj x_eta>
chk["W x_eta = c * conj(x_eta): c"] = str(c / ip(xeta, xeta)) if WPeta == (c / ip(xeta, xeta)) * xeta.apply_map(lambda z: z.conjugate()) else "NO"
chk["D(1) = <x_eta, W x_eta>"] = str(ip(xeta, W * xeta))
chk["W x0 = x0, W x1 = x1"] = [bool(W * x0 == x0), bool(W * x1 == x1)]
# S(n), D(n) for n < QV; check D(n) = S(p n) in the module sense: <x, B(n) W x> vs <x, B(np) x> (same operator; exact)
S = {}; D = {}
for n in range(1, QV):
    Tm = Tn(n); S[n] = ip(Tm * xeta, xeta); D[n] = ip(Tm * W * xeta, xeta)
chk["S(n), n<=12"] = [str(S[n]) for n in range(1, 13)]
chk["D(n), n<=12"] = [str(D[n]) for n in range(1, 13)]
n0 = next((n for n in range(1, QV) if D[n] != 0), None)
chk["n0 = first n with D != 0; S(n0), D(n0), s+(n0), s-(n0)"] = [n0, str(S[n0]), str(D[n0]), str((S[n0] + D[n0]) / 2), str((S[n0] - D[n0]) / 2)] if n0 else None
# CM block of B(n0) (M = T(n) U, integer counts) in the sorted CM order, and of B(n) for n < n0 (circulant check)
Mb = lambda n: [[int((Tn(n) * U)[a, b]) for b in xs] for a in xs]
chk["CM block of T(n)U, n = 1..n0"] = {n: Mb(n) for n in range(1, (n0 or 2) + 1)}
# ---- identity I2: x0 versus (T3 - 1) T2 x1 / 3 (several conventions)
cands = {"(T3-1)T2 x1": (T[3] - 1) * T[2] * x1, "(T3^t-1)T2^t x1": (T[3].transpose() - 1) * T[2].transpose() * x1,
         "U(T3-1)T2 U^-1 x1": U * (T[3] - 1) * T[2] * Ui * x1}
res = {}
for k, v in cands.items():
    # is x0 proportional to v, or to v minus its photon part plus multiple of photon?
    lam = None
    for i in range(H):
        if v[i] != 0: lam = x0[i] / v[i]; break
    res[k] = dict(proportional=bool(lam is not None and x0 == lam * v), lam=str(lam),
                  support=[i for i in range(H) if v[i] != 0])
chk["I2: x0 vs Hecke image of x1"] = res
log(chk)
# ---- Hecke orbits over Q
Tg = T[2] + 3 * T[3] + 7 * T[5]
fac = Tg.charpoly().factor()
assert all(e == 1 for g, e in fac)
orbits = []
for g, e in fac:
    F = NumberField(g, 't') if g.degree() > 1 else QQ
    tt = F.gen() if g.degree() > 1 else -g[0]
    Kb = (Tg.change_ring(F) - tt).right_kernel_matrix()
    assert Kb.nrows() == 1
    v = Kb.row(0)
    sgnW = (W * v)[0] / v[0] if v[0] != 0 else None
    for i in range(H):
        if v[i] != 0: sgnW = (W * v)[i] / v[i]; break
    eig = {}
    for q in [2, 3, 5, 7, 11, 13]:
        if q == p: continue
        Tv = T[q] * v
        i = next(i for i in range(H) if v[i] != 0)
        eig[q] = Tv[i] / v[i]
        assert Tv == eig[q] * v
    vv = v * Ui * v
    def wt(xr, xi):   # x = xr + omega xi (rational vectors); returns |<x, v>|^2 / <v, v> in F
        al = xr * Ui * v; be = xi * Ui * v
        return (al ** 2 - al * be + be ** 2) / vv
    # x_eta = U P, P = sum omega^k e_k  -> xr, xi
    xr = vector(QQ, [0] * H); xi = vector(QQ, [0] * H)
    for k, a in enumerate(xs):
        z = w3 ** k
        # omega^k = r + s omega
        r, s_ = z.list() if hasattr(z, "list") else (z, 0)
        xr[a] += u[a] * QQ(r); xi[a] += u[a] * QQ(s_)
    weta = wt(xr, xi); w0 = wt(x0, vector(QQ, [0] * H)); w1 = wt(x1, vector(QQ, [0] * H))
    eis = bool(g.degree() == 1 and eig[2] == 3)
    a2poly = eig[2].minpoly() if g.degree() > 1 else polygen(QQ) - eig[2]
    sub2 = [str(L[0].polynomial()) for L in F.subfields(2)] if g.degree() > 1 else []
    def tr(z): return z.trace() if g.degree() > 1 else z
    emb = []
    if g.degree() > 1:
        for phi in F.embeddings(RealField(60)):
            emb.append(dict(a2=float(phi(eig[2])), a3=float(phi(eig[3])), a5=float(phi(eig[5])), a7=float(phi(eig[7])),
                            w_eta=float(phi(weta)), w_P0=float(phi(w0)), w_x1=float(phi(w1))))
    else:
        emb.append(dict(a2=float(eig[2]), a3=float(eig[3]), a5=float(eig[5]), a7=float(eig[7]), w_eta=float(weta), w_P0=float(w0), w_x1=float(w1)))
    # identity I2 per orbit: w(P0) = kappa * a2^2 (a3-1)^2 * w(x1)
    ratio = (w0 / (eig[2] ** 2 * (eig[3] - 1) ** 2 * w1)) if (w1 != 0 and eig[2] != 0 and eig[3] != 1) else None
    orbits.append(dict(dim=int(g.degree()), W=int(sgnW), eisenstein=eis, a2_minpoly=str(a2poly), quadratic_subfields=sub2,
                       w_eta=str(weta), w_eta_minpoly=str(weta.minpoly()) if g.degree() > 1 else str(weta),
                       mass_eta=str(tr(weta)), mass_P0=str(tr(w0)), mass_x1=str(tr(w1)),
                       w_P0_zero=bool(w0 == 0), w_x1_zero=bool(w1 == 0),
                       I2_ratio=str(ratio) if ratio is not None else None, I2_ratio_rational=bool(ratio in QQ) if ratio is not None else None,
                       embeddings=emb))
    log("orbit dim %d W %+d eis %s a2 %s | mass eta %s P0 %s x1 %s | quad subfields %s | I2 ratio %s" % (
        g.degree(), sgnW, eis, a2poly, tr(weta), tr(w0), tr(w1), sub2, ratio))
    if g.degree() == 2:
        log("   w_eta =", weta, " minpoly", weta.minpoly(), " in terms of sqrt5:", [ (phi(weta), phi(eig[2])) for phi in F.embeddings(QQbar)])
massW = {1: 0, -1: 0}
for o in orbits:
    if not o["eisenstein"]: massW[o["W"]] += QQ(o["mass_eta"])
chk["eta mass W=+1 / W=-1 (cusp)"] = [str(massW[1]), str(massW[-1])]
# zeta_5 periods vs golden a2
Z5 = CyclotomicField(5); z = Z5.gen()
per = [z + z ** 4, z ** 2 + z ** 3]
sig2 = Z5.hom([z ** 2])
chk["zeta5 periods are roots of x^2+x-1"] = [bool(q ** 2 + q - 1 == 0) for q in per]
chk["Frob2 (z->z^2) swaps the periods"] = bool(sig2(per[0]) == per[1] and sig2(per[1]) == per[0])
chk["Frob2 on sqrt5 = 2(z+z^4)+1"] = str(sig2(2 * per[0] + 1) / (2 * per[0] + 1))
json.dump(dict(p=p, H=H, CM=xs, j0=j0, checks=chk, orbits=orbits, seconds=time.time() - t0), open("ga_exact_%d.json" % p, "w"), indent=1, default=str)
for k, v in chk.items(): log("CHECK", k, ":", v)
log("done")
