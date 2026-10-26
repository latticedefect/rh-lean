# ga_survey.sage -- D(N0), S(N0) and the CM block of B(n) near N0 = floor(p/108)+1 at many primes p = 2 mod 3.
# Usage: sage ga_survey.sage OUT.jsonl p1 p2 ...   (one json line per prime)
# Same conventions as ga_exact.sage; only the 3x3 CM block of M(n) = T(n)U (theta series of L_a conj(L_b)) is computed.
import sys, json, time
out = sys.argv[1]; plist = [int(a) for a in sys.argv[2:]]
K3 = CyclotomicField(3); w3 = K3.gen()
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(200)
aeta = [0] * 201
for dd in range(1, 201):
    mu = moebius(dd)
    if mu == 0: continue
    for m in range(1, 200 // dd + 1): aeta[dd * m] += mu * zl[m - 1]
for p in plist:
    t0 = time.time()
    Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
    u = [2 * ZZ(x) for x in Br.monodromy_weights()]
    xs = []
    for i in range(H):
        O = Lid[i].left_order(); b = O.basis()
        Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
        sv = Q.short_vector_list_up_to_length(37)
        m = 0
        for v in sv[36]:
            x = sum(ZZ(v[k]) * b[k] for k in range(4))
            if x.reduced_trace() == -6 and not any((x / d) in O for d in [2, 3]): m += 1
        xs += [i] * (m // u[i])
    xs.sort()
    n0 = p // 108 + 1; NM = n0 + 6
    th = {}
    for a in xs:
        for b in xs:
            th[(a, b)] = [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(max(NM, p) + 1)]
    # W on CM cells: b fixed iff the norm-p element exists in Hom(L_b, L_b); the other two are swapped
    fixed = [a for a in xs if th[(a, a)][p] != 0]
    Wc = {}
    if len(fixed) == 1:
        o = [a for a in xs if a != fixed[0]]
        Wc = {fixed[0]: fixed[0], o[0]: o[1], o[1]: o[0]}
    else:
        # fall back: W(a) = b iff theta(L_a conj L_b)[p] != 0
        for a in xs: Wc[a] = [b for b in xs if th[(a, b)][p] != 0][0]
    P = {a: w3 ** k for k, a in enumerate(xs)}
    WP = {Wc[a]: c for a, c in P.items()}
    def S(n): return sum(P[a] * th[(a, b)][n] * P[b].conjugate() for a in xs for b in xs)
    def D(n): return sum(WP[a] * th[(a, b)][n] * P[b].conjugate() for a in xs for b in xs)
    rec = dict(p=p, H=H, CM=xs, units=[int(u[a]) for a in xs], W_fixed=len(fixed), n0=n0, m=108 * n0 - p,
               S=[str(S(n)) for n in range(1, NM + 1)], D=[str(D(n)) for n in range(1, NM + 1)],
               aeta6=[int(6 * aeta[n]) for n in range(1, NM + 1)],
               block_n0=[[th[(a, b)][n0] for b in xs] for a in xs], W=[int(Wc[a]) for a in xs],
               blocks=[[[th[(a, b)][n] for b in xs] for a in xs] for n in range(1, NM + 1)], sec=time.time() - t0)
    with open(out, "a") as f: f.write(json.dumps(rec, default=int) + "\n")
    print(p, "n0", n0, "m", 108 * n0 - p, "S(n0)", S(n0), "D(n0)", D(n0), "6a(n0)", 6 * aeta[n0], "%.1fs" % (time.time() - t0), flush=True)
