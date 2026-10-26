# ds_phaseB.sage : all 19 levels. P1 diagonal, P3 frozen rule, P4 identities (5), I5 extended to j,m <= 100, P2 mechanism (Q_0 = Q_1 = Q_2 at zeros).
import sys, json, math
sys.stdout.reconfigure(line_buffering=True)
Kc = CyclotomicField(54); z = Kc.gen(); z3 = z**18
LEVELS = [167, 1013, 5003, 20021, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889]
V = [1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37, 43, 49, 52, 61, 63, 64, 67, 73, 76, 79, 81, 91, 97, 100]
def rule_zero(j, m): return (j % 2 == 0 and m % 2 == 0) or (j % 9 == 0 and m % 9 == 0) or j == 27 or m in (16, 49, 64, 81)
def bfor(p): return [b for b in range(54) if (b*b + p) % 27 == 0 and b % 2 == ((p - 1)//2) % 2][0]
def enum2(Gm, bound, sh=(0, 0)):   # verbatim from sl_build.sage
    a_, b_, c_ = Gm[0, 0], Gm[0, 1], Gm[1, 1]
    detg = a_ * c_ - b_ ** 2
    s0, s1 = QQ(sh[0]), QQ(sh[1])
    vmax = int(math.floor(math.sqrt(float(bound * a_ / detg)))) + 2
    outv = []
    for y in range(int(math.floor(-vmax - float(s1))), int(math.ceil(vmax - float(s1))) + 1):
        Y = y + s1
        disc = float(b_ * Y) ** 2 - float(a_) * (float(c_) * Y * Y - float(bound))
        if disc < -1e-9: continue
        disc = max(disc, 0.0)
        x0 = (-float(b_) * Y - math.sqrt(disc)) / float(a_) - float(s0); x1 = (-float(b_) * Y + math.sqrt(disc)) / float(a_) - float(s0)
        for x in range(int(math.floor(x0)) - 1, int(math.ceil(x1)) + 2):
            v = vector(QQ, [x + s0, Y])
            q = v * Gm * v
            if q <= bound: outv.append((x, y, q))
    return outv
M = lambda L: matrix(QQ, [[QQ(s) for s in row] for row in L])
def pairsums(p, JM=100):
    J = json.load(open("sl_%d.json" % p)); P = {}
    for pr in J["pairs"]:
        Gp, Gm, r = M(pr["Gplus"]), M(pr["Gminus"]), M(pr["r"])
        Bv = [(x3, x4, q * 108 / p) for (x3, x4, q) in enum2(Gm, QQ(p) / 108 * JM) if (x3, x4) != (0, 0)]
        Xi = enum2(27 * Gp.inverse(), JM); T = {}
        for (x3, x4, j) in Bv:
            c = vector(QQ, [x3, x4]) * r
            for (y1, y2, m) in Xi:
                ph0 = y1 * c[0] + y2 * c[1]; ph = ph0 - floor(ph0)
                T[(int(j), int(m))] = T.get((int(j), int(m)), Kc(0)) + z ** int(ph * 54)
        P[(pr["ia"], pr["ib"])] = T
    stored = {(rr["j"], rr["m"]): Kc(sage_eval(rr["exact"], locals={"zeta54": z})) for rr in J["coef_over_sqrt_p108"]}
    return P, stored
summary = {}; tables = {}
for p in LEVELS:
    P, T = pairsums(p); b = bfor(p)
    c = lambda j, m: T.get((j, m), Kc(0))
    Q = lambda k, j, m: sum((P[ab].get((j, m), Kc(0)) for ab in P if (ab[1] - ab[0]) % 3 == k), Kc(0))
    recon = all(sum(z3 ** ((ab[1] - ab[0]) % 3) * P[ab].get(k, Kc(0)) for ab in P) == T.get(k, Kc(0)) for k in set(T) | set(kk for t in P.values() for kk in t))
    diag_nz = [j for j in V if c(j, j) != 0]
    zeros = [(j, m) for j in V for m in V if c(j, m) == 0]
    rule_ok = all((c(j, m) == 0) == rule_zero(j, m) for j in V for m in V)
    mech = all(Q(0, j, m) == Q(1, j, m) == Q(2, j, m) for (j, m) in zeros)   # zero <=> Q0 = Q1 = Q2 (given Q1 = Q2)
    zeros_photon_zero = [(j, m) for (j, m) in zeros if Q(0, j, m) == 0]       # Q_k = 0 for all k: the trivial row vanishes too
    zeros_photon_nz = [(j, m) for (j, m) in zeros if Q(0, j, m) != 0]
    q12 = all(Q(1, j, m) == Q(2, j, m) for j in V for m in V)
    nonzero_q_unequal = all(not (Q(0, j, m) == Q(1, j, m)) for j in V for m in V if c(j, m) != 0)
    sig = lambda a: Kc.hom([z ** a])
    S5 = all(c(25*j, m) == c(j, 25*m) for j in V for m in V if 25*j <= 100 and 25*m <= 100)
    G5 = all(c(25*j, 25*m) == sig(25)(c(j, m)) for j in V for m in V if 25*j <= 100 and 25*m <= 100)
    c125 = (c(1, 25) == c(25, 1) == 2*(z**(5*b) + z**(-5*b)))
    c2525 = (c(25, 25) == 2*(z**(25*b) + z**(-25*b)))
    c11 = (c(1, 1) == 2*(z**b + z**(-b)))
    five = [k for k in T if T[k] != 0 and ((k[0] % 5 == 0 and k[0] % 25) or (k[1] % 5 == 0 and k[1] % 25))]
    real = all(T[k] == T[k].conjugate() for k in T)
    tables[p] = T
    s = dict(p=p, mod108=p % 108, b=b, reconstruction=recon, diag_nonzero=diag_nz, n_zeros=len(zeros), rule_exact=rule_ok,
             mechanism_Q0_eq_Q1_eq_Q2_at_every_zero=mech, zeros_where_photon_row_also_0=zeros_photon_zero, n_zeros_photon_row_nonzero=len(zeros_photon_nz), Q1_eq_Q2_everywhere=q12, nonzero_have_Q0_ne_Q1=nonzero_q_unequal,
             S5=S5, G5=G5, c1_25_eq_c25_1_eq_4cos5pib27=c125, c25_25_eq_4cos25pib27=c2525, c11_closed=c11, five_violations=five, real=real,
             c1_25=str(c(1, 25)), c1_25_float=float(CC(c(1, 25).complex_embedding()).real()), c25_25_float=float(CC(c(25, 25).complex_embedding()).real()))
    summary[p] = s
    print(json.dumps({k: (str(v) if not isinstance(v, (bool, int, float, list, str)) else v) for k, v in s.items() if k not in ("zeros_where_photon_row_also_0",)}, default=str)); print("   zeros where the photon row also vanishes:", zeros_photon_zero)
# I5 extended: table(p) = eps^{[j,m odd]} sigma_a(table(5003)) on j, m <= 100
T0 = tables[5003]; units = [a for a in range(1, 54) if gcd(a, 54) == 1]; gal = {}
for p in LEVELS:
    T = tables[p]; found = []
    for a in units:
        sg = Kc.hom([z ** a])
        for eps in (1, -1):
            if all(T.get(k, Kc(0)) == (eps if (k[0] % 2 and k[1] % 2) else 1) * sg(T0.get(k, Kc(0))) for k in set(T) | set(T0)):
                found.append((a, eps))
    gal[p] = found
    print("I5 j,m<=100: p=%d (mod 108 = %d): (a, eps) = %s" % (p, p % 108, found))
# trivial (photon) row on the zeros: 3 Q_0 (reported at 5003)
def py(o):
    if isinstance(o, dict): return {str(k): py(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [py(x) for x in o]
    if isinstance(o, (bool, float, str)): return o
    if o in ZZ: return int(o)
    return str(o)
json.dump(py(dict(summary=summary, galois=gal)), open("phaseB.json", "w"), indent=1)
print("ALL: rule exact at every level:", all(s["rule_exact"] for s in summary.values()),
      "| mechanism at every level:", all(s["mechanism_Q0_eq_Q1_eq_Q2_at_every_zero"] for s in summary.values()),
      "| diag set identical:", len(set(tuple(s["diag_nonzero"]) for s in summary.values())) == 1,
      "| S5, G5, c125, c2525, c11 all:", all(s["S5"] and s["G5"] and s["c1_25_eq_c25_1_eq_4cos5pib27"] and s["c25_25_eq_4cos25pib27"] and s["c11_closed"] for s in summary.values()),
      "| 5 never an index:", all(not s["five_violations"] for s in summary.values()),
      "| residues covered:", len(set(p % 108 for p in LEVELS)))
