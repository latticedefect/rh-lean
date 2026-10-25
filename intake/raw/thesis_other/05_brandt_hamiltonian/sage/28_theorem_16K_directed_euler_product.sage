# 28_theorem_16K_directed_euler_product.sage (2026-09-07)
# Theorem 1.6.K (Ch5 5.5.5) in the LINEAR (directed) form, and the prime directed flip-orbit counts.
# Extends 11_qm_brandt_arithmetic/sage/170_euler_product_over_prime_flip_orbits.sage,
#         10_sm_lagrangian/sage/14_two_nonbacktracking_counts.sage,
#         05_brandt_hamiltonian/sage/03f_walk_order_decomposition.sage.
# Hypotheses registered before the run:
#   H1 det(I-vB) = (1-3v)(1+v-v^2) v^12 Q_b(1/v) exactly in Q[v]                        predict HOLDS
#   H2 (I-uB)^{-1} = sum_k B^k u^k ; pencil I-uB+2u^2 I = v^H charpoly((1+2v^2)/v)      predict HOLDS
#   H3 tr(B^k) = sum_{d|k} d pi_d, pi_d nonneg integers, at all four levels             predict HOLDS
#   H4 pi_d vs N_Bk = Tr p_k(B): no term-by-term integer relation                       predict NO RELATION
#   H5 a hadron/tower integer (144, 240, 264, 273, 278, 137, 1836, ...) among the pi_d
#      or their partial sums, beyond the base rate                                      predict NO
# output: _out/28_theorem_16K_directed_euler_product.txt / .json
import json, os

lines = []
def P(s=""):
    print(s); lines.append(str(s))

out = {}
LEVELS = [167, 197, 263, 349]
NMAX = 20
Rq = PowerSeriesRing(QQ, 'u', default_prec=NMAX + 3); u = Rq.gen()
Ru = PolynomialRing(QQ, 'v'); v = Ru.gen()
Px = PolynomialRing(QQ, 'x'); x = Px.gen()

P("HYPOTHESES (registered before the run)")
P("  H1 det(I-vB) factors by sector exactly                       predict HOLDS")
P("  H2 linear determinant = local factor of sum_k B^k 2^{-ks}    predict HOLDS")
P("  H3 tr(B^k) = sum_{d|k} d pi_d, pi_d in Z_{>=0}, four levels  predict HOLDS")
P("  H4 pi_d vs N_Bk term-by-term integer relation                predict NO RELATION")
P("  H5 framework integer among pi_d / partial sums beyond base   predict NO")
P("")

Bs = {p: matrix(ZZ, BrandtModule(p).hecke_matrix(2)) for p in LEVELS}

# ---------------- (1) exact sector factorisation of the linear determinant ----------------
P("(1) THE LINEAR DETERMINANT BY SECTOR AT 167")
B = Bs[167]; H = B.nrows()
cp = B.charpoly(x)
P("  charpoly factors: %s" % cp.factor())
Qa = x**2 + x - 1
Qb = cp // ((x - 3) * Qa)
P("  (T-3)(T^2+T-1)Q_b == charpoly : %s   deg Q_b = %d" % ((x - 3) * Qa * Qb == cp, Qb.degree()))
detlin = (identity_matrix(Ru, H) - v * B.change_ring(Ru)).det()
QbRev = Ru(sum(Qb[k] * v**(12 - k) for k in range(13)))
sectored = (1 - 3*v) * (1 + v - v**2) * QbRev
P("  det(I - vB) == (1-3v)(1+v-v^2) * v^12 Q_b(1/v) : %s" % (detlin == sectored))
P("  det(I - vB) = %s" % detlin)
P("  orbit-a factor 1 + v - v^2 ; at v = 1 it equals 1 (the electron anchor's value)")
out["sector_factorisation_167"] = {"holds": bool(detlin == sectored), "Qb_degree": int(Qb.degree())}

# ---------------- (2) the two local objects at q = 2 ----------------
P("")
P("(2) THE TWO LOCAL OBJECTS AT THE PLACE q = 2")
Ms = identity_matrix(Rq, H) - u * B.change_ring(Rq)
res = Ms.inverse()
powsum = sum((B**k).change_ring(Rq) * u**k for k in range(NMAX + 1))
agree = all((res[i, j] - powsum[i, j]).truncate(NMAX) == 0 for i in range(H) for j in range(H))
P("  (I - uB)^{-1} == sum_{k<=%d} B^k u^k                      : %s" % (NMAX, agree))
pen = (identity_matrix(Ru, H) - v * B.change_ring(Ru) + 2 * v**2 * identity_matrix(Ru, H)).det()
penSub = Ru(sum(cp[k] * v**(H - k) * (1 + 2*v**2)**k for k in range(H + 1)))
P("  det(I - vB + 2v^2 I) == v^H charpoly((1+2v^2)/v)          : %s" % (pen == penSub))
P("  linear determinant   1/det(I - uB)       = local factor at 2 of  sum_k B^k 2^{-ks} = (I - 2^{-s}B)^{-1}")
P("  Hecke local factor   1/det(I-uB+2u^2 I)  = local factor at 2 of  sum_n T_n n^{-s}")
P("  the two differ by the Verschiebung 2u^2: the linear object is the L-series of the Frobenius TRACE")
P("  degrees: linear %d = H ; pencil %d = 2H" % (detlin.degree(), pen.degree()))
q2, r2 = pen.quo_rem((1 - v) * (1 - 2*v))
P("  pencil / (1-v)(1-2v): remainder %s ; quotient degree %d" % (r2, q2.degree()))
out["local_objects"] = {"resolvent_is_power_sum": bool(agree), "pencil_is_charpoly_substitution": bool(pen == penSub),
                        "linear_degree": int(detlin.degree()), "pencil_degree": int(pen.degree()),
                        "pencil_eisenstein_remainder_zero": bool(r2 == 0)}

# ---------------- (3) pi_d three ways ----------------
P("")
P("(3) PRIME DIRECTED FLIP-ORBIT COUNTS pi_d, THREE INDEPENDENT WAYS")

def mobius_pi(tr, N):
    return {d: sum(moebius(d // e) * tr[e] for e in divisors(d)) / d for d in range(1, N + 1)}

def edge_matrix(Bm):
    Hn = Bm.nrows()
    ed = [(i, j) for i in range(Hn) for j in range(Hn) for _ in range(Bm[i, j])]
    n = len(ed)
    E = matrix(ZZ, n, n)
    for a in range(n):
        for b in range(n):
            if ed[a][1] == ed[b][0]:
                E[a, b] = 1
    return E, ed

def brute_prime_cycles(Bm, dmax):
    Hn = Bm.nrows()
    ed = [(i, j, m) for i in range(Hn) for j in range(Hn) for m in range(Bm[i, j])]
    oute = {i: [e for e in ed if e[0] == i] for i in range(Hn)}
    res = {}
    for d in range(1, dmax + 1):
        seen = set()
        def rec(start, cur, path):
            if len(path) == d:
                if cur == start:
                    key = min(tuple(path[r:] + path[:r]) for r in range(d))
                    if key not in seen:
                        prim = all(any(path[k] != path[(k + per) % d] for k in range(d))
                                   for per in divisors(d) if per < d)
                        if prim:
                            seen.add(key)
                return
            for e in oute[cur]:
                rec(start, e[1], path + [e])
        for s0 in range(Hn):
            rec(s0, s0, [])
        res[d] = len(seen)
    return res

pi_all = {}
for p in LEVELS:
    Bm = Bs[p]; Hn = Bm.nrows()
    tr = [0] + [int((Bm**k).trace()) for k in range(1, NMAX + 1)]
    pi = mobius_pi(tr, NMAX)
    E, ed = edge_matrix(Bm)
    trE = [0] + [int((E**k).trace()) for k in range(1, NMAX + 1)]
    piE = mobius_pi(trE, NMAX)
    ok_int = all(pi[d] in ZZ and pi[d] >= 0 for d in pi)
    Z = Rq(1)
    for d in range(1, NMAX + 1):
        Z *= (1 - u**d)**(-ZZ(pi[d]))
    dl = (identity_matrix(Rq, Hn) - u * Bm.change_ring(Rq)).det()
    ok_prod = (Z * dl).truncate(NMAX + 1) == 1
    pi_all[p] = [int(pi[d]) for d in range(1, NMAX + 1)]
    P("  level %d  H = %d  #labelled edges = %d" % (p, Hn, len(ed)))
    P("    tr(B^k) k=1..10                : %s" % tr[1:11])
    P("    tr(E^k) edge matrix k=1..10    : %s   equal: %s" % (trE[1:11], tr == trE))
    P("    pi_d d=1..12 (Mobius on tr B)  : %s" % [int(pi[d]) for d in range(1, 13)])
    P("    pi_d d=1..12 (Mobius on tr E)  : %s   equal: %s" % ([int(piE[d]) for d in range(1, 13)], pi == piE))
    P("    all pi_d nonneg integers: %s ; prod (1-u^d)^{-pi_d} == 1/det(I-uB) to O(u^%d): %s" % (ok_int, NMAX + 1, ok_prod))
    out["pi_%d" % p] = {"tr": tr[1:], "pi": pi_all[p], "edge_matrix_agrees": bool(tr == trE),
                        "all_nonneg_int": bool(ok_int), "euler_product_ok": bool(ok_prod), "n_edges": int(len(ed))}

P("")
P("  brute-force primitive closed labelled-edge walks up to rotation (independent of Mobius):")
for p in LEVELS:
    br = brute_prime_cycles(Bs[p], 6)
    bl = [int(br[d]) for d in range(1, 7)]
    P("    level %d: brute %s   Mobius %s   match: %s" % (p, bl, pi_all[p][:6], bl == pi_all[p][:6]))
    out["pi_%d" % p]["brute_d_le_6"] = bl

# ---------------- (4) tr(B^k) = sum_{d|k} d pi_d ----------------
P("")
P("(4) tr(B^k) = sum_{d|k} d pi_d")
for p in LEVELS:
    Bm = Bs[p]
    tr = [int((Bm**k).trace()) for k in range(1, 13)]
    rec = [sum(d * pi_all[p][d - 1] for d in divisors(k)) for k in range(1, 13)]
    P("  level %d: tr  %s" % (p, tr))
    P("            rec %s   equal: %s" % (rec, tr == rec))
    out["pi_%d" % p]["trace_reconstruction_ok"] = bool(tr == rec)

# ---------------- (5) pi_d against N_Bk and the Ihara counts ----------------
P("")
P("(5) pi_d AGAINST THE CHEBYSHEV WALK COUNTS N_Bk = Tr p_k(B) AND THE IHARA COUNTS")
B = Bs[167]; H = B.nrows()
Rt = PowerSeriesRing(QQ, 't', default_prec=NMAX + 3); t = Rt.gen()
Mt = identity_matrix(Rt, H) - t * B.change_ring(Rt) + 2 * t**2 * identity_matrix(Rt, H)
NBser = Mt.inverse().trace()
NB = [NBser[k] for k in range(NMAX + 1)]
EV = QQ(sum(B[i, j] for i in range(H) for j in range(H))) / 2 - H
detM = Mt.det()
logz = -detM.log() - EV * (1 - t**2).log()
ihara = [k * logz[k] for k in range(1, NMAX + 1)]
P("  k                 : %s" % list(range(1, 13)))
P("  pi_d       (167)  : %s" % pi_all[167][:12])
P("  N_Bk = Tr p_k(B)  : %s" % [int(NB[k]) for k in range(1, 13)])
P("  Ihara count N_k   : %s   (E-V = %s)" % ([QQ(z) for z in ihara[:12]], EV))
P("  pi_d == N_Bd ?  %s" % (pi_all[167][:12] == [int(NB[k]) for k in range(1, 13)]))
P("  k, pi_d, N_Bk, N_k(Ihara), pi-N_B, pi-N_Ihara:")
for k in range(1, 13):
    a_, b_, c_ = pi_all[167][k - 1], int(NB[k]), QQ(ihara[k - 1])
    P("    %2d  %8d %8d %10s %8d %10s" % (k, a_, b_, c_, a_ - b_, QQ(a_) - c_))
sub = t / (1 + 2 * t**2)
dl_at_sub = (identity_matrix(Rt, H) - sub * B.change_ring(Rt)).det()
rhs = detM / (1 + 2 * t**2)**H
P("  the exact link between the two families is the change of variable u = t/(1+2t^2):")
P("    det(I - uB)|_{u=t/(1+2t^2)} == det(I - tB + 2t^2 I)/(1+2t^2)^H : %s" % ((dl_at_sub - rhs).truncate(NMAX) == 0))
out["walk_counts"] = {"pi_167": pi_all[167][:12], "NB": [int(NB[k]) for k in range(1, 13)],
                      "ihara": [str(QQ(z)) for z in ihara[:12]],
                      "pi_equals_NB": bool(pi_all[167][:12] == [int(NB[k]) for k in range(1, 13)]),
                      "substitution_identity": bool((dl_at_sub - rhs).truncate(NMAX) == 0)}

# ---------------- (6) framework-integer census with a base-rate control ----------------
P("")
P("(6) FRAMEWORK-INTEGER CENSUS ON pi_d AND PARTIAL SUMS, WITH BASE RATE")
NAMED = sorted(set([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 29, 30,
    33, 34, 37, 38, 42, 44, 46, 47, 48, 50, 52, 53, 54, 56, 58, 59, 60, 61, 63, 64, 66, 71, 72, 80, 84, 87,
    89, 94, 96, 97, 102, 103, 107, 112, 114, 120, 122, 127, 131, 132, 133, 136, 137, 142, 144, 151, 155, 156,
    159, 162, 165, 167, 168, 170, 173, 181, 189, 192, 196, 197, 205, 213, 225, 238, 240, 264, 273, 274, 277,
    278, 284, 299, 300, 305, 349, 363, 370, 406, 428, 433, 446, 447, 477, 529, 768, 1150, 1240, 1251, 1762,
    1836, 1844, 8217, 196883]))
NAMEDSET = set(NAMED)
psum = [sum(pi_all[167][:k]) for k in range(1, NMAX + 1)]
P("  named set size %d ; largest %d" % (len(NAMED), NAMED[-1]))
P("  pi_d        d=1..12 : %s" % pi_all[167][:12])
P("  named?              : %s" % [z in NAMEDSET for z in pi_all[167][:12]])
P("  partial sums d=1..12: %s" % psum[:12])
P("  named?              : %s" % [z in NAMEDSET for z in psum[:12]])
hadron = {"sigma_3 = 34": 34, "sigma_2 = 50": 50, "Z boson 97": 97, "Higgs 133": 133, "alpha^-1 137": 137,
          "N_B6 = 144": 144, "E8 roots 240": 240, "N_B7 = 264": 264, "pion 273": 273, "sigma_4 = 278": 278,
          "proton 1836": 1836}
P("  named hadron/tower integers among pi_d (d<=%d) or partial sums:" % NMAX)
for nm, val in sorted(hadron.items(), key=lambda kv: kv[1]):
    where = []
    if val in pi_all[167]:
        where.append("pi_%d" % (pi_all[167].index(val) + 1))
    if val in psum:
        where.append("sum_{d<=%d}" % (psum.index(val) + 1))
    P("    %-16s %6d : %s" % (nm, val, where if where else "absent"))
tot = 0.0
for k in range(NMAX):
    hi = max(pi_all[167][k], 2)
    tot += len([z for z in NAMED if z <= hi]) / hi
P("  base rate: expected named hits among pi_1..pi_%d if values were uniform in [1, pi_d] = %.3f" % (NMAX, tot))
P("  observed named hits among pi_1..pi_%d = %d ; among partial sums = %d"
  % (NMAX, sum(1 for z in pi_all[167] if z in NAMEDSET), sum(1 for z in psum if z in NAMEDSET)))
out["census"] = {"pi_167_20": pi_all[167], "partial_sums": [int(z) for z in psum],
                 "named_hits_pi": int(sum(1 for z in pi_all[167] if z in NAMEDSET)),
                 "named_hits_partial": int(sum(1 for z in psum if z in NAMEDSET)),
                 "base_rate_expected": float(tot),
                 "hadron_lookup": {k: ("pi_%d" % (pi_all[167].index(vv) + 1) if vv in pi_all[167] else
                                       ("sum_le_%d" % (psum.index(vv) + 1) if vv in psum else "absent"))
                                   for k, vv in hadron.items()}}

os.makedirs("_out", exist_ok=True)
open("_out/28_theorem_16K_directed_euler_product.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/28_theorem_16K_directed_euler_product.json", "w"), indent=1)
