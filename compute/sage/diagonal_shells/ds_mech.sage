# ds_mech.sage p : per-pair decomposition of c_jm from the pair data in sl_<p>.json (enum2 copied verbatim from sl_build.sage).
# c_jm/sqrt(p/108) = sum_ab zeta3^(ib-ia) P_ab(j,m),  P_ab(j,m) = sum_{x: (108/p) x G- x = j} sum_{y: y (27 G+^-1) y = m} e(x r y).
import sys, json, math
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); JM = int(sys.argv[2]) if len(sys.argv) > 2 else 100
J = json.load(open("sl_%d.json" % p))
Kc = CyclotomicField(54); z = Kc.gen(); z3 = z**18
def enum2(Gm, bound, sh=(0, 0)):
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
P = {}
pairs = []
for pr in J["pairs"]:
    Gp, Gm, r = M(pr["Gplus"]), M(pr["Gminus"]), M(pr["r"])
    ia, ib = pr["ia"], pr["ib"]
    Bv = [(x3, x4, q * 108 / p) for (x3, x4, q) in enum2(Gm, QQ(p) / 108 * JM) if (x3, x4) != (0, 0)]
    Xi = enum2(27 * Gp.inverse(), JM)
    T = {}
    for (x3, x4, j) in Bv:
        c = vector(QQ, [x3, x4]) * r
        for (y1, y2, m) in Xi:
            ph0 = y1 * c[0] + y2 * c[1]; ph = ph0 - floor(ph0)
            T[(int(j), int(m))] = T.get((int(j), int(m)), Kc(0)) + z ** int(ph * 54)
    P[(ia, ib)] = T
    pairs.append((ia, ib, Gp, Gm * 108 / p, r))
def c(j, m): return sum(z3 ** ((ib - ia) % 3) * P[(ia, ib)].get((j, m), Kc(0)) for (ia, ib) in P)
# consistency with the stored table
stored = {(rr["j"], rr["m"]): Kc(sage_eval(rr["exact"], locals={"zeta54": z})) for rr in J["coef_over_sqrt_p108"]}
keys = set(stored) | set(k for T in P.values() for k in T)
print("p=%d: reconstruction equals stored table on all %d keys: %s" % (p, len(keys), all(c(*k) == stored.get(k, Kc(0)) for k in keys)))
def show(j, m):
    parts = []
    for (ia, ib) in sorted(P):
        v = P[(ia, ib)].get((j, m), None)
        parts.append("(%d%d):%s" % (ia, ib, "-" if v is None else ("0" if v == 0 else "nz")))
    return " ".join(parts)
V = [1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37, 43, 49, 52, 61, 63, 64, 67, 73, 76, 79, 81, 91, 97, 100]
print("pair forms: (ia,ib) | G+ | (108/p)G-")
for (ia, ib, Gp, Gmn, r) in pairs: print("  (%d,%d) w=z3^%d  G+=%s  J=%s" % (ia, ib, (ib - ia) % 3, list(Gp), list(Gmn)))
for (j, m) in [(4, 4), (9, 9), (16, 16), (27, 1), (27, 27), (1, 16), (1, 49), (49, 49), (1, 64), (1, 81), (4, 28), (9, 27), (36, 36), (7, 7), (13, 13), (25, 25)]:
    print("(%d,%d) c=%s  per pair [-: no terms, 0: terms cancel inside the pair, nz]: %s" % (j, m, c(j, m), show(j, m)))
# classify every zero of the square: A = no terms at all, B = every pair sum is 0, C = pair sums nonzero, cancel through the zeta3 weights
cls = {}
for j in V:
    for m in V:
        if c(j, m) != 0: continue
        vs = [P[k].get((j, m), None) for k in P]
        if all(v is None for v in vs): t = "A"
        elif all(v is None or v == 0 for v in vs): t = "B"
        else: t = "C"
        cls.setdefault(t, []).append((j, m))
for t in sorted(cls): print("class %s (%d): %s" % (t, len(cls[t]), cls[t]))
json.dump({t: [[int(a), int(b)] for a, b in v] for t, v in cls.items()}, open("mech_%d.json" % p, "w"))
