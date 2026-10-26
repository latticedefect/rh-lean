# ds_lib.sage : pair sums P_ab(j, m) from the pair data in sl_<p>.json, with separate bounds on j and m (enum2 verbatim from sl_build.sage).
import json, math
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
def _M(L): return matrix(QQ, [[QQ(s) for s in row] for row in L])
def pairsums_jm(p, JMj, JMm):
    J = json.load(open("sl_%d.json" % p)); P = {}
    for pr in J["pairs"]:
        Gp, Gm, r = _M(pr["Gplus"]), _M(pr["Gminus"]), _M(pr["r"])
        Bv = [(x3, x4, q * 108 / p) for (x3, x4, q) in enum2(Gm, QQ(p) / 108 * JMj) if (x3, x4) != (0, 0)]
        Xi = enum2(27 * Gp.inverse(), JMm); T = {}
        for (x3, x4, j) in Bv:
            c = vector(QQ, [x3, x4]) * r
            for (y1, y2, m) in Xi:
                ph0 = y1 * c[0] + y2 * c[1]; ph = ph0 - floor(ph0)
                T[(int(j), int(m))] = T.get((int(j), int(m)), Kc(0)) + z ** int(ph * 54)
        P[(pr["ia"], pr["ib"])] = T
    return P
