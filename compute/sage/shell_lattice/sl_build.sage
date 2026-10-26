# sl_build.sage p : the CM(-108) Hom lattices of Brandt level p split along the CM plane; exact shell coefficients.
# Writes sl_<p>.json (per-pair data + exact c_jm) and prints checks. Only this folder is written.
import sys, json, time, math
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); JM = int(sys.argv[2]) if len(sys.argv) > 2 else 40
assert is_prime(p) and p % 3 == 2
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
A = Br.quaternion_algebra()
# --- CM cells exactly as build_level.sage, keeping the element x (trace -6, norm 36, optimal) ---
cells = []; mus = {}
for i in range(H):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(37)
    xs = []
    for v in sv[36]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -6 and not any((x / d) in O for d in [2, 3]): xs.append(x)
    if xs:
        cells.append(i); mus[i] = xs
log("H = %d, CM cells %s, #x per cell %s" % (H, cells, [len(mus[c]) for c in cells]))
assert len(cells) == 3
mu = {c: mus[c][0] + 3 for c in cells}          # mu^2 = -27
for c in cells: assert mu[c] ** 2 == -27
def coords(x): return vector(QQ, list(x))
K3 = CyclotomicField(3); z3 = K3.gen()
out = {"p": p, "cells": cells, "pairs": []}
NMAXc = 60
# --- per pair ---
pairdata = {}
for ia, a in enumerate(cells):
    for ib, b in enumerate(cells):
        L = Lid[a].multiply_by_conjugate(Lid[b]); bl = L.basis()
        NL = QQ(Lid[a].norm() * Lid[b].norm())
        Mt = matrix(QQ, [coords(x) for x in bl]); Mi = Mt.inverse()
        G = matrix(QQ, 4, 4, lambda k, l: (bl[k] * bl[l].conjugate()).reduced_trace() / 2) / NL
        assert G.denominator() == 1 or all((2 * G)[k, l] in ZZ for k in range(4) for l in range(4))
        mub_inv = mu[b] ** -1
        S = matrix(QQ, [coords(mu[a] * x * mub_inv) * Mi for x in bl])
        assert S * S == 1
        res = {}
        for sgn in (1, -1):
            Ss = sgn * S
            M = (Ss - 1); d = M.denominator(); Mz = (d * M).change_ring(ZZ)
            Kp = Mz.left_kernel().basis_matrix()   # saturated rank-2 sublattice of Z^4 (L-coords)
            Gp = Kp * G * Kp.transpose()
            res[sgn] = (Ss, Kp, Gp)
        # the CM plane is the one whose restricted form has Gram det 27 (disc -108)
        dets = {sg: res[sg][2].det() for sg in (1, -1)}
        sg = [s_ for s_ in (1, -1) if dets[s_] == 27]
        assert len(sg) == 1, dets
        sg = sg[0]; Ss, Kp, Gp = res[sg]
        # adapted unimodular basis
        Dm, U, V = Kp.change_ring(ZZ).smith_form()
        E = V.inverse()
        assert E.det() in (1, -1)
        # first two rows of E span Kp
        assert matrix(ZZ, E[:2]).row_space() == Kp.row_space()
        Pp = (1 + Ss) / 2; Pm = (1 - Ss) / 2
        Ei = E.inverse()
        rr = []
        for k in (2, 3):
            w = (E[k] * Pp) * Ei
            assert w[2] == 0 and w[3] == 0
            rr.append([w[0], w[1]])
        Gplus = matrix(QQ, E[:2]) * G * matrix(QQ, E[:2]).transpose()
        F = matrix(QQ, [E[2] * Pm, E[3] * Pm])
        Gminus = F * G * F.transpose()
        pairdata[(ia, ib)] = dict(Gplus=Gplus, Gminus=Gminus, r=matrix(QQ, rr), sgn=sg, dets=dets)
        out["pairs"].append(dict(a=int(a), b=int(b), ia=ia, ib=ib, sgn=int(sg),
                                 Gplus=[[str(x) for x in row] for row in Gplus],
                                 Gminus=[[str(x) for x in row] for row in Gminus],
                                 r=[[str(x) for x in row] for row in rr],
                                 det_other=str(dets[-sg]), det_minus=str(Gminus.det())))
        log("pair (%d,%d): G+ = %s, (108/p)G- = %s, r = %s, det(other plane) = %s" %
            (ia, ib, list(Gplus), list(Gminus * 108 / p), rr, dets[-sg]))
# --- check 1: theta of each L from the split equals Sage's theta series; window part ---
def enum2(Gm, bound, sh=(0, 0)):
    """integer v in Z^2 with (v+sh) Gm (v+sh)^T <= bound (Gm pos def rational); returns (v0, v1, value)"""
    a_, b_, c_ = Gm[0, 0], Gm[0, 1], Gm[1, 1]
    detg = a_ * c_ - b_ ** 2
    s0, s1 = QQ(sh[0]), QQ(sh[1])
    vmax = int(math.floor(math.sqrt(float(bound * a_ / detg)))) + 2
    outv = []
    for y in range(int(math.floor(-vmax - float(s1))), int(math.ceil(vmax - float(s1))) + 1):
        Y = y + s1
        disc = float(b_ * Y) ** 2 - float(a_) * (float(c_) * Y * Y - float(bound))
        if disc < -1e-9: continue
        disc = max(disc, 0.0)   # boundary points (value == bound) must not be lost to rounding
        x0 = (-float(b_) * Y - math.sqrt(disc)) / float(a_) - float(s0); x1 = (-float(b_) * Y + math.sqrt(disc)) / float(a_) - float(s0)
        for x in range(int(math.floor(x0)) - 1, int(math.ceil(x1)) + 2):
            v = vector(QQ, [x + s0, Y])
            q = v * Gm * v
            if q <= bound: outv.append((x, y, q))
    return outv
ok_theta = True
for (ia, ib), d in pairdata.items():
    a, b = cells[ia], cells[ib]
    th = Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(NMAXc + 1)
    cnt = [0] * (NMAXc + 1)
    Bv = enum2(d["Gminus"], NMAXc)
    Av = enum2(d["Gplus"], NMAXc)
    for (x3, x4, qb) in Bv:
        c = vector(QQ, [x3, x4]) * d["r"]
        for (x1, x2, qa) in enum2(d["Gplus"], NMAXc - qb, (c[0], c[1])):
            n = qa + qb
            if n <= NMAXc:
                assert n in ZZ
                cnt[int(n)] += 1
    if [int(x) for x in th[:NMAXc + 1]] != cnt:
        ok_theta = False; log("theta mismatch at pair", ia, ib, [(n_, int(th[n_]), cnt[n_]) for n_ in range(NMAXc + 1) if int(th[n_]) != cnt[n_]][:6], "len th", len(th))
log("check: split decomposition reproduces theta_series_vector of all 9 L_ab to n = %d: %s" % (NMAXc, ok_theta))
# window: sum_ab z^(b-a) theta(Lambda_ab) vs 6 a_eta
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(NMAXc)
aeta = [0] * (NMAXc + 1)
for dd in range(1, NMAXc + 1):
    if moebius(dd) == 0: continue
    for m_ in range(1, NMAXc // dd + 1): aeta[dd * m_] += moebius(dd) * zl[m_ - 1]
win = [K3(0)] * (NMAXc + 1)
for (ia, ib), d in pairdata.items():
    for (x1, x2, q) in enum2(d["Gplus"], NMAXc):
        win[int(q)] += z3 ** ((ib - ia) % 3)
ok_win = all(win[n] == 6 * aeta[n] for n in range(1, NMAXc + 1)) and win[0] == 0
log("check: sum_ab zeta^(b-a) theta(L_ab cap K) = 6 theta_eta exactly to n = %d: %s" % (NMAXc, ok_win))
out["checks"] = {"split_reproduces_theta": bool(ok_theta), "Kpart_is_6theta_eta": bool(ok_win)}
# --- j integrality and exact shell coefficients ---
N27 = 1
for d in pairdata.values(): N27 = lcm(N27, d["r"].denominator())
Kc = CyclotomicField(lcm(3, N27)); zc = Kc.gen(); zz3 = zc ** (Kc.zeta_order() // 3)
log("coset denominators lcm = %d; working in Q(zeta_%d)" % (N27, Kc.zeta_order()))
coef = {}   # (j,m) -> element of Kc, coefficient / sqrt(p/108)
jint = True
for (ia, ib), d in pairdata.items():
    pref = sqrt(QQ(27) / d["Gplus"].det()); assert pref == 1
    Gi = d["Gplus"].inverse()
    Bv = enum2(d["Gminus"], QQ(p) / 108 * JM)
    Xi = enum2(27 * Gi, JM)
    for (x3, x4, qb) in Bv:
        if (x3, x4) == (0, 0): continue
        j = qb * 108 / p
        if j not in ZZ: jint = False; continue
        c = vector(QQ, [x3, x4]) * d["r"]
        for (y1, y2, m_) in Xi:
            ph0 = y1 * c[0] + y2 * c[1]; ph = ph0 - floor(ph0)   # NB: Sage QQ % 1 is not the fractional part
            e = ph * Kc.zeta_order()
            assert e in ZZ
            key = (int(j), int(m_))
            coef[key] = coef.get(key, Kc(0)) + zz3 ** ((ib - ia) % 3) * zc ** int(e)
log("j = 108 n(beta)/p integral for all beta with j <= %d: %s" % (JM, jint))
out["checks"]["j_integral"] = bool(jint)
rows = []
for key in sorted(coef):
    v = coef[key]
    if v == 0: continue
    cv = complex(v.complex_embedding())
    rows.append(dict(j=key[0], m=key[1], exact=str(v), re=cv.real, im=cv.imag,
                     minpoly=str(v.minpoly()) if v.is_integral() else "?"))
out["coef_over_sqrt_p108"] = rows
out["zero_mode"] = {str(k): str(v) for k, v in coef.items() if k[1] == 0}
for r_ in rows:
    if r_["j"] <= 9 and r_["m"] <= 9:
        log("c_{%d,%d}/sqrt(p/108) = %.10f %+.2ei   (%s)" % (r_["j"], r_["m"], r_["re"], r_["im"], r_["minpoly"]))
json.dump(out, open("sl_%d.json" % p, "w"), indent=1)
log("wrote sl_%d.json" % p)
