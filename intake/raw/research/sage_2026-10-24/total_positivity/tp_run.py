# total_positivity: all tests for one kernel.  Usage: sage -python tp_run.py KERNEL  -> tp_KERNEL.json (log on stdout)
# KERNEL in polya, eta108, triv5003, eta5003, eta20021, triv20021, gauss, gumbel, box  (see tp_common.py)
#
# 1. value grid phi(k h), h = 0.01, |kh| <= X, at DPS digits; checks (transform at 0, evenness / Fricke)
# 2. coalescent PF_k test: Dk(x) = det[(-1)^j phi^{(i+j)}(x)]_{i,j<k} >= 0 is necessary for PF_k (limit of minors with
#    coalescing u's and v's: det -> prod_{i<j}(u_j-u_i)(v_j-v_i)/(prod i!)^2 * Dk); x in [-8, 8] step 0.05, k = 2..6
# 3. PF_k minors det[phi(u_i - v_j)], u_1<..<u_k, v_1<..<v_k on the 0.01 lattice in [-R, R]: random (log-uniform
#    spacings 0.05..1.5) and structured (equal spacing s, starts on a lattice), k = 2..6; R = 3 (items A-C) and
#    R = U in {0.5, 1, 2, 4} (item E). Normalised minor = det / prod of row 2-norms. Negatives and each order's minimum
#    are recomputed with directly evaluated entries at 2*DPS - 40 digits.
# 4. Toeplitz sections T_N = [phi((i-j) delta - s)]_{i,j<N} (a PF minor with u_i = i delta, v_j = j delta + s): the
#    first N with det T_N < 0 (leading-pivot elimination), delta in DELTAS, shifts s; recheck at higher precision.
# 5. moments b_m = int u^{2m} phi, c_m = int u^{2m+1} phi (trapezoid on the grid, exponentially accurate), m <= 46;
#    gamma(n) = n! b_n/(2n)! (GORZ normalisation: F(w) = sum gamma(n) w^n/n! with F(-z^2) = transform at z, i.e. F(w) =
#    A(i sqrt w)); Jensen J^{d,n}(X) = sum_j C(d,j) gamma(n+j) X^j, d <= 6, n <= 20: hyperbolic?; for the odd part
#    gammaB(n) = n! c_n/(2n+1)!; Toeplitz (ASWE/Edrei) minors of a_n = gamma(n)/n! = b_n/(2n)!, orders 2..6.
import sys, os, json, time, math, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import mpmath as mp
import sympy
from tp_common import *
sys.stdout.reconfigure(line_buffering=True)

NAME = sys.argv[1]
DPS = 80
mp.mp.dps = DPS
T0 = time.time()
def log(*a): print("[%7.1fs] %s:" % (time.time() - T0, NAME), *a)
random.seed(20261024 + sum(map(ord, NAME)))

K = make_kernel(NAME)
H = 100                                    # grid points per unit u
X = 10.0 if NAME[:3] in ("tri", "eta") and NAME != "eta108" else 8.0
NX = int(X * H)
res = dict(kernel=NAME, note=K.note, dps=DPS, grid_h=1.0 / H, grid_X=X, even=K.even)

# ---------------------------------------------------------------- 1. grid
t = time.time()
G = [K(mp.mpf(k) / H) for k in range(-NX, NX + 1)]
def phi_i(k):                                  # phi at k/H
    return G[k + NX]
res["t_grid"] = time.time() - t
pos = all(g >= 0 for g in G); strict = all(g > 0 for g in G)
res["phi_nonneg_on_grid"] = pos; res["phi_pos_on_grid"] = strict
h = mp.mpf(1) / H
I0 = h * mp.fsum(G)
res["integral_phi"] = mp.nstr(I0, 30)
odd = mp.fsum(abs(G[i] - G[2 * NX - i]) for i in range(len(G))); tot = mp.fsum(abs(G[i] + G[2 * NX - i]) for i in range(len(G)))
res["odd_over_even_L1"] = float(odd / tot)
log("grid %d pts in %.1fs; phi>=0: %s, >0: %s; int phi = %s; ||phi_o||_1/||phi_e||_1 = %.3e" % (len(G), res["t_grid"], pos, strict, mp.nstr(I0, 25), res["odd_over_even_L1"]))
if NAME in ("polya", "eta108"):
    us = [mp.mpf(x) / 10 for x in range(1, 16)]
    dev = max(abs(K.direct(-u) / K(u) - 1) for u in us)
    res["evenness_direct_sum_max_rel_dev_u_le_1.5"] = mp.nstr(dev, 3)
    log("evenness, direct sum at -u vs phi(u), u in [0.1,1.5]: max rel dev %s" % mp.nstr(dev, 3))
if NAME.startswith("triv") or (NAME.startswith("eta") and NAME != "eta108"):
    us = [mp.mpf(x) / 20 for x in range(1, 13)]
    dev = max(abs(K.direct(-u) / K(-u) - 1) for u in us)
    res["fricke_direct_vs_Dside_max_rel_dev_u_in_-0.6_0"] = mp.nstr(dev, 3)
    log("Fricke: direct S-sum at u<0 vs D side, u in [-0.6,-0.05]: max rel dev %s" % mp.nstr(dev, 3))
if NAME == "polya":
    xi = lambda s: s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    res["ref_Xi0"] = mp.nstr(xi(mp.mpf(1) / 2), 30)
    log("check: int Phi = %s vs xi(1/2) = %s" % (mp.nstr(I0, 25), mp.nstr(xi(mp.mpf(1) / 2), 25)))
if NAME == "eta108":
    try:
        import cypari2; pari = cypari2.Pari(); pari.set_real_precision(60)
        L = pari('lfundiv(lfuncreate(x^3-2),lfuncreate(1))')
        lam = pari.lfunlambda(L, pari('1/2'))
        ref = mp.mpf(str(lam).replace(' E', 'e')) / 2
        res["ref_Lambda_half_pari_over_2"] = mp.nstr(ref, 30)
        log("check: int phi = %s vs lfunlambda(L(eta),1/2)/2 = %s (PARI's Lambda = Gamma_R(s)Gamma_R(s+1) 108^{s/2} L = 2 x ours)" % (mp.nstr(I0, 25), mp.nstr(ref, 25)))
    except Exception as e:
        log("pari check failed:", e)

# ---------------------------------------------------------------- 2. coalescent determinants
t = time.time()
coal = {}
if NAME != "box":
    xs = [mp.mpf(k) / 20 for k in range(-160, 161)]
    DER = []
    for x in xs:
        if NAME == "gauss":
            e = mp.exp(-x * x); DER.append([(-1) ** m * mp.hermite(m, x) * e for m in range(11)])
        elif NAME == "gumbel":
            DER.append(Family(1, 1, [1], c=[1]).derivs(x, 10))
        else:
            DER.append(K.derivs(x, 10))
    for k in range(2, 7):
        vals = []
        for x, d in zip(xs, DER):
            M = mp.matrix(k, k)
            for i in range(k):
                for j in range(k): M[i, j] = (-1) ** j * d[i + j]
            if d[0] == 0 or all(M[i, j] == 0 for i in range(k) for j in range(k)): vals.append((float(x), None)); continue
            dd, nm = norm_minor(M); vals.append((float(x), nm))
        good = [(x, v) for x, v in vals if v is not None]
        neg = [x for x, v in good if v < 0]
        vmin = min(good, key=lambda z: z[1])
        coal[k] = dict(min_norm=mp.nstr(vmin[1], 6), x_at_min=vmin[0], n_neg=len(neg),
                       neg_x_ranges=None)
        # contiguous negative ranges
        rngs = []; cur = None
        for x, v in good:
            if v < 0:
                cur = [x, x] if cur is None else [cur[0], x]
            elif cur is not None: rngs.append(cur); cur = None
        if cur is not None: rngs.append(cur)
        coal[k]["neg_x_ranges"] = rngs
        coal[k]["profile"] = [[x, mp.nstr(v, 4) if v is not None else None] for x, v in vals[::8]]
        log("coalescent D_%d(x), x in [-8,8] step .05: min normalised %s at x = %.2f; negative at %d points %s" % (
            k, mp.nstr(vmin[1], 4), vmin[0], len(neg), rngs[:6]))
res["coalescent"] = coal; res["t_coalescent"] = time.time() - t


# ---------------------------------------------------------------- 3. PF_k minors
def spacing_draw(k, span):
    for _ in range(100):
        s = [int(round(math.exp(random.uniform(math.log(5), math.log(150))))) for _ in range(k - 1)]
        if sum(s) > span:
            f = span / sum(s); s = [max(5, int(x * f)) for x in s]
        if sum(s) <= span: return s
    return [5] * (k - 1)

def configs(k, R, nrand, nstruct):
    """Lattice integer positions (units 1/H) in [-R H, R H]."""
    RH = int(round(R * H)); span = 2 * RH
    out = []
    for _ in range(nrand):
        su = spacing_draw(k, span); sv = spacing_draw(k, span)
        a = random.randint(-RH, RH - sum(su)); b = random.randint(-RH, RH - sum(sv))
        u = [a] + [a + sum(su[:i + 1]) for i in range(k - 1)]; v = [b] + [b + sum(sv[:i + 1]) for i in range(k - 1)]
        out.append(("rand", u, v))
    st = []
    for s in (5, 10, 20, 30, 50, 75, 100, 120, 150):
        if (k - 1) * s > span: continue
        starts = list(range(-RH, RH - (k - 1) * s + 1, max(5, RH // 12)))
        for a in starts:
            for b in starts:
                st.append(("struct", [a + i * s for i in range(k)], [b + i * s for i in range(k)]))
    random.shuffle(st)
    princ = [c for c in st if c[1] == c[2]]
    out += princ[: nstruct // 4] + [c for c in st if c[1] != c[2]][: nstruct - min(len(princ), nstruct // 4)]
    return out

def minor_from_grid(u, v):
    k = len(u); M = mp.matrix(k, k)
    for i in range(k):
        for j in range(k): M[i, j] = phi_i(u[i] - v[j])
    return M

HICACHE = {}
def minor_direct(u, v, dps):
    with mp.workdps(dps):
        k = len(u); M = mp.matrix(k, k); cache = HICACHE
        for i in range(k):
            for j in range(k):
                d = u[i] - v[j]
                if d not in cache: cache[d] = K(mp.mpf(d) / H)
                M[i, j] = cache[d]
        return norm_minor(M)

def pf_block(R, nrand, nstruct, tag):
    out = {}
    for k in range(2, 7):
        t = time.time()
        cf = configs(k, R, nrand, nstruct)
        recs = []
        for kind, u, v in cf:
            d, nm = norm_minor(minor_from_grid(u, v))
            recs.append((nm, kind, u, v))
        negs = [r for r in recs if r[0] < 0]
        nonzero = [r for r in recs if r[0] != 0]
        rmin = min(recs, key=lambda r: r[0])
        # recheck: minimum, and up to 12 most negative / 12 smallest-|.| negatives
        chk = sorted(negs, key=lambda r: r[0])[:4] + sorted(negs, key=lambda r: abs(r[0]))[:4]
        if rmin not in chk: chk.append(rmin)
        rechecked = []
        for r in chk:
            d2, nm2 = minor_direct(r[2], r[3], 2 * DPS - 40)
            rel = abs(nm2 - r[0]) / abs(nm2) if nm2 != 0 else mp.inf
            rechecked.append(dict(norm=mp.nstr(r[0], 6), norm_hi=mp.nstr(nm2, 6), rel_dev=mp.nstr(rel, 3), kind=r[1],
                                  u=[x / H for x in r[2]], v=[x / H for x in r[3]],
                                  du=[(r[2][i + 1] - r[2][i]) / H for i in range(k - 1)], dv=[(r[3][i + 1] - r[3][i]) / H for i in range(k - 1)],
                                  args_u_minus_v_range=[min(a - b for a in r[2] for b in r[3]) / H, max(a - b for a in r[2] for b in r[3]) / H]))
        confirmed = [c for c in rechecked if mp.mpf(c["norm_hi"]) < 0 and mp.mpf(c["rel_dev"]) < 1e-6]
        smallest_pos = min((r[0] for r in recs if r[0] > 0), default=None)
        o = dict(n_configs=len(recs), n_rand=sum(1 for r in recs if r[1] == "rand"), n_struct=sum(1 for r in recs if r[1] == "struct"),
                 n_zero=len(recs) - len(nonzero), n_neg=len(negs), n_neg_rand=sum(1 for r in negs if r[1] == "rand"),
                 min_norm=mp.nstr(rmin[0], 6), min_kind=rmin[1], min_u=[x / H for x in rmin[2]], min_v=[x / H for x in rmin[3]],
                 smallest_positive_norm=mp.nstr(smallest_pos, 4) if smallest_pos is not None else None,
                 rechecked=rechecked, n_neg_confirmed_in_recheck=len(confirmed), seconds=time.time() - t)
        if negs:
            # most negative, and its scale
            w = min(negs, key=lambda r: r[0])
            o["most_negative"] = dict(norm=mp.nstr(w[0], 6), u=[x / H for x in w[2]], v=[x / H for x in w[3]])
        out[k] = o
        log("%s PF_%d: %d configs (%d rand, %d struct), %d zero, min normalised minor %s (%s; u=%s v=%s); negatives %d (confirmed in recheck %d of %d)" % (
            tag, k, len(recs), o["n_rand"], o["n_struct"], o["n_zero"], o["min_norm"], rmin[1], o["min_u"], o["min_v"], len(negs), len(confirmed), len(rechecked)))
    return out

t = time.time()
res["pf_R3"] = pf_block(3.0, 1500, 700, "R=3")
res["pf_U"] = {}
for U in (0.5, 1.0, 2.0, 4.0):
    res["pf_U"][str(U)] = pf_block(U, 400, 200, "U=%g" % U)
res["t_pf"] = time.time() - t

# ---------------------------------------------------------------- 4. Toeplitz sections
t = time.time()
DELTAS = [0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.75, 1.0]
SHIFTS = [0.0] if K.even else [-2.0, -1.0, 0.0, 1.0, 2.0, 3.0]
toe = []
for dl in DELTAS:
    for s in SHIFTS:
        di = int(round(dl * H)); si = int(round(s * H))
        N = min(80, int((NX - abs(si)) / di) + 1)
        if N < 2: continue
        M = mp.matrix(N, N)
        for i in range(N):
            for j in range(N): M[i, j] = phi_i((i - j) * di - si)
        dets, first = leading_minors_signs(M)
        floorN = None
        if isinstance(first, tuple): floorN = first[1]; first = None
        rec = dict(delta=dl, shift=s, Nmax=N, first_neg_N=first, precision_floor_at_N=floorN)
        if first is not None:
            with mp.workdps(2 * DPS):
                Mh = mp.matrix(first, first); cache = {}
                for i in range(first):
                    for j in range(first):
                        a = (i - j) * di - si
                        if a not in cache: cache[a] = K(mp.mpf(a) / H)
                        Mh[i, j] = cache[a]
                dh, fh = leading_minors_signs(Mh)
                fh = str(fh) if isinstance(fh, tuple) else fh
                d_, nmh = norm_minor(Mh)
            rec.update(first_neg_N_hi=fh, norm_minor_at_first=mp.nstr(nmh, 5), args_range=[(-(first - 1) * di - si) / H, ((first - 1) * di - si) / H])
        toe.append(rec)
        log("Toeplitz delta=%.2f shift=%.1f: N<=%d (precision floor at N=%s), first N with det T_N < 0: %s %s" % (dl, s, N, floorN, first,
            ("(recheck at %d digits: %s, normalised det %s)" % (2 * DPS, rec["first_neg_N_hi"], rec["norm_minor_at_first"])) if first else ""))
res["toeplitz"] = toe; res["t_toeplitz"] = time.time() - t

# ---------------------------------------------------------------- 5. moments, Jensen, ASWE
t = time.time()
MM = 46
us = [mp.mpf(k) / H for k in range(-NX, NX + 1)]
b = [h * mp.fsum(u ** (2 * m) * g for u, g in zip(us, G)) for m in range(MM + 1)]
c = [h * mp.fsum(u ** (2 * m + 1) * g for u, g in zip(us, G)) for m in range(MM + 1)]
gamA = [mp.factorial(n) * b[n] / mp.factorial(2 * n) for n in range(MM + 1)]
gamB = [mp.factorial(n) * c[n] / mp.factorial(2 * n + 1) for n in range(MM + 1)]
res["moments_b"] = [mp.nstr(x, 60) for x in b]; res["moments_c"] = [mp.nstr(x, 60) for x in c]
res["gammaA"] = [mp.nstr(x, 60) for x in gamA]; res["gammaB"] = [mp.nstr(x, 60) for x in gamB]
log("b_0..3 = %s; c_0..3 = %s" % ([mp.nstr(x, 12) for x in b[:4]], [mp.nstr(x, 12) for x in c[:4]]))
if NAME == "polya":
    xi = lambda s: s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    with mp.workdps(50):
        d2 = mp.diff(xi, mp.mpf(1) / 2, 2); d4 = mp.diff(xi, mp.mpf(1) / 2, 4)
    res["check_b1_vs_xi''(1/2)"] = [mp.nstr(b[1], 25), mp.nstr(d2, 25)]; res["check_b2_vs_xi''''(1/2)"] = [mp.nstr(b[2], 25), mp.nstr(d4, 25)]
    log("check b_1 = %s vs xi''(1/2) = %s; b_2 = %s vs xi''''(1/2) = %s" % (mp.nstr(b[1], 20), mp.nstr(d2, 20), mp.nstr(b[2], 20), mp.nstr(d4, 20)))

def jensen_table(gam, tag):
    tab = {}
    for d in range(1, 7):
        for n in range(0, 21):
            co = [mp.binomial(d, j) * gam[n + j] for j in range(d + 1)]
            if all(x == 0 for x in co): continue
            try:
                r = mp.polyroots(co[::-1], maxsteps=400, extraprec=200)
            except Exception as e:
                tab["%d,%d" % (d, n)] = dict(err=str(e)); continue
            sc = max(abs(z) for z in r)
            im = max(abs(mp.im(z)) for z in r) / sc
            # exact Sturm count of real roots of the (rationally rounded) polynomial
            Xs = sympy.Symbol("X")
            P = sympy.Poly([sympy.Rational(int(mp.nint(x * mp.mpf(10) ** 70)), 10 ** 70) if x != 0 else 0 for x in [y / max(abs(z) for z in co) for y in co[::-1]]], Xs)
            nreal = P.count_roots()
            tab["%d,%d" % (d, n)] = dict(hyperbolic=bool(nreal == d), n_real_roots_sturm=int(nreal), max_rel_im=mp.nstr(im, 3),
                                         roots=[mp.nstr(mp.re(z), 8) for z in r] if d <= 3 else None,
                                         coeff_signs="".join("+" if x > 0 else ("-" if x < 0 else "0") for x in co))
    nh = [k for k, v in tab.items() if not v.get("hyperbolic", False)]
    log("Jensen %s: %d (d,n) pairs, non-hyperbolic: %s" % (tag, len(tab), nh[:20]))
    return tab, nh

def aswe(gam, tag):
    a = [gam[n] / mp.factorial(n) for n in range(MM + 1)]
    out = {}
    for k in range(2, 7):
        recs = []
        for n in range(0, MM - k + 2):              # consecutive Toeplitz minors det[a_{n+i-j}]
            M = mp.matrix(k, k)
            for i in range(k):
                for j in range(k):
                    m = n + i - j; M[i, j] = a[m] if 0 <= m <= MM else 0
            recs.append(("consec", n, norm_minor(M)[1]))
        for _ in range(1500):
            rows = sorted(random.sample(range(0, MM + 1), k)); cols = sorted(random.sample(range(0, MM + 1), k))
            if max(rows) - min(cols) > MM: continue
            M = mp.matrix(k, k)
            for i in range(k):
                for j in range(k):
                    m = rows[i] - cols[j]; M[i, j] = a[m] if 0 <= m <= MM else 0
            recs.append(("rand", (rows, cols), norm_minor(M)[1]))
        nz = [r for r in recs if r[2] != 0]
        neg = [r for r in recs if r[2] < 0]
        rmin = min(nz, key=lambda r: r[2]) if nz else None
        out[k] = dict(n=len(recs), n_nonzero=len(nz), n_neg=len(neg), min_norm=mp.nstr(rmin[2], 5) if rmin else None,
                      min_at=str(rmin[1]) if rmin else None, neg_examples=[(r[0], str(r[1]), mp.nstr(r[2], 4)) for r in sorted(neg, key=lambda r: r[2])[:5]])
        log("ASWE %s PF_%d: %d minors (%d nonzero), negatives %d, min normalised %s at %s" % (tag, k, len(recs), len(nz), len(neg), out[k]["min_norm"], out[k]["min_at"]))
    return out

if NAME != "box":
    res["jensen_A"], res["jensen_A_nonhyp"] = jensen_table(gamA, "A (even part)")
    res["aswe_A"] = aswe(gamA, "A")
    if not K.even:
        res["jensen_B"], res["jensen_B_nonhyp"] = jensen_table(gamB, "B/z (odd part)")
        res["aswe_B"] = aswe(gamB, "B")
res["t_moments"] = time.time() - t
res["t_total"] = time.time() - T0
json.dump(res, open(os.path.join(HERE, "tp_%s.json" % NAME), "w"), indent=1, default=str)
log("done, %.1fs" % res["t_total"])
