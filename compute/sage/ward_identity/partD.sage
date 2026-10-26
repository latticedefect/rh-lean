# partD.sage -- (b) the Grassmann counterterm exactly (symbolic) and to 50 digits; identity (I); pole bookkeeping.
import sys, time, json
import mpmath as mm
sys.stdout.reconfigure(line_buffering=True)
t0 = time.time()
def log(*a): print("[D %7.1fs]" % (time.time() - t0), *a)
out = {}
# ---- D1, D2: symbolic (Sage), L > 0 and s generic
var('u L s t'); assume(L > 0)
Kint = (exp((1 - s) * u) - exp(-u)) / u
dK = diff(Kint, s)                         # integrand of dK/ds
dK_closed = integrate(dK, u, 0, L)
target = -(1 - exp((1 - s) * L)) / (s - 1)
D2 = bool((dK_closed - target).simplify_full() == 0)
out['D2 symbolic: dK_L/ds == -(1 - P^{1-s})/(s-1), P = e^L'] = D2; log("D2 dK/ds = -(1-P^{1-s})/(s-1):", D2, " (Sage:", dK_closed.simplify_full(), ")")
# D1 coefficientwise in t = s - 1: [t^k] K_L = (-1)^k L^k/(k k!) (k>=1), [t^0] = Ein(L)
okD1 = True
for k in range(1, 9):
    lhs = integrate(diff(exp(-t * u), t, k).subs(t=0) / factorial(k) / u, u, 0, L)
    rhs = -(-1) ** (k + 1) * L ** k / (k * factorial(k))
    okD1 &= bool((lhs - rhs).simplify_full() == 0)
out['D1 symbolic: K_L(s) = Ein(L) - Ein((s-1)L), t^1..t^8'] = okD1; log("D1 K = Ein(L) - Ein((s-1)L), coefficients t^1..t^8:", okD1)
# ---- 50-digit numerics
mm.mp.dps = 60
def Ein(z): return mm.nsum(lambda k: (-1) ** (k + 1) * z ** k / (k * mm.factorial(k)), [1, mm.inf])
def Kq(Lv, sv): return mm.quad(lambda x: (mm.exp((1 - sv) * x) - mm.exp(-x)) / x, [0, Lv / 2, Lv])
def Kp(Lv, sv): return mm.diff(lambda z: Kq(Lv, z), sv)
pts = [mm.mpf(3), mm.mpc(2.5, 1), mm.mpc(1.5, 2), mm.mpc(0.7, 3), mm.mpf('1.25'), mm.mpc(0.5, 14.134725)]
rows = []
worst = {'K quad vs Ein': 0, "K' vs -(1-P^{1-s})/(s-1)": 0, 'exp K vs E1/li form (principal ei)': 0, 'exp K vs entire li form': 0, 'identity (I)': 0}
for p in [167, 1013, 5003]:
    Lv = mm.log(p)
    for sv in pts:
        K1 = Kq(Lv, sv); K2 = Ein(Lv) - Ein((sv - 1) * Lv)
        e1 = abs(K1 - K2) / max(1, abs(K1))
        dk = Kp(Lv, sv); dt = -(1 - mm.power(p, 1 - sv)) / (sv - 1)
        e2 = abs(dk - dt) / abs(dt)
        lif = mm.exp(mm.e1(Lv)) * mm.exp(mm.ei((1 - sv) * Lv)) / (sv - 1)
        e3 = abs(mm.exp(K1) - lif) / abs(mm.exp(K1))
        z = (1 - sv) * Lv
        lient = mm.exp(mm.euler) * z * mm.exp(-Ein(-z))            # entire exp(Ei(z))
        e3b = abs(mm.exp(K1) - (-mm.exp(mm.e1(Lv)) * lient / (sv - 1))) / abs(mm.exp(K1))
        zf = mm.zeta(sv) * mm.zeta(sv - 1) * (1 - mm.power(p, 1 - sv))
        rhs = -((sv - 1) * mm.zeta(sv)) * mm.zeta(sv - 1) * dk
        e4 = abs(zf - rhs) / abs(zf)
        rows.append((p, mm.nstr(sv, 8), mm.nstr(e1, 3), mm.nstr(e2, 3), mm.nstr(e3, 3), mm.nstr(e3b, 3), mm.nstr(e4, 3), mm.nstr(zf, 15)))
        for kk, e in zip(worst, [e1, e2, e3, e3b, e4]): worst[kk] = max(worst[kk], e)
        log(p, mm.nstr(sv, 8), "rel.err: K", mm.nstr(e1, 3), " K'", mm.nstr(e2, 3), " eK~li(principal)", mm.nstr(e3, 3),
            " eK~-li(entire)", mm.nstr(e3b, 3), " (I)", mm.nstr(e4, 3))
out['D3/D4 rows (p, s, K, Kprime, expK-li principal, expK+li entire, identity I, z_full(s))'] = rows
out['worst relative errors'] = {k: mm.nstr(v, 3) for k, v in worst.items()}
# ---- s -> 1 on the photon line: z_full(1) = -(log p)/2, z_res(1) = -(1-1/p)(log p)/2; residue at s = 2
pole = []
for p in [167, 1013, 5003]:
    h = mm.mpf(10) ** -35
    z1 = mm.zeta(1 + h) * mm.zeta(h) * (1 - mm.power(p, -h))
    r2 = h * mm.zeta(2 + h) * mm.zeta(1 + h) * (1 - mm.power(p, -1 - h))
    pole.append((p, mm.nstr(z1, 20), mm.nstr(-mm.log(p) / 2, 20), mm.nstr(r2, 20), mm.nstr(mm.zeta(2) * (1 - mm.mpf(1) / p), 20)))
    log("p =", p, " z_full(1) =", mm.nstr(z1, 20), " vs -(log p)/2 =", mm.nstr(-mm.log(p) / 2, 20),
        "; Res_{s=2} z_full =", mm.nstr(r2, 20), " vs zeta(2)(1-1/p) =", mm.nstr(mm.zeta(2) * (1 - mm.mpf(1) / p), 20))
out['photon line at s=1 and s=2 (p, z(1), -(log p)/2, Res_2, zeta(2)(1-1/p))'] = pole
# ---- (c) L_* residue at 1: L(1,chi_-3) E(1) vs 3 pi/sqrt(108); E(1) exact; Ward factors at s = 1
E1v = (1 + QQ(2) / 4) * (1 - QQ(1) / 3 + QQ(3) / 9)
Lchi1 = mm.pi / (3 * mm.sqrt(3))
chk_chi = mm.nsum(lambda n: (1 / (3 * n + 1) - 1 / (3 * n + 2)), [0, mm.inf])
out['E(1) exact'] = str(E1v); out['Res L_* at 1 vs 3pi/sqrt108'] = mm.nstr(abs(Lchi1 * E1v - 3 * mm.pi / mm.sqrt(108)), 3)
out['L(1,chi_-3) series vs pi/(3 sqrt 3)'] = mm.nstr(abs(chk_chi - Lchi1), 3)
log("E(1) =", E1v, "; |L(1,chi)E(1) - 3pi/sqrt(108)| =", out['Res L_* at 1 vs 3pi/sqrt108'], "; L(1,chi) check", out['L(1,chi_-3) series vs pi/(3 sqrt 3)'])
# ---- per prime: photonPoly_l(s) = (1 - l^{-s}) * ( -(s-1) dK_{log l}/ds ) (symbolic, exact)
okpp = []
for l in [2, 3, 5, 7, 11, 13, 167]:
    ph = 1 - (l + 1) * l ** (-s) + l * l ** (-2 * s)
    rhs = (1 - l ** (-s)) * (-(s - 1)) * target.subs(L=ln(l))
    okpp.append((l, bool((ph - rhs).simplify_full() == 0)))
out['photonPoly_l == (1-l^-s)(-(s-1) dK_{log l}/ds) symbolic'] = okpp; log("photonPoly_l = (1-l^{-s}) * (-(s-1) K'_{log l}(s)):", okpp)
# ---- Grassmann product: convergence and the log split (sanity), P = 10^5, s = 2, 1.3, 1.5+2i (Re s > 1)
mm.mp.dps = 30
gp = []
for sv in [mm.mpf(2), mm.mpf('1.3'), mm.mpc(1.5, 2)]:
    for P in [10 ** 3, 10 ** 5]:
        prs = [int(q) for q in prime_range(2, P + 1)]
        lg = mm.fsum(mm.log(1 - mm.power(q, -sv)) for q in prs)
        li = mm.ei((1 - sv) * mm.log(P))
        zz = (1 - sv) * mm.log(P); RPent = mm.exp(lg) * mm.exp(mm.euler) * zz * mm.exp(-Ein(-zz)); RPli = mm.exp(lg + li); Kl = Kq(mm.log(P), sv); RLean = mm.exp(lg + Kl)  # Lean: primes < n; here <= P (P not prime)
        gp.append((mm.nstr(sv, 6), P, mm.nstr(abs(RPli - 1 / mm.zeta(sv)), 4), mm.nstr(abs(RLean - 1 / ((sv - 1) * mm.zeta(sv))), 4),
                   mm.nstr(lg, 10), mm.nstr(li, 10), mm.nstr(abs(RPent + 1 / mm.zeta(sv)), 4)))
        log("s =", mm.nstr(sv, 6), "P =", P, " |R_P^li - 1/zeta| =", gp[-1][2], " |R^Lean - 1/((s-1)zeta)| =", gp[-1][3],
            " sum log(1-l^-s) =", gp[-1][4], " li(P^{1-s}) =", gp[-1][5], " |R_P^{li,entire} + 1/zeta| =", gp[-1][6])
out['Grassmann convergence (s, P, |R_li - 1/zeta|, |R_Lean - 1/Z|, prime sum, li)'] = gp
json.dump(out, open('partD.json', 'w'), indent=1, default=str)
log("saved partD.json")
