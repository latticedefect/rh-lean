# wis_nodes.sage -- node values of the W-parity edge parts g+-(u) on rotated rays u = e^{v + i alpha}, in ball arithmetic.
# Usage: sage wis_nodes.sage inp_<tag>.npz out_<tag>.npz [PREC]
# Input: integer (or float) coefficients S, D, a, the level p, window N, first non-zero dual index n0, target weight tw (6 for the
# eta row: g = theta_S - 6 theta_a; 0 for a control: g = theta_S).  With S+- = (S +- D)/2, for |u| >= 1:
#   g+(u) = theta_{S+ - (tw/2) a}(u) - (tw/2) sqrt(Nr) u^-1 theta_a(Nr u),   g-(u) = theta_{S- - (tw/2) a}(u) + (tw/2) sqrt(Nr) u^-1 theta_a(Nr u),
# and g+-(u) = +- u^-2 g+-(1/u) for |u| < 1 (the iota-parity, from theta_S(1/y) = y^2 theta_D(y), D as Sage stores it).
# theta_c(u) = sum c(n) e^{-lam n u}, lam = 2 pi/sqrt p, Nr = p/108.  Bands in t with a rotation angle alpha each; Gauss-Legendre
# panels in v = log r (20 points).  Output complex128 w_k g+-(u_k) (rounded from 256-bit balls) and the max relative radius.
import sys, math, time
import numpy as np
inp, outp = sys.argv[1], sys.argv[2]
PREC = int(sys.argv[3]) if len(sys.argv) > 3 else 256
Z = np.load(inp)
p = int(Z["p"]); N = int(Z["N"]); n0 = int(Z["n0"]); tw = float(Z["tw"])
S = Z["S"]; D = Z["D"]; a = Z["a"]
isint = S.dtype.kind == 'i'
CB = ComplexBallField(PREC); RB = RealBallField(PREC)
lam_f = 2 * math.pi / math.sqrt(p); Nr_f = p / 108.0; X = lam_f * Nr_f
lam = 2 * RB.pi() / RB(p).sqrt(); Nr = RB(p) / 108; mu = lam * Nr
half = QQ(1) / 2
def coerce(v):
    return [ZZ(int(x)) for x in v] if isint else [QQ(float(x)) for x in v]
cp = coerce(S + D); cm = coerce(S - D); ca = coerce(a)
# 2 (S+ - tw/2 a) = S + D - tw a ; tw is 6 or 0
twq = QQ(int(round(tw)))
assert twq == tw
NMAX = len(S) - 1
Pc = [cp[n] - twq * ca[n] for n in range(NMAX + 1)]; Mc = [cm[n] - twq * ca[n] for n in range(NMAX + 1)]
Pc[0] = 0; Mc[0] = 0
ca[0] = 0
R = PolynomialRing(CB, 'z')
cmax = max(max(abs(float(x)) for x in Pc), max(abs(float(x)) for x in Mc), 1.0)
# truncation levels
levels = sorted(set([min(NMAX, int(math.ceil(max(n0, 8) * 1.12 ** k))) for k in range(0, 200)]))
levels = [L for L in levels if L <= NMAX]
if levels[-1] != NMAX: levels.append(NMAX)
PP = {L: R(Pc[:L + 1]) for L in levels}; MM = {L: R(Mc[:L + 1]) for L in levels}
AM = len(a) - 1
alevels = sorted(set([min(AM, int(math.ceil(8 * 1.12 ** k))) for k in range(0, 200)]))
QQp = {L: R(ca[:L + 1]) for L in alevels}
def pick(levs, need):
    for L in levs:
        if L >= need: return L
    raise RuntimeError("need degree %d > available %d" % (need, levs[-1]))
TARG = 4 * X + 60 + math.log(cmax * 1e3)
def gpm_big(u):
    """g+, g- at complex ball u with |u| >= 1 (closed forms)."""
    ur = float(u.real().mid())
    need = int(math.ceil(Nr_f + TARG / (lam_f * ur))) + 1
    L = pick(levels, min(need, NMAX)) if need <= NMAX else None
    if L is None: raise RuntimeError("theta needs n up to %d > NMAX %d (Re u = %.4g)" % (need, NMAX, ur))
    z = (-lam * u).exp()
    gp = PP[L](z) * half; gm = MM[L](z) * half
    if tw != 0:
        needa = int(math.ceil(1 + TARG / (lam_f * Nr_f * ur))) + 1
        La = pick(alevels, needa)
        w = (-mu * u).exp()
        T = (twq * half) * Nr.sqrt() / u * QQp[La](w)
        gp = gp - T; gm = gm + T
    return gp, gm
def gpm(u):
    if float(u.abs().mid()) >= 1.0:
        return gpm_big(u)
    ui = 1 / u
    gp, gm = gpm_big(ui)
    f = ui * ui            # u^-2
    return f * gp, -f * gm
def gl_panels(u0, u1, h, npt=20):
    x, w = np.polynomial.legendre.leggauss(npt)
    m = max(1, int(math.ceil((u1 - u0) / h)))
    e = np.linspace(u0, u1, m + 1); A = e[:-1, None]; B = e[1:, None]
    return (0.5 * (B - A) * x + 0.5 * (A + B)).ravel(), (0.5 * (B - A) * w).ravel()
import os
TTOP = float(os.environ.get("WIS_TTOP", "40.6"))
BANDS = [(0.0, 4.0), (4.0, 8.0), (8.0, 12.0), (12.0, 16.0), (16.0, 20.0), (20.0, 24.0), (24.0, 28.0), (28.0, 32.0), (32.0, 36.0), (36.0, 40.6)]
if TTOP > 40.6:
    BANDS = BANDS[:-1] + [(36.0, 40.0)] + [(40.0 + 4 * k, min(44.0 + 4 * k, TTOP)) for k in range(int(math.ceil((TTOP - 40.0) / 4)))]
def band_alpha(lo, hi):
    tm = 0.5 * (lo + hi)
    a1 = math.asin(min(1.0, tm / (2 * X)))
    a2 = math.pi / 2 - min(math.pi / 2, 8.0 / hi)
    return max(0.0, min(a1, a2))
out = {}
t0 = time.time()
nb = n0 if n0 > 0 else 1
for k, (lo, hi) in enumerate(BANDS):
    al = band_alpha(lo, hi); cal = math.cos(al)
    THR = 110.0
    rhi = 1.0
    while lam_f * nb * rhi * cal - 3.0 * math.log(rhi) < THR: rhi *= 1.1
    rlo = 1.0
    while lam_f * max(N, 1) * cal / rlo - 3.0 * math.log(1 / rlo) < THR: rlo /= 1.1
    omega = hi + 40.0 * math.tan(al) + 40
    h = min(0.05, 6.0 / omega)
    v, w = gl_panels(math.log(rlo), math.log(rhi), h, 20)
    GP = np.zeros(len(v), complex); GM = np.zeros(len(v), complex); rr = 0.0
    RP = np.zeros(len(v)); RM = np.zeros(len(v))
    alb = RB(al)
    for i in range(len(v)):
        u = CB(RB(v[i]).exp() * alb.cos(), RB(v[i]).exp() * alb.sin())
        gp, gm = gpm(u)
        RP[i] = float(gp.abs().rad()); RM[i] = float(gm.abs().rad())
        for G, val in ((GP, gp), (GM, gm)):
            G[i] = complex(float(val.real().mid()), float(val.imag().mid()))
            m = float(val.abs().mid())
            if m > 0: rr = max(rr, float(val.abs().rad()) / m)
    out["b%d_v" % k] = v; out["b%d_w" % k] = w; out["b%d_alpha" % k] = al
    out["b%d_gp" % k] = w * GP; out["b%d_gm" % k] = w * GM; out["b%d_relrad" % k] = rr
    out["b%d_radp" % k] = w * RP; out["b%d_radm" % k] = w * RM
    print("[%s %6.1fs] band %d [%g,%g) alpha=%.4f nodes=%d v in [%.2f,%.2f] max rel radius %.2e; sum w|rad| / max w|g|: + %.2e  - %.2e" % (inp, time.time() - t0, k, lo, hi, al, len(v), v[0], v[-1], rr, np.sum(w*RP)/np.max(np.abs(w*GP)), np.sum(w*RM)/np.max(np.abs(w*GM))), flush=True)
out["bands"] = np.array(BANDS); out["p"] = p; out["X"] = X; out["N"] = N; out["n0"] = n0; out["tw"] = tw
np.savez(outp, **out)
print("done", outp, "%.1fs" % (time.time() - t0))
