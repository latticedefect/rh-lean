# Task 2 (part b): the front |F_p - L| < 1e-6 and the classification of the zeros found by fz_zeros.sage.
# Usage: sage fz_front.sage 5003 20021 50021          -> front.json, front.log  (needs zeros_<p>.json, grid_<p>.npz)
# eta row: F_p(s) = Lambda_p(s)/(Gamma(s)(sqrt p/2pi)^s)/6, L = L(eta, s) = zeta_{Q(2^(1/3))}/zeta (PARI lfundiv,
#   conductor 108, gammaV [0,1]; = Dokchitser's). Zeros of L(eta) up to height 41: PARI lfunzeros.
# triv row (photon removed): F_p^0 = Sp^c/6 against L0c(s) = zeta_{Q(omega)}(s)(1+2*4^-s)(1-3^-s+3*9^-s)
#   - (36/(p-1)) zeta(s) zeta(s-1) (1 - p^(1-s))  (the window coefficients of S^c/6, RESULTS.md of brandt_rows).
# Front grid: sigma = grid sigma[::2] (step 0.04 on [-0.993, 2.947]), t = grid t[::5] (step 0.1 on [0.011, 40.311]).
# Front height t_f(sigma; eps) = first grid t where |F - L| >= eps, scanning up from t = 0.011.
# Zero classes (eta): in front = |F - L| < 1e-6 at the zero and at the 4 points zero +- 0.02, +- 0.02i;
#   on line = |Re rho - 1| < 1e-6; near L(eta) zero = |rho - (1/2 + i gamma)| < 0.05 (nearest gamma);
#   elsewhere = the rest.
import sys, os, json, math, time
sys.path.insert(0, os.getcwd())
import numpy as np
from fz_common import *
sys.stdout.reconfigure(line_buffering=True)
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a)
pari.set_real_precision(30)
Leta = pari('lfundiv(lfuncreate(x^3-2),lfuncreate(1))'); Leta_i = pari.lfuninit(Leta, [1, 2.1, 41])
Zk = pari('lfuncreate(x^2+x+1)'); Zk_i = pari.lfuninit(Zk, [1, 2.1, 41])
gam_eta = [float(g) for g in pari.lfunzeros(Leta, 41)]
gam_zk = [float(g) for g in pari.lfunzeros(Zk, 41)]
# zeros on Re s = 1/2 of the correction factors of the trivial row's window object
fac = []
for k in range(-2, 40):
    fac.append(float(math.pi * (2 * k + 1) / math.log(4)))                    # 1 + 2*4^-s = 0
for sgn in (1, -1):
    x = complex(1, sgn * math.sqrt(11)) / 6                                    # 3 x^2 - x + 1 = 0, x = 3^-s
    for k in range(-5, 30):
        fac.append(float((-math.atan2(x.imag, x.real) + 2 * math.pi * k) / math.log(3)))
fac = sorted(g for g in fac if 0 < g <= 41)
gam_L0 = sorted(gam_zk + fac)
log("L(eta) zeros 1/2 + i gamma, 0 < gamma <= 41: %d; first %s" % (len(gam_eta), ["%.6f" % g for g in gam_eta[:5]]))
log("L0 (trivial row window object) zeros on Re s = 1/2 up to 41: %d (zeta_Q(omega): %d, factors: %d)" % (len(gam_L0), len(gam_zk), len(fac)))

def Leta_at(s): return complex(pari.lfun(Leta_i, CC(s.real, s.imag)))
def L0c_at(s, p):
    s_ = CC(s.real, s.imag)
    v = pari.lfun(Zk_i, s_) * (1 + 2 * 4 ** (-s_)) * (1 - 3 ** (-s_) + 3 * 9 ** (-s_))
    v -= 36 / (p - 1) * pari.zeta(s_) * pari.zeta(s_ - 1) * (1 - p ** (1 - s_))
    return complex(v)

res = {"gamma_eta": gam_eta, "gamma_L0": gam_L0}
for p in [int(a) for a in sys.argv[1:]]:
    Z = json.load(open("zeros_%d.json" % p)); Gz = np.load("grid_%d.npz" % p)
    SIG = Gz["SIG"]; TT = Gz["TT"]
    sg = SIG[::2]; tt = TT[::5]
    S2 = sg[:, None] + 1j * tt[None, :]
    gf = gamma_fac(p, S2)
    for row in ("eta", "triv"):
        d = load(p, row)
        Fv = Gz["Lam_" + row][::2, ::5] / gf / 6.0
        Lv = np.array([[Leta_at(complex(a, b)) if row == "eta" else L0c_at(complex(a, b), p) for b in tt] for a in sg])
        E = np.abs(Fv - Lv)
        fronts = {}
        for eps in (1e-3, 1e-6, 1e-9):
            tf = []
            for i in range(len(sg)):
                bad = np.nonzero(E[i] >= eps)[0]
                tf.append(float(tt[bad[0]]) if len(bad) else float("inf"))
            fronts[eps] = tf
        def tf_at(x, eps):
            i = int(np.argmin(np.abs(sg - x))); return fronts[eps][i], float(sg[i])
        inside = (sg >= 0) & (sg <= 2)
        r = dict(E_at_055=float(abs(Fv[np.argmin(np.abs(sg - 0.55)), 0] - Lv[np.argmin(np.abs(sg - 0.55)), 0])))
        r["front"] = {str(eps): dict(at_half=tf_at(0.5, eps), at_one=tf_at(1.0, eps), at_0=tf_at(0.0, eps), at_15=tf_at(1.5, eps),
                                     at_2=tf_at(2.0, eps), min_0_2=float(min(np.array(fronts[eps])[inside])),
                                     sigma_at_min=float(sg[inside][np.argmin(np.array(fronts[eps])[inside])]),
                                     area_frac_0_2=float(np.mean(E[inside] < eps)))
                      for eps in fronts}
        r["E_t0_by_sigma"] = [[float(sg[i]), float(E[i, 0])] for i in range(0, len(sg), 10)]
        log("p=%d row=%s: |F-L| at s=0.557+0.011i: %.2e; |F-L| at t=0.011 for sigma=%s" % (
            p, row, r["E_at_055"], " ".join("%.2f:%.1e" % (a, b) for a, b in r["E_t0_by_sigma"])))
        for eps in (1e-3, 1e-6, 1e-9):
            f = r["front"][str(eps)]
            log("   front eps=%.0e: t_f at sigma 0.0/0.5/1.0/1.5/2.0 = %s; min over [0,2] %.3f at sigma %.3f; area fraction of [0,2]x(0,40.3] %.3f" % (
                eps, "/".join("%.2f" % f[k][0] for k in ("at_0", "at_half", "at_one", "at_15", "at_2")), f["min_0_2"], f["sigma_at_min"], f["area_frac_0_2"]))
        # classify zeros
        gams = gam_eta if row == "eta" else gam_L0
        zs = Z[row]["zeros"]
        qrs = {}
        def F_at(s):
            s = complex(s); k = min(int(s.imag / 5) if s.imag > 0 else 0, 7)
            if k not in qrs: qrs[k] = QR(d, band_alpha(Z["bands"][k][1]))
            return qrs[k].lam([s])[0] / complex(gamma_fac(p, s)) / 6.0
        Lfun = (lambda s: Leta_at(s)) if row == "eta" else (lambda s: L0c_at(s, p))
        cls = []
        for z in zs:
            rho = complex(z["re"], z["im"])
            if not (0 < rho.real < 2 and 0 < rho.imag <= 40): continue
            errs = [abs(F_at(rho + complex(dz)) - Lfun(rho + complex(dz))) for dz in (complex(0, 0), complex(0.02, 0), complex(-0.02, 0), complex(0, 0.02), complex(0, -0.02))]
            j = int(np.argmin([abs(rho - complex(0.5, g)) for g in gams]))
            dist = abs(rho - complex(0.5, gams[j]))
            c = dict(re=rho.real, im=rho.imag, front_err=float(max(errs)), in_front=bool(max(errs) < 1e-6),
                     on_line=bool(abs(rho.real - 1) < 1e-6), nearest_gamma=gams[j], dist=float(dist), near=bool(dist < 0.05))
            cls.append(c)
        # one-to-one matching for 'near'
        used = {}
        for c in sorted(cls, key=lambda c: c["dist"]):
            if c["near"]:
                if c["nearest_gamma"] in used: c["near"] = False
                else: used[c["nearest_gamma"]] = c
        n_front = sum(c["in_front"] for c in cls); n_line = sum(c["on_line"] for c in cls)
        n_near = sum(c["near"] for c in cls); n_else = sum((not c["near"]) and (not c["on_line"]) for c in cls)
        r["zeros"] = cls
        r["counts"] = dict(total=len(cls), in_front=n_front, on_line=n_line, near_L=n_near, elsewhere=n_else,
                           L_zeros_up_to_40=sum(1 for g in gams if g <= 40))
        r["max_re"] = max(c["re"] for c in cls) if cls else None
        r["max_re_in_front"] = max([c["re"] for c in cls if c["in_front"]], default=None)
        r["max_abs_re_minus_half"] = max(abs(c["re"] - 0.5) for c in cls) if cls else None
        log("   zeros in (0,2)x(0,40]: %d; in front (1e-6) %d; on Re s=1 %d; near 1/2+i gamma (<0.05, 1-1) %d; elsewhere %d; "
            "limit-object zeros with gamma<=40: %d; max Re rho = %.6f; max Re rho in front = %s" % (
            len(cls), n_front, n_line, n_near, n_else, r["counts"]["L_zeros_up_to_40"], r["max_re"], r["max_re_in_front"]))
        for c in cls:
            log("      rho = %.10f + %.10f i | nearest 1/2+i%.6f dist %.2e %s| front err %.1e%s%s" % (
                c["re"], c["im"], c["nearest_gamma"], c["dist"], "(near) " if c["near"] else "", c["front_err"],
                " IN FRONT" if c["in_front"] else "", " ON Re s=1" if c["on_line"] else ""))
        res["%d_%s" % (p, row)] = r
json.dump(res, open("front.json", "w"), indent=1, default=float)
log("done")
