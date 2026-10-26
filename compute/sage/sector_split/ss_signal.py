# ss_signal.py -- part (C): Moebius-inverted sector rows and the complex-time ("squeezed") c = 0 signal.
# Usage: PYTHONDONTWRITEBYTECODE=1 sage -python ss_signal.py p   -> signal_<p>.json, signal_<p>.log
# mu_X = Dirichlet inverse of X/X(1) (X = S (eta row), S+, S-, a_eta (1/L(eta) itself), control rows);
# s_X(x; T) = sum_n mu_X(n) n^{-iT} K(x/n), K(y) = y^{5/6} exp(-(log y)^2/4)/(2 sqrt pi)  (tighten.sage / rows_inverse.py).
# Window run: x = 30 log-spaced points on [2, N], n <= NMAX_t = 160 N + 200 (as tighten.sage), T = 0, 0.25, ..., 30;
# exponent = least-squares slope of log|s| against log x; median over T >= 3 (TIGHTEN_RESULTS' statistic).
# Beyond-window run (167, 1013, where the theta rows reach n = 16000): x on [max(2,N), X1] with X1 = NMAX/160.
import sys, os, json, math, time
import numpy as np
p = int(sys.argv[1])
T0 = time.time()
LOG = open("signal_%d.log" % p, "w")
def log(*a):
    s = "[p=%d %6.1fs] " % (p, time.time() - T0) + " ".join(str(x) for x in a)
    print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
NP = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
if p in (167, 1013):
    Z = np.load("rows_%d.npz" % p); S, D = Z["S"], Z["D"]; aeta = Z["aeta"]; N = int(Z["window"])
    rows = dict(row=S, plus=(S + D) / 2, minus=(S - D) / 2, L=aeta.copy(), crow=Z["CS"], cplus=(Z["CS"] + Z["CD"]) / 2, cminus=(Z["CS"] - Z["CD"]) / 2)
else:
    Z = np.load(NP % p); S = Z["G"][1][1].real.copy(); D = Z["D_f%d_r1" % FIXCELL[p]].real.copy(); aeta = Z["aeta"].real.copy(); N = int(Z["window"])
    rows = dict(row=S, plus=(S + D) / 2, minus=(S - D) / 2, L=aeta)
NMAX = len(S) - 1
def dir_inverse(a, M):
    a = np.asarray(a, dtype=float)[:M + 1]; inv = np.zeros(M + 1); inv[1] = 1.0 / a[1]
    acc = np.zeros(M + 1)
    for n in range(2, M + 1):
        inv[n] = -acc[n] / a[1] - a[n] * inv[1] / a[1]
        d = np.arange(2, M // n + 1)
        if d.size: acc[n * d] += a[d] * inv[n]
    return inv
def run(xg, M, label):
    mu = {k: dir_inverse(v / v[1], M) for k, v in rows.items()}
    n = np.arange(M + 1, dtype=float); n[0] = 1.0; logn = np.log(n)
    ly = np.log(xg)[:, None] - logn[None, :]
    Km = np.exp((5.0 / 6.0) * ly - ly * ly / 4.0) / (2.0 * math.sqrt(math.pi)); Km[:, 0] = 0.0
    A = np.vstack([np.log(xg), np.ones_like(xg)]).T
    Ts = np.arange(0.0, 30.0 + 1e-9, 0.25)
    res = {k: dict(exp=[], R0=[], R01=[], R02=[]) for k in rows}
    rel = {k: [] for k in rows}
    sig_all = {}
    for T in Ts:
        ph = np.exp(-1j * T * logn)
        for k in rows:
            s = Km @ (mu[k] * ph); a = np.abs(s); sig_all[(k, T)] = s
            e = float(np.linalg.lstsq(A, np.log(a), rcond=None)[0][0])
            res[k]["exp"].append(e)
            for dl, key in ((0.0, "R0"), (0.1, "R01"), (0.2, "R02")): res[k][key].append(float(np.max(a / xg ** (0.5 - dl))))
        for k in rows:
            rel[k].append(float(np.max(np.abs(sig_all[(k, T)] - sig_all[("L", T)]) / np.abs(sig_all[("L", T)]))))
    hi = Ts >= 3
    summ = {}
    for k in rows:
        ex = np.array(res[k]["exp"])
        summ[k] = dict(exp_T0=float(ex[0]), median_exp_T_ge_3=float(np.median(ex[hi])), mean_exp=float(np.mean(ex[hi])),
                       q25=float(np.quantile(ex[hi], 0.25)), q75=float(np.quantile(ex[hi], 0.75)),
                       maxR_half=float(np.max(np.array(res[k]["R0"])[hi])), maxR_04=float(np.max(np.array(res[k]["R01"])[hi])),
                       maxR_03=float(np.max(np.array(res[k]["R02"])[hi])),
                       max_rel_dev_from_L=float(np.max(np.array(rel[k])[hi])), median_rel_dev_from_L=float(np.median(np.array(rel[k])[hi])))
        log("%s %-6s: exponent T=0 %+.3f | median T>=3 %+.3f (IQR %+.3f..%+.3f) | maxR(1/2) %.4f (0.4) %.4f (0.3) %.4f | |s - s_L|/|s_L| max %.2e median %.2e"
            % (label, k, summ[k]["exp_T0"], summ[k]["median_exp_T_ge_3"], summ[k]["q25"], summ[k]["q75"], summ[k]["maxR_half"], summ[k]["maxR_04"],
               summ[k]["maxR_03"], summ[k]["max_rel_dev_from_L"], summ[k]["median_rel_dev_from_L"]))
    # per-T sector difference in exponent
    dpm = np.array(res["plus"]["exp"]) - np.array(res["minus"]["exp"])
    summ["plus_minus_exp_diff"] = dict(max_abs=float(np.max(np.abs(dpm[hi]))), median=float(np.median(dpm[hi])))
    log("%s exponent(S+) - exponent(S-) over T >= 3: median %+.4f, max |.| %.4f" % (label, summ["plus_minus_exp_diff"]["median"], summ["plus_minus_exp_diff"]["max_abs"]))
    # inverse_window check: mu_plus = mu_minus = mu_L for n < n0
    n0 = int(np.nonzero(D)[0][0])
    summ["mu_window"] = dict(n0=n0, max_dev_plus=float(np.max(np.abs(mu["plus"][1:n0] - mu["L"][1:n0]))), max_dev_minus=float(np.max(np.abs(mu["minus"][1:n0] - mu["L"][1:n0]))),
                             first_dev_plus=next((m for m in range(1, M + 1) if abs(mu["plus"][m] - mu["L"][m]) > 1e-9), None))
    log("%s inverse_window: mu+ = mu- = mu_L for n < n0 = %d: max dev %.1e, %.1e; first n with |mu+ - mu_L| > 1e-9: %s"
        % (label, n0, summ["mu_window"]["max_dev_plus"], summ["mu_window"]["max_dev_minus"], summ["mu_window"]["first_dev_plus"]))
    summ["per_T"] = {k: res[k]["exp"] for k in rows}; summ["T"] = Ts.tolist()
    return summ
out = dict(p=p, N=N, NMAX=NMAX)
if N >= 3:
    Mt = min(NMAX, 160 * N + 200)
    out["window"] = run(np.exp(np.linspace(math.log(2.0), math.log(float(N)), 30)), Mt, "window[2,N]")
if p in (167, 1013):
    X1 = NMAX / 160.0
    xa = max(2.0, float(N))
    out["beyond"] = run(np.exp(np.linspace(math.log(xa), math.log(X1), 30)), NMAX, "beyond[%g,%g]" % (xa, X1))
    out["beyond"]["x_range"] = [xa, X1]
json.dump(out, open("signal_%d.json" % p, "w"), indent=1)
log("done")
