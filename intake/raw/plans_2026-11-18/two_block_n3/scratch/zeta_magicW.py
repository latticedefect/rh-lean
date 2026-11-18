"""zeta_magicW (quick test, not registered): the prime-side sum of squares of the widening step, as a weighted dual certificate
for zeta's own kernel. Method and LP shape of compute/sage/golden_four_magicW/golden_four_magicW.py (read end to end; the
functions lp_config and recheck are re-typed here with the zeta kernel, a longer tau range and tighter LP tolerances).

Step n (the form weilForm n on pole-free level-(n+1) windows): kernel K(tau) = k(tau) - sum_{m <= n} 2 Lambda(m) m^{-1/2}
cos(tau log m), k = Re psi(1/4 + i tau/2) - log pi; photon Pi(tau) = int_{-L}^{L} cosh(u/2) cos(tau u) du, L = log(n + 1);
far frequencies s_j = L + delta j. Certificate: (tau^2 + 1/4)^2 (K + c Pi) + sum_j d_j cos(tau s_j) >= m (tau^2 + 1/4)^2.
Why it is a sum of squares: an even pole-free window h is (1/4 - d^2) g of an even window g (pole moment = the pairing with
cosh(w/2), the kernel of the adjoint), so h^ = (tau^2 + 1/4) g^, the far cosines integrate to zero against g^2 (the
autocorrelation of g vanishes beyond L), the photon term reads the pole moment of h (zero), and
W(h) - m ||h||^2 = (1/pi) int g^2 [(tau^2+1/4)^2 (K + c Pi - m) + sum d_j cos(tau s_j)] >= 0.
By duality m <= lambda(n + 1), the photon-free minimum (widen_budget: 9.451e-4 at n = 2, 9.855e-8 at n = 3).
Tail: for tau >= T, k(tau) >= log(tau/2 pi) - 17/tau (sealed archKernel_ge_log_sharp, tau >= 3), |Pi| <= 2(T cosh(L/2) +
sinh(L/2)/2)/(T^2 + 1/4), so K + c Pi + sum d cos/w >= log(T/2pi) - 17/T - C - |c| Pi_bound - sum|d|/(T^2+1/4)^2.
Usage (repo root): sage -python zeta_magicW.py <n> <T_MAX> <h_lp> <h_fine> <out.json> [J:delta:D,...]
"""
import sys, json, time
import numpy as np
import mpmath as mp
from multiprocessing import Pool
from scipy.optimize import linprog

NW = 14
import os
COMB = float(os.environ.get("ZMW_COMB", "1"))   # control: prime weights times COMB
CFGS = None   # optional list of (J, delta, D), set from argv[6] as "J:delta:D,..."


def mangoldt(m):
    for p in range(2, m + 1):
        if m % p == 0:
            q = m
            while q % p == 0: q //= p
            return p if q == 1 else 0
    return 0


def k_at(t):
    mp.mp.dps = 20
    return float(mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi))


G = {}


def init(tau, K, Pi, L):
    G["tau"], G["K"], G["Pi"], G["L"] = tau, K, Pi, L
    G["w"] = (tau ** 2 + 0.25) ** 2


def lp_config(cfg):
    J, delta, D = cfg
    tau, K, Pi, w, L = G["tau"], G["K"], G["Pi"], G["w"], G["L"]
    s = L + delta * np.arange(1, J + 1)
    Cn = np.cos(np.outer(tau, s)) / w[:, None]
    A = np.hstack([-Cn, -Pi[:, None], np.ones((len(tau), 1))])
    obj = np.zeros(J + 2); obj[-1] = -1
    bounds = [(-D, D)] * J + [(-50, 50), (None, None)]
    t0 = time.time()
    res = linprog(obj, A_ub=A, b_ub=K, bounds=bounds, method="highs",
                  options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
    if not res.success:
        return {"J": J, "delta": delta, "D": D, "ok": False, "msg": str(res.message)}
    d, c, m = res.x[:J], res.x[J], res.x[J + 1]
    return {"J": J, "delta": delta, "D": D, "ok": True, "m": float(m), "c": float(c), "d": d.tolist(), "s": s.tolist(),
            "sum_abs_d": float(np.abs(d).sum()), "lp_s": round(time.time() - t0, 1)}


def main(n, T, h_lp, h_fine, out):
    t0 = time.time()
    L = float(np.log(n + 1))
    ms = [m for m in range(2, n + 1) if mangoldt(m)]
    wts = [COMB * 2 * np.log(mangoldt(m)) / np.sqrt(m) for m in ms]
    C = sum(wts)
    tauL = np.arange(0, T + h_lp / 2, h_lp)
    tauF = np.arange(0, T + h_fine / 2, h_fine)
    with Pool(NW) as pool:
        kL = np.array(pool.map(k_at, tauL.tolist(), chunksize=200))
        kF = np.array(pool.map(k_at, tauF.tolist(), chunksize=2000))

    def kern(tau, k):
        return k - sum(w * np.cos(tau * np.log(m)) for w, m in zip(wts, ms))

    def photon(tau):
        return 2 * (np.sinh(L / 2) / 2 * np.cos(tau * L) + tau * np.cosh(L / 2) * np.sin(tau * L)) / (tau ** 2 + 0.25)
    KL, PiL, KF, PiF = kern(tauL, kL), photon(tauL), kern(tauF, kF), photon(tauF)
    # photon closed form against quadrature
    mp.mp.dps = 20
    chkPi = max(abs(photon(np.array([t]))[0] - float(mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(t * u), [-L, L])))
                for t in [0.0, 0.7, 2.3, 5.0, 17.0])
    print(f"n={n} L=log {n+1} primes {ms} C={C:.6f}; K(0)={KL[0]:.6f}; tables {len(tauL)}+{len(tauF)} points, "
          f"{time.time()-t0:.0f}s; Pi check {chkPi:.1e}", flush=True)
    cfgs = CFGS or [(J, dl, D) for J in [40, 80, 160, 320] for dl in [0.05, 0.1, 0.2] for D in [1e2, 1e3, 1e4]]
    with Pool(NW, initializer=init, initargs=(tauL, KL, PiL, L)) as pool:
        rows = pool.map(lp_config, cfgs, chunksize=1)
    Pib = 2 * (T * np.cosh(L / 2) + 0.5 * np.sinh(L / 2)) / (T ** 2 + 0.25)
    for r in rows:
        if not r["ok"]: continue
        s, d, c = np.array(r["s"]), np.array(r["d"]), r["c"]
        wF = (tauF ** 2 + 0.25) ** 2
        vals = np.empty_like(tauF)
        for a in range(0, len(tauF), 20000):
            sl = slice(a, a + 20000)
            vals[sl] = KF[sl] + c * PiF[sl] + (np.cos(np.outer(tauF[sl], s)) @ d) / wF[sl]
        i = int(vals.argmin())
        r.update(fine_min=float(vals[i]), fine_at=float(tauF[i]),
                 tail=float(np.log(T / (2 * np.pi)) - 17 / T - C - abs(c) * Pib - np.abs(d).sum() / (T ** 2 + 0.25) ** 2))
    ok = sorted([r for r in rows if r["ok"]], key=lambda r: -r["m"])
    print("| J | delta | D | LP m | fine min (at tau) | c | sum|d| | tail | LP s |")
    for r in ok:
        print(f"| {r['J']} | {r['delta']} | {r['D']:.0e} | {r['m']:.4e} | {r['fine_min']:.4e} ({r['fine_at']:.3f}) | "
              f"{r['c']:.4f} | {r['sum_abs_d']:.1f} | {r['tail']:.3f} | {r['lp_s']} |")
    for r in rows:
        if not r["ok"]: print("failed:", r)
    json.dump({"n": n, "T": T, "h_lp": h_lp, "h_fine": h_fine, "C": C, "rows": rows}, open(out, "w"))
    print(f"wall {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    a = sys.argv
    if len(a) > 6:
        CFGS = [(int(t.split(":")[0]), float(t.split(":")[1]), float(t.split(":")[2])) for t in a[6].split(",")]
    main(int(a[1]), float(a[2]), float(a[3]), float(a[4]), a[5])
