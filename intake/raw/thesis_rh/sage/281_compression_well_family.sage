"""
281_compression_well_family.sage (2026-09-02, W5 drive: compression well vs Lambda)
Full (untruncated, numerically compact-support at RPHI) compression-well family
V(t) = W(Phi_t), Phi_t = e^{t u^2} * 2Phi(u), computed on the prime side (u-side Weil form,
269's W_pieces machinery) and independently on the zero side 2 * sum_{k<=40} H_t(gamma_k)^2
with H_t(tau) = int Phi_t(u) cos(tau u) du evaluated DIRECTLY (no symbolic differentiation of
Xi -- avoids unstable high-order numerical differentiation). Serial, single process (no
@parallel), per the drive's core-budget rule (275 holds 5 cores elsewhere).
Parameters (dps=25, 96-node GL, RPHI=1.5, comb X=25) calibrated by a standalone timing/precision
test (not receipted) BEFORE this run: reproduces 269's certified W(u^2 2Phi) = 5.140226474773155e-6
to 15 significant digits at ~31s/point, vs the original 269-verbatim params (dps30/192-node/
RPHI2.5/X60) which did not finish even ONE point in 15 min run serially (269 itself affords that
cost only via @parallel(ncpus=6), not available to a single-process drive) -- recorded in
notes/W5_compression_well_2026-09-02.md.
Predictions registered in notes/W5_compression_well_2026-09-02.md BEFORE this run:
  P-W5a: prime side == zero side to >= 10 digits at every t on the grid.
  P-W5b: quartic fit coefficient c4 > 0 on both sides (the well persists untruncated).
  P-W5c: c4(prime) == c4(zero) (the closed-form 4th-moment identity, numerically).
Receipt: _out/281_compression_well_family.json (incremental, one t per write).
"""
import json, os, sys, time
import mpmath as mp
from mpmath.calculus.quadrature import GaussLegendre

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "281_compression_well_family.json")
DPS = 25
mp.mp.dps = DPS
_gl = GaussLegendre(mp.mp)
NODES = _gl.calc_nodes(6, mp.mp.prec)   # 96-node fixed Gauss-Legendre rule (calibrated)


def gl(f, a, b):
    a = mp.mpf(a); b = mp.mpf(b)
    if b <= a: return mp.mpf(0)
    h = (b - a) / 2; c = (a + b) / 2
    return h * mp.fsum(wt * f(c + h * x) for x, wt in NODES)


def Phi(u, N=30):
    u = abs(mp.mpf(u)); e2u = mp.exp(2 * u)
    return mp.fsum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


def gPhi(u):
    return 2 * Phi(u)


def rho(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def prime_powers(nmax):
    out = []
    for n in range(2, nmax + 1):
        m, q = n, 2; pp = None
        while q * q <= m:
            if m % q == 0:
                k = m
                while k % q == 0: k //= q
                pp = q if k == 1 else None; break
            q += 1
        if pp is None and all(n % q for q in range(2, int(n ** 0.5) + 1)): pp = n
        if pp: out.append((n, pp))
    return out


RPHI = mp.mpf("1.5")   # Phi(1.5) ~ e^{-pi e^3} ~ 4e-28; a legitimate numerical compact support


def W_pieces(h, kinks, X):
    K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    ks = [mp.mpf(k) for k in kinks]
    lo, hi = ks[0], ks[-1]
    def integ(f):
        return mp.fsum(gl(f, ks[i], ks[i + 1]) for i in range(len(ks) - 1))
    norm2 = integ(lambda w: h(w) ** 2)
    M0 = integ(lambda w: h(w) * mp.exp(-w / 2))
    def A(u):
        u = mp.mpf(u)
        if u >= hi - lo: return mp.mpf(0)
        pts = sorted(set([lo, hi - u] + [k for k in ks if lo < k < hi - u] + [k - u for k in ks if lo < k - u < hi - u]))
        return mp.fsum(gl(lambda w: h(w) * h(w + u), pts[i], pts[i + 1]) for i in range(len(pts) - 1))
    span = hi - lo
    ubreaks = sorted(set([mp.mpf(0), span] + [abs(ks[i] - ks[j]) for i in range(len(ks)) for j in range(i)]))
    levy = mp.fsum(gl(lambda u: rho(u) * (norm2 - A(u)), ubreaks[i], ubreaks[i + 1]) for i in range(len(ubreaks) - 1))
    levy += norm2 * mp.quad(rho, [span, span + 20, mp.inf])
    comb = mp.mpf(0)
    for n, p in prime_powers(int(X)):
        ln = mp.log(n)
        if ln < span:
            comb += 2 * mp.log(p) / mp.sqrt(n) * A(ln)
    W = 2 * M0 ** 2 + K0 * norm2 + levy - comb
    return dict(W=str(W), pole=str(2 * M0 ** 2), k0norm=str(K0 * norm2), levy=str(levy), comb=str(comb))


def Phi_t_fn(t):
    tt = mp.mpf(t)
    return lambda u: mp.exp(tt * mp.mpf(u) ** 2) * gPhi(u)


def H_t(tau, phit_fn):
    tau = mp.mpf(tau)
    return gl(lambda u: phit_fn(u) * mp.cos(tau * u), -RPHI, 0) + gl(lambda u: phit_fn(u) * mp.cos(tau * u), 0, RPHI)


if __name__ == "__main__":
    t0 = time.time()
    print("loading 40 zeta zeros...", flush=True)
    zeros = [mp.zetazero(k).imag for k in range(1, 41)]
    print(f"  done, {time.time()-t0:.1f}s", flush=True)

    ts = [-0.5, -0.3, -0.15, -0.05, 0.0, 0.05, 0.15, 0.3, 0.5]
    out = {"ts": ts, "prime": {}, "zero": {}, "meta": {"dps": DPS, "nzeros": 40, "RPHI": str(RPHI), "combX": 25}}
    if os.path.exists(OUT):
        try:
            out.update(json.load(open(OUT)))
        except Exception:
            pass

    for t in ts:
        tkey = f"{t:+.3f}"
        if tkey in out["prime"] and tkey in out["zero"]:
            print(f"t={tkey} already done, skipping", flush=True)
            continue
        tp0 = time.time()
        phit = Phi_t_fn(t)
        r = W_pieces(phit, [-RPHI, RPHI], 25)
        out["prime"][tkey] = r
        zside = 2 * mp.fsum(H_t(g, phit) ** 2 for g in zeros)
        out["zero"][tkey] = str(zside)
        Wp = mp.mpf(r["W"])
        rel = (Wp - zside) / zside if zside != 0 else Wp
        json.dump(out, open(OUT, "w"), indent=1)   # receipt written BEFORE the print (269's crash was in the print)
        print(f"t={tkey}  prime={float(Wp):.10e}  zero={float(zside):.10e}  rel={float(rel):.2e}  ({time.time()-tp0:.1f}s, total {time.time()-t0:.1f}s)", flush=True)

    # quartic fits on the small-|t| sub-grid (|t| <= 0.3, drop the |t|=0.5 wing)
    import numpy as np
    small_ts = [t for t in ts if abs(t) <= 0.3]
    tp = np.array(small_ts)
    Vp = np.array([float(out["prime"][f"{t:+.3f}"]["W"]) for t in small_ts])
    Vz = np.array([float(out["zero"][f"{t:+.3f}"]) for t in small_ts])
    Tm = np.vstack([tp ** k for k in range(5)]).T
    cp = np.linalg.lstsq(Tm, Vp, rcond=None)[0]
    cz = np.linalg.lstsq(Tm, Vz, rcond=None)[0]
    out["fit_ts"] = small_ts
    out["fit_prime_c0_c4"] = cp.tolist()
    out["fit_zero_c0_c4"] = cz.tolist()
    json.dump(out, open(OUT, "w"), indent=1)

    print(f"prime fit c0..c4: {list(cp)}", flush=True)
    print(f"zero  fit c0..c4: {list(cz)}", flush=True)
    c4rel = (cp[4]-cz[4])/cz[4] if cz[4] != 0 else float('nan')
    print(f"c4 prime={float(cp[4]):.6e}  c4 zero={float(cz[4]):.6e}  rel={float(c4rel):.2e}", flush=True)
    print(f"saved {OUT}  {time.time()-t0:.1f}s", flush=True)
