"""
267_minimizer_at_zeros.sage (2026-09-02)

The certified near-null minimizers of the level-x Weil form (261b/263 machinery:
even cosine basis N = 28, mpmath 40 digits, unit norm) evaluated at the first K
zeta zeros: ghat_min(gamma_k) vs a generic raised-cosine window; partial
zero-side sums 2 sum_{k<=K} ghat(gamma_k)^2 vs lambda_min = W(g_min); the
Paley-Wiener crossing T* = 2 pi e x. x in {3,4,5,6,7}.
Receipt: _out/267_minimizer_at_zeros.json
"""
import json, os, sys, time
import importlib.util, importlib.machinery
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "267_minimizer_at_zeros.json")
_loader = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
_spec = importlib.util.spec_from_loader("m263", _loader)
m263 = importlib.util.module_from_spec(_spec)
_loader.exec_module(m263)

K = int(sys.argv[1]) if len(sys.argv) > 1 else 150
XS = [3.0, 4.0, 5.0, 6.0, 7.0]

t0 = time.time()
mp.mp.dps = 30
zeros = [mp.zetazero(k).imag for k in range(1, K + 1)]
print(f"{K} zeros, gamma_K = {float(zeros[-1]):.3f}, {time.time()-t0:.0f}s", flush=True)
out = dict(K=K, zeros=[float(z) for z in zeros], levels=[])


def ghat_cos(c, a, tau):
    """transform of sum_j c_j cos(j pi w / a) on [-a, a] at tau (mp)."""
    tot = mp.mpf(0)
    for j, cj in enumerate(c):
        if cj == 0:
            continue
        b = j * mp.pi / a
        for s in (b, -b):
            u = tau + s
            term = a if abs(u) < mp.mpf(10) ** (-25) else mp.sin(u * a) / u
            tot += cj * term
    return tot


def ghat_rc(a, tau):
    """transform of cos^2(pi w/(2a)) on [-a,a] (unnormalized), by quadrature."""
    return mp.quad(lambda w: mp.cos(mp.pi * w / (2 * a)) ** 2 * mp.cos(tau * w), [-a, 0, a])


for x in XS:
    tx = time.time()
    a_f, vecs = m263.minimizers_mp(x, N=28, dps=40, nvec=2)
    mp.mp.dps = 40
    a = mp.mpf(a_f)
    lam, cfl = vecs[0]
    c = [mp.mpf(float(v)) for v in cfl]           # coefficients at double precision (as stored)
    # unit-norm check: ||g||^2 = sum c_j^2 G_j, G_0 = 2a, G_j = a
    norm2 = sum((c[j] ** 2) * (2 * a if j == 0 else a) for j in range(len(c)))
    Tstar = 2 * mp.pi * mp.e * x
    Tnyq = 2 * mp.pi * x
    rc_norm2 = mp.quad(lambda w: mp.cos(mp.pi * w / (2 * a)) ** 4, [-a, 0, a])
    rows = []
    S = mp.mpf(0)
    Sgen = mp.mpf(0)
    first_big = None
    for k, g in enumerate(zeros, start=1):
        gm = ghat_cos(c, a, g) / mp.sqrt(norm2)
        gg = ghat_rc(a, g) / mp.sqrt(rc_norm2)
        S += 2 * gm ** 2
        Sgen += 2 * gg ** 2
        ratio = abs(gm) / abs(gg) if gg != 0 else mp.inf
        if first_big is None and ratio > mp.mpf("0.1"):
            first_big = (k, float(g))
        rows.append(dict(k=k, gamma=float(g), ghat_min=float(gm), ghat_gen=float(gg), ratio=float(ratio),
                         S_partial=float(S), S_partial_over_lam=float(S / lam) if lam else None))
    rec = dict(x=x, a=float(a), lam_min=float(lam), norm2_check=float(norm2), T_nyquist=float(Tnyq), T_star=float(Tstar),
               first_ratio_gt_0p1=first_big, S_K=float(S), S_K_over_lam=float(S / lam), S_gen_K=float(Sgen),
               rows=rows, elapsed_s=time.time() - tx)
    out["levels"].append(rec)
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)
    print(f"\n=== x={x:.0f} a={float(a):.4f} lam_min={float(lam):.3e} ||g||^2={float(norm2):.6f} T_nyq={float(Tnyq):.1f} T*={float(Tstar):.1f} first |ghat_min/ghat_gen|>0.1 at {first_big} ===")
    print("   k   gamma      ghat_min       ghat_gen     ratio      2*sum ghat_min^2 / lam")
    for r in rows:
        if r["k"] <= 12 or r["k"] % 10 == 0 or (first_big and abs(r["k"] - first_big[0]) <= 2):
            print(f"  {r['k']:3d} {r['gamma']:8.3f}  {r['ghat_min']:+.3e}  {r['ghat_gen']:+.3e}  {r['ratio']:.2e}   {r['S_partial_over_lam']:.4e}")
    print(f"  S_K/lam = {float(S/lam):.4f}   (generic window: 2*sum ghat_gen^2 = {float(Sgen):.4f})   {time.time()-tx:.0f}s", flush=True)
print("saved", OUT)
