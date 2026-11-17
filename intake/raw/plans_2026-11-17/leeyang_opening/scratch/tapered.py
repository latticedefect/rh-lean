"""Quick test, not a receipt. The tapered sampled Polya kernel.
Q(z) = sum_k w(|u_k|/L) Phi(u_k) z^k, u_k = sigma (k - N/2), sigma = 2L/N.
Counts roots on the unit circle (sign changes of T(theta) on (0, pi), as compute/sage/sampled_polya/sampled_polya.py)
and the relative sup error E of the centred approximant against Xi/Xi(0) on |t| <= 10 (the same grid).
Functions phi_series, Phi, T_eval, sign_count, xi_grid, E_err are imported from that script (read end to end).
Usage: sage -python tapered.py <out.jsonl> [taper,...]
"""
import sys, os, json, time
from multiprocessing import get_context
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import sampled_polya as SP

def taper(mp, name, x):
    x = mp.mpf(x)
    if name == "hard": return mp.mpf(1)
    if name.startswith("tukey"):
        f = mp.mpf(name[5:])
        if x <= 1 - f: return mp.mpf(1)
        return mp.cos(mp.pi / 2 * (x - (1 - f)) / f) ** 2
    if name == "bump":
        return mp.mpf(0) if x >= 1 else mp.exp(1 - 1 / (1 - x * x))
    if name.startswith("pow"):
        p = int(name[3:]); return (1 - x * x) ** p
    raise ValueError(name)

def task(t):
    import mpmath as mp
    name, L, N = t
    t0 = time.time()
    mp.mp.dps = int(1.5 * float(mp.pi * mp.e ** (2 * L)) / 2.302585 + 80)
    sig = 2 * mp.mpf(L) / N
    c = [SP.Phi(mp, sig * j) * taper(mp, name, mp.mpf(j) / (N // 2)) for j in range(N // 2 + 1)]
    n1, _ = SP.sign_count(mp, c, 40 * N)
    n4, _ = SP.sign_count(mp, c, 160 * N)
    E = SP.E_err(mp, c, float(sig))
    return {"taper": name, "L": L, "N": N, "dps": mp.mp.dps, "n_c": 2 * n1, "n_c_160": 2 * n4, "E": E,
            "wall": round(time.time() - t0, 1)}

if __name__ == "__main__":
    out = sys.argv[1]
    names = sys.argv[2].split(",") if len(sys.argv) > 2 else ["hard", "tukey0.25", "tukey0.5", "tukey1", "bump", "pow4"]
    LS = [float(x) for x in os.environ.get("LS", "1.0,1.5,2.0,2.5").split(",")]
    NS = [int(x) for x in os.environ.get("NS", "128,256").split(",")]
    tasks = sorted([(n, L, N) for n in names for L in LS for N in NS], key=lambda t: -t[2] * t[1])
    with get_context("spawn").Pool(8) as pool, open(out, "w") as f:
        for r in pool.imap_unordered(task, tasks):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(r, flush=True)
