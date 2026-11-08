"""golden_comb (registered: compute/receipts/2026-11-07_golden_comb/proposal.md).
Even photon-free minimum of the golden Weil form of zeta * L(chi5) at integer levels, by widen_budget's machinery
(compute/sage/widen_budget/widen_budget.py, unchanged, imported) with the prime weights Lambda(m)(1 + chi5(m)) / 2 in place of
comb * Lambda(m): `mangoldt` is replaced in widen_budget's namespace by m -> p^(1 + chi5(m)) (p the prime of the prime power m,
0 otherwise), and comb = 1/2. widen_budget's level-x form is then  arch(g) - sum_{m < x} Lambda(m)(1 + chi5(m)) m^{-1/2} A_g(log m),
and the golden form on even photon-free windows is  2 * that + (log 5) ||g||^2  (GoldenRH.lean: kernel 2k + log 5).

Usage (from the repository root, `sage -python`):
  golden_comb.py <cache.json> <out.jsonl> <J,..> <dps,..> <N> <n,..>      one row per (n, J, dps): levels n and n + 1
"""
import sys, os, json, time
from multiprocessing import get_context

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "widen_budget"))
import widen_budget as wb

_mangoldt = wb.mangoldt

def chi5(m):
    r = m % 5
    return 0 if r == 0 else (1 if r in (1, 4) else -1)

def golden_mangoldt(m):
    p = _mangoldt(m)
    return 0 if p == 0 else p ** (1 + chi5(m))

# module level: this also runs in every spawned worker, which re-imports this file
wb.mangoldt = golden_mangoldt

def task(t):
    return wb._task(t)

def run(cache, out, Js, dpss, N, ns):
    import mpmath as mp
    mp.mp.dps = 50
    tasks = [(cache, n, J, d, N, "1/2") for d in dpss for J in Js for n in ns]
    tasks.sort(key=lambda t: -(t[2] ** 3 * t[3] * (1 + t[1] / 20)))
    t0 = time.time()
    with get_context('spawn').Pool(wb.NPROC) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(task, tasks):
            r["weights"] = "golden: Lambda(m)(1 + chi5(m)) / 2"
            r["golden_n"] = mp.nstr(2 * mp.mpf(r["lam_n"]) + mp.log(5), 30)
            r["golden_m"] = mp.nstr(2 * mp.mpf(r["lam_m"]) + mp.log(5), 30)
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"[{time.time() - t0:6.0f}s] n={r['n']:>2} J={r['J']} dps={r['dps']} lam_n {float(r['lam_n']):+.6e} "
                  f"lam_n+1 {float(r['lam_m']):+.6e} golden_n {float(r['golden_n']):+.6e} golden_n+1 {float(r['golden_m']):+.6e} "
                  f"lit {float(r['E_lit']):.1e} ({r['wall_s']}s)", flush=True)

if __name__ == "__main__":
    ints = lambda s: [int(t) for t in s.split(",")]
    run(sys.argv[1], sys.argv[2], ints(sys.argv[3]), ints(sys.argv[4]), int(sys.argv[5]), ints(sys.argv[6]))
