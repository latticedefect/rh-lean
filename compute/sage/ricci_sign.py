# compute/sage/ricci_sign.py — H93 out of sample: the ricci_levels flow (236h/236i choices) at the thesis's strict golden
# primes <= 3600; is the golden pair on the post-surgery core exactly where epsilon = -1?
# Usage (repository root): sage -python compute/sage/ricci_sign.py
# Proposal: compute/receipts/2026-10-31_ricci_sign/proposal.md (commit c57e2d35, before any computation).
#
# ---- PROPOSAL (filled in BEFORE running; copied into RUN.md) ----
QUESTION   = ("H93 (Tom, 2026-10-31: '167 is where I think light moves like alpha', 'the ones that don't ... there is your "
              "mass gap trapped'): under the thesis's Ollivier-Ricci flow and surgery, is the golden pair entirely on the "
              "post-surgery core exactly at the epsilon = -1 golden levels, out of sample (21 strict golden primes <= 3600)?")
HYPOTHESIS = "epsilon = -1 => golden core mass >= 0.99; epsilon = +1 => < 0.99 (trapped mass = the gap)."
REFUTES    = "Fisher p >= 0.2 on the sign x (on core / trapped) table, or mismatches >= matches."
NODES      = []
# ------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse.csgraph import shortest_path, connected_components
from multiprocessing import Pool

NAME = "ricci_sign"
DATE = "2026-10-31"
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)

SIGNS_FILE = "intake/raw/thesis_rh/sage/_out/154_golden_sign_sequence.json"
SOURCE = [23, 67, 107, 167, 191, 199, 251]
REF = "compute/receipts/2026-10-31_ricci_levels/data/levels.json"
params = dict(dt=0.05, recompute_every=50, max_steps=2000, eps=1e-8, factor_floor=1e-6, dead_rel=1e-4,
              on_core=0.99, lp="scipy HiGHS on supp(mu_i) x supp(mu_j)", procs=14, signs=SIGNS_FILE, source=SOURCE)


def run_level(p):
    from sage.all import BrandtModule, Matrix, QQ
    tl = time.time()
    BM = BrandtModule(p)
    Bs = BM.hecke_matrix(2)
    n = Bs.nrows()
    B = np.array([[int(Bs[i, j]) for j in range(n)] for i in range(n)], dtype=float)
    mw = [int(w) for w in BM.monodromy_weights()]
    A = ((B + B.T) > 0).astype(int)
    np.fill_diagonal(A, 0)
    dist = shortest_path(A, unweighted=True)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j]]
    EI = np.array([e[0] for e in edges]); EJ = np.array([e[1] for e in edges])

    def kappa(W, i, j):          # 236h ollivier_curvature, restricted to the supports (exact)
        d_ij = dist[i, j]
        if d_ij == 0:
            return 0.0
        deg_i = W[i].sum(); deg_j = W[j].sum()
        if deg_i < 1e-15 or deg_j < 1e-15:
            return 0.0
        Si = np.nonzero(W[i] > 0)[0]; Sj = np.nonzero(W[j] > 0)[0]
        mi = W[i, Si] / deg_i; mj = W[j, Sj] / deg_j
        a, b = len(Si), len(Sj)
        c = dist[np.ix_(Si, Sj)].ravel()
        Aeq = np.zeros((a + b, a * b))
        for r in range(a):
            Aeq[r, r * b:(r + 1) * b] = 1
        for s in range(b):
            Aeq[a + s, s::b] = 1
        res = linprog(c, A_eq=Aeq, b_eq=np.concatenate([mi, mj]), bounds=(0, None), method="highs")
        if res.status != 0:
            return 0.0
        return 1.0 - res.fun / d_ij

    W = B.copy()
    kap = {e: kappa(W, *e) for e in edges}
    step = 0; converged = False; max_rel = None
    prev = W[EI, EJ].copy()
    while step < params["max_steps"] and not converged:
        keys = list(kap.keys())
        KI = np.array([k[0] for k in keys], dtype=int); KJ = np.array([k[1] for k in keys], dtype=int)
        fac = np.maximum(params["factor_floor"], 1.0 - params["dt"] * np.array([kap[k] for k in keys]))
        for _ in range(params["recompute_every"]):
            step += 1
            tot_b = W[EI, EJ].sum()
            W[KI, KJ] *= fac; W[KJ, KI] *= fac
            tot_a = W[EI, EJ].sum()
            if tot_a > 1e-15:
                W *= tot_b / tot_a
        kap = {e: kappa(W, *e) for e in edges if W[e] > 1e-15}
        cur = W[EI, EJ].copy()
        max_rel = float(np.max(np.abs(cur - prev) / np.maximum(np.abs(prev), 1e-15)))
        prev = cur
        if max_rel < params["eps"]:
            converged = True
    wts = W[EI, EJ]
    thr = params["dead_rel"] * wts.sum() / len(edges)
    dead = [list(edges[k]) for k in range(len(edges)) if wts[k] < thr]
    live = [edges[k] for k in range(len(edges)) if wts[k] >= thr]
    L = np.zeros((n, n), dtype=int)
    for (i, j) in live:
        L[i, j] = L[j, i] = 1
    ncomp, lab = connected_components(L, directed=False)
    comps = sorted(([v for v in range(n) if lab[v] == c] for c in range(ncomp)), key=lambda c: (-len(c), c))
    core = comps[0]; shed = [v for v in range(n) if v not in core]
    Bq = Matrix(QQ, Bs)
    Vb = (Bq * Bq + Bq - 1).right_kernel().basis()
    gdim = len(Vb)
    gcore = None; shed_mass = {}
    if gdim:
        M = np.array([[float(x) for x in v] for v in Vb]).T
        Q, _ = np.linalg.qr(M)
        vm = (Q ** 2).sum(axis=1) / gdim          # golden mass per vertex, sums to 1
        gcore = float(vm[core].sum())
        shed_mass = {int(v): float(vm[v]) for v in shed if vm[v] > 1e-12}
    deg = A.sum(axis=1)
    out = dict(p=int(p), n=int(n), edges=len(edges), steps=step, converged=converged, max_rel=max_rel, dead=dead,
               max_dead_w=float(max([wts[k] for k in range(len(edges)) if wts[k] < thr], default=0.0)),
               min_live_w=float(min(wts[k] for k in range(len(edges)) if wts[k] >= thr)), surgery=ncomp > 1,
               comp_sizes=[len(c) for c in comps], shed=shed, golden_dim=gdim, golden_core=gcore,
               trapped=(None if gcore is None else 1.0 - gcore), trapped_on=shed_mass,
               trapped_on_cm={str(v): mw[v] for v in shed_mass if mw[v] > 1},
               trapped_on_pendant=[v for v in shed_mass if deg[v] <= 1],
               cm=[v for v in range(n) if mw[v] > 1], shed_cm=[v for v in shed if mw[v] > 1],
               shed_pendant=[v for v in shed if deg[v] <= 1], eisenstein_core=len(core) / n,
               seconds=round(time.time() - tl, 1))
    with open(os.path.join(OUT, "data", f"level_{p}.json"), "w") as f:
        json.dump(out, f, indent=1)
    return out


def fisher_one_sided(a, b, c, d):
    """P(X >= a) for the table [[a, b], [c, d]] with fixed margins (hypergeometric)."""
    r1, c1, N = a + b, a + c, a + b + c + d
    tot = comb(N, c1)
    return sum(comb(r1, x) * comb(N - r1, c1 - x) for x in range(a, min(r1, c1) + 1)) / tot


if __name__ == "__main__":
    class _Tee:
        def __init__(self, *s): self.s = s
        def write(self, x):
            for f in self.s: f.write(x); f.flush()
        def flush(self):
            for f in self.s: f.flush()
    _log = open(os.path.join(OUT, "log.txt"), "w")
    sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
    t0 = time.time()
    seq = dict((int(p), int(s)) for p, s in json.load(open(SIGNS_FILE))["data"]["sequence"])
    test = [p for p in sorted(seq) if p not in SOURCE]
    params["test"] = test
    print(f"source {SOURCE}; test {test}")

    # 1. reproduction check on the source levels
    ref = json.load(open(REF))
    with Pool(params["procs"]) as pool:
        src = dict((r["p"], r) for r in pool.map(run_level, SOURCE))
    repro = {}
    for p in SOURCE:
        r, q = src[p], ref[str(p)]
        ok = (sorted(map(tuple, r["dead"])) == sorted(map(tuple, q["dead"])) and r["comp_sizes"] == q["comp_sizes"]
              and abs((r["golden_core"] or 0) - (q["golden_core"] or 0)) < 1e-6)
        repro[p] = ok
        print(f"source p={p}: reproduces ricci_levels = {ok} (dead {r['dead']} sizes {r['comp_sizes']} "
              f"golden_core {r['golden_core']} vs {q['golden_core']})")
    repro_ok = all(repro.values())

    # 2. the test levels (largest first for balance)
    res = {}
    if repro_ok:
        with Pool(params["procs"]) as pool:
            for r in pool.imap_unordered(run_level, sorted(test, reverse=True)):
                res[r["p"]] = r
                print(f"p={r['p']:5d} eps={seq[r['p']]:+d} n={r['n']:4d} sizes={r['comp_sizes'][:6]}"
                      f"{'...' if len(r['comp_sizes']) > 6 else ''} golden_dim={r['golden_dim']} "
                      f"golden_core={r['golden_core']} trapped_on={r['trapped_on']} ({r['seconds']} s)")

    # 3. verdict (proposal rules)
    results = {}
    if not repro_ok:
        VERDICT = "inconclusive"
        results["reproduction"] = f"FAILED: {repro}"
    else:
        rows = [res[p] for p in test if p in res and res[p]["surgery"] and res[p]["golden_core"] is not None]
        a = sum(1 for r in rows if seq[r["p"]] == -1 and r["golden_core"] >= params["on_core"])   # eps -1, on core
        b = sum(1 for r in rows if seq[r["p"]] == -1 and r["golden_core"] < params["on_core"])    # eps -1, trapped
        c = sum(1 for r in rows if seq[r["p"]] == +1 and r["golden_core"] >= params["on_core"])   # eps +1, on core
        d = sum(1 for r in rows if seq[r["p"]] == +1 and r["golden_core"] < params["on_core"])    # eps +1, trapped
        match, mism = a + d, b + c
        pval = fisher_one_sided(a, b, c, d) if rows else None
        if rows and pval < 0.01 and mism <= 2:
            VERDICT = "positive"
        elif (not rows) or pval >= 0.2 or mism >= match:
            VERDICT = "negative"
        else:
            VERDICT = "mixed"
        results.update({
            "reproduction (7 source levels)": "ok",
            "test levels run / missing": f"{len(res)} / {[p for p in test if p not in res]}",
            "test levels without surgery (excluded)": [p for p in test if p in res and not res[p]["surgery"]],
            "table eps=-1: on core / trapped": f"{a} / {b}",
            "table eps=+1: on core / trapped": f"{c} / {d}",
            "matches / mismatches": f"{match} / {mism}",
            "Fisher one-sided p": pval,
            "mismatched levels": [r["p"] for r in rows if (seq[r["p"]] == -1) != (r["golden_core"] >= params["on_core"])],
        })
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    from sage.all import version
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
                f"- NODES: (none)\n- registered in proposal.md and H93 (commit c57e2d35) before any computation\n\n## Run\n"
                f"- command: `sage -python compute/sage/ricci_sign.py`\n- sage: {version()}\n- machine: {platform.platform()}\n"
                f"- repo commit: {commit}\n- parameters: `{json.dumps(params, default=str)}`\n"
                f"- wall time: {time.time()-t0:.1f} s\n- log: log.txt; per-level data: data/level_<p>.json\n")
    with open(os.path.join(OUT, "results.json"), "w") as f:
        json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
        for k, v in results.items():
            f.write(f"| {k} | {v} |\n")
        f.write("\n## Levels\n\n| p | role | ε | n | component sizes | golden dim | golden core mass | trapped | trapped on "
                "(vertex: mass) | of which CM (weight) | of which pendant | Eisenstein core (= |core|/n) | steps |\n"
                "|---|---|---|---|---|---|---|---|---|---|---|---|---|\n")
        allr = dict(src); allr.update(res)
        for p in sorted(allr):
            r = allr[p]
            sizes = r["comp_sizes"] if len(r["comp_sizes"]) <= 8 else r["comp_sizes"][:8] + ["…"]
            tr = {k: round(v, 4) for k, v in r["trapped_on"].items()}
            f.write(f"| {p} | {'source' if p in SOURCE else 'test'} | {seq[p]:+d} | {r['n']} | {sizes} | {r['golden_dim']} | "
                    f"{r['golden_core']} | {r['trapped']} | {tr} | {r['trapped_on_cm']} | {r['trapped_on_pendant']} | "
                    f"{round(r['eisenstein_core'], 4)} | {r['steps']} |\n")
    print(f"receipt written to {OUT} (verdict: {VERDICT})")
