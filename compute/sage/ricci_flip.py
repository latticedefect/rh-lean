# compute/sage/ricci_flip.py — H94: the ricci_sign flow in j-coordinates (SupersingularModule), with the Frobenius flip.
# Does the surgery shed only fixed points of the flip (j in F_p)? C0: dead and shed sets are flip-invariant (theorem).
# Usage (repository root): sage -python compute/sage/ricci_flip.py
# Proposal: compute/receipts/2026-10-31_ricci_flip/proposal.md (commit 69d0f8f6, before any computation).
QUESTION   = ("H94 (Tom, 2026-10-31: 'the involution is the mechnism of energy trasnfer', '111 crystal and e8'): under the "
              "thesis's Ricci flow, in j-coordinates, are the shed vertices exactly fixed points of the Frobenius flip "
              "j -> j^p (j in F_p: j = 0 the (111) hexagonal lattice, j = 1728 the (100) square lattice)?")
HYPOTHESIS = "Q1: shed is contained in the flip's fixed locus at every level with surgery. C0 (theorem): dead/shed flip-invariant."
REFUTES    = "Q1 NEG: fixed share among shed vertices not above the fixed share among all vertices (pooled)."
import os, sys, time, json, subprocess, platform
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, "compute/sage")
import ricci_sign as RS          # the same flow code and parameters (ricci_sign.params)

NAME = "ricci_flip"; DATE = "2026-10-31"
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
SIGNREF = "compute/receipts/2026-10-31_ricci_sign/data"


def flow_on(Tn):
    """ricci_sign's flow and surgery on an integer matrix (code path identical to RS.run_level)."""
    from scipy.optimize import linprog
    from scipy.sparse.csgraph import shortest_path, connected_components
    P = RS.params
    n = Tn.shape[0]
    B = Tn.astype(float)
    A = ((B + B.T) > 0).astype(int); np.fill_diagonal(A, 0)
    dist = shortest_path(A, unweighted=True)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j]]
    EI = np.array([e[0] for e in edges]); EJ = np.array([e[1] for e in edges])

    def kappa(W, i, j):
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
        return 0.0 if res.status != 0 else 1.0 - res.fun / d_ij

    W = B.copy()
    kap = {e: kappa(W, *e) for e in edges}
    step = 0; converged = False
    prev = W[EI, EJ].copy()
    while step < P["max_steps"] and not converged:
        keys = list(kap.keys())
        KI = np.array([k[0] for k in keys], dtype=int); KJ = np.array([k[1] for k in keys], dtype=int)
        fac = np.maximum(P["factor_floor"], 1.0 - P["dt"] * np.array([kap[k] for k in keys]))
        for _ in range(P["recompute_every"]):
            step += 1
            tot_b = W[EI, EJ].sum()
            W[KI, KJ] *= fac; W[KJ, KI] *= fac
            tot_a = W[EI, EJ].sum()
            if tot_a > 1e-15:
                W *= tot_b / tot_a
        kap = {e: kappa(W, *e) for e in edges if W[e] > 1e-15}
        cur = W[EI, EJ].copy()
        converged = float(np.max(np.abs(cur - prev) / np.maximum(np.abs(prev), 1e-15))) < P["eps"]
        prev = cur
    wts = W[EI, EJ]
    thr = P["dead_rel"] * wts.sum() / len(edges)
    dead = [edges[k] for k in range(len(edges)) if wts[k] < thr]
    L = np.zeros((n, n), dtype=int)
    for k in range(len(edges)):
        if wts[k] >= thr:
            i, j = edges[k]; L[i, j] = L[j, i] = 1
    ncomp, lab = connected_components(L, directed=False)
    comps = sorted(([v for v in range(n) if lab[v] == c] for c in range(ncomp)), key=lambda c: (-len(c), c))
    return dict(dead=dead, comps=comps, deg=A.sum(axis=1))


def run_level(p):
    from sage.all import SupersingularModule, BrandtModule, DiGraph, Matrix, QQ, Integer
    tl = time.time()
    S = SupersingularModule(Integer(p))
    T = S.hecke_matrix(2)
    n = T.nrows()
    sp = S.supersingular_points()
    js = list(sp[0]) if isinstance(sp, tuple) else list(sp)
    assert len(js) == n
    Bb = BrandtModule(p).hecke_matrix(2)
    def dg(M):
        D = DiGraph(M.nrows(), loops=True)
        for i in range(M.nrows()):
            for j in range(M.nrows()):
                if M[i, j]:
                    D.add_edge(i, j, int(M[i, j]))
        return D
    iso = dg(T).is_isomorphic(dg(Bb), edge_labels=True)
    flip = [js.index(j ** p) for j in js]
    fixed = [v for v in range(n) if flip[v] == v]
    def jtype(v):
        j = js[v]
        if j == 0: return "j=0 (111) hexagonal"
        if j == 1728: return "j=1728 (100) square"
        if flip[v] == v: return "other j in F_p"
        return "swapped pair"
    Tn = np.array([[int(T[i, j]) for j in range(n)] for i in range(n)])
    fl = flow_on(Tn)
    core = fl["comps"][0]; shed = [v for v in range(n) if v not in core]
    dead_set = set(map(tuple, fl["dead"]))
    dead_inv = all(tuple(sorted((flip[i], flip[j]))) in dead_set for (i, j) in dead_set)
    shed_inv = set(flip[v] for v in shed) == set(shed)
    Tq = Matrix(QQ, T)
    Vb = (Tq * Tq + Tq - 1).right_kernel().basis()
    gdim = len(Vb); gcore = None; vm = None
    if gdim:
        M = np.array([[float(x) for x in v] for v in Vb]).T
        Q, _ = np.linalg.qr(M)
        vm = (Q ** 2).sum(axis=1) / gdim
        gcore = float(vm[core].sum())
    out = dict(p=int(p), n=int(n), iso_to_brandt=bool(iso), n_fixed=len(fixed), dead=len(fl["dead"]),
               comp_sizes=[len(c) for c in fl["comps"]], surgery=len(fl["comps"]) > 1,
               shed=[dict(v=int(v), j=str(js[v]), type=jtype(v), pendant=bool(fl["deg"][v] <= 1),
                          golden_mass=(None if vm is None else float(vm[v]))) for v in shed],
               shed_fixed=sum(1 for v in shed if flip[v] == v), dead_flip_invariant=bool(dead_inv),
               shed_flip_invariant=bool(shed_inv), golden_dim=gdim, golden_core=gcore,
               golden_on_fixed=(None if vm is None else float(vm[fixed].sum())),
               seconds=round(time.time() - tl, 1))
    with open(os.path.join(OUT, "data", f"level_{p}.json"), "w") as f:
        json.dump(out, f, indent=1)
    return out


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
    seq = dict((int(p), int(s)) for p, s in json.load(open(RS.SIGNS_FILE))["data"]["sequence"])
    levels = sorted(seq, reverse=True)
    res = {}
    with Pool(14) as pool:
        for r in pool.imap_unordered(run_level, levels):
            res[r["p"]] = r
            print(f"p={r['p']:5d} eps={seq[r['p']]:+d} n={r['n']} iso={r['iso_to_brandt']} fixed={r['n_fixed']} "
                  f"sizes={r['comp_sizes'][:6]} shed={[(s['j'], s['type']) for s in r['shed']]} "
                  f"C0 dead/shed invariant={r['dead_flip_invariant']}/{r['shed_flip_invariant']} ({r['seconds']} s)")
    # gate against ricci_sign
    gate = {}
    for p, r in res.items():
        q = json.load(open(os.path.join(SIGNREF, f"level_{p}.json")))
        gate[p] = (r["iso_to_brandt"] and r["dead"] == len(q["dead"]) and r["comp_sizes"] == q["comp_sizes"]
                   and abs((r["golden_core"] or 0) - (q["golden_core"] or 0)) < 1e-6)
    good = [p for p in res if gate[p]]
    surg = [res[p] for p in good if res[p]["surgery"]]
    shed_n = sum(len(r["shed"]) for r in surg); shed_fx = sum(r["shed_fixed"] for r in surg)
    all_n = sum(r["n"] for r in surg); all_fx = sum(r["n_fixed"] for r in surg)
    c0 = all(res[p]["dead_flip_invariant"] and res[p]["shed_flip_invariant"] for p in good)
    if shed_n and shed_fx == shed_n:
        VERDICT = "positive"
    elif (not shed_n) or (shed_fx / shed_n <= all_fx / all_n):
        VERDICT = "negative"
    else:
        VERDICT = "mixed"
    if not c0:
        VERDICT = "inconclusive"
    from collections import Counter
    types = Counter(s["type"] for r in surg for s in r["shed"])
    trapped_by_type = Counter()
    for r in surg:
        for s in r["shed"]:
            if s["golden_mass"]:
                trapped_by_type[s["type"]] += s["golden_mass"]
    results = {
        "gate (iso to Brandt and = ricci_sign surgery)": f"{len(good)} / {len(res)} levels pass; failing {[p for p in res if not gate[p]]}",
        "C0 dead and shed sets flip-invariant (control)": c0,
        "levels with surgery": len(surg),
        "shed vertices that are flip-fixed / shed": f"{shed_fx} / {shed_n}",
        "all vertices flip-fixed / all (same levels)": f"{all_fx} / {all_n} = {all_fx / all_n if all_n else None}",
        "shed by type": dict(types),
        "golden mass on shed vertices by type (summed over levels)": {k: round(v, 6) for k, v in trapped_by_type.items()},
        "golden mass on the fixed locus, eps=-1 levels (max)": max([res[p]["golden_on_fixed"] for p in good
                                                                   if seq[p] == -1 and res[p]["golden_on_fixed"] is not None], default=None),
    }
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    from sage.all import version
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
                f"- NODES: (none)\n- registered in proposal.md and H94 (commit 69d0f8f6) before any computation\n\n## Run\n"
                f"- command: `sage -python compute/sage/ricci_flip.py`\n- sage: {version()}\n- machine: {platform.platform()}\n"
                f"- repo commit: {commit}\n- flow parameters: ricci_sign.params `{json.dumps(RS.params, default=str)}`\n"
                f"- wall time: {time.time()-t0:.1f} s\n- log: log.txt; per-level data: data/level_<p>.json\n")
    with open(os.path.join(OUT, "results.json"), "w") as f:
        json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
        for k, v in results.items():
            f.write(f"| {k} | {v} |\n")
        f.write("\n## Levels\n\n| p | ε | n | flip-fixed | gate | component sizes | shed (j: type, pendant, golden mass) | golden on fixed locus |\n"
                "|---|---|---|---|---|---|---|---|\n")
        for p in sorted(res):
            r = res[p]
            sh = "; ".join(f"{s['j']}: {s['type']}, {'pendant' if s['pendant'] else 'not pendant'}, "
                           f"{None if s['golden_mass'] is None else round(s['golden_mass'], 4)}" for s in r["shed"])
            f.write(f"| {p} | {seq[p]:+d} | {r['n']} | {r['n_fixed']} | {gate[p]} | {r['comp_sizes'][:8]} | {sh} | "
                    f"{None if r['golden_on_fixed'] is None else round(r['golden_on_fixed'], 4)} |\n")
    print(f"receipt written to {OUT} (verdict: {VERDICT})")
