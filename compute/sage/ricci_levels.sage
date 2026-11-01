# compute/sage/ricci_levels.sage — the thesis's Ollivier–Ricci flow (receipts 236h/236i, unchanged choices) across levels.
# Usage: sage compute/sage/ricci_levels.sage   (run from the repository root)
# Proposal: compute/receipts/2026-10-31_ricci_levels/proposal.md (commit dc529e24, before any computation).
#
# ---- PROPOSAL (fill in BEFORE running; copied verbatim into the receipt's RUN.md) ----
QUESTION   = ("Tom, 2026-10-31 ('I think it does', 'run it'): does the thesis's normalised Ollivier-Ricci flow on B_2(p) "
              "(236h/236i) put the golden pair entirely on the post-surgery core and shed the CM vertices at every golden "
              "level (23, 67, 107, 167, 191, 199), as it does at 167? Controls: every other prime 11 <= p <= 311, dim >= 5.")
HYPOTHESIS = ("P1: golden pair ker(B^2+B-I) has >= 0.99 of its mass on the core, above the median cusp eigenvector, at every "
              "golden level with surgery. P2: every CM vertex (monodromy weight 2 or 3) is shed. P3 (control identity): "
              "Schur fixed point = 3. P4: record core sizes.")
REFUTES    = ("P1 NEG: golden core mass < 0.9 or <= the median cusp eigenvector at some golden level with surgery. "
              "P2 NEG: CM vertices shed at or below their vertex share, or most CM vertices kept in the core.")
NODES      = []   # no Lean statement analysed
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
from collections import Counter
NAME = "ricci_levels"
DATE = "2026-10-31"
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "log.txt"), "w")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()

GOLDEN = [23, 67, 107, 167, 191, 199]
PMAX = 311
params = dict(dt=0.05, recompute_every=50, max_steps=2000, eps=1e-8, factor_floor=1e-6,
              dead_rel=1e-4, golden=GOLDEN, controls=f"primes 11..{PMAX}, dim>=5, not golden",
              schur_z0=5.0, schur_iters=60, ncpus=14, timeout_s=900)

def run_level(p):
    """236h flow + 236i surgery at level p; returns a dict of measurements."""
    tl = time.time()
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    n = B.nrows()
    mw = [int(w) for w in BM.monodromy_weights()]
    G = Graph(n)
    for i in range(n):
        for j in range(i+1, n):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    edges = sorted(G.edges(labels=False))
    dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(n) for j in range(n)}

    def kappa(W, i, j):   # 236h ollivier_curvature, unchanged
        d_ij = dist.get((i,j), 1)
        if d_ij == 0:
            return 0.0
        deg_i = sum(W[i,k] for k in range(n)); deg_j = sum(W[j,k] for k in range(n))
        if deg_i < 1e-15 or deg_j < 1e-15:
            return 0.0
        mu_i = [float(W[i,k]) / float(deg_i) for k in range(n)]
        mu_j = [float(W[j,k]) / float(deg_j) for k in range(n)]
        lp = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
        f = lp.new_variable(real=True, nonnegative=True)
        lp.set_objective(sum(f[a,b] * dist[(a,b)] for a in range(n) for b in range(n)))
        for a in range(n):
            lp.add_constraint(sum(f[a,b] for b in range(n)) == mu_i[a])
        for b in range(n):
            lp.add_constraint(sum(f[a,b] for a in range(n)) == mu_j[b])
        try:
            lp.solve()
            return 1.0 - lp.get_objective_value() / d_ij
        except Exception:
            return 0.0

    W = Matrix(RDF, B)
    kap = {e: kappa(W, *e) for e in edges}
    k_init = Counter(round(v * 3) / 3 for v in kap.values())
    step = 0; converged = False
    prev = {e: float(W[e]) for e in edges}
    max_rel = None
    while step < params["max_steps"] and not converged:
        for _ in range(params["recompute_every"]):
            step += 1
            tot_b = sum(W[i,j] for (i,j) in edges)
            for (i,j), k in kap.items():
                fac = max(params["factor_floor"], 1.0 - params["dt"] * k)
                W[i,j] *= fac; W[j,i] *= fac
            tot_a = sum(W[i,j] for (i,j) in edges)
            if tot_a > 1e-15:
                s = tot_b / tot_a
                for a in range(n):
                    for b in range(n):
                        W[a,b] *= s
        kap = {e: kappa(W, *e) for e in edges if W[e] > 1e-15}
        cur = {e: float(W[e]) for e in edges}
        max_rel = max(abs(cur[e] - prev[e]) / max(abs(prev[e]), 1e-15) for e in edges)
        prev = cur
        if max_rel < params["eps"]:
            converged = True
    wts = {e: float(W[e]) for e in edges}
    tot = sum(wts.values())
    thr = params["dead_rel"] * tot / len(edges)
    dead = [e for e in edges if wts[e] < thr]
    live = [e for e in edges if wts[e] >= thr]
    k_final = Counter(round(kappa(W, *e), 6) for e in live)
    Gc = Graph(G)
    for e in dead:
        Gc.delete_edge(*e)
    comps = sorted((sorted(c) for c in Gc.connected_components()), key=lambda c: (-len(c), c))
    core = comps[0]; shed = [v for v in range(n) if v not in core]
    surgery = len(comps) > 1

    # spectral data (236i: right eigenvectors, standard coordinates)
    Bq = Matrix(QQ, B)
    Vg = (Bq * Bq + Bq - 1).right_kernel()
    def core_frac_space(basis):
        if not basis:
            return None
        M = Matrix(RDF, basis).transpose()          # columns = basis
        Q, _ = M.QR()
        Q = Q[:, :M.ncols()]
        tot_m = sum(Q[i,c]**2 for i in range(n) for c in range(Q.ncols()))
        core_m = sum(Q[i,c]**2 for i in core for c in range(Q.ncols()))
        return float(core_m / tot_m)
    golden_dim = Vg.dimension()
    golden_core = core_frac_space([list(v) for v in Vg.basis()])
    phi = (1 + sqrt(RDF(5))) / 2
    other = []
    for (ev, vecs, mult) in Matrix(RDF, B).eigenvectors_right():
        evr = float(ev.real()) if hasattr(ev, "real") else float(ev)
        if abs(evr - 3.0) < 1e-6 or abs(evr - float(phi - 1)) < 1e-6 or abs(evr + float(phi)) < 1e-6:
            continue
        for v in vecs:
            vv = [float(x.real()) if hasattr(x, "real") else float(x) for x in v]
            t2 = sum(x*x for x in vv)
            if t2 > 1e-24:
                other.append(sum(vv[i]**2 for i in core) / t2)
    other.sort()
    other_median = other[len(other)//2] if other else None

    # Schur complement fixed point (control identity)
    schur = None
    if shed:
        Bf = Matrix(RDF, B)
        C, S = core, shed
        BCC = Bf.matrix_from_rows_and_columns(C, C); BCS = Bf.matrix_from_rows_and_columns(C, S)
        BSC = Bf.matrix_from_rows_and_columns(S, C); BSS = Bf.matrix_from_rows_and_columns(S, S)
        z = params["schur_z0"]
        for _ in range(params["schur_iters"]):
            Beff = BCC + BCS * (z * identity_matrix(RDF, len(S)) - BSS).inverse() * BSC
            z = max(float(e.real()) for e in Beff.eigenvalues())
        schur = z

    pendant = [v for v in range(n) if G.degree(v) <= 1]
    cm = [v for v in range(n) if mw[v] > 1]
    return dict(p=int(p), n=int(n), edges=len(edges), steps=step, converged=converged, max_rel=max_rel,
                dead=[list(e) for e in dead], max_dead_w=max([wts[e] for e in dead], default=None),
                min_live_w=min(wts[e] for e in live), thr=thr, surgery=surgery,
                comp_sizes=[len(c) for c in comps], core=core, shed=shed,
                cm=cm, cm_weights=[mw[v] for v in cm], cm_shed=[v for v in cm if v in shed], pendant=pendant,
                shed_pendant=[v for v in shed if v in pendant], shed_cm=[v for v in shed if v in cm],
                golden_dim=int(golden_dim), golden_core=golden_core, other_core_median=other_median,
                other_core_min=(other[0] if other else None), schur_fixed_point=schur,
                kappa_init={str(k): v for k, v in sorted(k_init.items())},
                kappa_final_distinct=len(k_final), seconds=round(time.time() - tl, 1))

controls = [p for p in prime_range(11, PMAX + 1) if p not in GOLDEN and BrandtModule(p).dimension() >= 5]
levels = GOLDEN + controls
params["levels"] = levels
print(f"{len(levels)} levels: golden {GOLDEN}; {len(controls)} controls {controls[0]}..{controls[-1]}")

@parallel(ncpus=params["ncpus"], timeout=params["timeout_s"])
def _job(p):
    return run_level(p)

res = {}
for (args, kw), out in _job(levels):
    p = args[0]
    if isinstance(out, dict):
        res[p] = out
        print(f"p={p:4d} n={out['n']:3d} steps={out['steps']:4d} conv={out['converged']} dead={len(out['dead'])} "
              f"sizes={out['comp_sizes']} golden_core={out['golden_core']} med_other={out['other_core_median']} "
              f"cm={out['cm']} shed={out['shed']} schur={out['schur_fixed_point']} ({out['seconds']} s)")
    else:
        print(f"p={p}: NO RESULT ({out})")
dropped = [p for p in levels if p not in res]

# ---- verdicts (rules from the proposal) ----
results = {}
g_rows = [res[p] for p in GOLDEN if p in res]
g_surg = [r for r in g_rows if r["surgery"]]
p1_neg = any((r["golden_core"] is not None) and (r["golden_core"] < 0.9 or
             (r["other_core_median"] is not None and r["golden_core"] <= r["other_core_median"])) for r in g_surg)
p1_pos = bool(g_surg) and all((r["golden_core"] is not None) and r["golden_core"] >= 0.99 and
             (r["other_core_median"] is None or r["golden_core"] > r["other_core_median"]) for r in g_surg)
P1 = "NEG" if p1_neg else ("POS" if p1_pos else "MIXED")
surg_all = [r for r in res.values() if r["surgery"]]
cm_total = sum(len(r["cm"]) for r in surg_all); cm_shed = sum(len(r["cm_shed"]) for r in surg_all)
v_total = sum(r["n"] for r in surg_all); v_shed = sum(len(r["shed"]) for r in surg_all)
cm_rate = cm_shed / cm_total if cm_total else None
base_rate = v_shed / v_total if v_total else None
shed_tot = sum(len(r["shed"]) for r in surg_all)
shed_pend = sum(len(r["shed_pendant"]) for r in surg_all); shed_cm = sum(len(r["shed_cm"]) for r in surg_all)
if cm_total and (cm_rate <= base_rate or cm_shed < cm_total / 2):
    P2 = "NEG"
elif cm_total and cm_shed == cm_total:
    P2 = "POS"
else:
    P2 = "MIXED"
VERDICT = "positive" if (P1 == "POS" and P2 == "POS") else ("negative" if P1 == "NEG" else "mixed")
results.update({
    "P1 (golden pair on core, golden levels with surgery)": P1,
    "P2 (CM vertices shed)": P2,
    "golden levels with surgery": [r["p"] for r in g_surg],
    "golden levels without surgery": [r["p"] for r in g_rows if not r["surgery"]],
    "levels run / dropped": f"{len(res)} / {dropped}",
    "levels with surgery (all)": f"{len(surg_all)} of {len(res)}",
    "CM vertices shed / CM vertices (levels with surgery)": f"{cm_shed} / {cm_total} = {cm_rate}",
    "all vertices shed / all vertices (same levels)": f"{v_shed} / {v_total} = {base_rate}",
    "shed vertices that are pendants / CM / total": f"{shed_pend} / {shed_cm} / {shed_tot}",
    "core sizes equal to 12": [r["p"] for r in res.values() if r["surgery"] and r["comp_sizes"][0] == 12],
    "Schur fixed point max |z - 3| (control identity)": max([abs(r["schur_fixed_point"] - 3) for r in res.values()
                                                            if r["schur_fixed_point"] is not None], default=None),
})
with open(os.path.join(OUT, "data", "levels.json"), "w") as f:
    json.dump({str(p): res[p] for p in sorted(res)}, f, indent=1, default=str)

# ---- receipts ----
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: (none)\n- registered in proposal.md (commit dc529e24) before any computation\n\n## Run\n"
            f"- command: `sage compute/sage/ricci_levels.sage`\n- sage: {version()}\n- machine: {platform.platform()}\n"
            f"- repo commit: {commit}\n- parameters: `{json.dumps(params, default=str)}`\n- dropped levels (timeout): {dropped}\n"
            f"- wall time: {time.time()-t0:.1f} s\n- log: log.txt; per-level data: data/levels.json\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
    f.write("\n## Golden levels\n\n| p | n | steps | dead edges | component sizes | golden core mass | median other cusp "
            "| min other cusp | CM (weight) | shed | shed pendants | Schur z* |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n")
    for p in GOLDEN:
        if p in res:
            r = res[p]
            f.write(f"| {p} | {r['n']} | {r['steps']} | {r['dead']} | {r['comp_sizes']} | {r['golden_core']} | "
                    f"{r['other_core_median']} | {r['other_core_min']} | {list(zip(r['cm'], r['cm_weights']))} | "
                    f"{r['shed']} | {r['shed_pendant']} | {r['schur_fixed_point']} |\n")
    f.write("\n## Controls\n\n| p | n | dead | component sizes | CM | CM shed | shed | shed pendants |\n"
            "|---|---|---|---|---|---|---|---|\n")
    for p in sorted(res):
        if p in GOLDEN:
            continue
        r = res[p]
        f.write(f"| {p} | {r['n']} | {len(r['dead'])} | {r['comp_sizes']} | {r['cm']} | {r['cm_shed']} | {r['shed']} | "
                f"{r['shed_pendant']} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
