# 121b_attractor_property_lepton_levels.sage  (2026-09-05)
# Extension of receipt 121 to the lepton levels p = 197, 263, 349 (modes B uniform, C self-loops x0, D self-loops moved).
# Test of "the Ollivier-Ricci flow on B_2(167) is an attractor flow" (FKS 1995 eq. 19-20: fixed points depend on the charges,
# not on the asymptotic values of the moduli).  Same flow as receipt 94 (functions copied verbatim), run from perturbed
# starting points:  (A) off-diagonal weights B_ij (1 + eps u_ij), u uniform in [-1,1], symmetric, self-loops untouched;
# (B) uniform off-diagonal weights (all edges 1), self-loops kept;  (C) self-loops scaled by s in {0, 0.5, 2, 5};
# (D) self-loops moved: the diagonal (1,2,1 at vertices 0,12,14 ... whatever B carries) permuted to other vertices.
# Output per run: shed set, core size, dead edges.  Baseline shed at 167 (receipt 94): [0, 11, 12].  Also: the discriminant
# arithmetic S_BH = 2 pi J/sqrt5 = pi sqrt(4J^2/5): integral |D| iff 5 | J; h(-20), h(-180).  Rows saved incrementally (RowLog).
import json, os, sys, random, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from _rows import RowLog
OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
log = RowLog(os.path.join(OUT, "121b_attractor_property_lepton_levels.jsonl"))

def ollivier_curvature(W_mat, i, j, dist_cache):
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0: return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn)); deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b] * dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn): pr.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn): pr.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        pr.solve(); return 1.0 - pr.get_objective_value() / d_ij
    except Exception:
        return 0.0

def ricci_surgery_W(B, W0, dt=0.05, max_steps=1500, recompute_every=50):
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    edges_list = list(G.edges(labels=False))
    dist_cache = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
    W = Matrix(RDF, W0)
    kappas = {(i,j): ollivier_curvature(W, i, j, dist_cache) for (i,j) in edges_list}
    for step in range(1, max_steps + 1):
        total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            factor = max(1e-10, 1.0 - dt * kap); W[ii,jj] *= factor; W[jj,ii] *= factor
        total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(nn):
                for jj in range(nn): W[ii,jj] *= s
        if step % recompute_every == 0:
            kappas = {(i,j): ollivier_curvature(W, i, j, dist_cache) for (i,j) in edges_list if W[i,j] > 1e-15}
    max_w = max(W[i,j] for (i,j) in edges_list); thr = max_w * 1e-6
    dead = [(i,j) for (i,j) in edges_list if W[i,j] < thr]
    alive = [(i,j) for (i,j) in edges_list if W[i,j] >= thr]
    G_cut = Graph(nn)
    for (i,j) in alive: G_cut.add_edge(i, j)
    comps = G_cut.connected_components(); comps.sort(key=lambda c: -len(c))
    core = sorted(comps[0]); shed = sorted(v for c in comps[1:] for v in c)
    return dead, core, shed


results = {}
for p in (197, 263, 349):
    B = BrandtModule(p).hecke_matrix(2); nn = B.nrows()
    def make_W(mode, eps, seed, B=B, nn=nn):
        rng = random.Random(int(seed)); eps = float(eps); W = Matrix(RDF, B)
        if mode == "B":
            for i in range(nn):
                for j in range(nn):
                    if i != j and (B[i,j] > 0 or B[j,i] > 0): W[i,j] = 1.0
        elif mode == "C":
            for i in range(nn): W[i,i] = float(B[i,i])*eps
        elif mode == "D":
            perm = list(range(nn)); rng.shuffle(perm)
            for i in range(nn): W[i,i] = 0.0
            for i in range(nn): W[perm[i], perm[i]] = float(B[i,i])
        return W
    runs = [("p%d_baseline" % p, "A", 0.0, 0), ("p%d_uniform" % p, "B", 0.0, 0), ("p%d_selfloop_x0" % p, "C", 0.0, 0),
            ("p%d_selfloop_moved_s1" % p, "D", 0.0, 1), ("p%d_selfloop_moved_s2" % p, "D", 0.0, 2)]
    todo = [r for r in runs if not log.done([r[0]])]
    print("p = %d dim %d : %d runs to do" % (p, nn, len(todo)), flush=True)
    @parallel(ncpus=5)
    def work(label, mode, eps, seed):
        t0 = time.time(); W0 = make_W(mode, eps, seed)
        dead, core, shed = ricci_surgery_W(B, W0)
        return dict(label=label, p=int(p), dim=int(nn), mode=mode, shed=[int(v) for v in shed], core=int(len(core)),
                    dead=[[int(a), int(b)] for a, b in dead], secs=round(time.time()-t0, 1))
    for args, row in work(todo):
        if not isinstance(row, dict): print("worker failed:", args, row); continue
        log.add([row["label"]], row)
rows = [json.loads(l)["row"] for l in open(os.path.join(OUT, "121b_attractor_property_lepton_levels.jsonl"))]
by = {r["label"]: r for r in rows}
for p in (197, 263, 349):
    base = by["p%d_baseline" % p]["shed"]
    print("\np = %d baseline shed %s core %d" % (p, base, by["p%d_baseline" % p]["core"]))
    for lab in ("p%d_uniform" % p, "p%d_selfloop_x0" % p, "p%d_selfloop_moved_s1" % p, "p%d_selfloop_moved_s2" % p):
        r = by[lab]; print("  %-24s shed %-12s core %3d %s" % (lab, r["shed"], r["core"], "" if r["shed"] == base else "<-- differs"))
log.finish(os.path.join(OUT, "121b_attractor_property_lepton_levels.json"))
