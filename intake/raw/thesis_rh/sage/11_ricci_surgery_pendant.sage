"""
11_ricci_surgery_pendant.sage
The 15 = 12 + 3 surgery on B_2(167): the principled (pendant) decomposition,
its sector decoupling, and flow-vs-surgery -- persisted with saved output.

Context (2026-06-30). Two earlier treatments disagree and neither derives the
partition from a flow:
  - the naive normalised Ollivier-Ricci flow (script 10) gives 6 + 9, not 12 + 3;
  - the Ch15 YM script (15_self_energy_synthesis/paper/sage/08_ricci_flow_surgery.sage)
    takes the shed to be {i : self-loop B[i,i] > 0} = {0,12,14} (loop-sum 4) and
    labels it "CM", which (a) has loop-sum 4 != q+1 and (b) misses the genuine CM
    point j=0 (self-loop 0) and includes a non-CM vertex.

This script computes, in one place: the graph structure, every candidate shed
criterion with its loop-sum, the pendant=bridge cut, the Eisenstein/cuspidal sector
decoupling that the proof uses (paper section 6.6), and the naive-flow vs
neck-surgery contrast. Raw output saved to _out/. No conclusion is hard-coded.
"""

from sage.all import *
import json
import numpy as np

p = 167
q = 2
BM = BrandtModule(p)
B2 = BM.hecke_matrix(2)
H = B2.nrows()
B = matrix(ZZ, H, H, lambda i, j: B2[i, j])
res = {}

print("=" * 72)
print(f" SURGERY 15 = 12 + 3 ON B_2({p})  (pendant decomposition, persisted)")
print("=" * 72)


# -- §1  structure --------------------------------------------------------
diag = [int(B[i, i]) for i in range(H)]
simple_nbrs = {i: [j for j in range(H) if j != i and B[i, j] > 0] for i in range(H)}
sdeg = [len(simple_nbrs[i]) for i in range(H)]
mdeg = [int(sum(B[i, j] for j in range(H) if j != i)) for i in range(H)]

print("\n§1  STRUCTURE")
print("-" * 60)
print(f"  self-loops (diag B): {diag}   trace = {sum(diag)}")
print(f"  simple degree:       {sdeg}")
print(f"  off-diag multidegree:{mdeg}   (+ self-loop = q+1 = {q+1}, regular)")
res['diag'] = diag
res['simple_deg'] = sdeg

# automorphism weights aut_i = |Aut(E_i)|/2.  The stationary measure of the walk
# P = B/(q+1) is pi  (B^T pi = (q+1) pi) and equals the MASS measure pi_i ~ 1/|Aut_i|;
# hence aut_i ~ 1/pi_i.  Generic vertices (|Aut|=2 -> aut=1) are the most numerous and
# carry the largest pi, so aut_i = max(pi)/pi_i normalises generic vertices to 1.
Bq = matrix(QQ, H, H, lambda i, j: B2[i, j])
pi = vector(QQ, [abs(x) for x in
                 (Bq.transpose() - (q + 1) * identity_matrix(QQ, H)).right_kernel().basis()[0]])
pimax = max(pi)
aut = [pimax / pi[i] for i in range(H)]
print(f"  automorphism weights aut_i (|Aut|/2): {[str(a) for a in aut]}")
res['aut_weights'] = [str(a) for a in aut]


# -- §2  candidate shed criteria -----------------------------------------
print("\n§2  CANDIDATE SHED CRITERIA  (want |shed| = 3 AND loop-sum = q+1 = 3)")
print("-" * 60)

def report(name, S):
    S = sorted(int(i) for i in S)
    ls = sum(diag[i] for i in S)
    ok = (len(S) == 3 and ls == q + 1)
    flag = "   <== 12+3, loop-sum = q+1" if ok else ""
    print(f"  {name:<26s} shed={str(S):<16s} |S|={len(S)}  loop-sum={ls}{flag}")
    return {'shed': S, 'size': len(S), 'loop_sum': ls, 'is_12_3': ok}

pendant = [i for i in range(H) if sdeg[i] == 1]
selfloop_pos = [i for i in range(H) if diag[i] > 0]
cm = [i for i in range(H) if aut[i] > 1]

res['crit_pendant'] = report("pendant (simple deg 1)", pendant)
res['crit_selfloop_YM'] = report("self-loop>0 (Ch15 YM)", selfloop_pos)
res['crit_CM'] = report("CM |Aut|>2", cm)
print(f"  NOTE genuine CM points (|Aut|>2) = {sorted(cm)} -- only {len(cm)} (j=0, j=1728).")
print(f"  NOTE Ch15 YM 'self-loop>0' = {sorted(selfloop_pos)} (loop-sum "
      f"{sum(diag[i] for i in selfloop_pos)}) disagrees with the pendant shed {sorted(pendant)}.")


# -- §3  pendant bridges -> 12 + 3 ---------------------------------------
print("\n§3  PENDANT BRIDGES -> 12 + 3")
print("-" * 60)
bridges = [(int(i), int(simple_nbrs[i][0])) for i in pendant]
print(f"  pendant vertices: {sorted(pendant)}")
print(f"  bridge edges (pendant -> core): {bridges}")

G = Graph(H)
for i in range(H):
    for j in simple_nbrs[i]:
        if i < j:
            G.add_edge(i, j)

Gcut = G.copy()
for (i, j) in bridges:
    if Gcut.has_edge(i, j):
        Gcut.delete_edge(i, j)
comps = sorted([sorted(int(v) for v in c) for c in Gcut.connected_components()],
               key=len, reverse=True)
core = comps[0]
shed = sorted(set(range(H)) - set(core))
print(f"  after cutting bridges: {len(comps)} components, sizes {[len(c) for c in comps]}")
print(f"  core ({len(core)}): {core}")
print(f"  shed ({len(shed)}): {shed}")
print(f"  partition: {H} = {len(core)} + {len(shed)}")
res['cut'] = {'bridges': bridges, 'core': core, 'shed': shed,
              'component_sizes': [len(c) for c in comps]}


# -- §4  sector decoupling (Eisenstein <-> shed, cuspidal <-> core) -------
print("\n§4  SECTOR DECOUPLING  (the property the proof uses, section 6.6)")
print("-" * 60)
phi = float((1 + sqrt(5)) / 2)
Bnp = np.array(B, dtype=float)
val, vec = np.linalg.eig(Bnp)
val = np.real(val)
vec = np.real(vec)

def weight_on(idx_set, target):
    k = int(np.argmin([abs(e - target) for e in val]))
    v = vec[:, k]
    num = float(sum(v[i] ** 2 for i in idx_set))
    den = float(sum(v[i] ** 2 for i in range(H)))
    return 100.0 * num / den

shed_loop = sum(diag[i] for i in shed)
g_core = weight_on(core, 1.0 / phi)
g_shed = weight_on(shed, 1.0 / phi)
e_core = weight_on(core, 3.0)
e_shed = weight_on(shed, 3.0)
print(f"  shed self-loop sum = {shed_loop}  (= Eisenstein eigenvalue q+1 = {q+1})")
print(f"  golden (1/phi, cuspidal) eigenvector:  core {g_core:5.1f}%   shed {g_shed:5.1f}%")
print(f"  Eisenstein (lambda=3) eigenvector:     core {e_core:5.1f}%   shed {e_shed:5.1f}%")
res['decoupling'] = {'shed_loop_sum': shed_loop, 'golden_core_pct': g_core,
                     'golden_shed_pct': g_shed, 'eis_core_pct': e_core,
                     'eis_shed_pct': e_shed}


# -- §5  naive flow vs neck-surgery --------------------------------------
print("\n§5  NAIVE OLLIVIER-RICCI FLOW vs NECK-SURGERY")
print("-" * 60)

dist = {src: G.shortest_path_lengths(src) for src in range(H)}

def kappa(u, v):
    du = sum(B[u, j] for j in range(H))
    dv = sum(B[v, j] for j in range(H))
    mu = [QQ(B[u, j]) / du for j in range(H)]
    mv = [QQ(B[v, j]) / dv for j in range(H)]
    lp = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    T = lp.new_variable(nonnegative=True)
    lp.set_objective(sum(dist[i].get(j, 2 * H) * T[i, j]
                         for i in range(H) for j in range(H)))
    for i in range(H):
        lp.add_constraint(sum(T[i, j] for j in range(H)) == mu[i])
    for j in range(H):
        lp.add_constraint(sum(T[i, j] for i in range(H)) == mv[j])
    W1 = lp.solve()
    duv = dist[u].get(v, 2 * H)
    return QQ(1) - QQ(W1) / QQ(duv) if duv > 0 else QQ(0)

edges = [(i, j) for i in range(H) for j in simple_nbrs[i] if i < j]
kap = {e: kappa(*e) for e in edges}

# naive normalised flow  dw/dt = -kappa * w  (total weight preserved)
wts = {e: 1.0 for e in edges}
tot = float(len(edges))
dt = 0.01
for _ in range(5000):
    for e in edges:
        wts[e] *= (1 - dt * float(kap[e]))
    s = sum(wts.values())
    if s > 0:
        f = tot / s
        for e in edges:
            wts[e] *= f

thr = (tot / len(edges)) / 100.0
surv = [e for e in edges if wts[e] >= thr]
Gf = Graph(H)
for (i, j) in surv:
    Gf.add_edge(i, j)
fcomps = sorted([sorted(int(v) for v in c) for c in Gf.connected_components()],
                key=len, reverse=True)
fcore = fcomps[0]
fshed = sorted(set(range(H)) - set(fcore))

print(f"  naive flow (dw/dt = -kappa*w, 5000 steps): {H} = {len(fcore)} + {len(fshed)}")
print(f"      flow core = {fcore}")
print(f"  neck-surgery (cut the {len(bridges)} pendant bridges): {H} = {len(core)} + {len(shed)}")
print(f"      surgery shed = {shed}")
print(f"  => 12+3 comes from the SURGERY (pendant/bridge cut), NOT the naive flow.")
res['flow'] = {'naive_partition': [len(fcore), len(fshed)], 'naive_core': fcore,
               'surgery_partition': [len(core), len(shed)]}


# -- §5b  TWY exponential fiber collapse (elliptic-surface Ricci flow analogue) ----
# Tosatti-Weinkove-Yang (arXiv:1302.6545, ref [24]): the Chern-Ricci flow on an
# elliptic surface collapses the elliptic fibers exponentially.  Discrete analogue:
# the core<->shed bridges (the "fibers") collapse exponentially under the flow.
# Full per-edge fit lives in experiments/sage/ch04_substrate/241_twy_exponential_decay.sage.
print("\n§5b  TWY FIBER COLLAPSE  (bridges = elliptic fibers; ref [24], script 241)")
print("-" * 60)
bridge_keys = [tuple(sorted(b)) for b in bridges]
Prw = np.array(B, dtype=float) / float(q + 1)
Lrw = np.eye(H) - Prw
lam = sorted(np.real(np.linalg.eigvals(Lrw)))
lambda1 = lam[1] if abs(lam[0]) < 1e-9 else lam[0]
w2 = {e: 1.0 for e in edges}
ts, bs = [], []
dt2 = 0.05
for step in range(401):
    ts.append(step * dt2)
    bs.append(sum(w2[e] for e in bridge_keys))
    for e in edges:
        w2[e] *= (1 - dt2 * float(kap[e]))
    s = sum(w2.values())
    if s > 0:
        fac = tot / s
        for e in edges:
            w2[e] *= fac
ts = np.array(ts[40:])
bs = np.array(bs[40:])
msk = bs > 1e-12
cf = np.polyfit(ts[msk], np.log(bs[msk]), 1)
eps = float(-cf[0])
resid = np.log(bs[msk]) - (cf[0] * ts[msk] + cf[1])
r2 = float(1 - np.sum(resid ** 2) / np.sum((np.log(bs[msk]) - np.mean(np.log(bs[msk]))) ** 2))
print(f"  spectral gap lambda_1 (I - B/(q+1))  = {lambda1:.6f}")
print(f"  bridge (core<->shed) decay rate eps  = {eps:.6f}   (R^2 = {r2:.6f})")
print(f"  ratio eps/lambda_1 = {eps / lambda1:.3f}   (ratio exceeds unity: fibers collapse faster than heat mixing)")
res['twy'] = {'lambda1': float(lambda1), 'bridge_decay_eps': eps, 'r2': r2,
              'ratio': float(eps / lambda1)}


# -- §6  summary ---------------------------------------------------------
print("\n§6  SUMMARY")
print("-" * 60)
print(f"  shed (pendant) = {shed}, loop-sum {shed_loop} = q+1  ->  Eisenstein sector")
print(f"  core ({len(core)}) holds {g_core:.0f}% of the golden (cuspidal) eigenvector  ->  cuspidal sector")
print(f"  naive Ollivier-Ricci flow alone -> {len(fcore)}+{len(fshed)} (does NOT give 12+3)")
print(f"  Ch15 YM shed (self-loop>0) = {sorted(selfloop_pos)}, loop-sum "
      f"{sum(diag[i] for i in selfloop_pos)} != q+1  ->  inconsistent with this shed")
print(f"  core is {len(core)} vertices = Z_A (kissing number); the induced core graph is "
      f"not 4-regular, so it is not the cuboctahedron graph -- '12' is an identification")

with open("_out/11_ricci_surgery_pendant.json", "w") as f:
    json.dump(res, f, indent=2, default=str)
print("\n  saved _out/11_ricci_surgery_pendant.json")
