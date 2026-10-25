# =============================================================================
# 30_ricci_flow_vacuum_einstein.sage
# Ollivier-Ricci flow on B_2(167): mean curvature of the IR fixed point.
#   - Ollivier-Ricci kappa(u,v) = 1 - W1(m_u, m_v)/d(u,v), m_u = weighted
#     random-walk measure, W1 = exact Wasserstein-1 (LP).
#   - normalised flow  w_e <- w_e * exp(-dt*(kappa_e - <kappa>))  (keeps total w),
#     recompute kappa each step.
#   - reports per step: <kappa>, spread, shed-bridge weight {0,11,12}, core weight.
# DATE: 2026-06-30
# =============================================================================

from sage.all import *
import numpy as np
from scipy.optimize import linprog

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
A0 = np.array([[float(B[i, j]) if i != j else 0.0 for j in range(n)] for i in range(n)])
edges = [(i, j) for i in range(n) for j in range(i+1, n) if A0[i, j] > 0 or A0[j, i] > 0]
SHED = {0, 11, 12}

def graph_dist(Adj):
    n = Adj.shape[0]; D = np.full((n, n), 1e9);
    for i in range(n):
        D[i, i] = 0
        st = [i]; h = 0
        while h < len(st):
            u = st[h]; h += 1
            for v in np.where(Adj[u] > 0)[0]:
                v = int(v)
                if D[i, v] > D[i, u] + 1:
                    D[i, v] = D[i, u] + 1; st.append(v)
    return D

def kappa(w, dist):
    # w: symmetric weight matrix; measures m_u(v)=w[u,v]/sum_v
    n = w.shape[0]
    deg = w.sum(axis=1)
    res = {}
    for (u, v) in edges:
        mu = w[u] / deg[u] if deg[u] > 0 else np.zeros(n)
        mv = w[v] / deg[v] if deg[v] > 0 else np.zeros(n)
        supu = np.where(mu > 1e-12)[0]; supv = np.where(mv > 1e-12)[0]
        cost = np.array([dist[a][b] for a in supu for b in supv])
        Aeq = np.zeros((len(supu)+len(supv), len(supu)*len(supv)))
        for ia, a in enumerate(supu):
            for ib, b in enumerate(supv):
                Aeq[ia, ia*len(supv)+ib] = 1
                Aeq[len(supu)+ib, ia*len(supv)+ib] = 1
        beq = np.concatenate([mu[supu], mv[supv]])
        r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*len(cost), method='highs')
        W1 = r.fun
        res[(u, v)] = 1.0 - W1 / dist[u][v]
    return res

# ---------------------------------------------------------------------------
# run the flow
# ---------------------------------------------------------------------------
print("=" * 72)
print(" RICCI FLOW ON B_2(167): is the IR fixed point Ricci-flat (vacuum Einstein)?")
print("=" * 72)
w = A0.copy()
dist = graph_dist((A0 > 0).astype(float))
dt = 0.25
print("\n  step | <kappa>   max|k-<k>| | shed-bridge weight | core weight")
print("  " + "-" * 60)
for step in range(0, 61):
    k = kappa(w, dist)
    kv = np.array(list(k.values()))
    kmean = kv.mean(); kspread = np.abs(kv - kmean).max()
    shed_w = sum(w[u, v] for (u, v) in edges if (u in SHED) != (v in SHED) or (u in SHED and v in SHED))
    core_w = sum(w[u, v] for (u, v) in edges if u not in SHED and v not in SHED)
    if step % 10 == 0 or step == 60:
        print("  %4d | %+7.4f   %8.4f | %18.4f | %10.4f" %
              (step, kmean, kspread, shed_w, core_w))
    # normalised flow: w_e <- w_e * exp(-dt*(k_e - <k>)); keep symmetric + total
    for (u, v) in edges:
        f = np.exp(-dt * (k[(u, v)] - kmean))
        w[u, v] *= f; w[v, u] *= f
    tot = w.sum()
    if tot > 0:
        w *= (A0.sum() / tot)

print("\n  FINAL fixed-point read:")
kf = kappa(w, dist); kfv = np.array(list(kf.values()))
print("    mean kappa (Ricci) = %+.4f   spread = %.4f" % (kfv.mean(), np.abs(kfv-kfv.mean()).max()))
print("    Ricci-flat (mean ~0)?  %s" % (abs(kfv.mean()) < 0.05))
print("    surviving core edges (kappa): %s" %
      ["%.3f" % kf[(u, v)] for (u, v) in edges if u not in SHED and v not in SHED][:8])
shed_edges = [(u, v) for (u, v) in edges if (u in SHED) or (v in SHED)]
print("    shed-touching edges collapsed?  mean weight = %.4f" %
      np.mean([w[u, v] for (u, v) in shed_edges]))
print("=" * 72)
