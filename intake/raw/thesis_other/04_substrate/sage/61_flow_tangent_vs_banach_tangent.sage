# 61_flow_tangent_vs_banach_tangent.sage  (2026-09-06)
# Exact comparison of two Ollivier-Ricci tangents on B_2(p), p = 167, 263, 349.
#   (A) the normalised edge-weight flow of 11_qm_brandt_arithmetic/sage/124 (exact map):
#       mu_i = W[i,:]/deg_i, unweighted graph distance, kappa = 1 - W_1,
#       w_ij <- s * w_ij (1 - dt kappa_ij), s fixing sum_{i<j} w_ij; self-loops scale by s only.
#       Tangent at dt -> 0 from the Brandt weights W = B.
#   (B) the tangent of experiments/sage/lepton_banach_chemical_ricci.sage:
#       P = B/3, kappa_ii = 0, Tdot_ij = B_ij [ sum_k P_ik kappa_ik - kappa_ij ].
# Same transport (own exact PPL code), same distances, same measures. Reports:
#   the exact curvatures; the exact weighted mean curvature; the two tangents; their difference;
#   row sums and edge-weight sums of each; and the induced dn*/drho at the muon and tau roots.
import json, os, time
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
RF = RealField(220)
phi = (1 + RF(5).sqrt()) / 2

def brandt(p):
    return matrix(QQ, BrandtModule(p).hecke_matrix(2))

def simple_graph(B):
    n = B.nrows()
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if B[i, j] != 0 or B[j, i] != 0]
    return Graph([list(range(n)), edges], format='vertices_and_edges'), edges

def exact_curvature(B):
    n = B.nrows()
    G, edges = simple_graph(B)
    P = B / 3
    dist = {(a, b): (0 if a == b else G.distance(a, b)) for a in range(n) for b in range(n)}
    kap = matrix(QQ, n)
    for (i, j) in edges:
        aa = [k for k in range(n) if P[i, k] != 0]
        bb = [l for l in range(n) if P[j, l] != 0]
        lp = MixedIntegerLinearProgram(maximization=False, solver='PPL')
        f = lp.new_variable(real=True, nonnegative=True)
        lp.set_objective(sum(dist[(k, l)] * f[k, l] for k in aa for l in bb))
        for k in aa:
            lp.add_constraint(sum(f[k, l] for l in bb) == P[i, k])
        for l in bb:
            lp.add_constraint(sum(f[k, l] for k in aa) == P[j, l])
        lp.solve()
        kap[i, j] = kap[j, i] = 1 - QQ(lp.get_objective_value())
    return G, edges, P, kap

def tangents(B, edges, P, kap):
    n = B.nrows()
    local = [sum(P[i, j] * kap[i, j] for j in range(n)) for i in range(n)]
    num = sum(B[i, j] * kap[i, j] for (i, j) in edges)
    den = sum(B[i, j] for (i, j) in edges)
    kbar = num / den
    V = matrix(QQ, n, n, lambda i, j: B[i, j] * (local[i] - kap[i, j]))
    Wd = matrix(QQ, n, n, lambda i, j: B[i, j] * (kbar - kap[i, j]))
    return local, kbar, V, Wd

def framework_fraction(q):
    tab = {1: "1", 2: "q", 3: "n_c", 4: "sigma_1", 5: "S", 6: "Z_B", 7: "b", 8: "rank E8", 9: "n_c^2",
           10: "T_4", 11: "beta_0", 12: "Z_A", 13: "N_+", 14: "dim G2", 15: "H(167)", 18: "h(E7)",
           20: "sigma_1 S", 21: "n_c b", 26: "2 N_+", 27: "n_c^3", 29: "m_8", 42: "n_c dim G2",
           50: "sigma_2", 99: "n_c^2 beta_0", 34: "sigma_3"}
    a, b = abs(q.numerator()), q.denominator()
    return "%s / %s" % (tab.get(int(a), str(a)), tab.get(int(b), str(b)))

params = {263: (QQ(144) / 13, QQ(3) / 13, [0, -1, -22, 35, 9, -85, -53, 116]),
          349: (QQ(305) / 18, QQ(33) / 46, [0, -21, -34, -49, 89, -103, -116, 86])}

rows = []
for p in [167, 197, 263, 349]:
    t0 = time.time()
    B = brandt(p)
    n = B.nrows()
    G, edges, P, kap = exact_curvature(B)
    local, kbar, V, Wd = tangents(B, edges, P, kap)
    ones = vector(QQ, [1] * n)
    print("=" * 78)
    print("level p = %d   dim = %d   edges = %d   (%.0fs)" % (p, n, len(edges), time.time() - t0))
    print("  kappa by value:")
    vals = sorted(set(kap[i, j] for (i, j) in edges))
    for v in vals:
        es = [e for e in edges if kap[e[0], e[1]] == v]
        print("    kappa = %-6s  count %2d   %s" % (v, len(es), es if p == 167 else ""))
    print("  weighted mean curvature kbar_w = %s = %s  (float %.12f)" % (kbar, framework_fraction(kbar), float(kbar)))
    print("  row-local means local_i = sum_j P_ij kappa_ij (kappa_ii = 0):")
    print("    " + "  ".join("%d:%s" % (i, local[i]) for i in range(n)))
    print("  local_i constant: %s   local_i == kbar for all i: %s"
          % (len(set(local)) == 1, all(x == kbar for x in local)))
    print("  Banach tangent V:  row sums zero: %s   sum_{i<j} V_ij = %s"
          % (V * ones == 0, sum(V[i, j] for (i, j) in edges)))
    print("  flow tangent Wdot: row sums zero: %s   sum_{i<j} Wdot_ij = %s"
          % (Wd * ones == 0, sum(Wd[i, j] for (i, j) in edges)))
    print("  flow tangent Wdot row sums = %s" % list(Wd * ones))
    D = diagonal_matrix(QQ, [local[i] - kbar for i in range(n)])
    print("  V - Wdot == diag(local - kbar) * B : %s" % (V - Wd == D * B))
    print("  max |V - Wdot| entry = %s ;  ||V - Wdot||_1 = %s"
          % (max(abs((V - Wd)[i, j]) for i in range(n) for j in range(n)),
             sum(abs((V - Wd)[i, j]) for i in range(n) for j in range(n))))
    print("  V diagonal (self-loop response): %s" % [V[i, i] for i in range(n) if V[i, i] != 0])
    print("  Wdot diagonal: %s" % [Wd[i, i] for i in range(n) if Wd[i, i] != 0])
    rec = dict(level=int(p), dim=int(n), edges=len(edges), kbar_w=str(kbar),
               kappa={"%d-%d" % e: str(kap[e[0], e[1]]) for e in edges},
               local=[str(x) for x in local],
               V_rows_zero=bool(V * ones == 0), Wdot_rows_zero=bool(Wd * ones == 0),
               identity_V_minus_Wdot_eq_diag_times_B=bool(V - Wd == D * B))
    if p in params:
        b, c, digits = params[p]
        delta = sum(QQ(digits[k]) / 240 ** (k + 1) for k in range(8))
        cp = B.charpoly()
        dcp = cp.derivative()
        nn = RF(b)
        for _ in range(200):
            x = phi ** nn
            nxt = RF(b + delta) + RF(c) * (x * dcp(x) / cp(x) - n)
            if abs(nxt - nn) < RF(2) ** (-185):
                nn = nxt
                break
            nn = nxt
        x = phi ** nn
        d2cp = dcp.derivative()
        dZdx = dcp(x) / cp(x) + x * (d2cp(x) * cp(x) - dcp(x) ** 2) / cp(x) ** 2
        Fn = RF(c) * RF(phi).log() * x * dZdx
        Rm = (x * identity_matrix(RF, n) - matrix(RF, B)).inverse()
        out = {}
        for name, T in [("banach_V", V), ("flow_Wdot", Wd)]:
            tr = (Rm * matrix(RF, T) * Rm).trace()
            dF = RF(c) * x * tr
            ndot = dF / (1 - Fn)
            out[name] = (tr, dF, ndot, ndot * RF(phi).log())
        print("  lepton fixed point n* = %s   x = phi^n* = %s   F_n = %s" % (nn.str(digits=17), x.str(digits=17), Fn.str(digits=12)))
        for name in ("banach_V", "flow_Wdot"):
            tr, dF, ndot, lm = out[name]
            print("    %-10s Tr(R T R) = %-24s dn*/drho = %-24s dlog m/drho = %s"
                  % (name, tr.str(digits=14), ndot.str(digits=14), lm.str(digits=14)))
        r = out["flow_Wdot"][2] / out["banach_V"][2]
        print("    ratio dn*/drho (flow / banach) = %s" % r.str(digits=14))
        rec.update(n_star=nn.str(digits=25), F_n=Fn.str(digits=20),
                   dn_drho_banach=out["banach_V"][2].str(digits=20),
                   dn_drho_flow=out["flow_Wdot"][2].str(digits=20),
                   dlogm_drho_banach=out["banach_V"][3].str(digits=20),
                   dlogm_drho_flow=out["flow_Wdot"][3].str(digits=20),
                   ratio_flow_over_banach=r.str(digits=20))
    rows.append(rec)

json.dump(rows, open(os.path.join(OUT, "61_flow_tangent_vs_banach_tangent.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/61_flow_tangent_vs_banach_tangent.json")
