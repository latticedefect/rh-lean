# 165_ricci_tangent_vs_flow_first_step.sage  (2026-09-06)
# Test C(e).  The Banach note's Ollivier-Ricci tangent (LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md,
# experiments/sage/lepton_banach_chemical_ricci.sage) is
#     Tdot_ij = B_ij [ sum_k P_ik kappa_ik - kappa_ij ],  P = B/3,
# every row sum zero (Ward preserved).  Chapter 11 section 11.6.7's flow (receipts 07, 30, 94, 121, 122) is
#     w_e <- s * w_e (1 - dt kappa_e),  s the global renormalisation,  kappa exact by PPL transport,
# whose first-order-in-dt tangent is  Wdot_ij = w_ij (<kappa>_w - kappa_ij),  <kappa>_w = sum w kappa / sum w.
# Computed here at 167 with one exact curvature table (PPL, unweighted graph distance, as receipt 122):
#   (1) the exact curvatures kappa_ij (rationals), reproducing receipt 122's "brandt" weighting;
#   (2) both tangents, entrywise;
#   (3) row sums of each; the symmetry of each; the difference matrix;
#   (4) whether one is a scalar multiple or a rank-one correction of the other.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))

B = BrandtModule(167).hecke_matrix(2); nn = B.nrows()
G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges_list = sorted(G.edges(labels=False))
dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}

def kappa_exact(W, i, j):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    mu_i = [QQ(W[i,k])/QQ(deg_i) for k in range(nn)]; mu_j = [QQ(W[j,k])/QQ(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='PPL')
    f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve()
    return 1 - QQ(pr.get_objective_value())/dist[(i,j)]

W0 = Matrix(QQ, B)
kap = {}
for (i, j) in edges_list:
    kap[(i,j)] = kappa_exact(W0, i, j); kap[(j,i)] = kap[(i,j)]
P("(1) EXACT OLLIVIER CURVATURES AT 167, BRANDT WEIGHTING (PPL, unweighted graph distance)")
for e in sorted(edges_list, key=lambda e: -kap[e]):
    P("    edge %-8s kappa = %s" % (str(e), kap[e]))
P("    positive %d, zero %d, negative %d ; mean over edges = %s"
  % (sum(1 for e in edges_list if kap[e] > 0), sum(1 for e in edges_list if kap[e] == 0),
     sum(1 for e in edges_list if kap[e] < 0), sum(kap[e] for e in edges_list)/len(edges_list)))

# loop (self-loop) curvature set to zero, as in the note
def k(i, j):
    if i == j: return QQ(0)
    return kap.get((i,j), QQ(0))

# ---------- (2) the note's tangent
Pmat = Matrix(QQ, B)/3
Tdot = Matrix(QQ, nn, nn, 0)
for i in range(nn):
    rowterm = sum(Pmat[i,kk]*k(i,kk) for kk in range(nn))
    for j in range(nn):
        if B[i,j] != 0:
            Tdot[i,j] = B[i,j]*(rowterm - k(i,j))
# ---------- the flow's first-order tangent (global normalisation, symmetric edge weights)
tot = sum(W0[i,j] for (i,j) in edges_list)
kbar = sum(W0[i,j]*kap[(i,j)] for (i,j) in edges_list)/tot
Wdot = Matrix(QQ, nn, nn, 0)
for (i, j) in edges_list:
    Wdot[i,j] = W0[i,j]*(kbar - kap[(i,j)])
    Wdot[j,i] = W0[j,i]*(kbar - kap[(i,j)])

P("")
P("(2) THE TWO TANGENTS")
P("    note's Tdot (row-normalised, Ward-preserving):")
for i in range(nn):
    P("      row %2d : %s" % (i, [str(Tdot[i,j]) for j in range(nn)]))
P("    flow's Wdot (globally normalised, symmetric), <kappa>_w = %s :" % kbar)
for i in range(nn):
    P("      row %2d : %s" % (i, [str(Wdot[i,j]) for j in range(nn)]))

P("")
P("(3) ROW SUMS, SYMMETRY, DIFFERENCE")
P("    row sums of Tdot : %s" % [str(sum(Tdot[i,j] for j in range(nn))) for i in range(nn)])
P("    row sums of Wdot : %s" % [str(sum(Wdot[i,j] for j in range(nn))) for i in range(nn)])
P("    Tdot symmetric: %s ; Wdot symmetric: %s" % (Tdot == Tdot.transpose(), Wdot == Wdot.transpose()))
P("    Tdot supported on the self-loops too: diagonal = %s" % [str(Tdot[i,i]) for i in range(nn)])
P("    Wdot diagonal (self-loops not flowed): %s" % [str(Wdot[i,i]) for i in range(nn)])
D = Tdot - Wdot
P("    max |Tdot - Wdot| = %s ; number of entries where they differ = %d of %d"
  % (max(abs(D[i,j]) for i in range(nn) for j in range(nn)),
     sum(1 for i in range(nn) for j in range(nn) if D[i,j] != 0), nn*nn))

P("")
P("(4) IS ONE A MULTIPLE OR A RANK-ONE CORRECTION OF THE OTHER?")
ratios = set()
for i in range(nn):
    for j in range(nn):
        if Wdot[i,j] != 0: ratios.add(Tdot[i,j]/Wdot[i,j])
P("    set of entrywise ratios Tdot/Wdot on the support of Wdot (size %d): %s"
  % (len(ratios), sorted(ratios)[:12]))
P("    rank(Tdot) = %d ; rank(Wdot) = %d ; rank(Tdot - Wdot) = %d" % (Tdot.rank(), Wdot.rank(), D.rank()))
P("    Tdot * 1 = 0 (Ward preserved): %s ; Wdot * 1 = 0 : %s"
  % (all(sum(Tdot[i,j] for j in range(nn)) == 0 for i in range(nn)),
     all(sum(Wdot[i,j] for j in range(nn)) == 0 for i in range(nn))))
# the row-normalised version of the flow tangent, for comparison
Wrow = Matrix(QQ, nn, nn, 0)
for i in range(nn):
    rowk = sum(W0[i,j]*k(i,j) for j in range(nn))/sum(W0[i,j] for j in range(nn))
    for j in range(nn):
        if W0[i,j] != 0: Wrow[i,j] = W0[i,j]*(rowk - k(i,j))
P("    row-normalised flow tangent equals the note's Tdot: %s" % bool(Wrow == Tdot))

rec = {"date": "2026-09-06", "level": 167,
       "kappa": {"%d-%d" % e: str(kap[e]) for e in edges_list},
       "kappa_bar_w": str(kbar),
       "Tdot": [[str(Tdot[i,j]) for j in range(nn)] for i in range(nn)],
       "Wdot": [[str(Wdot[i,j]) for j in range(nn)] for i in range(nn)],
       "Tdot_rowsums_zero": bool(all(sum(Tdot[i,j] for j in range(nn)) == 0 for i in range(nn))),
       "Wdot_rowsums_zero": bool(all(sum(Wdot[i,j] for j in range(nn)) == 0 for i in range(nn))),
       "Tdot_symmetric": bool(Tdot == Tdot.transpose()), "Wdot_symmetric": bool(Wdot == Wdot.transpose()),
       "row_normalised_flow_equals_note": bool(Wrow == Tdot),
       "n_entries_differ": int(sum(1 for i in range(nn) for j in range(nn) if D[i,j] != 0))}
open(os.path.join(OUT, "165_ricci_tangent_vs_flow_first_step.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "165_ricci_tangent_vs_flow_first_step.json"), "w"), indent=1, default=str)
print("wrote _out/165_*")
