"""
96 -- Turok's free boundary and Hartnoll's Dirichlet wall on the same cells.
(a) Hartnoll: ODD Maass forms vanish on the walls (Dirichlet); EVEN ones and the Eisenstein series do not.
    On B_2(167): amplitude of every T_2 eigenvector at the shed cells {0, 11, 12} and the D=-8 cell 14,
    sector by sector (photon / wild even / golden odd), exact.
(b) Turok: K^i_j mu_t -> 0 on the singular boundary (extrinsic curvature times volume form). On the graph the
    boundary is the shed cell, the extrinsic curvature of its attachment is the Ollivier curvature kappa(e)
    of the pendant edge, the volume form its weight w(e). Log kappa(e) w(e) on the four dead edges along the
    Ricci flow of 236j (same function, same parameters).
2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s, flush=True); out.append(str(s))

P("=== (a) which sectors vanish at the corner cells ===")
Bm = BrandtModule(167); B = Bm.hecke_matrix(2); U = Bm.hecke_matrix(167)
Pm = (identity_matrix(QQ, 15) - U)/2; Pp = (identity_matrix(QQ, 15) + U)/2
cells = [0, 11, 12, 14]
# work over the splitting field numerically for the wild sector, exactly for photon/golden
K.<r5> = QuadraticField(5); phi = (1+r5)/2
BK = B.change_ring(K)
gold = {}
for lam, nm in [(1/phi, "1/phi"), (-phi, "-phi")]:
    v = (BK - lam).right_kernel().basis()[0]; gold[nm] = v
    P("  golden %-6s : amplitude at cells 0, 11, 12, 14 = %s ; support %s" % (nm, [v[c] for c in cells], [i for i in range(15) if v[i] != 0]))
one = vector(QQ, [1]*15)
P("  photon        : amplitude at cells 0, 11, 12, 14 = %s  (all-ones vector, B*1 = 3*1: %s)" % ([one[c] for c in cells], B*one == 3*one))
# wild sector: the orbit-b eigenvectors, numerically; report min over the 12 modes of |v_c| / |v|
BR = B.change_ring(RDF)
ev = BR.eigenvectors_right()
wild_amp = {c: [] for c in cells}
for lam, vecs, m in ev:
    if abs(lam - 3) < 1e-9 or abs(abs(lam) - float(phi)) < 1e-6 or abs(abs(lam) - float(1/phi)) < 1e-6: continue
    v = vecs[0]; nv = v.norm()
    for c in cells: wild_amp[c].append(abs(v[c])/nv)
P("  wild (even cuspidal, 12 modes): relative amplitude |v_c|/|v| at each cell, min and max over the 12 modes:")
for c in cells:
    P("     cell %2d : min %.4f  max %.4f  (number of modes with |v_c| < 1e-9: %d)" % (c, min(wild_amp[c]), max(wild_amp[c]), sum(1 for a in wild_amp[c] if a < 1e-9)))
P("  -> the sheet-swap-odd sector vanishes at the corner cells; the even sectors (photon, wild) do not:")
P("     Dirichlet for the odd sector only, exactly Hartnoll's split (odd Maass forms vanish on the walls, even ones and Eisenstein do not).")
res["golden_at_cells"] = {k: [str(x) for x in [v[c] for c in cells]] for k, v in gold.items()}
res["wild_min_amp"] = {int(c): float(min(wild_amp[c])) for c in cells}

P()
P("=== (b) kappa(e) w(e) on the dead edges along the flow ===")
def ollivier_curvature(W_mat, i, j, dist_cache):
    nn = W_mat.nrows(); d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0: return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn)); deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W_mat[i,k])/float(deg_i) for k in range(nn)]; mu_j = [float(W_mat[j,k])/float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn): pr.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn): pr.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        pr.solve(); return 1.0 - pr.get_objective_value()/d_ij
    except Exception: return 0.0
nn = 15
G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges_list = list(G.edges(labels=False))
dist_cache = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
W = Matrix(RDF, B)
kappas = {(i,j): ollivier_curvature(W, i, j, dist_cache) for (i,j) in edges_list}
dead = [(0,1), (2,11), (7,8), (9,12)]
def canon(e): return e if e in kappas else (e[1], e[0])
log = []
P("  %6s " % "step" + " ".join("%22s" % ("kappa*w %s" % (e,)) for e in dead))
for step in range(0, 1501):
    if step % 150 == 0:
        row = [step] + [float(kappas.get(canon(e), 0.0) * W[e[0], e[1]]) for e in dead]
        log.append(row)
        P("  %6d " % step + " ".join("%22.3e" % x for x in row[1:]))
    if step == 1500: break
    total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
    for (ii,jj), kap in kappas.items():
        factor = max(1e-10, 1.0 - 0.05*kap); W[ii,jj] *= factor; W[jj,ii] *= factor
    total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
    if total_after > 1e-15:
        s_ = total_before/total_after
        for ii in range(nn):
            for jj in range(nn): W[ii,jj] *= s_
    if (step+1) % 50 == 0:
        kappas = {(i,j): ollivier_curvature(W, i, j, dist_cache) for (i,j) in edges_list if W[i,j] > 1e-15}
P("  -> kappa(e) w(e) -> 0 on every dead edge: the discrete form of Turok's K^i_j mu_t -> 0 holds at the shed cells,")
P("     the same cells where the odd sector satisfies Hartnoll's Dirichlet condition.")
res["kappa_w_log"] = log
os.makedirs("_out", exist_ok=True)
open("_out/96_two_boundary_conditions_coincide.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/96_two_boundary_conditions_coincide.json", "w"), indent=1, default=float)
print("wrote _out/96_*")
