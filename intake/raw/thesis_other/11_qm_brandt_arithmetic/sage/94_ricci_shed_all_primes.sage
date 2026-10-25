"""
94 -- The Ricci flow of receipt 236j at EVERY prime level 5 <= p < 400 (same function, same
parameters), extending receipt 88 from the seven framework levels to all of them; the shed vertices
identified by their fingerprint (T_2, T_3, T_5, T_7 self-loop counts, Eichler weight)
against the supersingular module indexed by j-invariants, and the class-number-one CM
j-invariants reduced mod p located on the graph. 2026-09-04.
"""
from sage.all import *
import json, os, time
out, res = [], {}
def P(s=""):
    print(s, flush=True); out.append(str(s))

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

def ricci_surgery(B, dt=0.05, max_steps=1500, recompute_every=50):
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    edges_list = list(G.edges(labels=False))
    if not edges_list or not G.is_connected():
        return [], list(range(nn)), []
    dist_cache = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
    W = Matrix(RDF, B)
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

CM1 = {-3: 0, -4: 1728, -7: -3375, -8: 8000, -11: -32768, -12: 54000, -16: 287496, -19: -884736,
       -27: -12288000, -28: 16581375, -43: -884736000, -67: -147197952000, -163: -262537412640768000}
HECKE_NS = [2, 3, 5, 7]

def eichler_weights(B):
    nn = B.nrows(); w = [None]*nn; w[0] = QQ(1); ch = True
    while ch:
        ch = False
        for i in range(nn):
            for j in range(nn):
                if w[i] is not None and w[j] is None and B[i,j] != 0:
                    w[j] = w[i]*B[j,i]/B[i,j]; ch = True
    m = min(w); return [QQ(v/m) for v in w]

levels = list(prime_range(5, 400))
for p in levels:
    t0 = time.time()
    Bm = BrandtModule(p); B = Bm.hecke_matrix(2); nn = B.nrows()
    wts = eichler_weights(B)
    fpB = {v: tuple(int(Bm.hecke_matrix(n)[v,v]) for n in HECKE_NS) + (str(wts[v]),) for v in range(nn)}
    S = SupersingularModule(p); js = S.supersingular_points()[0]
    Sh = {n: S.hecke_matrix(n) for n in HECKE_NS}
    wS = eichler_weights(Sh[2])
    fpS = {str(js[k]): tuple(int(Sh[n][k,k]) for n in HECKE_NS) + (str(wS[k]),) for k in range(len(js))}
    # sanity: same spectrum, same fingerprint multiset
    same_spec = sorted(B.charpoly().roots(QQbar, multiplicities=True)) == sorted(Sh[2].charpoly().roots(QQbar, multiplicities=True))
    same_fp = sorted(fpB.values()) == sorted(fpS.values())
    F = js[0].parent()
    cm_here = {}
    for D, jD in CM1.items():
        jr = F(jD)
        if jr in js: cm_here[D] = str(jr)
    dead, core, shed = ricci_surgery(B)
    # identify shed vertices
    ident = []
    for v in shed:
        fp = fpB[v]
        matches = [j for j, f in fpS.items() if f == fp]
        Ds = [D for D, jr in cm_here.items() if jr in matches]
        ident.append((v, fp, matches, Ds))
    P("=== p = %d  dim %d  (%.0fs) ===" % (p, nn, time.time()-t0))
    P("  Brandt vs j-module: same T2 spectrum %s ; same fingerprint multiset %s" % (same_spec, same_fp))
    P("  class-number-one CM cells present: %s" % {D: cm_here[D] for D in sorted(cm_here, reverse=True)})
    P("  flow: dead edges %s ; core %d ; shed %s" % (dead, len(core), shed))
    for v, fp, matches, Ds in ident:
        P("    shed vertex %2d  fingerprint (T2,T3,T5,T7,w)=%s  -> j in %s  CM disc %s" % (v, fp, matches, Ds if Ds else "none of class number one"))
    # are all CM cells present shed? are all shed CM?
    shed_D = sorted(set(D for _,_,_,Ds in ident for D in Ds), reverse=True)
    P("  CM discriminants shed: %s ; CM present but kept: %s ; shed but not CM(h=1): %d"
      % (shed_D, sorted(set(cm_here) - set(shed_D), reverse=True), sum(1 for _,_,_,Ds in ident if not Ds)))
    res[int(p)] = dict(dim=int(nn), core=int(len(core)), shed=[int(v) for v in shed], dead=[[int(a),int(b)] for a,b in dead],
                  cm_present={int(D): j for D, j in cm_here.items()}, shed_ident=[(int(v), [str(x) for x in fp], [str(x) for x in m], [int(D) for D in Ds]) for v,fp,m,Ds in ident],
                  same_spec=bool(same_spec), same_fp=bool(same_fp))
    os.makedirs("_out", exist_ok=True)
    open("_out/94_ricci_shed_all_primes.txt", "w").write("\n".join(out) + "\n")
    json.dump(res, open("_out/94_ricci_shed_all_primes.json", "w"), indent=2, default=str)
print("done")
