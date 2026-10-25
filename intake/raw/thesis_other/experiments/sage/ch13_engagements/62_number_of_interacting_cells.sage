# =============================================================================
# 62_number_of_interacting_cells.sage  (Tom: "examine the number of interacting cells")
#   Receipt 58: a 1-cell defect on finite B2(167) traps at V*~2.515; the infinite tree (receipt 59) at 1/sqrt2.
#   The NUMBER OF INTERACTING CELLS is what interpolates 1-cell <-> tree. Examine, computed:
#   (1) trapping threshold V_c(k) as the defect cluster grows k = 1,2,...,15 cells (does any k hit 1/sqrt2?).
#   (2) the RESONANCE eigenfrequencies of the k-cell interacting cluster -- do they fill the tempered band /
#       densify toward the prime/zeta structure as k grows ("eigenfrequencies become prime-roots", Tom)?
#   (3) framework cell counts to watch: kissing Z_A=12, cluster N+=13, full h=15, photon mode.
#   Report raw; read in chat.
# =============================================================================
from sage.all import BrandtModule, matrix, RR, sqrt, identity_matrix, vector, Graph

p = 167
BM = BrandtModule(p)
A = BM.hecke_matrix(2).change_ring(RR)
n = A.nrows()
band = 2*float(sqrt(RR(2)))
thr_tree = 1/float(sqrt(RR(2)))
print("="*84)
print(" 62  the number of interacting cells: threshold and resonance vs cluster size on B2(167)")
print("="*84)
print(f" n={n} cells; tree band edge 2sqrt2={band:.5f}; tree threshold 1/sqrt2={thr_tree:.5f}")

# build the graph to grow clusters by graph distance from cell 0
Aint = BM.hecke_matrix(2).change_ring(RR)
G = Graph(matrix(n,n,[[1 if Aint[i,j]>0 and i!=j else 0 for j in range(n)] for i in range(n)]), multiedges=False)
dist = G.distance_all_pairs()

def cluster(k):
    # the k cells closest to cell 0 (by graph distance), tie-broken by index
    order = sorted(range(n), key=lambda j: (dist[0].get(j, 99), j))
    return order[:k]

def threshold(cells):
    # H(V) = A - V * P_cells ; find smallest V s.t. lowest eigenvalue < -band (split below tree band edge)
    D = matrix(RR, n, n)
    for c in cells: D[c,c] = 1.0
    def lowest(V): return min(float(x) for x in (A - V*D).eigenvalues())
    lo_V, hi_V = 0.0, 8.0
    if lowest(hi_V) > -band: return None
    for _ in range(50):
        m = (lo_V+hi_V)/2
        if lowest(m) < -band: hi_V = m
        else: lo_V = m
    return (lo_V+hi_V)/2

print("\n (1) trapping threshold V_c(k) vs number of interacting cells k:")
print("   k(cells)   V_c(k)        V_c/  (1/sqrt2)     note")
print("   " + "-"*60)
for k in range(1, n+1):
    cells = cluster(k)
    Vc = threshold(cells)
    if Vc is None:
        print(f"   {k:>3}        (no split below tree band edge in [0,8])")
        continue
    note = ""
    if k==12: note="<- Z_A kissing"
    if k==13: note="<- N+ cluster"
    if k==15: note="<- full h=15"
    print(f"   {k:>3}        {Vc:.5f}      {Vc/thr_tree:.4f}            {note}")

# ---- (2) resonance eigenfrequencies of the k-cell interacting cluster (submatrix spectrum) ----
print("\n (2) eigenfrequencies of the k-cell interacting sub-cluster (A restricted to k cells):")
print("   do they densify toward the tempered band [-2sqrt2,2sqrt2] as k grows?")
print("   k    eigenvalues of A[cluster] (sorted)")
print("   " + "-"*70)
for k in [1,3,7,12,13,15]:
    cells = cluster(k)
    sub = A.matrix_from_rows_and_columns(cells, cells)
    evs = sorted([round(float(x),3) for x in sub.eigenvalues()])
    inband = sum(1 for e in evs if abs(e) <= band+1e-9)
    print(f"   {k:>2}   {evs}   ({inband}/{k} in band)")

print("\n" + "="*84)
print(" RAW above: V_c(k) trend and the cluster eigenfrequencies. Reading in chat whether a special cell")
print(" count (12/13/15) approaches 1/sqrt2 or the prime/zeta resonance structure.")
print("="*84)
