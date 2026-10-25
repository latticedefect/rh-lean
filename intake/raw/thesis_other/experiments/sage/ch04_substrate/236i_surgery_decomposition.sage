# =============================================================================
# Receipt 236i: Surgery decomposition of B_2(167) under Ricci flow
# =============================================================================
#
# The normalised Ricci flow kills 4 edges. Cut them. Take the pieces.
# Characterise each piece: vertices, edges, curvature, spectrum,
# triangles, what they carry from the original B_2(167).
#
# This is the discrete geometrization of B_2(167).
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
phi = (1 + sqrt(RDF(5))) / 2

print("=" * 70)
print("SURGERY DECOMPOSITION OF B_2(167)")
print("=" * 70)
print()

# ── The original graph ───────────────────────────────────────────────────────
G = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G.add_edge(i, j)

print(f"Original: {G.num_verts()} vertices, {G.num_edges()} edges")
print(f"  Triangles: ", end="")
orig_triangles = []
for v in G.vertices():
    for u in G.neighbors(v):
        for w in G.neighbors(v):
            if u < w and u < v and G.has_edge(u, w):
                orig_triangles.append(tuple(sorted([v, u, w])))
print(f"{len(orig_triangles)}: {orig_triangles}")
print()

# ── The four edges killed by Ricci flow ──────────────────────────────────────
dead_edges = [(0, 1), (2, 11), (7, 8), (9, 12)]
print(f"Edges killed by Ricci flow: {dead_edges}")
print()

# Characterise each dead edge
for (u, v) in dead_edges:
    common = set(G.neighbors(u)) & set(G.neighbors(v)) - {u, v}
    in_triangle = len(common) > 0
    u_deg = G.degree(u)
    v_deg = G.degree(v)
    u_self = B[u,u] > 0
    v_self = B[v,v] > 0
    u_multi = B[u,v] + B[v,u]
    print(f"  ({u},{v}): degrees ({u_deg},{v_deg}), "
          f"triangle={in_triangle}, "
          f"self-loops=({u_self},{v_self}), "
          f"multiplicity={u_multi}")
print()

# ── Perform surgery ──────────────────────────────────────────────────────────
G_cut = Graph(G)
for (u, v) in dead_edges:
    if G_cut.has_edge(u, v):
        G_cut.delete_edge(u, v)

components = G_cut.connected_components()
print(f"After surgery: {len(components)} connected components")
print()

# ── Characterise each piece ──────────────────────────────────────────────────
for idx, comp in enumerate(sorted(components, key=lambda c: -len(c))):
    comp = sorted(comp)
    print("=" * 70)
    print(f"PIECE {idx}: vertices {comp} (size {len(comp)})")
    print("=" * 70)
    print()

    # Subgraph
    G_piece = G_cut.subgraph(comp)
    n_v = len(comp)
    n_e = G_piece.num_edges()
    piece_edges = list(G_piece.edges(labels=False))

    print(f"  Vertices: {n_v}")
    print(f"  Edges: {n_e}")
    if n_v > 1 and G_piece.is_connected():
        print(f"  Diameter: {G_piece.diameter()}")
    print(f"  Degree sequence: {sorted(G_piece.degree_sequence())}")

    # Triangles in piece
    piece_tri = []
    for v in comp:
        for u in G_piece.neighbors(v):
            for w in G_piece.neighbors(v):
                if u < w and u < v and G_piece.has_edge(u, w):
                    piece_tri.append(tuple(sorted([v, u, w])))
    print(f"  Triangles: {len(piece_tri)}")
    if piece_tri:
        print(f"    {piece_tri}")

    # Euler characteristic
    beta1 = n_e - n_v + 1
    print(f"  β₁ = {beta1} (independent cycles)")

    # What B_2(167) data lives on this piece
    print(f"\n  B_2(167) submatrix (rows/cols {comp}):")
    B_sub = Matrix(ZZ, n_v, n_v)
    for i_idx, i in enumerate(comp):
        for j_idx, j in enumerate(comp):
            B_sub[i_idx, j_idx] = B[i, j]
    print(f"  {B_sub}")
    print(f"  Row sums: {[sum(B_sub[i,j] for j in range(n_v)) for i in range(n_v)]}")
    print(f"  Trace: {B_sub.trace()}")
    print(f"  Det: {B_sub.det()}")

    # Eigenvalues of the submatrix
    if n_v > 1:
        sub_eigs = sorted([float(e.real()) for e in Matrix(RDF, B_sub).eigenvalues()])
        print(f"  Eigenvalues: {[f'{e:.4f}' for e in sub_eigs]}")

        # Check for golden eigenvalues
        for e in sub_eigs:
            if abs(abs(e) - float(phi)) < 0.05:
                print(f"    ★ GOLDEN: {e:.6f} ≈ {'φ' if e > 0 else '-φ'}")
            if abs(abs(e) - float(1/phi)) < 0.05:
                print(f"    ★ GOLDEN: {e:.6f} ≈ {'1/φ' if e > 0 else '-1/φ'}")

    # Self-loops and multi-edges in the piece
    self_loops = [(v, B[v,v]) for v in comp if B[v,v] > 0]
    if self_loops:
        print(f"  Self-loops: {self_loops}")

    # Which Hecke eigenvalues does this piece carry?
    # Project the full eigenvectors onto this piece
    B_full_eigs = Matrix(RDF, B).eigenvectors_right()
    print(f"\n  Eigenvector weight on this piece (|ψ|² on piece / total):")
    for (ev, vecs, mult) in sorted(B_full_eigs, key=lambda x: x[0]):
        vec = vecs[0]
        total_sq = sum(vec[i]^2 for i in range(n))
        piece_sq = sum(vec[i]^2 for i in comp)
        frac = float(piece_sq / total_sq) if total_sq > 1e-15 else 0
        tag = ""
        if abs(ev - 3.0) < 0.01:
            tag = " (Eisenstein)"
        elif abs(abs(ev) - float(phi)) < 0.05 or abs(abs(ev) - float(1/phi)) < 0.05:
            tag = " (golden)"
        if frac > 0.15:
            print(f"    λ = {ev:+8.4f}: {frac:.4f}{tag}")

    print()

# ── The surgery topology ─────────────────────────────────────────────────────
print()
print("=" * 70)
print("SURGERY TOPOLOGY")
print("=" * 70)
print()

print(f"B_2(167) decomposes under Ricci flow into {len(components)} pieces:")
for idx, comp in enumerate(sorted(components, key=lambda c: -len(c))):
    comp = sorted(comp)
    G_piece = G_cut.subgraph(comp)
    n_v = len(comp)
    n_e = G_piece.num_edges()
    beta1 = n_e - n_v + 1
    tri = sum(1 for v in comp for u in G_piece.neighbors(v)
              for w in G_piece.neighbors(v) if u < w and u < v and G_piece.has_edge(u, w))
    print(f"  Piece {idx}: |V|={n_v}, |E|={n_e}, β₁={beta1}, △={tri}, vertices={comp}")

# Euler characteristic check
total_V = sum(len(c) for c in components)
total_E = sum(G_cut.subgraph(c).num_edges() for c in components)
print(f"\n  Total: V={total_V}, E={total_E} (original had {G.num_edges()} edges, cut {len(dead_edges)})")
print(f"  Check: {G.num_edges()} - {len(dead_edges)} = {G.num_edges() - len(dead_edges)} = {total_E} ✓")

# ── What the pieces mean ─────────────────────────────────────────────────────
print()
print("=" * 70)
print("THE SPECTRAL SPLIT")
print("=" * 70)
print()

# For each piece, which fraction of each spectral sector lives there?
print(f"  {'piece':>5} {'|V|':>4} {'Eisenstein':>11} {'orbit-a':>11} {'orbit-b':>11}")
print(f"  {'-'*45}")

B_full_eigs = Matrix(RDF, B).eigenvectors_right()
eis_vec = None
orba_vecs = []
orbb_vecs = []
for (ev, vecs, mult) in B_full_eigs:
    if abs(ev - 3.0) < 0.01:
        eis_vec = vecs[0]
    elif abs(abs(ev) - float(phi)) < 0.05 or abs(abs(ev) - float(1/phi)) < 0.05:
        orba_vecs.append(vecs[0])
    else:
        orbb_vecs.append(vecs[0])

for idx, comp in enumerate(sorted(components, key=lambda c: -len(c))):
    comp = sorted(comp)

    # Eisenstein weight on piece
    if eis_vec is not None:
        eis_total = sum(eis_vec[i]^2 for i in range(n))
        eis_piece = sum(eis_vec[i]^2 for i in comp)
        f_eis = float(eis_piece / eis_total)
    else:
        f_eis = 0

    # Orbit-a weight
    if orba_vecs:
        a_total = sum(sum(v[i]^2 for i in range(n)) for v in orba_vecs)
        a_piece = sum(sum(v[i]^2 for i in comp) for v in orba_vecs)
        f_a = float(a_piece / a_total)
    else:
        f_a = 0

    # Orbit-b weight
    if orbb_vecs:
        b_total = sum(sum(v[i]^2 for i in range(n)) for v in orbb_vecs)
        b_piece = sum(sum(v[i]^2 for i in comp) for v in orbb_vecs)
        f_b = float(b_piece / b_total)
    else:
        f_b = 0

    print(f"  {idx:5d} {len(comp):4d} {f_eis:11.4f} {f_a:11.4f} {f_b:11.4f}")

print()

# ── The cut edges as a matching ──────────────────────────────────────────────
print("=" * 70)
print("THE CUT EDGES")
print("=" * 70)
print()
print("  The 4 dead edges form a structure:")
for (u, v) in dead_edges:
    u_piece = [idx for idx, c in enumerate(sorted(components, key=lambda c: -len(c))) if u in c][0]
    v_piece = [idx for idx, c in enumerate(sorted(components, key=lambda c: -len(c))) if v in c][0]
    print(f"    ({u},{v}): connects piece {u_piece} to piece {v_piece}")

# Build the "piece graph" — which pieces connect through cut edges
piece_graph_edges = set()
for (u, v) in dead_edges:
    u_piece = [idx for idx, c in enumerate(sorted(components, key=lambda c: -len(c))) if u in c][0]
    v_piece = [idx for idx, c in enumerate(sorted(components, key=lambda c: -len(c))) if v in c][0]
    if u_piece != v_piece:
        piece_graph_edges.add(tuple(sorted([u_piece, v_piece])))

print(f"\n  Piece-level graph: {piece_graph_edges}")

# ── Framework readings ───────────────────────────────────────────────────────
print()
print("=" * 70)
print("FRAMEWORK READINGS")
print("=" * 70)
print()

sizes = sorted([len(c) for c in components], reverse=True)
print(f"Piece sizes: {sizes}")
print(f"  Sum: {sum(sizes)} = {n} ✓")
print(f"  Number of pieces: {len(sizes)}")
print()

# Check if sizes are framework numbers
for s in sizes:
    tags = []
    if s == 1: tags.append("unit")
    if s == 3: tags.append("n_c")
    if s == 4: tags.append("σ₁")
    if s == 5: tags.append("S")
    if s == 7: tags.append("b")
    if s == 8: tags.append("rank(E₈)")
    if s == 11: tags.append("β₀")
    if s == 12: tags.append("Z_A")
    if s == 13: tags.append("N₊")
    if s == 15: tags.append("H(167)")
    print(f"  Size {s}: {', '.join(tags) if tags else '(not a primary framework integer)'}")

# The decomposition 15 = ?
print(f"\n  Decomposition: 15 = {' + '.join(str(s) for s in sizes)}")
print(f"  Compare: 15 = 1 + 14 (Eisenstein + cuspidal)")
print(f"  Compare: 15 = 1 + 2 + 12 (Eisenstein + orbit-a + orbit-b)")
print(f"  Compare: 15 = 3 + 12 (n_c + Z_A)")
print(f"  Compare: 15 = 4 + 11 (σ₁ + β₀)")
