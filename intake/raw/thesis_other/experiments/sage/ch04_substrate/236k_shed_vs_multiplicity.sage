# =============================================================================
# Receipt 236k: Are the shed vertices the weakly-connected ones?
# =============================================================================
#
# The Ricci flow sheds {1, 0, 0, 3, 2, 2, 2} vertices across the cascade.
# Tom's hypothesis: these are the vertices with anomalous Brandt multiplicity
# — self-loops (diagonal entries > 0, i.e., degree-2 endomorphisms) and/or
# multi-edges (off-diagonal entries > 1, i.e., multiple isogenies).
#
# The check: for each prime, identify vertices that are "weakly connected"
# (self-loop or multi-edge), and see if they match the shed set exactly.
# =============================================================================

from sage.all import *

def classify_vertices(p_val):
    """Classify each vertex of B_2(p) by its multiplicity structure."""
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()

    vertices = []
    for v in range(nn):
        has_self_loop = B[v, v] > 0
        self_loop_weight = int(B[v, v])

        # Multi-edges: any off-diagonal entry > 1 in row or column
        multi_out = [(j, int(B[v, j])) for j in range(nn) if j != v and B[v, j] > 1]
        multi_in = [(i, int(B[i, v])) for i in range(nn) if i != v and B[i, v] > 1]

        # Simple degree (number of distinct neighbors)
        simple_degree = sum(1 for j in range(nn) if j != v and (B[v, j] > 0 or B[j, v] > 0))

        # Weighted degree (row sum)
        weighted_degree = sum(int(B[v, j]) for j in range(nn))

        # "Weakly connected" = has self-loop OR has multi-edge OR simple degree ≤ 1
        is_weak = has_self_loop or len(multi_out) > 0 or len(multi_in) > 0 or simple_degree <= 1

        vertices.append({
            'v': v,
            'self_loop': has_self_loop,
            'self_loop_weight': self_loop_weight,
            'multi_out': multi_out,
            'multi_in': multi_in,
            'simple_degree': simple_degree,
            'weighted_degree': weighted_degree,
            'is_weak': is_weak,
        })

    return vertices, B


# ── Run across cascade + particle primes ─────────────────────────────────────
primes = [23, 67, 107, 167, 197, 263, 349]
role_map = {23:'seed', 67:'space', 107:'e-rung', 167:'VACUUM',
            197:'electron', 263:'muon', 349:'tau'}

# Shed sets from receipt 236j
shed_sets = {
    23: [2],
    67: [],
    107: [],
    167: [0, 11, 12],
    197: [0, 16],
    263: [0, 19],
    349: [27, 28],
}

print("=" * 80)
print("RECEIPT 236k: SHED VERTICES vs BRANDT MULTIPLICITY STRUCTURE")
print("=" * 80)
print()

for p_val in primes:
    verts, B = classify_vertices(p_val)
    nn = B.nrows()
    shed = shed_sets[p_val]
    weak_verts = [v['v'] for v in verts if v['is_weak']]

    print(f"{'='*70}")
    print(f"p = {p_val} ({role_map[p_val]}, dim {nn})")
    print(f"{'='*70}")
    print()

    # Show the full vertex classification
    print(f"  {'v':>3} {'self':>5} {'sw':>3} {'multi_out':>20} {'multi_in':>20} {'sdeg':>4} {'weak':>5}")
    print(f"  {'-'*65}")
    for vi in verts:
        mo = str(vi['multi_out']) if vi['multi_out'] else ''
        mi = str(vi['multi_in']) if vi['multi_in'] else ''
        sl = '✓' if vi['self_loop'] else ''
        wk = '★' if vi['is_weak'] else ''
        shed_mark = ' ← SHED' if vi['v'] in shed else ''
        print(f"  {vi['v']:3d} {sl:>5} {vi['self_loop_weight']:3d} {mo:>20} {mi:>20} {vi['simple_degree']:4d} {wk:>5}{shed_mark}")

    print()
    print(f"  Weak vertices:  {sorted(weak_verts)}")
    print(f"  Shed vertices:  {sorted(shed)}")
    match = sorted(weak_verts) == sorted(shed)
    print(f"  MATCH: {match}")

    if not match:
        extra_weak = set(weak_verts) - set(shed)
        extra_shed = set(shed) - set(weak_verts)
        if extra_weak:
            print(f"  Weak but NOT shed: {sorted(extra_weak)}")
        if extra_shed:
            print(f"  Shed but NOT weak: {sorted(extra_shed)}")

    print()

# ── Summary ──────────────────────────────────────────────────────────────────
print()
print("=" * 80)
print("SUMMARY")
print("=" * 80)
print()

all_match = True
for p_val in primes:
    verts, B = classify_vertices(p_val)
    shed = shed_sets[p_val]
    weak = sorted([v['v'] for v in verts if v['is_weak']])
    match = weak == sorted(shed)
    if not match:
        all_match = False
    tag = "✓" if match else "✗"
    print(f"  p={p_val:3d} ({role_map[p_val]:>8}): shed={sorted(shed)}, "
          f"weak={weak}, {tag}")

print()
if all_match:
    print("  ✓ ALL MATCH: the shed vertices ARE the weakly-connected vertices")
    print("    (self-loops, multi-edges, or pendant)")
    print()
    print("  The Ricci flow sheds exactly the vertices with anomalous")
    print("  Brandt multiplicity — those carrying degree-2 endomorphisms")
    print("  (self-loops) or multiple isogenies (multi-edges).")
    print("  The shed count {1,0,0,3,2,2,2} IS the multiplicity structure.")
else:
    print("  NOT all match. The shed set is related to but not identical")
    print("  to the weak-vertex set. Details above.")

# ── What IS the multiplicity structure? ──────────────────────────────────────
print()
print("=" * 80)
print("THE MULTIPLICITY STRUCTURE")
print("=" * 80)
print()
print("  For each prime, detail the anomalous vertices:")
print()

for p_val in primes:
    verts, B = classify_vertices(p_val)
    nn = B.nrows()
    shed = shed_sets[p_val]
    weak = [v for v in verts if v['is_weak']]

    if not weak:
        print(f"  p={p_val}: no anomalous vertices (graph is simple, no self-loops/multi-edges)")
        continue

    print(f"  p={p_val} ({role_map[p_val]}):")
    for v in weak:
        parts = []
        if v['self_loop']:
            parts.append(f"self-loop weight {v['self_loop_weight']}")
        if v['multi_out']:
            parts.append(f"multi-edge out: {v['multi_out']}")
        if v['multi_in']:
            parts.append(f"multi-edge in: {v['multi_in']}")
        if v['simple_degree'] <= 1:
            parts.append(f"pendant (degree {v['simple_degree']})")
        in_shed = "SHED" if v['v'] in shed else "kept"
        print(f"    vertex {v['v']}: {', '.join(parts)} [{in_shed}]")
    print()
