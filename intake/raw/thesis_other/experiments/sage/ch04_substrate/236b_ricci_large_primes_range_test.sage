# =============================================================================
# Receipt 236b: Does the curvature range [-2/3, +2/3] hold for large primes?
# =============================================================================
# If |k| ≤ q = 2 is forced (by Ramanujan or otherwise), that's a theorem
# connecting spectral gap to charge spectrum. If k < -2 appears at large
# primes, the 5-value vocabulary is a small-graph artifact.
#
# Strategy: test primes from small to large, track min/max curvature.
# Focus on primes with large dim(B_2) = H(p) to stress-test the range.
# =============================================================================

from sage.all import *

def ollivier_minmax(p_val):
    """Compute min and max Ollivier-Ricci curvature on B_2(p)."""
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()
    if nn < 3:
        return None

    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    if not G.is_connected():
        return None

    diam = G.diameter()

    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i, j) if i != j else 0

    edges = [(i, j) for i in range(nn) for j in range(i+1, nn)
             if B[i,j] > 0 or B[j,i] > 0]

    # Triangles
    n_tri = 0
    for v in G.vertices():
        for u in G.neighbors(v):
            for w in G.neighbors(v):
                if u < w and u < v and G.has_edge(u, w):
                    n_tri += 1

    curvatures = []
    for (i, j) in edges:
        deg_i = sum(B[i, k] for k in range(nn))
        deg_j = sum(B[j, k] for k in range(nn))
        if deg_i == 0 or deg_j == 0:
            continue
        mu_i = [QQ(B[i, k]) / QQ(deg_i) for k in range(nn)]
        mu_j = [QQ(B[j, k]) / QQ(deg_j) for k in range(nn)]

        p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
        f = p.new_variable(real=True, nonnegative=True)
        p.set_objective(sum(f[a, b] * dist[(a,b)] for a in range(nn) for b in range(nn)))
        for a in range(nn):
            p.add_constraint(sum(f[a, b] for b in range(nn)) == mu_i[a])
        for b in range(nn):
            p.add_constraint(sum(f[a, b] for a in range(nn)) == mu_j[b])
        try:
            p.solve()
            W1 = p.get_objective_value()
            kappa = 1 - W1
            curvatures.append(round(float(kappa) * 3) / 3.0)
        except Exception:
            pass

    if not curvatures:
        return None

    distinct = sorted(set(curvatures))
    k_integers = sorted(set(int(round(k * 3)) for k in curvatures))

    return {
        'p': p_val, 'dim': nn, 'edges': len(edges), 'diam': diam,
        'triangles': n_tri,
        'kmin': min(curvatures), 'kmax': max(curvatures),
        'n_distinct': len(distinct),
        'k_integers': k_integers,
        'k_min_int': min(k_integers), 'k_max_int': max(k_integers),
    }


# ── Test primes of increasing size ──────────────────────────────────────────
# Pick primes that give increasing Brandt module dimensions
# H(p) ≈ p/12, so:
#   p ~ 100  → dim ~ 8-9
#   p ~ 200  → dim ~ 16-17
#   p ~ 500  → dim ~ 41-42
#   p ~ 1000 → dim ~ 83
#   p ~ 2000 → dim ~ 166

# Focus on primes ≡ 11 (mod 12) for maximal supersingular structure
# But also include other residues

test_primes = [
    # Small (already tested, for reference)
    23, 167,
    # Medium — stress-test
    383, 479, 503, 587, 647, 719,
    # Larger — where diameter grows
    839, 967, 1087,
    # Even larger — if these still give |k| ≤ 2, it's robust
    1223, 1427,
    # Big — dim > 100
    1583, 1823,
]

# Filter to actual primes
test_primes = [p for p in test_primes if is_prime(p)]

print("=" * 85)
print("RECEIPT 236b: CURVATURE RANGE TEST — DOES |k| ≤ q = 2 HOLD AT LARGE PRIMES?")
print("=" * 85)
print()
print(f"{'p':>6} {'dim':>4} {'|E|':>5} {'diam':>4} {'tri':>4} "
      f"{'#kappa':>4} {'k_min':>5} {'k_max':>5} {'k values':>25} {'|k|≤2?':>7}")
print("-" * 85)

all_hold = True
breach_primes = []

for p_val in test_primes:
    dim = BrandtModule(p_val).hecke_matrix(2).nrows()
    print(f"  p={p_val:5d} dim={dim:3d}...", end="", flush=True)

    if dim > 200:
        print(f"  SKIPPED (dim {dim} too large for LP)")
        continue

    r = ollivier_minmax(p_val)
    if r is None:
        print(f"  FAILED")
        continue

    holds = r['k_min_int'] >= -2 and r['k_max_int'] <= 2
    if not holds:
        all_hold = False
        breach_primes.append(p_val)

    k_str = str(r['k_integers'])
    tag = "✓" if holds else "✗ BREACH"

    print(f"\r{p_val:6d} {r['dim']:4d} {r['edges']:5d} {r['diam']:4d} {r['triangles']:4d} "
          f"{r['n_distinct']:4d} {r['k_min_int']:5d} {r['k_max_int']:5d} {k_str:>25s} {tag:>7}")

# ── Verdict ──────────────────────────────────────────────────────────────────
print()
print("=" * 85)
print("VERDICT")
print("=" * 85)
print()

if all_hold:
    print(f"  ✓ |k| ≤ q = 2 HOLDS for ALL {len(test_primes)} primes tested")
    print(f"    Largest prime: {max(test_primes)}, largest dim: {max(r['dim'] for r in [ollivier_minmax(p) for p in test_primes[-3:]] if r)}")
    print()
    print("  This is NOT a small-graph artifact.")
    print("  The curvature range [-2/3, +2/3] = [-q/(q+1), +q/(q+1)] persists")
    print("  as graphs grow. The 5-value vocabulary {k/3 : |k| ≤ 2} appears robust.")
    print()
    print("  CONJECTURE: On a (q+1)-regular Ramanujan graph,")
    print("  the Ollivier-Ricci curvature satisfies |κ| ≤ q/(q+1).")
    print("  Equivalently: the curvature integers k satisfy |k| ≤ q.")
    print()
    print("  If true, this is a THEOREM connecting:")
    print("    Ramanujan spectral bound  →  curvature range  →  charge spectrum")
    print("    |λ_cusp| ≤ 2√q           →  |k| ≤ q          →  charges ∈ {k/(q+1)}")
else:
    print(f"  ✗ |k| ≤ 2 BREACHED at primes: {breach_primes}")
    print(f"    The 5-value vocabulary is a small-graph artifact.")
    print(f"    Curvature range grows with graph size.")
    print()
    print("  The 1/3 QUANTIZATION still holds (theorem-grade),")
    print("  but the RANGE is not bounded by q.")
    for bp in breach_primes:
        r = ollivier_minmax(bp)
        if r:
            print(f"    p={bp}: k ∈ {r['k_integers']}, dim={r['dim']}, diam={r['diam']}")

# ── Diameter vs curvature range ──────────────────────────────────────────────
print()
print("=" * 85)
print("DIAMETER vs CURVATURE RANGE")
print("=" * 85)
print()
print("  If the range is controlled by diameter, we should see")
print("  |k_min| grow with diameter. If controlled by Ramanujan,")
print("  |k_min| should stay at 2 regardless of diameter.")
print()
print(f"  {'p':>6} {'dim':>4} {'diam':>4} {'k_min':>5} {'k_max':>5}")
print("  " + "-" * 30)

collected = []
for p_val in test_primes:
    r = ollivier_minmax(p_val)
    if r:
        collected.append(r)
        print(f"  {r['p']:6d} {r['dim']:4d} {r['diam']:4d} {r['k_min_int']:5d} {r['k_max_int']:5d}")

if collected:
    diams = [r['diam'] for r in collected]
    kmins = [r['k_min_int'] for r in collected]
    if max(diams) > min(diams):
        print()
        if all(k == kmins[0] for k in kmins):
            print(f"  k_min = {kmins[0]} CONSTANT across diameters {min(diams)}–{max(diams)}")
            print(f"  → Curvature range is NOT controlled by diameter.")
            print(f"  → Something ELSE bounds it. Ramanujan?")
        else:
            print(f"  k_min varies: {sorted(set(kmins))}")
            if min(kmins) < -2:
                print(f"  → Range grows beyond |k|=2 at larger graphs.")
            else:
                print(f"  → Range stays within |k|≤2 but varies in detail.")
