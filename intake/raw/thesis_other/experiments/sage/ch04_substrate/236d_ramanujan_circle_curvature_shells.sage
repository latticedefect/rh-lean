# =============================================================================
# Receipt 236d: The Ramanujan circle inside the Kerr-Fano plane
# =============================================================================
# Put the Ramanujan bound |λ| ≤ 2√q as a circle/sphere in spectral space.
# The curvature strata should be SHELLS of this circle.
#
# For each edge (u,v): decompose its spectral weight into
#   - Eisenstein component (λ = 3, OUTSIDE the circle)
#   - Orbit-a component (λ = φ, -1/φ, INSIDE the circle)
#   - Orbit-b component (|λ| < 2√2, INSIDE the circle)
# and see if curvature κ(u,v) correlates with the decomposition.
#
# Then: increase dimensionality through the cascade.
# =============================================================================

from sage.all import *

q = 2
ram_bound = 2 * sqrt(RDF(q))  # 2√2 ≈ 2.828

def full_analysis(p_val):
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()

    # Eigenvectors and eigenvalues
    B_rdf = Matrix(RDF, B)
    eig_data = B_rdf.eigenvectors_right()
    eig_data.sort(key=lambda x: x[0])

    eigenvalues = []
    eigenvectors = []
    for (ev, vecs, mult) in eig_data:
        for v in vecs:
            eigenvalues.append(ev)
            eigenvectors.append(v)

    # Classify eigenvalues
    phi = (1 + sqrt(RDF(5))) / 2
    classes = []
    for ev in eigenvalues:
        if abs(ev - (q+1)) < 0.01:
            classes.append('Eisenstein')
        elif abs(abs(ev) - phi) < 0.05 or abs(abs(ev) - 1/phi) < 0.05:
            classes.append('orbit-a')
        elif abs(ev) <= ram_bound + 0.01:
            classes.append('orbit-b')
        else:
            classes.append('OUTSIDE')  # shouldn't happen for Ramanujan

    # Build graph and distances
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    if not G.is_connected():
        return None
    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i, j) if i != j else 0

    # Ollivier curvature
    def ollivier(i, j):
        d_ij = dist[(i,j)]
        if d_ij == 0:
            return None
        deg_i = sum(B[i,k] for k in range(nn))
        deg_j = sum(B[j,k] for k in range(nn))
        mu_i = [QQ(B[i,k])/QQ(deg_i) for k in range(nn)]
        mu_j = [QQ(B[j,k])/QQ(deg_j) for k in range(nn)]
        p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
        f = p.new_variable(real=True, nonnegative=True)
        p.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn)))
        for a in range(nn):
            p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
        for b in range(nn):
            p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
        p.solve()
        return round(float(1 - p.get_objective_value()) * 3) / 3.0

    # For each edge: curvature + spectral decomposition
    edges = [(i,j) for i in range(nn) for j in range(i+1,nn) if B[i,j]>0 or B[j,i]>0]
    edge_data = []

    for (i, j) in edges:
        kappa = ollivier(i, j)

        # Spectral weight on edge (i,j):
        # For each eigenvector ψ_k, the "edge weight" is |ψ_k(i)| · |ψ_k(j)|
        # (how much that mode contributes to the edge)
        w_eis = 0.0    # Eisenstein (λ = 3, OUTSIDE Ramanujan circle)
        w_a = 0.0      # orbit-a (golden, INSIDE)
        w_b = 0.0      # orbit-b (cuspidal, INSIDE)

        for k in range(len(eigenvalues)):
            weight = abs(eigenvectors[k][i]) * abs(eigenvectors[k][j])
            if classes[k] == 'Eisenstein':
                w_eis += weight
            elif classes[k] == 'orbit-a':
                w_a += weight
            elif classes[k] == 'orbit-b':
                w_b += weight

        total = w_eis + w_a + w_b
        if total > 1e-15:
            f_eis = w_eis / total  # fraction OUTSIDE circle
            f_inside = (w_a + w_b) / total  # fraction INSIDE circle
            f_a = w_a / total
            f_b = w_b / total
        else:
            f_eis = f_inside = f_a = f_b = 0

        edge_data.append({
            'edge': (i,j), 'kappa': kappa,
            'f_eis': f_eis, 'f_inside': f_inside,
            'f_a': f_a, 'f_b': f_b,
            'w_eis': w_eis, 'w_a': w_a, 'w_b': w_b,
        })

    return {
        'p': p_val, 'dim': nn, 'edges': edge_data,
        'eigenvalues': eigenvalues, 'classes': classes,
    }


# ── Run across cascade + particle primes ─────────────────────────────────────
primes = [23, 67, 107, 167, 197, 263, 349]

print("=" * 80)
print("RECEIPT 236d: RAMANUJAN CIRCLE × CURVATURE STRATA")
print("=" * 80)
print()
print(f"Ramanujan bound: |λ_cusp| ≤ 2√q = 2√2 = {float(ram_bound):.6f}")
print(f"Eisenstein: λ = q+1 = 3 (OUTSIDE the circle)")
print(f"Orbit-a: λ = φ, -1/φ (INSIDE the circle)")
print(f"Orbit-b: |λ| < 2√2 (INSIDE the circle)")
print()

for p_val in primes:
    print(f"{'='*80}")
    print(f"p = {p_val}")
    print(f"{'='*80}")

    r = full_analysis(p_val)
    if r is None:
        print("  FAILED\n")
        continue

    # Eigenvalue classification
    from collections import Counter
    cls_count = Counter(r['classes'])
    print(f"  dim = {r['dim']}, eigenvalues: {cls_count}")
    print(f"  Eigenvalues: {[f'{e:.3f}({c[0]})' for e,c in zip(r['eigenvalues'], r['classes'])]}")
    print()

    # Group edges by curvature
    by_kappa = {}
    for ed in r['edges']:
        k = ed['kappa']
        if k not in by_kappa:
            by_kappa[k] = []
        by_kappa[k].append(ed)

    print(f"  {'κ':>6} {'count':>5} {'f_Eis(out)':>10} {'f_inside':>10} "
          f"{'f_orb-a':>10} {'f_orb-b':>10} {'interpretation':>20}")
    print(f"  {'-'*75}")

    for k in sorted(by_kappa.keys()):
        group = by_kappa[k]
        n_g = len(group)
        avg_eis = sum(e['f_eis'] for e in group) / n_g
        avg_ins = sum(e['f_inside'] for e in group) / n_g
        avg_a = sum(e['f_a'] for e in group) / n_g
        avg_b = sum(e['f_b'] for e in group) / n_g

        # Interpretation
        if avg_eis > avg_ins:
            interp = "OUTSIDE circle"
        elif avg_eis < avg_ins * 0.5:
            interp = "INSIDE circle"
        else:
            interp = "ON circle"

        print(f"  {k:+6.3f} {n_g:5d} {avg_eis:10.4f} {avg_ins:10.4f} "
              f"{avg_a:10.4f} {avg_b:10.4f} {interp:>20}")

    # Correlation
    kappas = [e['kappa'] for e in r['edges']]
    f_eis_vals = [e['f_eis'] for e in r['edges']]
    f_ins_vals = [e['f_inside'] for e in r['edges']]

    if len(set(kappas)) > 1 and len(set(f_eis_vals)) > 1:
        # Pearson correlation
        n_e = len(kappas)
        mean_k = sum(kappas) / n_e
        mean_e = sum(f_eis_vals) / n_e
        cov = sum((kappas[i]-mean_k)*(f_eis_vals[i]-mean_e) for i in range(n_e))
        var_k = sum((kappas[i]-mean_k)**2 for i in range(n_e))
        var_e = sum((f_eis_vals[i]-mean_e)**2 for i in range(n_e))
        if var_k > 0 and var_e > 0:
            corr = cov / sqrt(var_k * var_e)
            print(f"\n  Correlation(κ, f_Eisenstein): {float(corr):+.4f}")
            if corr > 0.3:
                print(f"  → POSITIVE: more Eisenstein weight ↔ more positive curvature")
                print(f"    Edges OUTSIDE the Ramanujan circle are positively curved!")
            elif corr < -0.3:
                print(f"  → NEGATIVE: more Eisenstein weight ↔ more negative curvature")
                print(f"    Edges OUTSIDE the Ramanujan circle are negatively curved!")
            else:
                print(f"  → WEAK correlation")

        mean_i = sum(f_ins_vals) / n_e
        cov_i = sum((kappas[i]-mean_k)*(f_ins_vals[i]-mean_i) for i in range(n_e))
        var_i = sum((f_ins_vals[i]-mean_i)**2 for i in range(n_e))
        if var_k > 0 and var_i > 0:
            corr_i = cov_i / sqrt(var_k * var_i)
            print(f"  Correlation(κ, f_inside):     {float(corr_i):+.4f}")

    print()


# ── THE DIMENSIONAL ASCENT ───────────────────────────────────────────────────
print()
print("=" * 80)
print("THE DIMENSIONAL ASCENT: FANO → PG(3,2) → ...")
print("=" * 80)
print()
print("  The Fano plane = PG(2, F_2): 7 points, the 2D Kerr shadow (d=8)")
print(f"  PG(3, F_2): {2**4 - 1} = 15 points = H(167) = dim B_2(167)")
print(f"  PG(4, F_2): {2**5 - 1} = 31 points")
print(f"  PG(n, F_2): 2^(n+1) - 1 points")
print()
print("  The cascade dimensions are T_k = k(k+1)/2:")
print("    T_2 = 3, T_3 = 6, T_4 = 10, T_5 = 15")
print("  PG(3, F_2) has 15 = T_5 points ← the vacuum!")
print()

# Check: does each cascade rung correspond to a projective space?
print("  Cascade rung → projective space?")
for k, p_val, dim_target in [(2, 23, 3), (3, 67, 6), (4, 107, 10), (5, 167, 15)]:
    # PG(n, F_2) has 2^(n+1) - 1 points
    # Is dim_target = 2^m - 1 for some m?
    import math
    m = math.log2(dim_target + 1) if dim_target > 0 else 0
    is_pg = abs(m - round(m)) < 1e-10 and round(m) >= 1
    pg_str = f"PG({int(round(m))-1}, F_2)" if is_pg else "NOT a PG(n,2)"
    print(f"    T_{k} = {dim_target} (p={p_val}): {pg_str}")
    # Also check if dim_target = 2^m
    m2 = math.log2(dim_target)
    is_pow2 = abs(m2 - round(m2)) < 1e-10

print()

# How the Ramanujan circle radius scales with dimension
print("  Ramanujan circle radius = 2√q at each level:")
print("  This is FIXED at 2√2 ≈ 2.828 for q = 2 (all levels use T_2 = 2-isogenies)")
print("  But the Eisenstein eigenvalue = q+1 = 3 is also fixed.")
print("  The ratio: Eisenstein/Ramanujan = 3/(2√2) = 3√2/4 ≈ 1.061")
print(f"  The Eisenstein mode sits just {100*(3/(2*sqrt(2.0))-1):.1f}% outside the Ramanujan circle.")
print()
print("  As dimension increases (more eigenvalues), the Ramanujan circle fills up")
print("  with more cuspidal modes, but its RADIUS doesn't change.")
print("  The Eisenstein mode stays at the same fractional distance outside.")
print("  The curvature strata — shells of the circle — stay at {k/3 : |k| ≤ 2}.")

# ── Per-edge detail for p = 167 ──────────────────────────────────────────────
print()
print("=" * 80)
print("DETAIL: p = 167, EDGE-BY-EDGE SPECTRAL DECOMPOSITION")
print("=" * 80)
print()

r167 = full_analysis(167)
if r167:
    print(f"  {'edge':>8} {'κ':>6} {'f_Eis':>7} {'f_orb-a':>7} {'f_orb-b':>7} {'shell':>10}")
    print(f"  {'-'*50}")
    for ed in sorted(r167['edges'], key=lambda x: x['kappa']):
        i, j = ed['edge']
        shell = "OUTSIDE" if ed['f_eis'] > 0.5 else ("INSIDE" if ed['f_eis'] < 0.2 else "BOUNDARY")
        print(f"  ({i:2d},{j:2d}) {ed['kappa']:+6.3f} {ed['f_eis']:7.4f} {ed['f_a']:7.4f} "
              f"{ed['f_b']:7.4f} {shell:>10}")
