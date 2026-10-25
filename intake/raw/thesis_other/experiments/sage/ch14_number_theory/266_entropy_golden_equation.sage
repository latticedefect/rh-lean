#!/usr/bin/env python3
# 266_entropy_golden_equation.sage
# Chapter 14 — Ricci flow fixed-point entropy vs golden ratio equation H^2 = H + 1
#
# Tests whether the Ollivier-Ricci flow on B_2(167) produces a weight
# distribution whose Shannon entropy satisfies the golden recursion,
# and whether consecutive-weight ratios involve 1/phi.
#
# Run with: /usr/bin/python3 266_entropy_golden_equation.sage
# Requires: GraphRicciCurvature, networkx, numpy (all under /usr/bin/python3)
# Sage subprocess used only to extract B_2(p) edge lists.

import subprocess
import json
import sys
import math
import numpy as np
import networkx as nx
from GraphRicciCurvature.OllivierRicci import OllivierRicci

PHI = (1 + math.sqrt(5)) / 2   # golden ratio ~ 1.6180339887
INV_PHI = 1 / PHI               # ~ 0.6180339887

# ── helpers ──────────────────────────────────────────────────────────

def get_brandt_edges(p):
    """Call Sage to build B_2(p) and return its edge list as [(i,j), ...]."""
    sage_code = f"""
from sage.all import *
p = {p}
BM = BrandtModule(p)
B = BM.hecke_matrix(2)
H = B.nrows()
edges = []
for i in range(H):
    for j in range(i+1, H):
        if B[i,j] > 0:
            for _ in range(int(B[i,j])):
                edges.append([i, j])
# also self-loops as node annotations (ignored for simple graph)
import json
print(json.dumps({{"n": H, "edges": edges}}))
"""
    result = subprocess.run(
        ["sage", "-c", sage_code],
        capture_output=True, text=True, timeout=120
    )
    if result.returncode != 0:
        print(f"  [Sage error for p={p}]: {result.stderr[:300]}")
        return None
    # parse last JSON line
    for line in reversed(result.stdout.strip().split('\n')):
        line = line.strip()
        if line.startswith('{'):
            data = json.loads(line)
            return data
    print(f"  [No JSON found for p={p}]")
    return None


def build_simple_graph(data):
    """Build a simple undirected NetworkX graph from edge data."""
    G = nx.Graph()
    G.add_nodes_from(range(data["n"]))
    for e in data["edges"]:
        G.add_edge(e[0], e[1])
    return G


def run_ricci_flow(G, alpha=0.0, iterations=300):
    """Run Ollivier-Ricci flow and return the ORC object."""
    orc = OllivierRicci(G, alpha=alpha)
    orc.compute_ricci_flow(iterations=iterations)
    return orc


def extract_weights(orc):
    """Extract edge weights from the flowed graph, return array of alive weights."""
    G = orc.G
    weights = []
    for u, v, d in G.edges(data=True):
        w = d.get("weight", 1.0)
        weights.append(w)
    weights = np.array(weights)
    alive = weights[weights > 1e-8]
    return weights, alive


def shannon_entropy(p_arr):
    """H_1 = -sum p_i ln p_i (natural log)."""
    p = p_arr[p_arr > 0]
    return -np.sum(p * np.log(p))


def renyi_entropy(p_arr, alpha):
    """H_alpha = 1/(1-alpha) * ln(sum p_i^alpha), alpha != 1."""
    p = p_arr[p_arr > 0]
    if abs(alpha - 1.0) < 1e-12:
        return shannon_entropy(p)
    return (1.0 / (1.0 - alpha)) * np.log(np.sum(p ** alpha))


# ── main analysis for one prime ─────────────────────────────────────

def analyze_prime(p, iterations=300):
    """Full entropy-golden analysis for B_2(p)."""
    print(f"\n{'='*72}")
    print(f"  PRIME p = {p}")
    print(f"{'='*72}")

    data = get_brandt_edges(p)
    if data is None:
        print(f"  SKIPPED (Sage construction failed)")
        return None

    n = data["n"]
    print(f"  H(p) = {n}  (class number)")
    print(f"  Edge list: {len(data['edges'])} edges from Sage")

    G = build_simple_graph(data)
    print(f"  Simple graph: {G.number_of_nodes()} nodes, {G.number_of_edges()} edges")

    if G.number_of_edges() == 0:
        print(f"  SKIPPED (no edges)")
        return None

    # Run Ricci flow
    print(f"  Running Ollivier-Ricci flow (alpha=0.0, {iterations} iters)...")
    orc = run_ricci_flow(G, alpha=0.0, iterations=iterations)

    all_weights, alive = extract_weights(orc)
    n_alive = len(alive)
    n_dead = len(all_weights) - n_alive
    print(f"  Total edges: {len(all_weights)}, alive: {n_alive}, dead: {n_dead}")

    if n_alive == 0:
        print(f"  SKIPPED (all edges dead)")
        return None

    # ── 1. Normalize to probability distribution ──
    p_arr = alive / alive.sum()

    # ── 2. Shannon entropy ──
    H1 = shannon_entropy(p_arr)
    print(f"\n  --- ENTROPY ANALYSIS ---")
    print(f"  Shannon entropy H_1 = {H1:.12f}")
    print(f"  ln(n_alive={n_alive})   = {np.log(n_alive):.12f}  (max possible)")
    print(f"  H_1 / ln(n_alive)       = {H1/np.log(n_alive):.12f}  (uniformity)")

    # ── 3. Golden equation: H^2 vs H + 1 ──
    H1_sq = H1 ** 2
    H1_plus_1 = H1 + 1
    golden_residual = H1_sq - H1_plus_1
    print(f"\n  --- GOLDEN EQUATION H^2 = H + 1 ---")
    print(f"  H_1^2     = {H1_sq:.12f}")
    print(f"  H_1 + 1   = {H1_plus_1:.12f}")
    print(f"  Residual   = {golden_residual:+.12e}")
    print(f"  |Residual| = {abs(golden_residual):.6e}")

    # Check if H1 is close to phi
    print(f"  phi        = {PHI:.12f}")
    print(f"  H_1 - phi  = {H1 - PHI:+.12e}")

    # ── 4. Renyi-2 (collision entropy) ──
    H2 = renyi_entropy(p_arr, 2.0)
    print(f"\n  --- RENYI-2 (collision entropy) ---")
    print(f"  H_2          = {H2:.12f}")
    print(f"  H_1 / H_2    = {H1/H2:.12f}")
    print(f"  phi           = {PHI:.12f}")
    print(f"  H_1/H_2 - phi = {H1/H2 - PHI:+.12e}")

    # ── 5. Renyi spectrum for k = 0.5, 1, 2, ..., 10 ──
    print(f"\n  --- RENYI SPECTRUM ---")
    alphas = [0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0]
    renyi_vals = {}
    for a in alphas:
        Ha = renyi_entropy(p_arr, a)
        renyi_vals[a] = Ha
        tag = ""
        if abs(Ha - PHI) < 0.05:
            tag = "  <-- NEAR phi!"
        if abs(Ha - INV_PHI) < 0.05:
            tag = "  <-- NEAR 1/phi!"
        if abs(Ha - 1.0) < 0.05:
            tag = "  <-- NEAR 1!"
        if abs(Ha) < 0.05:
            tag = "  <-- NEAR 0!"
        print(f"  H_{a:<5} = {Ha:.10f}{tag}")

    # Ratios of consecutive Renyi entropies
    print(f"\n  --- RENYI RATIOS ---")
    for i in range(len(alphas) - 1):
        a1, a2 = alphas[i], alphas[i+1]
        if renyi_vals[a2] != 0:
            ratio = renyi_vals[a1] / renyi_vals[a2]
            tag = ""
            if abs(ratio - PHI) < 0.02:
                tag = "  <-- NEAR phi!"
            if abs(ratio - INV_PHI) < 0.02:
                tag = "  <-- NEAR 1/phi!"
            print(f"  H_{a1}/H_{a2} = {ratio:.10f}{tag}")

    # ── 6. Weight distribution structure ──
    sorted_alive = np.sort(alive)[::-1]  # decreasing order
    print(f"\n  --- WEIGHT DISTRIBUTION ---")
    print(f"  Top 10 weights (sorted decreasing):")
    for i, w in enumerate(sorted_alive[:min(10, len(sorted_alive))]):
        print(f"    w[{i}] = {w:.10f}")

    # Consecutive ratios
    print(f"\n  --- CONSECUTIVE WEIGHT RATIOS ---")
    ratios = []
    for i in range(min(20, len(sorted_alive) - 1)):
        if sorted_alive[i] > 1e-12:
            r = sorted_alive[i+1] / sorted_alive[i]
            ratios.append(r)
            tag = ""
            if abs(r - INV_PHI) < 0.02:
                tag = "  <-- NEAR 1/phi!"
            if abs(r - PHI) < 0.02:
                tag = "  <-- NEAR phi!"
            if abs(r - 1.0) < 0.02:
                tag = "  <-- NEAR 1 (degenerate)"
            print(f"    w[{i+1}]/w[{i}] = {r:.10f}{tag}")

    # ── 7. Partition function at special beta values ──
    print(f"\n  --- PARTITION FUNCTION Z(beta) = sum w_i^beta ---")
    betas = {
        "1/phi": INV_PHI,
        "1": 1.0,
        "phi": PHI,
        "2": 2.0,
        "pi": math.pi,
        "e": math.e,
    }
    for name, beta in betas.items():
        Z = np.sum(alive ** beta)
        print(f"  Z({name:>5}) = {Z:.10f}")

    # ── 8. Fibonacci-like recursion test ──
    # Group edges by weight class (cluster nearby weights)
    print(f"\n  --- FIBONACCI RECURSION TEST ---")
    # Cluster weights: group if within 1% of each other
    classes = []
    for w in sorted_alive:
        found = False
        for c in classes:
            if abs(w - c[0]) / max(abs(c[0]), 1e-15) < 0.01:
                c.append(w)
                found = True
                break
        if not found:
            classes.append([w])

    print(f"  Number of weight classes: {len(classes)}")
    class_reps = [np.mean(c) for c in classes]
    class_sizes = [len(c) for c in classes]
    print(f"  Class representatives (mean weight, count):")
    for i, (rep, sz) in enumerate(zip(class_reps, class_sizes)):
        print(f"    Class {i}: w = {rep:.10f}, count = {sz}")

    if len(class_reps) >= 3:
        print(f"  Fibonacci test: w[i-2]/w[i] + w[i-1]/w[i] =? 1 (golden recursion)")
        for i in range(2, len(class_reps)):
            ratio_sum = class_reps[i-2] / class_reps[i] + class_reps[i-1] / class_reps[i]
            print(f"    Classes {i-2},{i-1} -> {i}: ratio_sum = {ratio_sum:.10f}")

    # ── 9. Golden-equation normalized form ──
    # Test: (H1/c)^2 = H1/c + 1 for what c?
    # Solving: H1^2/c^2 = H1/c + 1 => c = H1^2/(H1+1) if H satisfies it, c=H1/phi
    if H1 > 0:
        c_golden = H1 / PHI
        H_normed = H1 / c_golden
        print(f"\n  --- NORMALIZED GOLDEN TEST ---")
        print(f"  If we set c = H1/phi = {c_golden:.12f}")
        print(f"  then H1/c = {H_normed:.12f} (should be phi)")
        print(f"  (H1/c)^2 = {H_normed**2:.12f}")
        print(f"  (H1/c)+1 = {H_normed+1:.12f}")
        print(f"  These match iff H1 = c*phi = phi^2 * (H1/phi^2) ... tautological")

        # More interesting: does H1^2 - H1 equal an integer or framework constant?
        discriminant = H1**2 - H1
        print(f"\n  H1^2 - H1 = {discriminant:.12f}")
        print(f"  Compare: 1       = 1.000000000000")
        print(f"  Compare: phi-1   = {PHI-1:.12f}")
        print(f"  Compare: ln(2)   = {np.log(2):.12f}")
        print(f"  Compare: 1/phi   = {INV_PHI:.12f}")

    # Collect results
    results = {
        "p": p,
        "n": n,
        "n_edges": G.number_of_edges(),
        "n_alive": n_alive,
        "H1": H1,
        "H1_sq": H1_sq,
        "H1_plus_1": H1_plus_1,
        "golden_residual": golden_residual,
        "H2": H2,
        "H1_over_H2": H1 / H2 if H2 != 0 else None,
        "phi_distance": H1 - PHI,
    }
    return results


# ══════════════════════════════════════════════════════════════════════
#  MAIN
# ══════════════════════════════════════════════════════════════════════

print("="*72)
print("RECEIPT 266: ENTROPY GOLDEN EQUATION")
print("Does the Ricci-flow fixed-point entropy satisfy H^2 = H + 1?")
print(f"phi = {PHI:.15f}")
print(f"1/phi = {INV_PHI:.15f}")
print("="*72)

# ── Run p = 167 first (the framework prime) with full detail ──
results_167 = analyze_prime(167, iterations=300)

# ── Then cascade and particle primes ──
test_primes = [23, 67, 107, 197, 263, 349]
all_results = {}
if results_167 is not None:
    all_results[167] = results_167

for p in test_primes:
    # Fewer iterations for comparison primes (still enough to converge)
    r = analyze_prime(p, iterations=300)
    if r is not None:
        all_results[p] = r

# ══════════════════════════════════════════════════════════════════════
#  COMPARATIVE SUMMARY
# ══════════════════════════════════════════════════════════════════════

print(f"\n\n{'='*72}")
print(f"  COMPARATIVE SUMMARY ACROSS ALL PRIMES")
print(f"{'='*72}")

print(f"\n  {'p':>5} {'H(p)':>5} {'#edges':>7} {'#alive':>7} "
      f"{'H1':>14} {'H1^2-(H1+1)':>16} {'H1-phi':>14} {'H1/H2':>10}")
print(f"  {'-'*5} {'-'*5} {'-'*7} {'-'*7} {'-'*14} {'-'*16} {'-'*14} {'-'*10}")

for p in sorted(all_results.keys()):
    r = all_results[p]
    h1_h2_str = f"{r['H1_over_H2']:.8f}" if r['H1_over_H2'] is not None else "N/A"
    print(f"  {r['p']:>5d} {r['n']:>5d} {r['n_edges']:>7d} {r['n_alive']:>7d} "
          f"{r['H1']:>14.10f} {r['golden_residual']:>+16.10e} "
          f"{r['phi_distance']:>+14.10e} {h1_h2_str:>10}")

# ── Key finding ──
if 167 in all_results:
    r167 = all_results[167]
    print(f"\n  KEY FINDING for p = 167:")
    print(f"    Shannon entropy H_1     = {r167['H1']:.12f}")
    print(f"    Golden residual H^2-H-1 = {r167['golden_residual']:+.6e}")
    if abs(r167['golden_residual']) < 0.01:
        print(f"    STATUS: GOLDEN EQUATION APPROXIMATELY SATISFIED")
    elif abs(r167['phi_distance']) < 0.5:
        print(f"    STATUS: H_1 is near phi but golden equation not exact")
    else:
        print(f"    STATUS: H_1 is NOT near phi")
        print(f"    The entropy carries its own value; test what it encodes")

    # Check if golden_residual is smallest at 167
    residuals = {p: abs(all_results[p]['golden_residual']) for p in all_results}
    min_p = min(residuals, key=residuals.get)
    print(f"\n    Smallest |golden residual| is at p = {min_p}: {residuals[min_p]:.6e}")
    if min_p == 167:
        print(f"    --> p = 167 IS the golden-equation prime!")
    else:
        print(f"    --> p = {min_p} has smaller residual than p = 167")

# ══════════════════════════════════════════════════════════════════════
#  FOCUSED ANALYSIS: Renyi spectrum crossing phi (p=167 only?)
# ══════════════════════════════════════════════════════════════════════

print(f"\n\n{'='*72}")
print(f"  FOCUSED ANALYSIS: RENYI SPECTRUM vs PHI")
print(f"{'='*72}")

# For each prime, find the Renyi order alpha* where H_alpha = phi
# by bisection on the continuous Renyi function
def find_renyi_crossing_phi(p_arr, target=PHI, lo=0.1, hi=50.0, tol=1e-10):
    """Find alpha* such that H_alpha(p_arr) = target by bisection."""
    def H(a):
        return renyi_entropy(p_arr, a)
    H_lo, H_hi = H(lo), H(hi)
    if (H_lo - target) * (H_hi - target) > 0:
        return None  # no crossing in [lo, hi]
    for _ in range(200):
        mid = (lo + hi) / 2
        H_mid = H(mid)
        if abs(H_mid - target) < tol:
            return mid
        if (H_lo - target) * (H_mid - target) < 0:
            hi = mid
            H_hi = H_mid
        else:
            lo = mid
            H_lo = H_mid
    return (lo + hi) / 2

for p_val in sorted(all_results.keys()):
    data = get_brandt_edges(p_val)
    if data is None:
        continue
    G = build_simple_graph(data)
    orc = run_ricci_flow(G, alpha=0.0, iterations=300)
    _, alive = extract_weights(orc)
    if len(alive) == 0:
        continue
    p_arr = alive / alive.sum()

    alpha_star = find_renyi_crossing_phi(p_arr, target=PHI)
    H1 = shannon_entropy(p_arr)
    H_inf = -np.log(np.max(p_arr))  # min-entropy (Renyi at infinity)

    if alpha_star is not None:
        H_check = renyi_entropy(p_arr, alpha_star)
        print(f"  p = {p_val:>3d}: alpha* = {alpha_star:.10f}  "
              f"(H_{{alpha*}} = {H_check:.12f}, target phi = {PHI:.12f})")
        # Is alpha* itself golden?
        print(f"           alpha* - phi = {alpha_star - PHI:+.10e}")
        print(f"           alpha* - e   = {alpha_star - math.e:+.10e}")
        print(f"           alpha* - pi  = {alpha_star - math.pi:+.10e}")
        print(f"           alpha*       = {alpha_star:.10f}")
        # Check if alpha* is an integer, half-integer, etc.
        frac_part = alpha_star - int(alpha_star)
        print(f"           frac(alpha*) = {frac_part:.10f}")
    else:
        print(f"  p = {p_val:>3d}: H_alpha never reaches phi "
              f"(H_1 = {H1:.6f}, H_inf = {H_inf:.6f})")


# ══════════════════════════════════════════════════════════════════════
#  FOCUSED: Partition function ratios
# ══════════════════════════════════════════════════════════════════════

print(f"\n\n{'='*72}")
print(f"  FOCUSED ANALYSIS: PARTITION FUNCTION RATIOS")
print(f"{'='*72}")

for p_val in sorted(all_results.keys()):
    data = get_brandt_edges(p_val)
    if data is None:
        continue
    G = build_simple_graph(data)
    orc = run_ricci_flow(G, alpha=0.0, iterations=300)
    _, alive = extract_weights(orc)
    if len(alive) == 0:
        continue

    Z = lambda beta: np.sum(alive ** beta)
    Z1 = Z(1.0)
    Z_phi = Z(PHI)
    Z_inv_phi = Z(INV_PHI)
    Z2 = Z(2.0)

    print(f"\n  p = {p_val}:")
    print(f"    Z(1)       = {Z1:.10f}")
    print(f"    Z(phi)     = {Z_phi:.10f}")
    print(f"    Z(1/phi)   = {Z_inv_phi:.10f}")
    print(f"    Z(2)       = {Z2:.10f}")
    print(f"    Z(phi)/Z(1)     = {Z_phi/Z1:.10f}")
    print(f"    Z(1)/Z(1/phi)   = {Z1/Z_inv_phi:.10f}")
    print(f"    Z(2)/Z(phi)     = {Z2/Z_phi:.10f}")

    # Golden test on partition function: Z(phi)^2 vs Z(phi) + Z(1)?
    zp2 = Z_phi ** 2
    zp_plus_z1 = Z_phi + Z1
    print(f"    Z(phi)^2         = {zp2:.10f}")
    print(f"    Z(phi) + Z(1)    = {zp_plus_z1:.10f}")
    print(f"    Ratio            = {zp2/zp_plus_z1:.10f}")

    # Does Z(phi)/Z(1) + Z(1)/Z(phi) = something?
    forward = Z_phi / Z1
    backward = Z1 / Z_phi
    print(f"    Z(phi)/Z(1) + Z(1)/Z(phi) = {forward + backward:.10f}")
    print(f"    Compare: phi + 1/phi = {PHI + INV_PHI:.10f}")
    print(f"    Compare: 3           = 3.0000000000")

    # Fibonacci: Z(1/phi) + Z(1) vs Z(phi)?
    fib_sum = Z_inv_phi + Z1
    print(f"    Z(1/phi) + Z(1) = {fib_sum:.10f}")
    print(f"    Z(phi)          = {Z_phi:.10f}")
    print(f"    Ratio           = {fib_sum/Z_phi:.10f}")
    print(f"    Compare: 1/phi  = {INV_PHI:.10f}")
    print(f"    Compare: 1      = 1.0000000000")


# ══════════════════════════════════════════════════════════════════════
#  FOCUSED: What does H_1 = 2.2970... encode at p=167?
# ══════════════════════════════════════════════════════════════════════

if 167 in all_results:
    print(f"\n\n{'='*72}")
    print(f"  WHAT DOES H_1 = 2.2970... ENCODE AT p = 167?")
    print(f"{'='*72}")

    H1_167 = all_results[167]["H1"]
    n_alive_167 = all_results[167]["n_alive"]

    print(f"\n  H_1 = {H1_167:.15f}")
    print(f"\n  Comparisons:")
    print(f"    ln(15)       = {np.log(15):.15f}")
    print(f"    ln(14)       = {np.log(14):.15f}")
    print(f"    ln(10)       = {np.log(10):.15f}  (n_alive/2 ~ 10)")
    print(f"    phi^2 - 1    = {PHI**2 - 1:.15f}")
    print(f"    phi + 1/phi  = {PHI + INV_PHI:.15f}  (= sqrt(5))")
    print(f"    sqrt(5)      = {np.sqrt(5):.15f}")
    print(f"    2*ln(phi)    = {2*np.log(PHI):.15f}")
    print(f"    3*ln(phi)    = {3*np.log(PHI):.15f}")
    print(f"    pi/ln(phi)   = {np.pi/np.log(PHI):.15f}")
    print(f"    e - 1/phi    = {np.e - INV_PHI:.15f}")
    print(f"    phi * ln(3)  = {PHI * np.log(3):.15f}")
    print(f"    ln(3) + ln(phi) = {np.log(3) + np.log(PHI):.15f}")

    # What is exp(H1)?
    eH1 = np.exp(H1_167)
    print(f"\n  exp(H_1) = {eH1:.15f}")
    print(f"    Compare: 15/exp(1) = {15/np.e:.15f}")
    print(f"    Compare: pi*pi     = {np.pi**2:.15f}")
    print(f"    Compare: 10        = 10.0")
    print(f"    Compare: 3*phi^2   = {3*PHI**2:.15f}")

    # effective number of modes = exp(H1)
    print(f"\n  Effective number of modes = exp(H_1) = {eH1:.6f}")
    print(f"    This is the 'perplexity' of the weight distribution.")
    print(f"    Out of {n_alive_167} edges, the flow concentrates on ~{eH1:.1f} effective modes.")


# ── Honest tier marking ──
print(f"\n{'='*72}")
print(f"  TIER: Computation-grade")
print(f"  All values are numerical outputs of Ollivier-Ricci flow")
print(f"  (alpha=0.0, 300 iterations, simple graph from B_2(p)).")
print(f"  The golden equation test is empirical, not proven.")
print(f"{'='*72}")
