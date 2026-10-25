# =============================================================================
# Receipt 244b: Corrected moment computation and KM convergence
# =============================================================================
#
# Fixes from 244:
# 1. Tr(B²) = (B*B).trace() = Σ λ_i², NOT Σ_{i,j} B[i,j]²
# 2. KM second moment limit is q, not (q+1)²+q
# 3. Framework's σ₂ integers checked properly
# =============================================================================
from sage.all import *

p = 167
print("=" * 70)
print("CORRECTED MOMENT AND KM CONVERGENCE")
print("=" * 70)
print()

# ── Correct Tr(B²) ────────────────────────────────────────────────────────
for q in [2, 3, 5, 7]:
    Bq = BrandtModule(p).hecke_matrix(q)
    n = Bq.nrows()

    # The CORRECT trace of B²
    B2_matrix = Bq * Bq
    tr_B2 = int(B2_matrix.trace())

    # The WRONG Frobenius norm squared (what 244 computed)
    frob = int(sum(Bq[i, j]**2 for i in range(n) for j in range(n)))

    # Eigenvalue sum check
    evals = [float(e) for e in Matrix(RDF, Bq).eigenvalues()]
    eval_sum_sq = sum(e**2 for e in evals)

    print("q=%d: Tr(B²) = %d,  Σ|B_{ij}|² = %d,  Σλ² = %.1f" %
          (q, tr_B2, frob, eval_sum_sq))

    # Framework integers
    if q == 2:
        print("    Framework: σ₂(T₂) = Tr(B₂²) = %d  (N_{B_6} = 144? or 50?)" % tr_B2)
    elif q == 3:
        print("    Framework: σ₂(T₃) = Tr(B₃²) = %d  (Z_A·Z_B = 72?)" % tr_B2)

print()

# ── KM convergence: Tr(B_q²)/H(p) → ? ────────────────────────────────────
print("KESTEN-MCKAY CONVERGENCE: Tr(B_q(p)²)/H(p)")
print("-" * 50)
print()
print("KM second moment for (q+1)-regular tree = q+1")
print("(each vertex has q+1 return walks of length 2)")
print()

for q in [2, 3]:
    km_limit = q + 1  # closed walks of length 2 from a vertex on (q+1)-regular tree
    print("q=%d: KM limit = %d" % (q, km_limit))
    print("  %5s  %5s  %8s  %8s  %8s" % ("p", "H(p)", "Tr(B²)", "Tr/H", "→ KM"))
    print("  " + "-" * 45)

    for pp in sorted(set([23, 37, 47, 53, 59, 67, 71, 79, 89, 97, 107, 127,
                          137, 149, 167, 179, 197, 227, 263, 307, 349, 397, 449])):
        if not is_prime(pp):
            continue
        try:
            BM = BrandtModule(pp)
            h = BM.dimension()
            if h < 3:
                continue
            Bqp = BM.hecke_matrix(q)
            tr2 = int((Bqp * Bqp).trace())
            ratio = float(tr2) / float(h)
            print("  %5d  %5d  %8d  %8.4f  %8.1f" % (pp, h, tr2, ratio, km_limit))
        except Exception:
            pass
    print()

# ── Garland re-check ──────────────────────────────────────────────────────
print("GARLAND RE-CHECK")
print("-" * 50)
print()
print("Garland condition: link spectral gap 1 - 1/√q")
print("Framework Deligne gap: (√q - 1)² (absolute)")
print("Normalised Deligne gap: (√q - 1)²/(q+1) (normalised by degree)")
print()
print("  q  link_gap    Δ_abs      Δ_norm     Δ_norm/link_gap")
print("  " + "-" * 55)
for q in [2, 3, 5, 7]:
    link = float(1 - 1/sqrt(RDF(q)))
    delta_abs = float((sqrt(RDF(q)) - 1)**2)
    delta_norm = delta_abs / (q + 1)
    ratio = delta_norm / link if link > 0 else 0
    print("  %d  %.6f   %.6f   %.6f   %.4f" % (q, link, delta_abs, delta_norm, ratio))

print()
print("Note: the Garland comparison depends on whether we use")
print("the absolute gap or the normalised gap. The link gap is")
print("defined on the normalised Laplacian (eigenvalues in [0,2]).")
print("The Deligne gap (√q-1)² is on the UNNORMALISED operator B_q.")
print("Correct comparison: Δ_norm = (√q-1)²/(q+1) vs link 1-1/√q.")
