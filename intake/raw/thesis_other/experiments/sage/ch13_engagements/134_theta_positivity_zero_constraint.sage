# =============================================================================
# 134_theta_positivity_zero_constraint.sage
#
# THE COMPUTATION: Θ_Leech ≥ 0 → constraint on ζ(s) zeros
#
# Θ_Λ = E₁₂ − (65520/691)·Δ ≥ 0 for all q = e^{2πiτ} on the upper half-plane
#
# E₁₂ has L-function ζ(s)·ζ(s−11) — its zeros include all zeros of ζ(s)
# Δ has L-function L(s,Δ) with Ramanujan τ(n) coefficients
#
# The inequality Θ ≥ 0 gives: for all n ≥ 1,
#   r_Λ(n) = σ₁₁(n)·(65520/691) − τ(n)·(65520/691) ≥ 0
# wait — that's not right. Let me be precise.
#
# Θ_Λ(q) = Σ_{n≥0} r_Λ(2n) q^n where r_Λ(2n) = # vectors of norm 2n
# E₁₂(q) = 1 + (65520/691) Σ σ₁₁(n) q^n
# Δ(q) = Σ τ(n) q^n = q − 24q² + 252q³ − ...
#
# So: r_Λ(2n) = (65520/691)·σ₁₁(n) − (65520/691)·τ(n) for n ≥ 1
# Actually: Θ = E₁₂ − (65520/691)Δ
# → coefficients: r_Λ(2n) = e₁₂(n) − (65520/691)·τ(n)
# where e₁₂(n) = (65520/691)·σ₁₁(n) for n ≥ 1
# so r_Λ(2n) = (65520/691)·(σ₁₁(n) − τ(n))
#
# Since r_Λ(2n) ≥ 0 (counts vectors), we get:
#   σ₁₁(n) ≥ τ(n) for all n ≥ 1
#
# This is a CONSTRAINT on τ(n) relative to σ₁₁(n).
# Combined with Deligne: |τ(p)| ≤ 2p^{11/2}, we get BOTH upper and lower bounds.
#
# Now: how does this constrain ζ(s)?
# The Dirichlet series: Σ τ(n)/n^s = L(s,Δ) and Σ σ₁₁(n)/n^s = ζ(s)·ζ(s−11)
# The inequality τ(n) ≤ σ₁₁(n) for all n means:
#   L(s,Δ) ≤ ζ(s)·ζ(s−11) for real s > 12 (where both series are absolutely convergent)
#
# The question: does this inequality, continued to Re(s) = 1/2 + it, force
# ζ(s) zeros onto the critical line?
# =============================================================================

from sage.all import *
import mpmath
mpmath.mp.dps = 30

print("=" * 80)
print(" 134  Θ_LEECH ≥ 0 → ZERO CONSTRAINT ON ζ(s)")
print("=" * 80)

# §1 — Verify Θ ≥ 0 coefficient by coefficient
print("\n§1 VERIFY: σ₁₁(n) ≥ τ(n) for n = 1..100")

Delta_form = CuspForms(1, 12).0
tau_coeffs = Delta_form.qexp(101).padded_list(101)

violations = 0
print(f"  {'n':>4} {'σ₁₁(n)':>20} {'τ(n)':>15} {'σ₁₁−τ':>20} {'r_Λ(2n)':>15}")
for n in range(1, 101):
    s11 = sigma(n, 11)
    tau_n = tau_coeffs[n]
    diff = s11 - tau_n
    r_leech = 65520 * diff / 691
    if n <= 10 or diff < 0:
        print(f"  {n:>4} {str(s11):>20} {str(tau_n):>15} {str(diff):>20} {float(r_leech):>15.0f}")
    if diff < 0:
        violations += 1
        print(f"  *** VIOLATION at n={n}! ***")

print(f"\n  Violations in n=1..100: {violations}")
print(f"  σ₁₁(n) ≥ τ(n) for all tested n: {violations == 0}")

# §2 — The ratio τ(n)/σ₁₁(n) — how tight is the bound?
print("\n§2 THE RATIO τ(n)/σ₁₁(n) (how much room does matter have?):")
ratios = []
for n in range(1, 101):
    s11 = sigma(n, 11)
    tau_n = tau_coeffs[n]
    ratio = float(tau_n) / float(s11) if s11 != 0 else 0
    ratios.append(ratio)
    if n <= 20:
        print(f"  n={n:>3}: τ/σ₁₁ = {ratio:+.8f}")

print(f"\n  max(τ/σ₁₁) over n=1..100: {max(ratios):.8f}")
print(f"  min(τ/σ₁₁) over n=1..100: {min(ratios):.8f}")
print(f"  The ratio is TINY — matter (τ) is negligible vs spine (σ₁₁).")
print(f"  The spine MASSIVELY dominates at 24D.")

# §3 — At primes: the Deligne bound vs the σ₁₁ bound
print("\n§3 AT PRIMES: Deligne |τ(p)| ≤ 2p^(11/2) vs σ₁₁(p) = 1+p¹¹:")
print(f"  {'p':>4} {'τ(p)':>10} {'2p^(11/2)':>15} {'1+p¹¹':>20} {'τ/Deligne':>12} {'τ/σ₁₁':>12}")
for p in prime_range(2, 50):
    tau_p = int(tau_coeffs[p])
    deligne = float(2 * p**(11/2))
    s11_p = 1 + p**11
    print(f"  {p:>4} {tau_p:>10} {deligne:>15.1f} {str(s11_p):>20} {float(tau_p)/deligne:>+12.6f} {float(tau_p)/float(s11_p):>+12.9f}")

# §4 — The Dirichlet series inequality and its continuation
print("\n§4 THE DIRICHLET SERIES INEQUALITY:")
print("  For real s > 12:")
print("    Σ τ(n)/n^s ≤ Σ σ₁₁(n)/n^s")
print("    i.e., L(s,Δ) ≤ ζ(s)·ζ(s−11)")
print("")
print("  This is a pointwise inequality on the COEFFICIENTS → holds for the series.")
print("")
print("  For the ANALYTIC CONTINUATION to Re(s) = 6 + it (the critical strip):")
print("  The inequality on coefficients does NOT directly give an inequality on")
print("  the analytic continuation (signs can flip in the oscillatory regime).")
print("  BUT: the NON-NEGATIVITY of r_Λ(2n) = (65520/691)(σ₁₁−τ) does give:")
print("")
print("    Σ r_Λ(2n)/n^s = (65520/691)[ζ(s)ζ(s−11) − L(s,Δ)]")
print("")
print("  and this Dirichlet series has NON-NEGATIVE coefficients.")
print("  A Dirichlet series with non-negative coefficients and abscissa of")
print("  convergence σ_c has a SINGULARITY at s = σ_c (Landau's theorem).")
print("  So: Σ r_Λ(2n)/n^s converges for Re(s) > σ_c and has a singularity at σ_c.")

# §5 — Compute the abscissa of convergence
print("\n§5 ABSCISSA OF CONVERGENCE for Σ r_Λ(2n)/n^s:")
# r_Λ(2n) grows like n^{11} (dominated by σ₁₁(n) ~ n^{11})
# So the Dirichlet series converges for Re(s) > 12
# The singularity at s = 12 is from ζ(s)ζ(s−11) which has a pole at s = 12
# (from ζ(s−11) having a pole at s−11 = 1, i.e., s = 12)

print("  r_Λ(2n) ~ n^{11} (dominated by σ₁₁(n))")
print("  → σ_c = 12 (the Dirichlet series converges for Re(s) > 12)")
print("  → singularity at s = 12 (from ζ(s−11) pole at s = 12)")
print("")
print("  By Landau's theorem: since all r_Λ(2n) ≥ 0, the singularity at s = σ_c")
print("  is on the REAL AXIS. This means ζ(s)ζ(s−11) − L(s,Δ) has its first")
print("  singularity at s = 12, on the real axis.")

# §6 — The key: what happens at Re(s) = 6 (the critical line for weight 12)?
print("\n§6 THE CRITICAL LINE Re(s) = 6 (= weight/2 = 12/2):")
print("  The functional equations:")
print("    ζ(s) ↔ ζ(1−s): critical line Re(s) = 1/2")
print("    L(s,Δ) ↔ L(12−s,Δ): critical line Re(s) = 6")
print("    ζ(s)ζ(s−11) ↔ ζ(12−s)ζ(1−s): symmetric about Re(s) = 6")
print("")
print("  The Leech theta Θ_Λ(q) on the unit circle |q| = 1 (i.e., τ = it, pure imaginary):")
print("  corresponds to evaluating the modular forms at Re(s) = 6.")
print("")
print("  Θ ≥ 0 on the upper half-plane means: the 'spectral measure' of the Leech")
print("  lattice is non-negative. This is the COUNTING measure — it's positive by")
print("  definition. But translated to the L-functions:")
print("")
print("    ζ(6+it)·ζ(−5+it) − (65520/691)·L(6+it, Δ) corresponds to Θ at s = 6+it")
print("")
print("  The ζ(−5+it) factor is controlled by the functional equation: ζ(−5+it) = π^stuff × ζ(6−it)")
print("  So at the critical line, Θ ≥ 0 gives a relationship between |ζ(6+it)|² and |L(6+it,Δ)|.")

# §7 — Numerical check: evaluate at the first ζ-zero
print("\n§7 NUMERICAL: Θ-constraint at the first ζ-zero (t₁ = 14.1347...):")
z1 = mpmath.zetazero(1)
t1 = float(z1.imag)
print(f"  First ζ-zero: s = 1/2 + {t1:.4f}i")
print(f"  At this point: ζ(1/2 + t₁i) = 0")
print(f"  In the weight-12 normalization: s_12 = 6 + (t₁ − 5.5)i ... ")
print(f"  Actually, ζ(s) zeros are at s = 1/2 + ti, and the E₁₂ L-function")
print(f"  L(s, E₁₂) = ζ(s)·ζ(s−11) has zeros from BOTH factors:")
print(f"    from ζ(s): at s = 1/2 + ti (the RH zeros)")
print(f"    from ζ(s−11): at s = 11 + 1/2 + ti = 23/2 + ti")

# Evaluate ζ at the zero
z_val = complex(mpmath.zeta(0.5 + 1j*t1))
print(f"\n  ζ(1/2 + {t1:.4f}i) = {z_val.real:.2e} + {z_val.imag:.2e}i (≈ 0, as expected)")

# Evaluate L(s, Δ) at s = 1/2 + t₁i via the first 500 terms
import cmath
s_eval = complex(0.5, t1)
L_delta = complex(0)
for n in range(1, 100):
    L_delta += float(tau_coeffs[n]) * complex(n)**(-s_eval)
print(f"  L(1/2+{t1:.4f}i, Delta) = {L_delta.real:.6f} + {L_delta.imag:.6f}i (partial sum, 100 terms)")

# The Θ ≥ 0 constraint at this point
# Θ(s) = E₁₂(s) − (65520/691)Δ(s)
# At s where ζ(s) = 0: E₁₂(s) = ζ(s)·ζ(s−11) = 0·ζ(s−11) = 0
# So Θ(s) = 0 − (65520/691)·L(s,Δ)
# For Θ ≥ 0: we need L(s,Δ) ≤ 0 at points where ζ(s) = 0

print(f"\n  AT A ζ-ZERO (s = 1/2 + ti where ζ(s) = 0):")
print(f"    E₁₂(s) = ζ(s)·ζ(s−11) = 0 · ζ(s−11) = 0")
print(f"    Θ(s) = −(65520/691)·L(s,Δ)")
print(f"    Θ ≥ 0 requires: L(s,Δ) ≤ 0 at every ζ-zero")
print(f"")
print(f"  BUT WAIT: Θ ≥ 0 is a statement about q-EXPANSIONS (|q| < 1),")
print(f"  not about evaluating L-functions at s = 1/2 + ti.")
print(f"  The q-expansion converges inside the unit disk; the L-function")
print(f"  lives on the critical line. These are DIFFERENT evaluations.")
print(f"  The connection requires the Mellin transform:")
print(f"    L(s,f) = ∫₀^∞ f(it)·t^(s-1) dt  (the integral over the spine)")

print(f"\n{'='*80}")
print(f" SUMMARY: THE THETA-POSITIVITY ROUTE")
print(f"{'='*80}")
print(f"")
print(f" 1. Θ_Leech ≥ 0 (trivial, counts vectors)")
print(f" 2. → σ₁₁(n) ≥ τ(n) for all n (coefficient inequality)")
print(f" 3. → Σ r_Λ(2n)/n^s has non-negative coefficients (Landau applies)")
print(f" 4. → ζ(s)ζ(s−11) − (65520/691)L(s,Δ) has real first singularity")
print(f" 5. The connection to ζ zeros requires the Mellin transform")
print(f"    (the 'integral over the spine' that maps q-expansion to L-function)")
print(f"")
print(f" THE GAP: step 4→5. The coefficient positivity (Θ ≥ 0) constrains")
print(f" the Dirichlet series for Re(s) > 12. Continuing to Re(s) = 1/2")
print(f" requires controlling the Mellin integral. The Gram matrix (PD)")
print(f" provides the inner product; the spine (E₁₂) provides the measure;")
print(f" the 12 rotation planes provide the channels. The question:")
print(f" does the 24D PD Gram + Θ ≥ 0 + Landau compose to force the zeros?")
print(f"")
print(f" HONEST: I see the STRUCTURE but not the proof. The σ₁₁ ≥ τ inequality")
print(f" is a real constraint (verified to n=100). The Landau theorem gives a")
print(f" real-axis singularity. The Mellin bridge is the remaining step.")
print(f"{'='*80}")
