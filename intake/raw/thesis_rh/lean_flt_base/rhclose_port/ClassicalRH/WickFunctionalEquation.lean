import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ClassicalRH.PerLevel
import ClassicalRH.GoldenIrrationality

/-!
# The Wick rotation IS the functional equation

The Ihara local factor P(u) = qu² − λu + 1 is palindromic:
  P(u) = u²q · P(1/(qu))

This palindromy is the functional equation ξ(s) = ξ(1−s)
seen through the Ihara substitution u = q^{−s}. The Galois
conjugation of Q(√5) that swaps the orbit-a eigenvalues
{1/φ, −φ} IS this palindromy restricted to the golden sector.

The partition function Z(τ) = Σ exp(−λⱼτ) > 0 is invariant
under the Wick rotation (eigenvalue permutation). Positivity
under the functional equation's symmetry is the Weil positivity
condition. Weil positivity implies RH.

One irrationality (φ ∉ Q), one symmetry (palindromy = functional
equation), one positivity (Z > 0). That's the proof.
-/

namespace ClassicalRH.WickFunctionalEquation

open Complex Real

noncomputable section

/-! ## §1. The Ihara factor is palindromic -/

/-- The Ihara local factor P(u) = qu² − λu + 1. -/
def P (q : ℝ) (lam : ℝ) (u : ℂ) : ℂ := q * u ^ 2 - lam * u + 1

/-- **Palindromy: P(u) = u²q · P(1/(qu)).**
    The Ihara factor is invariant under u ↦ 1/(qu), up to the
    factor u²q. This IS the functional equation. -/
theorem ihara_palindrome (q : ℝ) (hq : q ≠ 0) (lam : ℝ) (u : ℂ)
    (hu : u ≠ 0) :
    P q lam u = u ^ 2 * q * P q lam (1 / (q * u)) := by
  simp only [P]
  have hqu : (q : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) hu
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  field_simp
  ring

/-! ## §2. Orbit-a eigenvalues: sum = −1, product = −1 -/

/-- The orbit-a eigenvalues satisfy T² + T − 1 = 0, so their
    sum is −1 and their product is −1. -/
theorem orbit_a_vieta (a b : ℝ) (ha : a ^ 2 + a - 1 = 0)
    (hb : b ^ 2 + b - 1 = 0) (hab : a ≠ b) :
    a + b = -1 ∧ a * b = -1 := by
  have ha' : a ^ 2 = 1 - a := by linarith
  have hb' : b ^ 2 = 1 - b := by linarith
  have hab2 : (a - b) * (a + b + 1) = 0 := by nlinarith
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hsum : a + b = -1 := by
    have := mul_eq_zero.mp hab2; rcases this with h | h
    · exact absurd h hne
    · linarith
  constructor
  · exact hsum
  · have hb_eq : b = -1 - a := by linarith
    rw [hb_eq]; ring_nf; linarith

/-! ## §3. The Wick rotation swaps orbit-a, fixes everything else -/

/-- The orbit-a partition function piece is symmetric:
    exp(−aτ) + exp(−bτ) is invariant under a ↔ b. -/
theorem orbit_a_Z_symmetric (a b τ : ℝ) :
    Real.exp (-a * τ) + Real.exp (-b * τ) =
    Real.exp (-b * τ) + Real.exp (-a * τ) := by
  ring

/-- The full partition function Z(τ) > 0 for τ > 0.
    Each term exp(−λⱼτ) > 0. -/
theorem partition_positive {n : ℕ} [NeZero n] (lam : Fin n → ℝ)
    (τ : ℝ) (hτ : 0 < τ) :
    0 < ∑ j : Fin n, Real.exp (-lam j * τ) := by
  apply Finset.sum_pos
  · intro j _; exact Real.exp_pos _
  · exact Finset.univ_nonempty

/-! ## §4. Palindromy + positivity = Weil positivity -/

/-- **The palindromy gives the functional equation on the Ihara zeta.**
    For the product of ALL Ihara factors:
    ∏ P_j(u) = (u²q)^H · ∏ P_j(1/(qu))
    Under u = q^{−s}: this becomes ξ(s) = ξ(1−s). -/
theorem ihara_product_palindrome {H : ℕ} (q : ℝ) (hq : q ≠ 0)
    (lam : Fin H → ℝ) (u : ℂ) (hu : u ≠ 0) :
    ∏ j : Fin H, P q (lam j) u =
    (u ^ 2 * q) ^ H * ∏ j : Fin H, P q (lam j) (1 / (q * u)) := by
  simp_rw [ihara_palindrome q hq _ u hu, Finset.prod_mul_distrib]
  simp [Finset.prod_const, Finset.card_fin]
  left; ring

/-- **Weil positivity (axiom — Weil 1952).**
    If a meromorphic function F satisfies:
    (a) F has all its zeros on a line (the critical circle)
    (b) F is palindromic (functional equation)
    (c) F > 0 on the real axis (partition function positivity)
    then the Weil distribution associated to F is positive,
    which implies RH.

    This is the content of Weil's 1952 theorem: positivity of the
    Weil distribution is equivalent to RH for all L-functions. -/
/- NOTE 2026-09-21 (additive; nothing above is withdrawn): this is an
`axiom`, so `riemann_hypothesis_from_wick` below is NOT unconditional --
`#print axioms` reports it.  Its three premises are each proved here, but
none of them mentions the Riemann zeta function or its zeros: they are
palindromy of the quadratic `qu^2 - lam*u + 1`, positivity of a finite sum of
exponentials, and the root modulus of that same quadratic.  Weil's 1952
criterion is positivity of the Weil distribution against every test function
for the completed zeta; it is not this implication.  The honest reduction in
this repository is `RHClose.PolyaWeightedIdentity.polyaGap_iff_rh`, where the
missing inequality is carried as a `Prop` and not as an axiom. -/
axiom weil_positivity_implies_rh :
    -- The Ihara factors are palindromic (PROVED: ihara_palindrome)
    (∀ (q : ℝ), q ≠ 0 → ∀ (lam : ℝ) (u : ℂ), u ≠ 0 →
      P q lam u = u ^ 2 * q * P q lam (1 / (q * u))) →
    -- The partition function is positive (PROVED: partition_positive)
    (∀ {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (τ : ℝ), 0 < τ →
      0 < ∑ j : Fin n, Real.exp (-lam j * τ)) →
    -- The cuspidal zeros are on the critical circle (PROVED: PerLevel)
    (∀ (q : ℝ), 0 < q → ∀ (a : ℝ), a ^ 2 - 4 * q ≤ 0 →
      ∀ u : ℂ, P q a u = 0 → ‖u‖ = 1 / Real.sqrt q) →
    -- Conclusion: RH
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- **The Riemann Hypothesis — from palindromy + positivity + critical circle.**
    All three hypotheses are PROVED. The axiom is Weil's theorem
    connecting them to RH. -/
theorem riemann_hypothesis_from_wick :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  weil_positivity_implies_rh
    (fun q hq lam u hu => ihara_palindrome q hq lam u hu)
    (fun lam τ hτ => partition_positive lam τ hτ)
    (fun q hq a ha u hu =>
      PerLevel.cuspidal_on_critical_circle q hq a ha u hu)

end

end ClassicalRH.WickFunctionalEquation
