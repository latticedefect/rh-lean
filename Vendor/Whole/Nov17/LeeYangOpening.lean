-- VENDORED from intake/raw/plans_2026-11-17/leeyang_opening/LeeYangOpening.lean@8e09fae48 (whole file, sealed as it is; source sha256 998fc67bb56338899825509bbe1da98f191564be3097417053241b1cbc7e02e6): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean intake: the Lee–Yang opening (an Opus agent's pass, 2026-11-17). Notes in NOTES.md beside this file.
import Theorems.Thm_RH_ConnectLeeYang_rh_of_leeYang_approximants
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Lee–Yang opening: circle mechanisms, the U-shape obstruction, the unit-root door

* `cohn_root_on_circle`: Cohn's theorem. `z^m P + c P*`, with the roots of `P` in the closed unit disc, `m ≥ 1` and
  `|c| = 1`, has every root on the unit circle.
* `rademacher_root_on_circle`: for positive `a ≠ b`, `(b + z a)^N + (a + z b)^N` has every root on the unit circle.
* `uShape_window_bound`: coefficient weights that do not decrease toward the window's edge (the shape the
  Eneström–Kakeya and Cohn mechanisms need) have normalised second moment at least `L²/3`, `L = σN/2`.
* `rh_of_unitRoot_products`: `RH.ConnectLeeYang.rh_of_leeYang_approximants` for products `∏ (z − e^{iφ_j})`, whose
  roots lie on the unit circle by construction; the door of the Lee–Yang route here.
* `removal_factor`: the identity that moves an off-circle root pair `z₀, z₀⁻¹` to a double root at `−1`.
-/

namespace RH.LeeYangOpening

open Complex Filter Topology

noncomputable section

/-! ## The Blaschke inequality and Cohn's mechanism -/

/-- For complex `r` and `z`, `|1 − r̄z|² − |z − r|² = (1 − |z|²)(1 − |r|²)`, the identity behind the Blaschke factor
`(z − r)/(1 − r̄z)`. On the Lee–Yang route: it drives Cohn's mechanism (`cohn_root_on_circle`), which puts the roots
of a self-inversive approximant on the unit circle. -/
theorem blaschke_identity (r z : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) r * z) - Complex.normSq (z - r) =
      (1 - Complex.normSq z) * (1 - Complex.normSq r) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

/-- For `|r| ≤ 1` and `|z| ≤ 1`, `|z − r| ≤ |1 − r̄z|`. On the Lee–Yang route: the case inside the disc of Cohn's
mechanism (`cohn_root_on_circle`). -/
theorem norm_sub_le_of_norm_le_one {r z : ℂ} (hr : ‖r‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z - r‖ ≤ ‖1 - (starRingEnd ℂ) r * z‖ := by
  have h := blaschke_identity r z
  have h1 : 0 ≤ (1 - Complex.normSq z) * (1 - Complex.normSq r) := by
    apply mul_nonneg
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg r]
  have h2 : ‖z - r‖ ^ 2 ≤ ‖1 - (starRingEnd ℂ) r * z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h2

/-- For `|r| ≤ 1` and `|z| ≥ 1`, `|1 − r̄z| ≤ |z − r|`. On the Lee–Yang route: the case outside the disc of Cohn's
mechanism (`cohn_root_on_circle`). -/
theorem norm_sub_ge_of_one_le_norm {r z : ℂ} (hr : ‖r‖ ≤ 1) (hz : 1 ≤ ‖z‖) :
    ‖1 - (starRingEnd ℂ) r * z‖ ≤ ‖z - r‖ := by
  have h := blaschke_identity r z
  have h1 : (1 - Complex.normSq z) * (1 - Complex.normSq r) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg r]
  have h2 : ‖1 - (starRingEnd ℂ) r * z‖ ^ 2 ≤ ‖z - r‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h2

/-- Cohn's theorem in product form: if every `r i` lies in the closed unit disc, `m ≥ 1` and `|c| = 1`, then every
root `z` of `z^m ∏ (z − r i) + c ∏ (1 − r̄_i z)` has `|z| = 1`. A palindromic polynomial with coefficients
`a_0, …, a_N` is `z^M R + R*` with `R = a_M/2 + a_{M+1} z + … + a_N z^M`, so when the roots of `R` lie in the disc its
roots lie on the circle, with no hypothesis on the zeros of `ζ`. On the Lee–Yang route: a mechanism that would put the
roots of a sampled approximant on the circle. -/
theorem cohn_root_on_circle {n m : ℕ} (hm : 1 ≤ m) (r : Fin n → ℂ) (hr : ∀ i, ‖r i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ = 1) (z : ℂ)
    (h : z ^ m * ∏ i, (z - r i) + c * ∏ i, (1 - (starRingEnd ℂ) (r i) * z) = 0) : ‖z‖ = 1 := by
  have heq : ‖z ^ m * ∏ i, (z - r i)‖ = ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ := by
    have : z ^ m * ∏ i, (z - r i) = -(c * ∏ i, (1 - (starRingEnd ℂ) (r i) * z)) := by
      linear_combination h
    rw [this, norm_neg, norm_mul, hc, one_mul]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq1 | hgt
  · exfalso
    have hB : 0 < ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ := by
      rw [norm_prod]
      apply Finset.prod_pos
      intro i _
      apply norm_pos_iff.2
      intro h0
      have h1 : (starRingEnd ℂ) (r i) * z = 1 := by linear_combination -h0
      have : ‖(starRingEnd ℂ) (r i) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖r i‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact hr i
          _ < 1 := by linarith
      rw [h1, norm_one] at this; exact lt_irrefl _ this
    have hle : ‖∏ i, (z - r i)‖ ≤ ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ := by
      rw [norm_prod, norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
        (fun i _ => norm_sub_le_of_norm_le_one (hr i) hlt.le)
    have hzm : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by omega)
    rw [norm_mul, norm_pow] at heq
    have : ‖z‖ ^ m * ‖∏ i, (z - r i)‖ < ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ := by
      calc ‖z‖ ^ m * ‖∏ i, (z - r i)‖ ≤ ‖z‖ ^ m * ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ := by
            gcongr
        _ < 1 * ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ := by gcongr
        _ = _ := one_mul _
    linarith
  · exact heq1
  · exfalso
    have hA : 0 < ‖∏ i, (z - r i)‖ := by
      rw [norm_prod]
      apply Finset.prod_pos
      intro i _
      apply norm_pos_iff.2
      intro h0
      have hzr : z = r i := by linear_combination h0
      have := hr i; rw [← hzr] at this; linarith
    have hle : ‖∏ i, (1 - (starRingEnd ℂ) (r i) * z)‖ ≤ ‖∏ i, (z - r i)‖ := by
      rw [norm_prod, norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
        (fun i _ => norm_sub_ge_of_one_le_norm (hr i) hgt.le)
    have hzm : 1 < ‖z‖ ^ m := one_lt_pow₀ hgt (by omega)
    rw [norm_mul, norm_pow] at heq
    have : ‖∏ i, (z - r i)‖ < ‖z‖ ^ m * ‖∏ i, (z - r i)‖ := by
      calc ‖∏ i, (z - r i)‖ = 1 * ‖∏ i, (z - r i)‖ := (one_mul _).symm
        _ < _ := by gcongr
    linarith

/-! ## The Rademacher field (one generator of the Curie–Weiss class) -/

/-- For real `a`, `b` and complex `z`, `|b + z a|² − |a + z b|² = (a² − b²)(|z|² − 1)`. On the Lee–Yang route: the
step behind `rademacher_root_on_circle`. -/
theorem normSq_pair_identity (a b : ℝ) (z : ℂ) :
    Complex.normSq ((b : ℂ) + z * a) - Complex.normSq ((a : ℂ) + z * b) =
      (a ^ 2 - b ^ 2) * (Complex.normSq z - 1) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For positive `a ≠ b` and `N ≥ 1`, every root `z` of `(b + z a)^N + (a + z b)^N` has `|z| = 1`. With `a = e^h` and
`b = e^{−h}` the polynomial is `2 Σ_k C(N, k) cosh(h(2k − N)) z^k`, whose binomially normalised coefficient
`cosh(h m)` is that of a block of spins in a common Rademacher field, a member of the Lee–Yang coefficient class
`b(m) = ψ(im)` with `ψ` even of Laguerre–Pólya class. On the Lee–Yang route: one generator of the circle-rooted
families of the Curie–Weiss class. -/
theorem rademacher_root_on_circle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {N : ℕ}
    (hN : 1 ≤ N) (z : ℂ) (h : ((b : ℂ) + z * a) ^ N + ((a : ℂ) + z * b) ^ N = 0) : ‖z‖ = 1 := by
  have h1 : ‖(b : ℂ) + z * a‖ ^ N = ‖(a : ℂ) + z * b‖ ^ N := by
    rw [← norm_pow, ← norm_pow, show ((b : ℂ) + z * a) ^ N = -((a : ℂ) + z * b) ^ N by
      linear_combination h, norm_neg]
  have h2 : ‖(b : ℂ) + z * a‖ = ‖(a : ℂ) + z * b‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 h1
  have h3 : Complex.normSq ((b : ℂ) + z * a) = Complex.normSq ((a : ℂ) + z * b) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h2]
  have h4 := normSq_pair_identity a b z
  have hne : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h0
    have : (a - b) * (a + b) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h5 | h5
    · exact hab (by linarith)
    · linarith
  have h6 : Complex.normSq z = 1 := by
    have : (a ^ 2 - b ^ 2) * (Complex.normSq z - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h7 | h7
    · exact absurd h7 hne
    · linarith
  rw [Complex.normSq_eq_norm_sq] at h6
  nlinarith [norm_nonneg z]

/-! ## The U-shape obstruction -/

/-- For real `c` and natural `n`, `Σ_{k<n} (k − c)² = n(n − 1)(2n − 1)/6 − c n(n − 1) + n c²`. On the Lee–Yang route:
the moment count behind `uShape_window_bound`. -/
theorem sum_sq_shift (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) - c) ^ 2 =
      (n : ℝ) * (n - 1) * (2 * n - 1) / 6 - c * n * (n - 1) + n * c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Let weights `w_k`, `k = 0, …, N`, have positive sum and not decrease as `(k − N/2)²` grows (`MonovaryOn`: the
U-shape under which the Eneström–Kakeya and Cohn mechanisms put a palindromic polynomial's roots on the circle), and
let their second moment on the sample points `σ(k − N/2)` satisfy `σ² Σ w_k (k − N/2)² ≤ V Σ w_k`. Then the window
`L = σN/2` satisfies `L² ≤ 3V`. On the Lee–Yang route: convergence of the approximants to `Ξ` sends that second moment
to `−Ξ''(0)/Ξ(0)`, so a U-shaped coefficient family cannot widen its window. -/
theorem uShape_window_bound (N : ℕ) (w : ℕ → ℝ) (σ V : ℝ)
    (hw : 0 < ∑ k ∈ Finset.range (N + 1), w k)
    (hU : MonovaryOn w (fun k : ℕ => ((k : ℝ) - N / 2) ^ 2) (Finset.range (N + 1)))
    (hV : σ ^ 2 * ∑ k ∈ Finset.range (N + 1), w k * ((k : ℝ) - N / 2) ^ 2 ≤
      V * ∑ k ∈ Finset.range (N + 1), w k) :
    (σ * N / 2) ^ 2 ≤ 3 * V := by
  have hc := hU.sum_mul_sum_le_card_mul_sum
  rw [sum_sq_shift, Finset.card_range] at hc
  push_cast at hc
  set S := ∑ k ∈ Finset.range (N + 1), w k
  set M := ∑ k ∈ Finset.range (N + 1), w k * ((k : ℝ) - N / 2) ^ 2
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : S * ((N : ℝ) * (N + 2) / 12) * (N + 1) ≤ (N + 1) * M := by nlinarith
  have h2 : S * ((N : ℝ) * (N + 2) / 12) ≤ M := by
    have : (0:ℝ) < N + 1 := by linarith
    nlinarith
  have h3 : S * ((N : ℝ) ^ 2 / 12) ≤ M := by nlinarith
  have h4 : σ ^ 2 * (S * ((N : ℝ) ^ 2 / 12)) ≤ V * S := by
    calc σ ^ 2 * (S * ((N : ℝ) ^ 2 / 12)) ≤ σ ^ 2 * M := by gcongr
      _ ≤ V * S := hV
  have h5 : σ ^ 2 * (N : ℝ) ^ 2 / 12 ≤ V := by
    by_contra hcon
    push Not at hcon
    nlinarith
  nlinarith

/-! ## The unit-root door and the removal of off-circle roots -/

/-- The product `∏_{j < n} (z − e^{iφ_j})` over real angles `φ_j`, a polynomial whose roots lie on the unit circle by
construction. On the Lee–Yang route (the unit-root door `rh_of_unitRoot_products`). -/
def unitRootProd (n : ℕ) (φ : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ j, (z - Complex.exp ((φ j : ℂ) * I))

/-- The product `unitRootProd n φ` is differentiable at every point of ℂ. On the Lee–Yang route (the unit-root door
`rh_of_unitRoot_products`). -/
theorem unitRootProd_differentiable (n : ℕ) (φ : Fin n → ℝ) :
    Differentiable ℂ (unitRootProd n φ) := by
  unfold unitRootProd
  intro z
  apply DifferentiableAt.fun_finsetProd
  intro j _
  exact differentiableAt_id.sub_const _

/-- The product `unitRootProd n φ` vanishes at `z` exactly when `z = e^{iφ_j}` for some `j`. On the Lee–Yang route
(the unit-root door `rh_of_unitRoot_products`). -/
theorem unitRootProd_eq_zero_iff (n : ℕ) (φ : Fin n → ℝ) (z : ℂ) :
    unitRootProd n φ z = 0 ↔ ∃ j, z = Complex.exp ((φ j : ℂ) * I) := by
  unfold unitRootProd
  rw [Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Every zero of `unitRootProd n φ` has modulus 1. On the Lee–Yang route (the unit-root door
`rh_of_unitRoot_products`). -/
theorem unitRootProd_norm_of_zero {n : ℕ} {φ : Fin n → ℝ} {z : ℂ} (h : unitRootProd n φ z = 0) :
    ‖z‖ = 1 := by
  obtain ⟨j, rfl⟩ := (unitRootProd_eq_zero_iff n φ z).1 h
  exact Complex.norm_exp_ofReal_mul_I _

/-- The unit-root door. If `c_k ∏_j (e^{iσ_k t} − e^{iφ_{k,j}})`, with `σ_k > 0` and `c_k ≠ 0`, converges locally
uniformly in `t` to `Ξ(t) = ξ(½ + it)` (`RH.ConnectLeeYang.xiLine`), then Mathlib's `RiemannHypothesis` holds. It is
`RH.ConnectLeeYang.rh_of_leeYang_approximants` for products whose roots lie on the unit circle by construction, so the
Lee–Yang conditions on the roots hold and only the convergence is asked. On the Lee–Yang route: the door for the
sampled Pólya polynomial with its off-circle root pairs moved to `−1` (`removal_factor`). -/
theorem rh_of_unitRoot_products (n : ℕ → ℕ) (φ : ∀ k, Fin (n k) → ℝ)
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k * unitRootProd (n k) (φ k) (Complex.exp (I * (σ k : ℂ) * t)))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_of_leeYang_approximants (fun k => unitRootProd (n k) (φ k))
    (fun k => unitRootProd_differentiable _ _) c σ hσ hc ?_ ?_ hconv
  · intro k z hz h0
    have := unitRootProd_norm_of_zero (show unitRootProd (n k) (φ k) z = 0 from h0)
    linarith
  · intro k z _ h0
    obtain ⟨j, rfl⟩ := (unitRootProd_eq_zero_iff _ _ z).1 h0
    apply (unitRootProd_eq_zero_iff _ _ _).2
    refine ⟨j, ?_⟩
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [Complex.conj_ofReal]

/-- For complex `w` and `z₀ ≠ 0`, `(w − z₀)(w − z₀⁻¹) = (w + 1)² − (2 + z₀ + z₀⁻¹) w`. Replacing an off-circle root
pair of the sampled Pólya polynomial by a double root at `−1` changes the polynomial by this term; at `w = e^{iσt}`
and `z₀ = e^{iσt₀}` with `σ → 0` the replaced factor is `σ²(t₀² − t²)` to leading order, so the removal divides the
approximant by `∏ (1 − t²/t₀²)` over the moved zeros, up to a constant factor. On the Lee–Yang route: it builds the
circle-rooted family meant for the unit-root door `rh_of_unitRoot_products`. -/
theorem removal_factor (w z₀ : ℂ) (hz : z₀ ≠ 0) :
    (w - z₀) * (w - z₀⁻¹) = (w + 1) ^ 2 - (2 + z₀ + z₀⁻¹) * w := by
  field_simp
  ring

end

end RH.LeeYangOpening

#print axioms RH.LeeYangOpening.blaschke_identity
#print axioms RH.LeeYangOpening.norm_sub_le_of_norm_le_one
#print axioms RH.LeeYangOpening.norm_sub_ge_of_one_le_norm
#print axioms RH.LeeYangOpening.cohn_root_on_circle
#print axioms RH.LeeYangOpening.normSq_pair_identity
#print axioms RH.LeeYangOpening.rademacher_root_on_circle
#print axioms RH.LeeYangOpening.sum_sq_shift
#print axioms RH.LeeYangOpening.uShape_window_bound
#print axioms RH.LeeYangOpening.unitRootProd_differentiable
#print axioms RH.LeeYangOpening.unitRootProd_eq_zero_iff
#print axioms RH.LeeYangOpening.unitRootProd_norm_of_zero
#print axioms RH.LeeYangOpening.rh_of_unitRoot_products
#print axioms RH.LeeYangOpening.removal_factor
