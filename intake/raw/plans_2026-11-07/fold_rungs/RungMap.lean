import Mathlib
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_LineCount_Wire
import Theorems.Thm_riemannHypothesis_of_re_logDeriv_xi_nonneg
import Theorems.Thm_zeroFree_of_re_logDeriv_xi_nonneg
import Theorems.Thm_rungs_iff_zeroFree
import Theorems.Thm_RH_Thesis_Xi_logDeriv_xi_eq_add_tsum
import Theorems.Thm_summable_hadamard
import Theorems.Thm_xiZeros_summable_shift
import Theorems.Thm_RH_Thesis_Xi_xiZeros_summable_divisor_inv_sq
import Theorems.Thm_re_logDeriv_xi_poisson
import Theorems.Thm_xiDivisor_pos
import Theorems.Thm_zero_re_bounds

/-!
# The map over the rungs

The rung `D` (`2 < D ≤ 4`) of the fold is the line `Re w = D/4`; the rungs in `(D, 4]` are definite exactly when every
zero of `ξ` has real part at most `D/4` (`rungs_iff_zeroFree`). This file states the map over the rungs as a
reproducing-kernel realisation: at rung `D`, a complex inner product space `E` and a map `U` from the points to the right
of the rung into `E` whose Gram kernel is the rung kernel
`K_D(s, t) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − D/2)`.
On the diagonal `K_D(s, s) = Re ξ'/ξ(s) / (Re s − D/4)`, so a realisation makes `Re ξ'/ξ ≥ 0` right of the rung;
the sealed Lagarias criterion and `rungs_iff_zeroFree` then give the rungs above `D` and, over all rungs, RH.
`rungMap_all` is the input of the route; `rungMap_of_zeroFree` is the converse of `zeroFree_of_rungMap`, so that the
map at rung `D` is equivalent to the zero-free region `Re s > D/4`.
The operator doors `rungMap_of_isometry` and `rungMap_of_contraction` give the map at rung `D` from an isometry, or a
contraction with its defect operator, whose resolvent realises `ξ'/ξ` on `Re s > D/4` through the Cayley variable
`z = (s − D/4 − 1)/(s − D/4 + 1)`.
-/

noncomputable section

open RH.Thesis RH.Thesis.Xi Complex

namespace RH.RungRoute

/-- The rung kernel `K_D(s, t) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − D/2)`. Proof path: the rung route through
Lagarias's criterion; the kernel whose realisation at every rung gives `Re ξ'/ξ ≥ 0` right of `Re s = 1/2`. -/
def rungKernel (D : ℝ) (s t : ℂ) : ℂ :=
  (logDeriv xi s + starRingEnd ℂ (logDeriv xi t)) / (s + starRingEnd ℂ t - (D : ℂ) / 2)

/-- The map at rung `D`: a complex inner product space `E` and `U : ℂ → E` with `⟪U t, U s⟫ = K_D(s, t)` for all `s, t`
with real part above `D/4` and `ξ s, ξ t ≠ 0`. Proof path: the rung route through Lagarias's criterion; the realisation
asked at each rung `D ∈ (2, 4]`. -/
def RungMap (D : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (U : ℂ → E),
    ∀ s t : ℂ, D / 4 < s.re → D / 4 < t.re → xi s ≠ 0 → xi t ≠ 0 → inner ℂ (U t) (U s) = rungKernel D s t

/-- On the diagonal the rung kernel is the real number `2 Re ξ'/ξ(s) / (2 Re s − D/2)`. Proof path: the rung route
through Lagarias's criterion; the diagonal of the rung kernel, which carries `Re ξ'/ξ`. -/
theorem rungKernel_self (D : ℝ) (s : ℂ) :
    rungKernel D s s = ((2 * (logDeriv xi s).re / (2 * s.re - D / 2) : ℝ) : ℂ) := by
  unfold rungKernel
  rw [Complex.add_conj, Complex.add_conj]
  push_cast
  ring

/-- A map at rung `D` makes `Re ξ'/ξ(s) ≥ 0` at every `s` with `Re s > D/4` and `ξ s ≠ 0`. Proof path: the rung route
through Lagarias's criterion; the positivity the realisation gives on `Re s > D/4`. -/
theorem re_logDeriv_xi_nonneg_of_rungMap {D : ℝ} (h : RungMap D) {s : ℂ} (hs : D / 4 < s.re) (hx : xi s ≠ 0) :
    0 ≤ (logDeriv xi s).re := by
  obtain ⟨E, _, _, U, hU⟩ := h
  have h1 := hU s s hs hs hx hx
  rw [rungKernel_self, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖U s‖ ^ 2 = 2 * (logDeriv xi s).re / (2 * s.re - D / 2) := by
    rw [← RCLike.ofReal_pow] at h1
    exact RCLike.ofReal_injective h1
  have hden : 0 < 2 * s.re - D / 2 := by linarith
  have h3 : 0 ≤ 2 * (logDeriv xi s).re / (2 * s.re - D / 2) := h2 ▸ sq_nonneg _
  have h4 := (div_nonneg_iff.mp h3).resolve_right (fun h => by linarith [h.2])
  linarith [h4.1]

/-- A map at rung `D` puts every zero of `ξ` at real part at most `D/4`. Proof path: the rung route through Lagarias's
criterion; the zero-free region `Re s > D/4` from the map at rung `D`. -/
theorem zeroFree_of_rungMap {D : ℝ} (h : RungMap D) (u : XiZeros) : u.val.re ≤ D / 4 :=
  zeroFree_of_re_logDeriv_xi_nonneg (fun _ hs hx => re_logDeriv_xi_nonneg_of_rungMap h hs hx) u

/-- For `2 ≤ D ≤ 4`, a map at rung `D` makes every rung in `(D, 4]` definite. Proof path: the rung route through
Lagarias's criterion; the map at one rung certifies every rung above it. -/
theorem rungDefinite_of_rungMap {D : ℝ} (h2 : 2 ≤ D) (h4 : D ≤ 4) (h : RungMap D) :
    ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D' :=
  (rungs_iff_zeroFree h2 h4).2 (zeroFree_of_rungMap h)

/-- A map at every rung `D ∈ (2, 4]` gives the Riemann hypothesis. Proof path: the rung route through Lagarias's
criterion; the door of the rung route. -/
theorem riemannHypothesis_of_rungMaps (h : ∀ D : ℝ, 2 < D → D ≤ 4 → RungMap D) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_re_logDeriv_xi_nonneg fun s hs hx => ?_
  have hD2 : 2 < min 4 (2 * s.re + 1) := lt_min (by norm_num) (by linarith)
  have hDs : min 4 (2 * s.re + 1) / 4 < s.re := by
    rcases le_total 4 (2 * s.re + 1) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  exact re_logDeriv_xi_nonneg_of_rungMap (h _ hD2 (min_le_left _ _)) hDs hx

/-- A map at every rung `D ∈ (2, 4]`. Proof path: the rung route through Lagarias's criterion; the single input, from
which `riemannHypothesis_of_rungMaps` concludes `RiemannHypothesis`. -/
theorem rungMap_all : ∀ D : ℝ, 2 < D → D ≤ 4 → RungMap D := by
  sorry

/-- `ξ 0 ≠ 0`. Proof path: the rung route through Lagarias's criterion; the base point at which the constant of the
Hadamard log-derivative is read off. -/
theorem xi_zero_ne_zero : xi 0 ≠ 0 := by
  simp [xi]

/-- `Σ_ρ m_ρ · 2 Re ρ / ‖ρ‖²` is summable. Proof path: the rung route through Lagarias's criterion; the summability
that splits `Re(1/ρ)` off the Hadamard series in the rung kernel. -/
theorem summable_divisor_two_re_div :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℝ) * (2 * (u.val.re / ‖u.val‖ ^ 2))) := by
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_)
    (xiZeros_summable_divisor_inv_sq.mul_left 2)
  · have h1 := (zero_re_bounds u).1
    have h2 : (0 : ℝ) ≤ xiDivisor u.val := by exact_mod_cast (zero_le_one.trans (xiDivisor_pos u.prop))
    positivity
  · have h1 := zero_re_bounds u
    have h2 : (0 : ℝ) ≤ xiDivisor u.val := by exact_mod_cast (zero_le_one.trans (xiDivisor_pos u.prop))
    have h3 : 0 ≤ 1 / ‖u.val‖ ^ 2 := by positivity
    have h4 : u.val.re / ‖u.val‖ ^ 2 ≤ 1 / ‖u.val‖ ^ 2 := by
      apply div_le_div_of_nonneg_right h1.2.le (by positivity)
    calc (xiDivisor u.val : ℝ) * (2 * (u.val.re / ‖u.val‖ ^ 2))
        ≤ (xiDivisor u.val : ℝ) * (2 * (1 / ‖u.val‖ ^ 2)) := by gcongr
      _ = 2 * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by ring

/-- `1/z + conj (1/z) = 2 Re z / ‖z‖²`. Proof path: the rung route through Lagarias's criterion; the real part of
`1/ρ` in the rung kernel. -/
theorem one_div_add_conj (z : ℂ) :
    1 / z + starRingEnd ℂ (1 / z) = ((2 * (z.re / ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.add_conj, one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]

/-- Any constant `B` of the Hadamard form of `ξ'/ξ` equals `ξ'/ξ(0)`. Proof path: the rung route through Lagarias's
criterion; reading off the constant of the Hadamard log-derivative. -/
theorem logDeriv_xi_zero_eq_const {B : ℂ}
    (hB : ∀ s : ℂ, xi s ≠ 0 → logDeriv xi s = B + ∑' u : XiZeros,
      ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) : logDeriv xi 0 = B := by
  rw [hB 0 xi_zero_ne_zero]
  have : (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / (0 - u.val) + 1 / u.val)) = fun _ => 0 := by
    funext u
    rw [zero_sub, one_div, one_div, inv_neg, neg_add_cancel, mul_zero]
  rw [this, tsum_zero, add_zero]

/-- `Re ξ'/ξ(0) = −Σ_ρ m_ρ Re ρ / ‖ρ‖²`. Proof path: the rung route through Lagarias's criterion; the Poisson formula
at `0`, which cancels the constant in the rung kernel. -/
theorem re_logDeriv_xi_zero :
    (logDeriv xi 0).re = -∑' u : XiZeros, (xiDivisor u.val : ℝ) * (u.val.re / ‖u.val‖ ^ 2) := by
  rw [re_logDeriv_xi_poisson xi_zero_ne_zero, ← tsum_neg]
  congr 1
  funext u
  rw [Complex.zero_re, zero_sub, zero_sub, norm_neg, neg_div, mul_neg]

/-- The conjugate Hadamard series `Σ_ρ conj (m_ρ (1/(t−ρ) + 1/ρ))` is summable when `ξ t ≠ 0`. Proof path: the rung
route through Lagarias's criterion; the conjugate half of the rung kernel numerator. -/
theorem summable_conj_hadamard {t : ℂ} (ht : xi t ≠ 0) :
    Summable (fun u : XiZeros =>
      starRingEnd ℂ ((xiDivisor u.val : ℂ) * (1 / (t - u.val) + 1 / u.val))) :=
  Complex.summable_conj.mpr (summable_hadamard ht)

/-- `Σ_ρ m_ρ (1/ρ + conj (1/ρ))` is summable. Proof path: the rung route through Lagarias's criterion; the constant
term split off the rung kernel numerator. -/
theorem summable_divisor_inv_add_conj :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val))) := by
  have : (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val))) =
      fun u : XiZeros => (((xiDivisor u.val : ℝ) * (2 * (u.val.re / ‖u.val‖ ^ 2)) : ℝ) : ℂ) := by
    funext u
    rw [one_div_add_conj]
    push_cast
    ring
  rw [this]
  exact Complex.summable_ofReal.mpr summable_divisor_two_re_div

/-- `Σ_ρ m_ρ (1/ρ + conj (1/ρ)) = 2 Σ_ρ m_ρ Re ρ / ‖ρ‖²`. Proof path: the rung route through Lagarias's criterion; the
constant term split off the rung kernel numerator. -/
theorem tsum_divisor_inv_add_conj :
    ∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val)) =
      ((2 * ∑' u : XiZeros, (xiDivisor u.val : ℝ) * (u.val.re / ‖u.val‖ ^ 2) : ℝ) : ℂ) := by
  have : (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val))) =
      fun u : XiZeros => (((2 * ((xiDivisor u.val : ℝ) * (u.val.re / ‖u.val‖ ^ 2))) : ℝ) : ℂ) := by
    funext u
    rw [one_div_add_conj]
    push_cast
    ring
  rw [this, ← Complex.ofReal_tsum, tsum_mul_left]

/-- For `ξ s, ξ t ≠ 0`, `ξ'/ξ(s) + conj (ξ'/ξ(t)) = Σ_ρ m_ρ (1/(s−ρ) + conj (1/(t−ρ)))`. Proof path: the rung route
through Lagarias's criterion; the numerator of the rung kernel as a sum over the zeros. -/
theorem logDeriv_xi_add_conj {s t : ℂ} (hs : xi s ≠ 0) (ht : xi t ≠ 0) :
    logDeriv xi s + starRingEnd ℂ (logDeriv xi t) =
      ∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / (s - u.val) + starRingEnd ℂ (1 / (t - u.val))) := by
  obtain ⟨B, hB⟩ := logDeriv_xi_eq_add_tsum
  have hB0 := logDeriv_xi_zero_eq_const hB
  have hRe : B.re = -∑' u : XiZeros, (xiDivisor u.val : ℝ) * (u.val.re / ‖u.val‖ ^ 2) :=
    hB0 ▸ re_logDeriv_xi_zero
  have hBB : B + starRingEnd ℂ B =
      -∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val)) := by
    rw [Complex.add_conj, tsum_divisor_inv_add_conj, hRe]
    push_cast
    ring
  have key : ∀ u : XiZeros,
      (xiDivisor u.val : ℂ) * (1 / (s - u.val) + starRingEnd ℂ (1 / (t - u.val))) =
        (xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) +
          starRingEnd ℂ ((xiDivisor u.val : ℂ) * (1 / (t - u.val) + 1 / u.val)) -
          (xiDivisor u.val : ℂ) * (1 / u.val + starRingEnd ℂ (1 / u.val)) := by
    intro u
    rw [map_mul, map_add, map_intCast]
    ring
  rw [hB s hs, hB t ht, map_add, Complex.conj_tsum, tsum_congr key,
    Summable.tsum_sub ((summable_hadamard hs).add (summable_conj_hadamard ht)) summable_divisor_inv_add_conj,
    Summable.tsum_add (summable_hadamard hs) (summable_conj_hadamard ht)]
  linear_combination hBB

/-- The Cayley coordinates `√2 · ((a−1)/(a+1))ⁿ / (a+1)`. Proof path: the rung route through Lagarias's criterion; the
coordinates realising `1/(a + conj b)` for `Re a, Re b > 0` in the map at rung `D`. -/
def cay (a : ℂ) (n : ℕ) : ℂ := (Real.sqrt 2 : ℂ) * ((a - 1) / (a + 1)) ^ n / (a + 1)

/-- `Re a > 0` gives `a + 1 ≠ 0`. Proof path: the rung route through Lagarias's criterion; the denominators of the
Cayley coordinates. -/
theorem add_one_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) : a + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- `Re a > 0` gives `‖(a−1)/(a+1)‖ < 1`. Proof path: the rung route through Lagarias's criterion; convergence of the
Cayley coordinates. -/
theorem norm_cayley_lt_one {a : ℂ} (ha : 0 < a.re) : ‖(a - 1) / (a + 1)‖ < 1 := by
  have h1 : a + 1 ≠ 0 := add_one_ne_zero_of_re_pos ha
  rw [norm_div, div_lt_one (norm_pos_iff.mpr h1)]
  have h2 : ‖a - 1‖ ^ 2 < ‖a + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

/-- `‖cay a n‖² = 2/‖a+1‖² · (‖(a−1)/(a+1)‖²)ⁿ`. Proof path: the rung route through Lagarias's criterion; the
square-summability of the Cayley coordinates. -/
theorem norm_cay_sq (a : ℂ) (n : ℕ) :
    ‖cay a n‖ ^ 2 = 2 / ‖a + 1‖ ^ 2 * (‖(a - 1) / (a + 1)‖ ^ 2) ^ n := by
  unfold cay
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← pow_mul, ← pow_mul, mul_comm 2 n]
  ring

/-- For `Re a > 0`, `Σ_n ‖cay a n‖²` is summable. Proof path: the rung route through Lagarias's criterion; the Cayley
coordinates lie in `ℓ²`. -/
theorem summable_norm_cay_sq {a : ℂ} (ha : 0 < a.re) : Summable (fun n => ‖cay a n‖ ^ 2) := by
  simp_rw [norm_cay_sq]
  refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
  have := norm_cayley_lt_one ha
  nlinarith [norm_nonneg ((a - 1) / (a + 1))]

/-- For `Re a, Re b > 0`, `Σ_n cay a n · conj (cay b n) = 1/(a + conj b)`. Proof path: the rung route through
Lagarias's criterion; the Gram kernel of the Cayley coordinates, the denominator of the rung kernel. -/
theorem tsum_cay_mul_conj {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∑' n, cay a n * starRingEnd ℂ (cay b n) = 1 / (a + starRingEnd ℂ b) := by
  have ha1 : a + 1 ≠ 0 := add_one_ne_zero_of_re_pos ha
  have hb1 : starRingEnd ℂ b + 1 ≠ 0 := by
    apply add_one_ne_zero_of_re_pos
    simpa using hb
  have hab : a + starRingEnd ℂ b ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz := norm_cayley_lt_one ha
  have hw : ‖(starRingEnd ℂ b - 1) / (starRingEnd ℂ b + 1)‖ < 1 := by
    apply norm_cayley_lt_one
    simpa using hb
  have hzw : ‖(a - 1) / (a + 1) * ((starRingEnd ℂ b - 1) / (starRingEnd ℂ b + 1))‖ < 1 := by
    rw [norm_mul]
    calc _ < 1 * 1 := mul_lt_mul'' hz hw (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_mul 1
  have hne : 1 - (a - 1) / (a + 1) * ((starRingEnd ℂ b - 1) / (starRingEnd ℂ b + 1)) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hzw
    exact lt_irrefl _ hzw
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hterm : ∀ n, cay a n * starRingEnd ℂ (cay b n) =
      2 / ((a + 1) * (starRingEnd ℂ b + 1)) *
        ((a - 1) / (a + 1) * ((starRingEnd ℂ b - 1) / (starRingEnd ℂ b + 1))) ^ n := by
    intro n
    unfold cay
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_sub, map_add, map_one]
    rw [mul_pow, ← hsq]
    field_simp
  have h1zw : 1 - (a - 1) / (a + 1) * ((starRingEnd ℂ b - 1) / (starRingEnd ℂ b + 1)) =
      2 * (a + starRingEnd ℂ b) / ((a + 1) * (starRingEnd ℂ b + 1)) := by
    field_simp
    ring
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hzw, h1zw]
  field_simp

/-- The coordinates `rungVec θ s`: `√m_ρ/(s−ρ)` at `ρ`, and `√(2 m_ρ (θ − Re ρ))/(s−ρ) · cay (s−θ) n` at `(ρ, n)`.
Proof path: the rung route through Lagarias's criterion; with `θ = D/4`, the map at rung `D`, whose Gram kernel is the
rung kernel when every zero has real part at most `θ`. -/
def rungVec (θ : ℝ) (s : ℂ) : XiZeros ⊕ (XiZeros × ℕ) → ℂ :=
  Sum.elim (fun u => (Real.sqrt (xiDivisor u.val) : ℂ) / (s - u.val))
    (fun p => (Real.sqrt (2 * xiDivisor p.1.val * (θ - p.1.val.re)) : ℂ) / (s - p.1.val) *
      cay (s - θ) p.2)

/-- `0 ≤ m_ρ` for a zero `ρ` of `ξ`. Proof path: the rung route through Lagarias's criterion; the square roots of the
multiplicities in the map at rung `D`. -/
theorem xiDivisor_nonneg (u : XiZeros) : (0 : ℝ) ≤ xiDivisor u.val := by
  exact_mod_cast (zero_le_one.trans (xiDivisor_pos u.prop))

/-- If every zero has real part at most `θ` and `Re s > θ`, the coordinates `rungVec θ s` are in `ℓ²`. Proof path: the
rung route through Lagarias's criterion; the map at rung `D` lands in a Hilbert space. -/
theorem rungVec_memℓp {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {s : ℂ} (hs : θ < s.re) :
    Memℓp (rungVec θ s) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast]
  have ha : 0 < (s - (θ : ℂ)).re := by simp; linarith
  refine Summable.sum _ ?_ ?_
  · have : ((fun i => ‖rungVec θ s i‖ ^ 2) ∘ Sum.inl) =
        fun u : XiZeros => (xiDivisor u.val : ℝ) / ‖s - u.val‖ ^ 2 := by
      funext u
      simp only [Function.comp, rungVec, Sum.elim_inl]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (xiDivisor_nonneg u)]
    rw [this]
    exact xiZeros_summable_shift s
  · have : ((fun i => ‖rungVec θ s i‖ ^ 2) ∘ Sum.inr) =
        fun p : XiZeros × ℕ => (2 * xiDivisor p.1.val * (θ - p.1.val.re)) / ‖s - p.1.val‖ ^ 2 *
          ‖cay (s - θ) p.2‖ ^ 2 := by
      funext p
      simp only [Function.comp, rungVec, Sum.elim_inr]
      have h0 : (0 : ℝ) ≤ 2 * xiDivisor p.1.val * (θ - p.1.val.re) := by
        have := xiDivisor_nonneg p.1
        have := hθ p.1
        have : 0 ≤ θ - p.1.val.re := by linarith
        positivity
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        div_pow, Real.sq_sqrt h0]
    rw [this]
    have hf : Summable (fun u : XiZeros =>
        (2 * xiDivisor u.val * (θ - u.val.re)) / ‖s - u.val‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_)
        ((xiZeros_summable_shift s).mul_left (2 * θ))
      · have := xiDivisor_nonneg u
        have := hθ u
        have : 0 ≤ θ - u.val.re := by linarith
        positivity
      · have := xiDivisor_nonneg u
        have := (zero_re_bounds u).1
        have h3 : 0 ≤ (xiDivisor u.val : ℝ) / ‖s - u.val‖ ^ 2 := by positivity
        calc (2 * xiDivisor u.val * (θ - u.val.re)) / ‖s - u.val‖ ^ 2
            = (2 * (θ - u.val.re)) * ((xiDivisor u.val : ℝ) / ‖s - u.val‖ ^ 2) := by ring
          _ ≤ (2 * θ) * ((xiDivisor u.val : ℝ) / ‖s - u.val‖ ^ 2) := by gcongr; linarith
    have hf0 : 0 ≤ (fun u : XiZeros =>
        (2 * xiDivisor u.val * (θ - u.val.re)) / ‖s - u.val‖ ^ 2) := by
      intro u
      have := xiDivisor_nonneg u
      have := hθ u
      have : 0 ≤ θ - u.val.re := by linarith
      simp only [Pi.zero_apply]
      positivity
    have hg0 : 0 ≤ (fun n => ‖cay (s - θ) n‖ ^ 2) := by
      intro n
      simp only [Pi.zero_apply]
      positivity
    have key := Summable.mul_of_nonneg hf (summable_norm_cay_sq ha) hf0 hg0
    exact key

/-- If `ξ s ≠ 0` then `s − ρ ≠ 0` for every zero `ρ`. Proof path: the rung route through Lagarias's criterion; the
denominators of the coordinates of the map at rung `D`. -/
theorem sub_xiZero_ne_zero {s : ℂ} (hs : xi s ≠ 0) (u : XiZeros) : s - u.val ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  exact hs (h ▸ u.prop)

/-- For `ξ s, ξ t ≠ 0`, `s + conj t − 2θ ≠ 0` and a zero `ρ` with `Re ρ ≤ θ`: the `ρ`-term of the Gram kernel of
`rungVec θ`, its Cayley sum taken as `1/((s − θ) + conj (t − θ))`, is `m_ρ (1/(s−ρ) + conj (1/(t−ρ))) / (s + conj t − 2θ)`.
Proof path: the rung route through Lagarias's criterion; the termwise identity behind the map at rung `D`. -/
theorem rungVec_term {θ : ℝ} {s t : ℂ} (hxs : xi s ≠ 0) (hxt : xi t ≠ 0)
    (hP' : s + starRingEnd ℂ t - 2 * (θ : ℂ) ≠ 0) (u : XiZeros) (hu : u.val.re ≤ θ) :
    (Real.sqrt (xiDivisor u.val) : ℂ) / (s - u.val) *
        starRingEnd ℂ ((Real.sqrt (xiDivisor u.val) : ℂ) / (t - u.val)) +
      (Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) / (s - u.val) *
        starRingEnd ℂ ((Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) / (t - u.val)) *
        (1 / (s - (θ : ℂ) + starRingEnd ℂ (t - (θ : ℂ)))) =
      (xiDivisor u.val : ℂ) * (1 / (s - u.val) + starRingEnd ℂ (1 / (t - u.val))) /
        (s + starRingEnd ℂ t - 2 * (θ : ℂ)) := by
  have h1 := sub_xiZero_ne_zero hxs u
  have h2 : starRingEnd ℂ t - starRingEnd ℂ u.val ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero _).mpr (sub_xiZero_ne_zero hxt u)
  have hm := xiDivisor_nonneg u
  have hd : (0 : ℝ) ≤ 2 * xiDivisor u.val * (θ - u.val.re) := by
    have : 0 ≤ θ - u.val.re := by linarith
    positivity
  have hX : (Real.sqrt (xiDivisor u.val) : ℂ) * (Real.sqrt (xiDivisor u.val) : ℂ) =
      (xiDivisor u.val : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm]
    simp
  have hY : (Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) *
      (Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) =
      2 * (xiDivisor u.val : ℂ) * ((θ : ℂ) - (u.val.re : ℂ)) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd]
    push_cast
    ring
  have hρ : u.val + starRingEnd ℂ u.val = 2 * (u.val.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have hPP : s - (θ : ℂ) + (starRingEnd ℂ t - (θ : ℂ)) = s + starRingEnd ℂ t - 2 * (θ : ℂ) := by ring
  simp only [map_div₀, Complex.conj_ofReal, map_sub, map_one]
  rw [hPP]
  field_simp
  linear_combination (s + starRingEnd ℂ t - 2 * (θ : ℂ)) * hX + hY + (xiDivisor u.val : ℂ) * hρ

/-- If every zero has real part at most `θ`, `Re s, Re t > θ`, `ξ s, ξ t ≠ 0` and `Σ_i rungVec θ s i · conj (rungVec θ t i)`
is summable, then its sum is `(ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − 2θ)`. Proof path: the rung route through Lagarias's
criterion; the Gram kernel of the map at rung `D` is the rung kernel. -/
theorem tsum_rungVec {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {s t : ℂ} (hs : θ < s.re)
    (ht : θ < t.re) (hxs : xi s ≠ 0) (hxt : xi t ≠ 0)
    (hsum : Summable fun i => rungVec θ s i * starRingEnd ℂ (rungVec θ t i)) :
    ∑' i, rungVec θ s i * starRingEnd ℂ (rungVec θ t i) =
      (logDeriv xi s + starRingEnd ℂ (logDeriv xi t)) / (s + starRingEnd ℂ t - 2 * (θ : ℂ)) := by
  have ha : 0 < (s - (θ : ℂ)).re := by simp; linarith
  have hb : 0 < (t - (θ : ℂ)).re := by simp; linarith
  have hP' : s + starRingEnd ℂ t - 2 * (θ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hl := hsum.comp_injective Sum.inl_injective
  have hr := hsum.comp_injective Sum.inr_injective
  rw [Summable.tsum_sum hl hr]
  have hr' : Summable fun p : XiZeros × ℕ =>
      rungVec θ s (Sum.inr p) * starRingEnd ℂ (rungVec θ t (Sum.inr p)) := hr
  rw [Summable.tsum_prod hr']
  have hslice : ∀ u : XiZeros,
      ∑' n : ℕ, rungVec θ s (Sum.inr (u, n)) * starRingEnd ℂ (rungVec θ t (Sum.inr (u, n))) =
        (Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) / (s - u.val) *
          starRingEnd ℂ ((Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) / (t - u.val)) *
          (1 / (s - (θ : ℂ) + starRingEnd ℂ (t - (θ : ℂ)))) := by
    intro u
    simp only [rungVec, Sum.elim_inr]
    rw [← tsum_cay_mul_conj ha hb, ← tsum_mul_left]
    congr 1
    funext n
    rw [map_mul]
    ring
  have hGs := hr'.prod
  rw [funext hslice] at hGs
  have hl' : Summable fun u : XiZeros =>
      rungVec θ s (Sum.inl u) * starRingEnd ℂ (rungVec θ t (Sum.inl u)) := hl
  rw [tsum_congr hslice, ← Summable.tsum_add hl' hGs, logDeriv_xi_add_conj hxs hxt, ← tsum_div_const]
  refine tsum_congr fun u => ?_
  simp only [rungVec, Sum.elim_inl]
  exact rungVec_term hxs hxt hP' u (hθ u)

/-- If every zero of `ξ` has real part at most `D/4`, there is a map at rung `D`. Proof path: the rung route through
Lagarias's criterion; the converse of `zeroFree_of_rungMap`, so the map at rung `D` is equivalent to the zero-free region
`Re s > D/4`. -/
theorem rungMap_of_zeroFree {D : ℝ} (h : ∀ u : XiZeros, u.val.re ≤ D / 4) : RungMap D := by
  refine ⟨lp (fun _ : XiZeros ⊕ (XiZeros × ℕ) => ℂ) 2, inferInstance, inferInstance,
    fun s => if hs : D / 4 < s.re then (⟨rungVec (D / 4) s, rungVec_memℓp h hs⟩ : lp _ 2) else 0, ?_⟩
  intro s t hs ht hxs hxt
  beta_reduce
  rw [dif_pos hs, dif_pos ht, lp.inner_eq_tsum]
  have hsum := lp.summable_inner (𝕜 := ℂ)
    (⟨rungVec (D / 4) t, rungVec_memℓp h ht⟩ : lp (fun _ : XiZeros ⊕ (XiZeros × ℕ) => ℂ) 2)
    ⟨rungVec (D / 4) s, rungVec_memℓp h hs⟩
  simp only [RCLike.inner_apply] at hsum ⊢
  change Summable fun i => rungVec (D / 4) s i * starRingEnd ℂ (rungVec (D / 4) t i) at hsum
  change ∑' i, rungVec (D / 4) s i * starRingEnd ℂ (rungVec (D / 4) t i) = _
  rw [tsum_rungVec h hs ht hxs hxt hsum]
  unfold rungKernel
  congr 1
  push_cast
  ring

/-- There is a map at rung `4`. Proof path: the rung route through Lagarias's criterion; the top rung, from every zero
of `ξ` having real part below `1`. -/
theorem rungMap_four : RungMap 4 :=
  rungMap_of_zeroFree fun u => by
    have := (zero_re_bounds u).2
    norm_num
    linarith

/-- The Riemann hypothesis from `rungMap_all`. Proof path: the rung route through Lagarias's criterion; the door applied
to its input. -/
theorem riemannHypothesis_of_rungMap_all : _root_.RiemannHypothesis :=
  riemannHypothesis_of_rungMaps rungMap_all

/-! ## The operator doors -/

section OperatorDoor

/-- The Cayley variable `cayD θ s = (s − θ − 1)/(s − θ + 1)`.
Proof path: the rung route through Lagarias's criterion; the variable of the operator doors, which takes `Re s > θ` into the unit disc. -/
def cayD (θ : ℝ) (s : ℂ) : ℂ := (s - θ - 1) / (s - θ + 1)

/-- For `Re s > θ`, `s − θ + 1 ≠ 0`. Proof path: the rung route through Lagarias's criterion; the Cayley image of the half-plane is defined. -/
theorem cay_add_ne (θ : ℝ) {s : ℂ} (hs : θ < s.re) : s - θ + 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- For `Re s > θ`, the Cayley image `cayD θ s` lies in the open unit disc. Proof path: the rung route through Lagarias's criterion; the resolvents of the operator doors exist at every `s` with `Re s > θ`. -/
theorem norm_cay_lt_one (θ : ℝ) {s : ℂ} (hs : θ < s.re) : ‖cayD θ s‖ < 1 := by
  unfold cayD
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (cay_add_ne θ hs))]
  have h1 : ‖s - θ - 1‖ ^ 2 < ‖s - θ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- For `Re s > θ`, `1 − cayD θ s = 2/(s − θ + 1)`. Proof path: the rung route through Lagarias's criterion; the factor `1 − z` of the operator doors. -/
theorem one_sub_cay (θ : ℝ) {s : ℂ} (hs : θ < s.re) : 1 - cayD θ s = 2 / (s - θ + 1) := by
  unfold cayD; field_simp [cay_add_ne θ hs]; ring

/-- For `Re s, Re t > θ`, with `z = cayD θ s`, `w = cayD θ t`: `s + conj t − 2θ = 2(1 − z w̄)/((1 − z)(1 − w̄))`. Proof path: the rung route through Lagarias's criterion; turns the denominator of the rung kernel into the Szegő form on the disc. -/
theorem add_conj_eq (θ : ℝ) {s t : ℂ} (hs : θ < s.re) (ht : θ < t.re) :
    s + starRingEnd ℂ t - 2 * θ =
      2 * (1 - cayD θ s * starRingEnd ℂ (cayD θ t)) / ((1 - cayD θ s) * (1 - starRingEnd ℂ (cayD θ t))) := by
  have hs' := cay_add_ne θ hs
  have ht' : starRingEnd ℂ t - θ + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [one_sub_cay θ hs]
  have : 1 - starRingEnd ℂ (cayD θ t) = 2 / (starRingEnd ℂ t - θ + 1) := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, one_sub_cay θ ht]; simp [map_div₀, map_ofNat]
  rw [this]; unfold cayD; simp only [map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal]
  field_simp; ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For an isometry `W` and resolvent solutions `x − zWx = v`, `y − wWy = v`: `2⟪v, x⟫ + 2⟪y, v⟫ − 2⟪v, v⟫ = 2(1 − z w̄)⟪y, x⟫`. Proof path: the rung route through Lagarias's criterion; the resolvent identity of the isometry door. -/
theorem key_identity (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y)
    {v x y : E} {z w : ℂ} (hx : x - z • W x = v) (hy : y - w • W y = v) :
    2 * inner ℂ v x + 2 * inner ℂ y v - 2 * inner ℂ v v = 2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x := by
  subst hx
  have hy' : y - w • W y = x - z • W x := hy
  have e1 : inner ℂ (x - z • W x) x = inner ℂ (y - w • W y) x := by rw [hy']
  have e2 : inner ℂ (x - z • W x) (x - z • W x) = inner ℂ (y - w • W y) (x - z • W x) := by rw [hy']
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hW] at e1 e2 ⊢
  linear_combination 2 * e1 - 2 * e2

/-- For an isometry `W` of a complex Hilbert space and `‖z‖ < 1`, `x − zWx = v` has a solution (Neumann series). Proof path: the rung route through Lagarias's criterion; the resolvent of the isometry door. -/
theorem exists_resolvent (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y)
    {z : ℂ} (hz : ‖z‖ < 1) (v : E) : ∃ x : E, x - z • W x = v := by
  have hWn : ‖W‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have h := hW x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have : ‖W x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    rw [one_mul]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this)
  have hn : ‖z • W‖ < 1 := by
    calc ‖z • W‖ ≤ ‖z‖ * ‖W‖ := norm_smul_le _ _
      _ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by simpa using hz
  let u := Units.oneSub (z • W) hn
  refine ⟨(↑u⁻¹ : E →L[ℂ] E) v, ?_⟩
  have h1 : ((1 : E →L[ℂ] E) - z • W) * ↑u⁻¹ = 1 := by
    have := u.mul_inv; simpa [u, Units.oneSub] using this
  have := congrArg (fun T : E →L[ℂ] E => T v) h1
  simpa [sub_eq_add_neg] using this

/-- The isometry door: for an isometry `W` of a complex Hilbert space, `v` and real `c`, if
`ξ'/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` (that is, `⟪v, (1 + zW)(1 − zW)⁻¹ v⟫ + c·i`) for every `s` with `Re s > D/4`,
`ξ s ≠ 0`, and every `x` with `x − zWx = v`, `z = cayD (D/4) s`, then there is a map at rung `D`. Proof path: the rung
route through Lagarias's criterion; an isometry realising `ξ'/ξ` gives the map at rung `D`. -/
theorem rungMap_of_isometry {D : ℝ} (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y) (v : E) (c : ℝ)
    (hF : ∀ s : ℂ, D / 4 < s.re → xi s ≠ 0 → ∀ x : E, x - cayD (D / 4) s • W x = v →
      logDeriv xi s = 2 * inner ℂ v x - inner ℂ v v + c * I) : RungMap D := by
  classical
  refine ⟨E, inferInstance, inferInstance, fun s => if h : D / 4 < s.re then
    (1 - cayD (D / 4) s) • Classical.choose (exists_resolvent W hW (norm_cay_lt_one _ h) v) else 0, ?_⟩
  intro s t hs ht hxs hxt
  simp only [dif_pos hs, dif_pos ht]
  set x := Classical.choose (exists_resolvent W hW (norm_cay_lt_one _ hs) v)
  set y := Classical.choose (exists_resolvent W hW (norm_cay_lt_one _ ht) v)
  have hx : x - cayD (D / 4) s • W x = v := Classical.choose_spec (exists_resolvent W hW (norm_cay_lt_one _ hs) v)
  have hy : y - cayD (D / 4) t • W y = v := Classical.choose_spec (exists_resolvent W hW (norm_cay_lt_one _ ht) v)
  have hden := add_conj_eq (D / 4) hs ht
  set z := cayD (D / 4) s
  set w := cayD (D / 4) t
  have key := key_identity W hW hx hy
  have hz1 : 1 - z ≠ 0 := by rw [one_sub_cay _ hs]; exact div_ne_zero two_ne_zero (cay_add_ne _ hs)
  have hw1 : 1 - starRingEnd ℂ w ≠ 0 := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, map_ne_zero]
    rw [one_sub_cay _ ht]; exact div_ne_zero two_ne_zero (cay_add_ne _ ht)
  have hzw : 1 - z * starRingEnd ℂ w ≠ 0 := by
    intro h
    have h1 : ‖z * starRingEnd ℂ w‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_cay_lt_one _ hs) (norm_cay_lt_one _ ht).le
    have : z * starRingEnd ℂ w = 1 := by linear_combination -h
    rw [this, norm_one] at h1; exact lt_irrefl _ h1
  have hD : s + starRingEnd ℂ t - (D : ℂ) / 2 = s + starRingEnd ℂ t - 2 * ((D / 4 : ℝ) : ℂ) := by push_cast; ring
  unfold rungKernel
  rw [hF s hs hxs x hx, hF t ht hxt y hy, hD, hden, inner_smul_left, inner_smul_right]
  have hc : starRingEnd ℂ (2 * inner ℂ v y - inner ℂ v v + c * I) = 2 * inner ℂ y v - inner ℂ v v - c * I := by
    simp only [map_sub, map_add, map_mul, inner_conj_symm, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hc, map_sub, map_one]
  have hN : 2 * inner ℂ v x - inner ℂ v v + c * I + (2 * inner ℂ y v - inner ℂ v v - c * I) =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x := by linear_combination key
  rw [hN]
  have hzw' : 1 - starRingEnd ℂ w * z ≠ 0 := by rwa [mul_comm] at hzw
  field_simp


/-! ### The contraction door -/

omit [CompleteSpace E] in
/-- For a contraction `W` with defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`) and resolvent solutions
`x − zWx = v`, `y − wWy = v`: `2⟪v, x⟫ + 2⟪y, v⟫ − 2⟪v, v⟫ = 2(1 − z w̄)⟪y, x⟫ + 2 z w̄ ⟪Dw y, Dw x⟫`.
Proof path: the rung route through Lagarias's criterion; the resolvent identity of the contraction door. -/
theorem key_identity_contr (W Dw : E →L[ℂ] E) (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y))
    {v x y : E} {z w : ℂ} (hx : x - z • W x = v) (hy : y - w • W y = v) :
    2 * inner ℂ v x + 2 * inner ℂ y v - 2 * inner ℂ v v =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x + 2 * (z * starRingEnd ℂ w) * inner ℂ (Dw y) (Dw x) := by
  subst hx
  have hy' : y - w • W y = x - z • W x := hy
  have e1 : inner ℂ (x - z • W x) x = inner ℂ (y - w • W y) x := by rw [hy']
  have e2 : inner ℂ (x - z • W x) (x - z • W x) = inner ℂ (y - w • W y) (x - z • W x) := by rw [hy']
  have e3 := hD y x
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right] at e1 e2 ⊢
  linear_combination 2 * e1 - 2 * e2 - 2 * (z * starRingEnd ℂ w) * e3

omit [CompleteSpace E] in
/-- An operator `W` with a defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`) is a contraction, `‖W‖ ≤ 1`. Proof path: the rung route through Lagarias's criterion; the defect identity makes `W` a contraction, so the resolvents of the contraction door exist. -/
theorem norm_le_of_defect (W Dw : E →L[ℂ] E) (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y)) :
    ‖W‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := hD x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Dw x‖ ^ 2 = ‖x‖ ^ 2 - ‖W x‖ ^ 2 := by exact_mod_cast h
  have : ‖W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖Dw x‖]
  rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

/-- For a contraction `W` of a complex Hilbert space and `‖z‖ < 1`, `x − zWx = v` has a solution (Neumann series). Proof path: the rung route through Lagarias's criterion; the resolvent of the contraction door. -/
theorem exists_resolvent_contr (W : E →L[ℂ] E) (hW : ‖W‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) (v : E) :
    ∃ x : E, x - z • W x = v := by
  have hn : ‖z • W‖ < 1 := by
    calc ‖z • W‖ ≤ ‖z‖ * ‖W‖ := norm_smul_le _ _
      _ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by simpa using hz
  let u := Units.oneSub (z • W) hn
  refine ⟨(↑u⁻¹ : E →L[ℂ] E) v, ?_⟩
  have h1 : ((1 : E →L[ℂ] E) - z • W) * ↑u⁻¹ = 1 := by
    have := u.mul_inv; simpa [u, Units.oneSub] using this
  have := congrArg (fun T : E →L[ℂ] E => T v) h1
  simpa [sub_eq_add_neg] using this

/-- `doorVec z x dx`: `(1 − z) x` at index `0` and `(1 − z) zⁿ dx` at index `n ≥ 1`. Proof path: the rung route through
Lagarias's criterion; with `dx = Dw x`, the map `U s` of the contraction door. -/
def doorVec (z : ℂ) (x dx : E) (n : ℕ) : E := if n = 0 then (1 - z) • x else ((1 - z) * z ^ n) • dx

omit [CompleteSpace E] in
/-- For `‖z‖ < 1`, `doorVec z x dx` is square-summable. Proof path: the rung route through Lagarias's criterion; the vector of the contraction door lies in `ℓ²`. -/
theorem doorVec_memℓp {z : ℂ} (hz : ‖z‖ < 1) (x dx : E) : Memℓp (fun n => doorVec z x dx n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast]
  set A := ‖(1 - z) • x‖ ^ 2 + ‖1 - z‖ ^ 2 * ‖dx‖ ^ 2
  have hg : Summable (fun n : ℕ => A * (‖z‖ ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg z])).mul_left A
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [doorVec, pow_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · have : doorVec z x dx n = ((1 - z) * z ^ n) • dx := by simp [doorVec, hn.ne']
    rw [this, norm_smul, norm_mul, norm_pow]
    have e : (‖1 - z‖ * ‖z‖ ^ n * ‖dx‖) ^ 2 = ‖1 - z‖ ^ 2 * ‖dx‖ ^ 2 * (‖z‖ ^ 2) ^ n := by ring
    rw [e]
    have h0 : 0 ≤ (‖z‖ ^ 2) ^ n := by positivity
    have hA : ‖1 - z‖ ^ 2 * ‖dx‖ ^ 2 ≤ A := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right hA h0

/-- The contraction door: for `W` with defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`) on a complex Hilbert
space, `v` and real `c`, if
`ξ'/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` for every `s` with `Re s > D/4`, `ξ s ≠ 0`, and every `x` with `x − zWx = v`,
`z = cayD (D/4) s`, then there is a map at rung `D`. Proof path: the rung route through Lagarias's criterion; a
contraction realising `ξ'/ξ` gives the map at rung `D`. -/
theorem rungMap_of_contraction {D : ℝ} (W Dw : E →L[ℂ] E)
    (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y)) (v : E) (c : ℝ)
    (hF : ∀ s : ℂ, D / 4 < s.re → xi s ≠ 0 → ∀ x : E, x - cayD (D / 4) s • W x = v →
      logDeriv xi s = 2 * inner ℂ v x - inner ℂ v v + c * I) : RungMap D := by
  classical
  have hW := norm_le_of_defect W Dw hD
  refine ⟨lp (fun _ : ℕ => E) 2, inferInstance, inferInstance, fun s => if h : D / 4 < s.re then
    ⟨fun n => doorVec (cayD (D / 4) s) (Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ h) v))
      (Dw (Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ h) v))) n,
      doorVec_memℓp (norm_cay_lt_one _ h) _ _⟩ else 0, ?_⟩
  intro s t hs ht hxs hxt
  simp only [dif_pos hs, dif_pos ht]
  have hden := add_conj_eq (D / 4) hs ht
  have hx := Classical.choose_spec (exists_resolvent_contr W hW (norm_cay_lt_one _ hs) v)
  have hy := Classical.choose_spec (exists_resolvent_contr W hW (norm_cay_lt_one _ ht) v)
  set x := Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ hs) v)
  set y := Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ ht) v)
  set z := cayD (D / 4) s
  set w := cayD (D / 4) t
  have hzn := norm_cay_lt_one (D / 4) hs
  have hwn := norm_cay_lt_one (D / 4) ht
  have key := key_identity_contr W Dw hD hx hy
  rw [lp.inner_eq_tsum]
  have hsum := lp.summable_inner (𝕜 := ℂ)
    (⟨fun n => doorVec w y (Dw y) n, doorVec_memℓp hwn _ _⟩ : lp (fun _ : ℕ => E) 2)
    ⟨fun n => doorVec z x (Dw x) n, doorVec_memℓp hzn _ _⟩
  simp only at hsum ⊢
  rw [hsum.tsum_eq_zero_add]
  have hq : ‖starRingEnd ℂ w * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hwn hzn.le
  have htail : ∀ n : ℕ, inner ℂ (doorVec w y (Dw y) (n + 1)) (doorVec z x (Dw x) (n + 1)) =
      (starRingEnd ℂ (1 - w) * (1 - z) * inner ℂ (Dw y) (Dw x)) * ((starRingEnd ℂ w * z) * (starRingEnd ℂ w * z) ^ n) := by
    intro n
    simp only [doorVec, Nat.succ_ne_zero, if_false, inner_smul_left, inner_smul_right, map_mul, map_pow]
    ring
  simp_rw [htail]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  simp only [doorVec, if_true, inner_smul_left, inner_smul_right]
  have hD4 : s + starRingEnd ℂ t - (D : ℂ) / 2 = s + starRingEnd ℂ t - 2 * ((D / 4 : ℝ) : ℂ) := by push_cast; ring
  unfold rungKernel
  rw [hF s hs hxs x hx, hF t ht hxt y hy, hD4, hden]
  have hc : starRingEnd ℂ (2 * inner ℂ v y - inner ℂ v v + c * I) = 2 * inner ℂ y v - inner ℂ v v - c * I := by
    simp only [map_sub, map_add, map_mul, inner_conj_symm, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hc, map_sub, map_one]
  have hN : 2 * inner ℂ v x - inner ℂ v v + c * I + (2 * inner ℂ y v - inner ℂ v v - c * I) =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x + 2 * (z * starRingEnd ℂ w) * inner ℂ (Dw y) (Dw x) := by
    linear_combination key
  rw [hN]
  have hz1 : 1 - z ≠ 0 := by rw [one_sub_cay _ hs]; exact div_ne_zero two_ne_zero (cay_add_ne _ hs)
  have hw1 : 1 - starRingEnd ℂ w ≠ 0 := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, map_ne_zero]
    rw [one_sub_cay _ ht]; exact div_ne_zero two_ne_zero (cay_add_ne _ ht)
  have hzw : 1 - z * starRingEnd ℂ w ≠ 0 := by
    intro h
    have h1 : ‖z * starRingEnd ℂ w‖ < 1 := by rw [mul_comm]; exact hq
    have : z * starRingEnd ℂ w = 1 := by linear_combination -h
    rw [this, norm_one] at h1; exact lt_irrefl _ h1
  have hzw' : 1 - starRingEnd ℂ w * z ≠ 0 := by rwa [mul_comm] at hzw
  field_simp

end OperatorDoor

end RH.RungRoute

end

#print axioms RH.RungRoute.rungKernel_self
#print axioms RH.RungRoute.re_logDeriv_xi_nonneg_of_rungMap
#print axioms RH.RungRoute.zeroFree_of_rungMap
#print axioms RH.RungRoute.rungDefinite_of_rungMap
#print axioms RH.RungRoute.riemannHypothesis_of_rungMaps
#print axioms RH.RungRoute.riemannHypothesis_of_rungMap_all
#print axioms RH.RungRoute.rungMap_of_zeroFree
#print axioms RH.RungRoute.xi_zero_ne_zero
#print axioms RH.RungRoute.summable_divisor_two_re_div
#print axioms RH.RungRoute.one_div_add_conj
#print axioms RH.RungRoute.logDeriv_xi_zero_eq_const
#print axioms RH.RungRoute.re_logDeriv_xi_zero
#print axioms RH.RungRoute.summable_conj_hadamard
#print axioms RH.RungRoute.summable_divisor_inv_add_conj
#print axioms RH.RungRoute.tsum_divisor_inv_add_conj
#print axioms RH.RungRoute.logDeriv_xi_add_conj
#print axioms RH.RungRoute.add_one_ne_zero_of_re_pos
#print axioms RH.RungRoute.norm_cayley_lt_one
#print axioms RH.RungRoute.norm_cay_sq
#print axioms RH.RungRoute.summable_norm_cay_sq
#print axioms RH.RungRoute.tsum_cay_mul_conj
#print axioms RH.RungRoute.xiDivisor_nonneg
#print axioms RH.RungRoute.rungVec_memℓp
#print axioms RH.RungRoute.sub_xiZero_ne_zero
#print axioms RH.RungRoute.rungVec_term
#print axioms RH.RungRoute.tsum_rungVec
#print axioms RH.RungRoute.rungMap_four
#print axioms RH.RungRoute.norm_cay_lt_one
#print axioms RH.RungRoute.add_conj_eq
#print axioms RH.RungRoute.key_identity
#print axioms RH.RungRoute.exists_resolvent
#print axioms RH.RungRoute.key_identity_contr
#print axioms RH.RungRoute.norm_le_of_defect
#print axioms RH.RungRoute.exists_resolvent_contr
#print axioms RH.RungRoute.doorVec_memℓp
#print axioms RH.RungRoute.rungMap_of_isometry
#print axioms RH.RungRoute.rungMap_of_contraction
