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
of the midpoint into `E` whose Gram kernel is the rung kernel
`K_D(s, t) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − D/2)`.
On the diagonal `K_D(s, s) = Re ξ'/ξ(s) / (Re s − D/4)`, so a realisation makes `Re ξ'/ξ ≥ 0` right of the midpoint;
the sealed Lagarias criterion and `rungs_iff_zeroFree` then give the rungs above `D` and, over all rungs, RH.
`rungMap_all` is the input of the route; `rungMap_of_zeroFree` is the converse of `zeroFree_of_rungMap`, so that the
map at rung `D` is equivalent to the zero-free region `Re s > D/4`.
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
through Lagarias's criterion; the positivity the realisation gives right of the midpoint. -/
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

/-- `‖cay a n‖² = 2/‖a+1‖² · (‖(a−1)/(a+1)‖²)ⁿ`. Proof path: the rung route through Lagarias's criterion; square-
summability of the Cayley coordinates. -/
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

/-- The coordinates of the map at rung `D` with `θ = D/4`: `√m_ρ/(s−ρ)` at `ρ`, and `√(2 m_ρ (θ − Re ρ))/(s−ρ) · cay
(s−θ) n` at `(ρ, n)`. Proof path: the rung route through Lagarias's criterion; the map whose Gram kernel is the rung
kernel when every zero has real part at most `θ`. -/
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

/-- The `ρ`-term of the Gram kernel of `rungVec` is `m_ρ (1/(s−ρ) + conj (1/(t−ρ))) / (s + conj t − 2θ)`. Proof path:
the rung route through Lagarias's criterion; the termwise identity behind the map at rung `D`. -/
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

/-- If every zero has real part at most `θ`, `Re s, Re t > θ` and `ξ s, ξ t ≠ 0`, then `Σ_i rungVec θ s i · conj
(rungVec θ t i) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − 2θ)`. Proof path: the rung route through Lagarias's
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
