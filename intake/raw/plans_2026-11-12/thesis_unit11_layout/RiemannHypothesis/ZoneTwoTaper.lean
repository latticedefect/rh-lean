import RiemannHypothesis.TaperAssembly
import RiemannHypothesis.AnnihilatorTail
import RiemannHypothesis.Assembly

/-!
# ZoneTwoTaper — Zone 2 of the annihilator knife, rebuilt on the taper carrier

**H3f (2026-08-30, "ZONE 2 REBUILT ON THE TAPER CARRIER").** This file closes
`AnnihilatorAssembly.lean`'s single named `sorry` (`exists_window_weilForm_neg_annihilator`,
the goal `t + r < 0`). It is built around the two facts `TaperAssembly.lean` established:

* **THE WALL** (`TaperAssembly.margin_ceiling_lt_strip_cap` + `tendsto_exp_div_exp_atTop`):
  any comparison that reaches the far zeros through `norm_mellinWindow_le_integral_abs_mul_exp`
  — i.e. that replaces `‖∫ g·e^{(ρ−½)w}‖` by `∫|g|·e^{cw}` — pays `exp(c²/(4a))` with `c` the
  COMPETING zero's drift, capped only by the strip-universal `|c| < ½`. Squared, that is
  `exp(1/(8a))`, and `σ₀²/2 < 1/8` at EVERY `ρ₀`: the margin's own ceiling loses at every
  width. The two Leibniz legs ADD, so annulus smallness cannot pay the main leg.
* **THE LIVE ROUTE** (`TaperAssembly.norm_mellinWindow_cosGaussWin_le_of_far`): the
  resonance-suppressed envelope `‖M(cosGaussWin a μ) ρ‖ ≤ 2√(π/a)·exp(((ρ.re−½)² − R²)/(4a))`
  for zeros at distance `≥ R` from the tuned height `μ`.

**How the wall is side-stepped rather than attacked (Part 5).** The `L¹`/`mainConst` leg is
still used — but exactly ONCE, paired with a single factor of the resonance-suppressed
envelope, never squared:
`‖M‖² ≤ ‖M‖ · farSup ≤ (mainConst/‖ρ−½‖^{2m}) · farSup`. At `R = 7/8` (the radius the
annihilated band of radius `1` leaves after the detuning `|δ| ≤ 1/8`) the envelope's rate is
`exp(−(33/256)/a)` and the `2m`-fold decay's ceiling is `exp(1/(16a)) = exp((16/256)/a)`, so
the product decays at `exp(−(17/256)/a)` (`farConst_le_rate`, `tendsto_farConst`). The height
split is at the FIXED height `|γ'| = 1` — no `a`-dependent dial — because below it the
annihilator polynomial is bounded outright and above it `‖ρ−½‖² ≥ (1+γ'²)/2`.

**The one genuinely new analytic input (Part 2).** `TaperDrift.cgCoeff a μ j` (the Hermite
ladder's coefficient `ℓ¹`-norm) is a formula but an unevaluated one, and item (v)'s comparison
needs its behaviour as `a → 0⁺`. `cgCoeff_le` proves `cgCoeff a μ j ≤ (2|a| + j + 1 + |μ|)^j`
from the ladder recursion (`X`-shift preserves the coefficient norm, `derivative` multiplies it
by at most the degree, `C μ` scales it by `|μ|`) — BOUNDED as `a → 0⁺`, which is all that is
needed, and the reason `mainConst`'s rate is finally on the page (`drift_le_majorant`).

**The quantifier order, fixed at the source (Part 1/Part 9).**
`weilForm_neg_of_annihilated_near_of_dominated_far` takes the window as an INPUT and the
comparison as a HYPOTHESIS, so the window is chosen AFTER the comparison — the defect
`TaperAssembly.lean`'s residue (1) named ("as a statement about an ARBITRARY window with a
negative `ρ₀`-term, `t + r < 0` is FALSE").

## Rebuild-rule audit (SHOWN)

Corpus (`SpherePacking/`) searched under MATHEMATICAL names before anything was written:
`tsum`, `Summable`, `Summable.of_nonneg_of_le`, `tsum_le_tsum`, `tsum_add`,
`Summable.tsum_eq_add_tsum_ite`, series head/tail decomposition, geometric tail bound,
`Polynomial.coeff`, `Polynomial.derivative`, coefficient `ℓ¹` norm, Gaussian, completing the
square, `iteratedDeriv`, Mellin. Files read for this dispatch:
`SpherePacking/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/SeriesSplit.lean`,
`SpherePacking/Dim24/Inequalities/AppendixA/GeometricTailBounds.lean`.

* `…/BLeadingNumLowerBound/SeriesSplit.lean` (`qhead`/`qtail`/`qseries_eq_qhead_add_qtail`,
  over `Mathlib`'s `Summable.sum_add_tsum_nat_add`) and `…/AppendixA/GeometricTailBounds.lean`
  (`tsum_powGeomTerm_tail_le`, `tsum_powGeomTerm_tail_le_two_mul`) are the corpus's series
  head/tail-with-tail-bound reduction. They are ℕ-INDEXED head/tail splits; the split needed
  here is by a PREDICATE (near/far) over the arbitrary countable index type `XiZeros`, for
  which the corpus carries nothing. **The reduction Part 1 stands on is therefore this tree's
  own `RiemannHypothesis/AnnihilatorTail.lean` Stage 7** (`Summable.of_nonneg_of_le` +
  `Summable.tsum_le_tsum` + `tsum_mul_left` against
  `Hadamard.xiZeros_summable_divisor_inv_sq`), whose indicator-vs-`K·W ρ` shape is reproduced
  here factor for factor.
* `SpherePacking/ForMathlib/ExpBounds.lean:16` (`exists_bound_pow_mul_exp_neg_mul`) and
  `SpherePacking/Dim24/Uniqueness/Input/Roots.lean:114`
  (`tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero`) are the corpus reductions for the
  polynomial-beaten-by-exponential facts; both are already recorded and consumed by
  `TaperDriftBound.lean` / `TaperAssembly.lean`, and this file consumes them THROUGH
  `TaperAssembly.tendsto_annulusRate_atZero` rather than re-deriving them.
* No corpus file carries a Hermite-ladder coefficient bound, a Mellin-multiplier identity for
  a compactly supported window, or a resonance-suppressed transform envelope; the corpus's
  Fourier-side machinery is Poisson-summation-and-Schwartz, not Mellin-on-windows (the same
  absence `TaperAssembly.lean`'s own audit records).

Project reductions consumed (all sorry-free): `Annihilator` (`annihilatorOp`,
`isWindow_annihilatorOp`, `mellinWindow_annihilatorOp`), `AnnihilatorTail`
(`annihilatorPoly`, `annihilatorPolyBound(_sq_le)`, `annihilatorPolyBoundConst`,
`zeroTransform_annihilator_dressed_bound`), `TaperAssembly`
(`norm_mellinWindow_cosGaussWin_le_of_far`, `norm_mellinWindow_taperWindow_mul_pow_le`,
`annulusConst_le_at_inv_dial`, `tendsto_annulusRate_atZero`), `TaperDriftBound`
(`mainConst`, `annulusConst`, `cgCoeff`, `taper_iteratedDeriv_uniform_bound`), `TaperWindow`
(`taperWindow`, `isWindow_taperWindow`, `taperδ`), `CosGaussLadder` (`hermiteLadder`,
`hermiteLadder_natDegree_le`), `TaperMarginRadius`
(`mellinWindow_detunedWindow_error_bound_at_radius_taper`, `marginErrorBoundAt_inv_eq_taper`),
`KnifeT7Margin` (`marginP`/`marginE0`/`marginEplus`,
`mellinWindow_cosGaussWin_margin_and_bounds` — CARRIER-FREE, reused verbatim),
`KnifeT7MarginRadius` (`windowLevelAt`, `marginErrorBoundAt`, `lt_inv_of_abs_shift_lt_two`,
`one_lt_windowLevelAt_inv`), `KnifeConstruction` (`cosGaussWin`, `detuning`, `resFreq`,
`tunedWidth`, `xiZero_shift_sq_lt_quarter`, `xiDivisor_pos_of_zero`,
`zeroTransform_orbit_partner_re_eq`), `KnifeT34` (`orbitSet`, `zeroTransform_re_eq_of_conj`,
`zeroTransform_re_eq_of_reflect`), `Assembly` (`explicit_formula_windows_weighted`),
`Hadamard` (`xiZeros_summable_divisor_inv_sq`, `xiDivisor_nonneg`).

No axioms beyond the tree's standard trio; no `native_decide`; no `sorry`. `AnnihilatorTail`,
`TaperAssembly`, `KnifeT7Margin`, `KnifeConstruction`, `KnifeT34` are untouched (read-only).
-/

namespace RiemannHypothesis.ZoneTwoTaper

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi
open RiemannHypothesis.Annihilator RiemannHypothesis.AnnihilatorTail

/-! ## Part 1 — the assembly skeleton -/

/-- The zero-side summable weight `m_ρ / ‖ρ‖²`. -/
noncomputable def zeroWeight (ρ' : XiZeros) : ℝ := (xiDivisor ρ'.val : ℝ) / ‖ρ'.val‖ ^ 2

theorem zeroWeight_nonneg (ρ' : XiZeros) : 0 ≤ zeroWeight ρ' :=
  div_nonneg (xiDivisor_nonneg ρ'.val) (sq_nonneg _)

theorem summable_zeroWeight : Summable zeroWeight := xiZeros_summable_divisor_inv_sq

/-- `Re (zeroTransform G ·)` is CONSTANT on the four-point Klein orbit. -/
theorem zeroTransform_re_eq_of_mem_orbitSet (G : ℝ → ℝ) (ρ₀' ρ' : XiZeros)
    (h : ρ' ∈ orbitSet ρ₀') :
    (zeroTransform G ρ'.val).re = (zeroTransform G ρ₀'.val).re := by
  simp only [orbitSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h
  · rw [h]
  · rw [h, orbitPartner_val]; exact zeroTransform_orbit_partner_re_eq G ρ₀'.val
  · rw [h, xiZerosConj_val]; exact zeroTransform_re_eq_of_conj G ρ₀'.val
  · rw [h, orbitReflect_val]; exact zeroTransform_re_eq_of_reflect G ρ₀'.val

/-- **THE ASSEMBLY.** -/
theorem weilForm_neg_of_annihilated_near_of_dominated_far
    (x : ℝ) (hx : 1 < x) (G : ℝ → ℝ) (hG : IsWindow x G) (ρ₀' : XiZeros)
    (nearSet : Set XiZeros)
    (hneg : (zeroTransform G ρ₀'.val).re < 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∈ nearSet → ρ' ∉ orbitSet ρ₀' → mellinWindow G ρ'.val = 0)
    (Kfar : ℝ) (hKfar : 0 ≤ Kfar)
    (hfar : ∀ ρ' : XiZeros, ρ' ∉ nearSet →
      |(xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re| ≤ Kfar * zeroWeight ρ')
    (hdom : Kfar * (∑' ρ' : XiZeros, zeroWeight ρ')
      < -((xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re)) :
    weilForm x G < 0 := by
  classical
  obtain ⟨hsummable, heq⟩ := Assembly.explicit_formula_windows_weighted x hx G hG
  have hsplit := hsummable.tsum_eq_add_tsum_ite ρ₀'
  set t : ℝ := (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re with htdef
  set f : XiZeros → ℝ := fun ρ' =>
    if ρ' = ρ₀' then (0 : ℝ) else (xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re with hfdef
  have hsum2 : Summable f := by
    have h := hsummable.update ρ₀' (0 : ℝ)
    refine h.congr fun ρ' => ?_
    rw [Function.update_apply]
  have hle : ∀ ρ' : XiZeros, f ρ' ≤ Kfar * zeroWeight ρ' := by
    intro ρ'
    have hw : 0 ≤ Kfar * zeroWeight ρ' := mul_nonneg hKfar (zeroWeight_nonneg ρ')
    by_cases hρ : ρ' = ρ₀'
    · simp only [hfdef, if_pos hρ]; exact hw
    · simp only [hfdef, if_neg hρ]
      by_cases hnear : ρ' ∈ nearSet
      · by_cases horbit : ρ' ∈ orbitSet ρ₀'
        · -- orbit point other than ρ₀' : its term is strictly negative
          have hre := zeroTransform_re_eq_of_mem_orbitSet G ρ₀' ρ' horbit
          have hxd : (0 : ℝ) ≤ (xiDivisor ρ'.val : ℝ) := xiDivisor_nonneg ρ'.val
          have : (xiDivisor ρ'.val : ℝ) * (zeroTransform G ρ'.val).re ≤ 0 := by
            rw [hre]
            exact mul_nonpos_of_nonneg_of_nonpos hxd hneg.le
          linarith
        · -- annihilated: the term is exactly zero
          have h0 : zeroTransform G ρ'.val = 0 := by
            rw [zeroTransform_sq x G hG ρ'.val, hann ρ' hnear horbit]
            ring
          rw [h0]
          simpa using hw
      · exact le_trans (le_abs_self _) (hfar ρ' hnear)
  have hr : (∑' ρ' : XiZeros, f ρ') ≤ Kfar * ∑' ρ' : XiZeros, zeroWeight ρ' := by
    have := Summable.tsum_le_tsum hle hsum2 (summable_zeroWeight.mul_left Kfar)
    rwa [tsum_mul_left] at this
  have hweil : weilForm x G = t + ∑' ρ' : XiZeros, f ρ' := by
    rw [heq, hsplit]
  rw [hweil]
  linarith [hr, hdom]


/-! ## Part 2 — the Hermite ladder's coefficient sum, bounded EXPLICITLY

`TaperDrift.cgCoeff a μ j` is the coefficient `ℓ¹`-norm of `CosGaussLadder.hermiteLadder a μ j`
— a formula, but an unevaluated one, and item (v)'s comparison needs its behaviour as
`a → 0⁺`. The ladder recursion `P_{j+1} = −2a·X·P_j + P_j' + μ·Q_j`,
`Q_{j+1} = −2a·X·Q_j − μ·P_j + Q_j'` multiplies the coefficient norm by at most
`2a + (j+1) + |μ|` at each rung (the `X`-shift preserves it, the derivative multiplies it by at
most the degree, the `C μ` factor scales it by `|μ|`), giving the closed bound
`cgCoeff a μ j ≤ (2a + j + |μ|)^j`: BOUNDED as `a → 0⁺`, which is all item (v) needs. -/

/-- The coefficient `ℓ¹`-norm of a polynomial, truncated at degree `N`. -/
noncomputable def cnorm (N : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), |P.coeff i|

theorem cnorm_nonneg (N : ℕ) (P : Polynomial ℝ) : 0 ≤ cnorm N P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cnorm_add_le (N : ℕ) (P Q : Polynomial ℝ) :
    cnorm N (P + Q) ≤ cnorm N P + cnorm N Q := by
  unfold cnorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

theorem cnorm_sub_le (N : ℕ) (P Q : Polynomial ℝ) :
    cnorm N (P - Q) ≤ cnorm N P + cnorm N Q := by
  unfold cnorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_sub]
  exact abs_sub _ _

theorem cnorm_C_mul (N : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    cnorm N (Polynomial.C c * P) = |c| * cnorm N P := by
  unfold cnorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

theorem cnorm_X_mul (N : ℕ) (P : Polynomial ℝ) :
    cnorm (N + 1) (Polynomial.X * P) = cnorm N P := by
  unfold cnorm
  rw [Finset.sum_range_succ']
  have h0 : (Polynomial.X * P).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  rw [h0, abs_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_X_mul]

theorem cnorm_mono (P : Polynomial ℝ) {N M : ℕ} (h : N ≤ M) : cnorm N P ≤ cnorm M P := by
  have hsub : Finset.range (N + 1) ⊆ Finset.range (M + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

theorem cnorm_eq_of_natDegree_le {P : Polynomial ℝ} {N M : ℕ} (hN : P.natDegree ≤ N)
    (h : N ≤ M) : cnorm M P = cnorm N P := by
  have hsub : Finset.range (N + 1) ⊆ Finset.range (M + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  refine (Finset.sum_subset hsub ?_).symm
  intro i _ hi
  have hlt : N < i := by
    by_contra hcon
    exact hi (Finset.mem_range.mpr (by omega))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hN hlt), abs_zero]

theorem cnorm_derivative_le (N : ℕ) (P : Polynomial ℝ) :
    cnorm N (Polynomial.derivative P) ≤ ((N : ℝ) + 1) * cnorm (N + 1) P := by
  have hstep : cnorm N (Polynomial.derivative P)
      ≤ ∑ i ∈ Finset.range (N + 1), ((N : ℝ) + 1) * |P.coeff (i + 1)| := by
    unfold cnorm
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Polynomial.coeff_derivative, abs_mul]
    have hile : i ≤ N := by have := Finset.mem_range.mp hi; omega
    have hi' : (i : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      have hc : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hile
      linarith
    have habs : |((i : ℝ) + 1)| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    calc |P.coeff (i + 1)| * |((i : ℕ) : ℝ) + 1| = |P.coeff (i + 1)| * ((i : ℝ) + 1) := by
          rw [habs]
      _ ≤ |P.coeff (i + 1)| * ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hi' (abs_nonneg _)
      _ = ((N : ℝ) + 1) * |P.coeff (i + 1)| := by ring
  have hsum : ∑ i ∈ Finset.range (N + 1), ((N : ℝ) + 1) * |P.coeff (i + 1)|
      ≤ ((N : ℝ) + 1) * cnorm (N + 1) P := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold cnorm
    rw [Finset.sum_range_succ' (fun i => |P.coeff i|) (N + 1)]
    have : (0 : ℝ) ≤ |P.coeff 0| := abs_nonneg _
    linarith [this]
  linarith [hstep, hsum]

/-- `cgCoeff` IS the ladder's pair of truncated coefficient norms. -/
theorem cgCoeff_eq (a μ : ℝ) (j : ℕ) :
    TaperDrift.cgCoeff a μ j
      = cnorm j (hermiteLadder a μ j).1 + cnorm j (hermiteLadder a μ j).2 := rfl

/-- **One rung of the coefficient-norm recursion.** -/
theorem cgCoeff_succ_le (a μ : ℝ) (j : ℕ) :
    TaperDrift.cgCoeff a μ (j + 1) ≤ (2 * |a| + (j : ℝ) + 2 + |μ|) * TaperDrift.cgCoeff a μ j := by
  obtain ⟨hPdeg, hQdeg⟩ := hermiteLadder_natDegree_le a μ j
  set P : Polynomial ℝ := (hermiteLadder a μ j).1 with hPdef
  set Q : Polynomial ℝ := (hermiteLadder a μ j).2 with hQdef
  have hP1 : (hermiteLadder a μ (j + 1)).1
      = Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
        + Polynomial.C μ * Q := rfl
  have hQ1 : (hermiteLadder a μ (j + 1)).2
      = Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
        + Polynomial.derivative Q := rfl
  -- the three atomic estimates, for an arbitrary polynomial of degree ≤ j
  have hX : ∀ S : Polynomial ℝ,
      cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * S) = 2 * |a| * cnorm j S := by
    intro S
    rw [mul_assoc, cnorm_C_mul, cnorm_X_mul]
    rw [show |(-2 : ℝ) * a| = 2 * |a| by rw [abs_mul]; norm_num]
  have hD : ∀ S : Polynomial ℝ, S.natDegree ≤ j →
      cnorm (j + 1) (Polynomial.derivative S) ≤ ((j : ℝ) + 2) * cnorm j S := by
    intro S hS
    have h1 := cnorm_derivative_le (j + 1) S
    have h2 : cnorm (j + 1 + 1) S = cnorm j S :=
      cnorm_eq_of_natDegree_le hS (by omega)
    rw [h2] at h1
    have h3 : ((j : ℕ) + 1 : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    calc cnorm (j + 1) (Polynomial.derivative S)
        ≤ (((j : ℕ) + 1 : ℝ) + 1) * cnorm j S := by exact_mod_cast h1
      _ = ((j : ℝ) + 2) * cnorm j S := by rw [h3]
  have hC : ∀ S : Polynomial ℝ, S.natDegree ≤ j →
      cnorm (j + 1) (Polynomial.C μ * S) = |μ| * cnorm j S := by
    intro S hS
    rw [cnorm_C_mul, cnorm_eq_of_natDegree_le hS (by omega : j ≤ j + 1)]
  have hPnn : 0 ≤ cnorm j P := cnorm_nonneg _ _
  have hQnn : 0 ≤ cnorm j Q := cnorm_nonneg _ _
  have hfirst : cnorm (j + 1) (hermiteLadder a μ (j + 1)).1
      ≤ 2 * |a| * cnorm j P + ((j : ℝ) + 2) * cnorm j P + |μ| * cnorm j Q := by
    rw [hP1]
    calc cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P
          + Polynomial.C μ * Q)
        ≤ cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P + Polynomial.derivative P)
            + cnorm (j + 1) (Polynomial.C μ * Q) := cnorm_add_le _ _ _
      _ ≤ (cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P)
            + cnorm (j + 1) (Polynomial.derivative P))
            + cnorm (j + 1) (Polynomial.C μ * Q) := by
          have := cnorm_add_le (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * P)
            (Polynomial.derivative P)
          linarith
      _ ≤ 2 * |a| * cnorm j P + ((j : ℝ) + 2) * cnorm j P + |μ| * cnorm j Q := by
          rw [hX P, hC Q hQdeg]
          linarith [hD P hPdeg]
  have hsecond : cnorm (j + 1) (hermiteLadder a μ (j + 1)).2
      ≤ 2 * |a| * cnorm j Q + ((j : ℝ) + 2) * cnorm j Q + |μ| * cnorm j P := by
    rw [hQ1]
    calc cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P
          + Polynomial.derivative Q)
        ≤ cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q - Polynomial.C μ * P)
            + cnorm (j + 1) (Polynomial.derivative Q) := cnorm_add_le _ _ _
      _ ≤ (cnorm (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q)
            + cnorm (j + 1) (Polynomial.C μ * P))
            + cnorm (j + 1) (Polynomial.derivative Q) := by
          have := cnorm_sub_le (j + 1) (Polynomial.C (-2 * a) * Polynomial.X * Q)
            (Polynomial.C μ * P)
          linarith
      _ ≤ 2 * |a| * cnorm j Q + ((j : ℝ) + 2) * cnorm j Q + |μ| * cnorm j P := by
          rw [hX Q, hC P hPdeg]
          linarith [hD Q hQdeg]
  rw [cgCoeff_eq, cgCoeff_eq]
  have habs : (0 : ℝ) ≤ |a| := abs_nonneg a
  have habsμ : (0 : ℝ) ≤ |μ| := abs_nonneg μ
  nlinarith [hfirst, hsecond, hPnn, hQnn]

/-- **THE LADDER COEFFICIENT BOUND** — `cgCoeff a μ j ≤ (2|a| + j + 1 + |μ|)^j`, in particular
BOUNDED as `a → 0⁺` at fixed order `j` and bounded `μ`. -/
theorem cgCoeff_le (a μ : ℝ) : ∀ j : ℕ,
    TaperDrift.cgCoeff a μ j ≤ (2 * |a| + (j : ℝ) + 1 + |μ|) ^ j
  | 0 => by
      have h : TaperDrift.cgCoeff a μ 0 = 1 := by
        rw [cgCoeff_eq]
        show (∑ i ∈ Finset.range 1, |(1 : Polynomial ℝ).coeff i|)
          + ∑ i ∈ Finset.range 1, |(0 : Polynomial ℝ).coeff i| = 1
        simp
      rw [h]; norm_num
  | j + 1 => by
      push_cast
      have hstep := cgCoeff_succ_le a μ j
      have hIH := cgCoeff_le a μ j
      have hbase : (0 : ℝ) ≤ 2 * |a| + (j : ℝ) + 1 + |μ| := by
        have := abs_nonneg a; have := abs_nonneg μ; positivity
      have hgrow : (2 * |a| + (j : ℝ) + 1 + |μ|) ^ j
          ≤ (2 * |a| + ((j : ℝ) + 1) + 1 + |μ|) ^ j := by
        refine pow_le_pow_left₀ hbase ?_ j
        linarith
      have hfac : (0 : ℝ) ≤ 2 * |a| + (j : ℝ) + 2 + |μ| := by linarith
      calc TaperDrift.cgCoeff a μ (j + 1)
          ≤ (2 * |a| + (j : ℝ) + 2 + |μ|) * TaperDrift.cgCoeff a μ j := hstep
        _ ≤ (2 * |a| + (j : ℝ) + 2 + |μ|)
              * (2 * |a| + ((j : ℝ) + 1) + 1 + |μ|) ^ j :=
            mul_le_mul_of_nonneg_left (le_trans hIH hgrow) hfac
        _ = (2 * |a| + ((j : ℝ) + 1) + 1 + |μ|) ^ (j + 1) := by
            rw [pow_succ]
            ring

/-! ## Part 3 — the far-zero envelope on the taper carrier, resonance KEPT

`TaperAssembly.norm_mellinWindow_cosGaussWin_le_of_far` supplies the resonance-suppressed
envelope for the IDEAL (uncut) resonant Gaussian; `TaperMarginRadius.
mellinWindow_detunedWindow_error_bound_at_radius_taper` at the `n := 1/a` dial supplies the
cutoff error, UNIFORMLY over the whole critical strip (its hypothesis `|σ|/(2a) < n` holds for
every zero of `ξ` at `n = 1/a`, by `lt_inv_of_abs_shift_lt_two`). Their sum is the far-zero sup
`farSup a R`, exponentially small in `1/a` as soon as `R² > 1/4`. -/

/-- The far-zero sup bound at radius `R`: resonance suppression plus the dial's cutoff error. -/
noncomputable def farSup (a R : ℝ) : ℝ :=
  2 * Real.sqrt (Real.pi / a) * Real.exp ((1 / 4 - R ^ 2) / (4 * a))
    + (4 / 3) * Real.exp (-(1 / (2 * a)))

theorem farSup_nonneg (a R : ℝ) : 0 ≤ farSup a R := by
  unfold farSup
  have h1 : (0:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
  have h2 := (Real.exp_pos ((1 / 4 - R ^ 2) / (4 * a))).le
  have h3 := (Real.exp_pos (-(1 / (2 * a)))).le
  nlinarith

/-- **The far-zero envelope for the TAPER window.** -/
theorem norm_mellinWindow_taperWindow_le_farSup (a : ℝ) (ha : 0 < a) (μ R : ℝ) (hR0 : 0 ≤ R)
    (ρ : ℂ) (hstrip : (ρ.re - 1 / 2) ^ 2 < 1 / 4)
    (hR1 : R ≤ |ρ.im + μ|) (hR2 : R ≤ |ρ.im - μ|) :
    ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)) ρ‖
      ≤ farSup a R := by
  have habs : |ρ.re - 1 / 2| < 1 / 2 := by
    have h : (ρ.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
    exact abs_lt_of_sq_lt_sq h (by norm_num)
  have h4a : (0 : ℝ) < 4 * a := by linarith
  -- the ideal leg, resonance kept
  have hcg0 := TaperAssembly.norm_mellinWindow_cosGaussWin_le_of_far a ha μ ρ R hR0 hR1 hR2
  have hmono : Real.exp (((ρ.re - 1 / 2) ^ 2 - R ^ 2) / (4 * a))
      ≤ Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right h4a]
    linarith [hstrip]
  have hcg : ‖mellinWindow (cosGaussWin a μ) ρ‖
      ≤ 2 * Real.sqrt (Real.pi / a) * Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
    refine le_trans hcg0 ?_
    have hpre : (0:ℝ) ≤ 2 * Real.sqrt (Real.pi / a) := by positivity
    exact mul_le_mul_of_nonneg_left hmono hpre
  -- the cutoff leg, at the `n := 1/a` dial
  have hn : |ρ.re - 1 / 2| / (2 * a) < 1 / a :=
    lt_inv_of_abs_shift_lt_two a ha (by linarith [habs, abs_nonneg (ρ.re - 1/2)])
  have herr0 := mellinWindow_detunedWindow_error_bound_at_radius_taper ρ a (1 / a) ha μ hn
    (one_lt_windowLevelAt_inv a ha)
  have heq := marginErrorBoundAt_inv_eq_taper ρ a ha (by linarith [habs, abs_nonneg (ρ.re - 1/2)])
  rw [heq] at herr0
  have herr : ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha)) ρ - mellinWindow (cosGaussWin a μ) ρ‖
      ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by
    refine le_trans herr0 ?_
    have hc0 : (0:ℝ) ≤ |ρ.re - 1 / 2| := abs_nonneg _
    have hfrac : 2 / (2 - |ρ.re - 1 / 2|) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hexp : Real.exp ((|ρ.re - 1 / 2| - 1) / a) ≤ Real.exp (-(1 / (2 * a))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -(1 / (2 * a)) = (-(1/2)) / a by field_simp,
        div_le_div_iff_of_pos_right ha]
      linarith
    have hepos : (0:ℝ) < Real.exp ((|ρ.re - 1 / 2| - 1) / a) := Real.exp_pos _
    calc 2 / (2 - |ρ.re - 1 / 2|) * Real.exp ((|ρ.re - 1 / 2| - 1) / a)
        ≤ (4 / 3) * Real.exp ((|ρ.re - 1 / 2| - 1) / a) :=
          mul_le_mul_of_nonneg_right hfrac hepos.le
      _ ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by
          exact mul_le_mul_of_nonneg_left hexp (by norm_num)
  calc ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha)) ρ‖
      ≤ ‖mellinWindow (cosGaussWin a μ) ρ‖
        + ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ - mellinWindow (cosGaussWin a μ) ρ‖ := by
        have := norm_add_le (mellinWindow (cosGaussWin a μ) ρ)
          (mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ - mellinWindow (cosGaussWin a μ) ρ)
        simpa using this
    _ ≤ farSup a R := by unfold farSup; linarith [hcg, herr]

/-! ## Part 4 — the `2m`-fold decay bound's own `a`-rate, made explicit

`TaperAssembly.norm_mellinWindow_taperWindow_mul_pow_le` carries the drift-tilted `L¹` bound
`mainConst + 2δ·annulusConst`; Part 2's ladder bound turns both into EXPLICIT functions of `a`
at the absorption dial `β := a`, with the SAME `exp(1/(16a))` ceiling H3c's diagnosis named —
which is exactly what the far-zero envelope's `exp(-33/(256a))` (`farSup` at `R = 7/8`) beats. -/

private lemma sqrt_le_self_of_one_le {y : ℝ} (h : 1 ≤ y) : Real.sqrt y ≤ y := by
  nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ y), Real.sqrt_nonneg y,
    Real.one_le_sqrt.mpr h]

/-- The ladder coefficient bound, in the uniform shape the majorants consume. -/
theorem cgCoeff_le_uniform (k : ℕ) (M : ℝ) (hM : 0 ≤ M) {a μ : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) {i : ℕ} (hi : i ≤ k) :
    TaperDrift.cgCoeff a μ i ≤ (3 + (k : ℝ) + M) ^ k := by
  have h1 := cgCoeff_le a μ i
  have hbase : (0 : ℝ) ≤ 2 * |a| + (i : ℝ) + 1 + |μ| := by
    have := abs_nonneg a; have := abs_nonneg μ; positivity
  have hb2 : 2 * |a| + (i : ℝ) + 1 + |μ| ≤ 3 + (k : ℝ) + M := by
    have hai : |a| = a := abs_of_pos ha
    have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi
    rw [hai]; linarith
  have h2 : (2 * |a| + (i : ℝ) + 1 + |μ|) ^ i ≤ (3 + (k : ℝ) + M) ^ i :=
    pow_le_pow_left₀ hbase hb2 i
  have h3 : (3 + (k : ℝ) + M) ^ i ≤ (3 + (k : ℝ) + M) ^ k :=
    pow_le_pow_right₀ (by linarith) hi
  linarith

/-- **The main leg's explicit majorant** at the absorption dial `β := a`. -/
theorem mainConst_le_majorant (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) (hc : |c| ≤ 1 / 2) :
    TaperDrift.mainConst a μ c a k
      ≤ ((3 + (k : ℝ) + M) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.sqrt Real.pi * 2
          * Real.exp (1 / 2)) * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a)) := by
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hcsq : c ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hc]
  have hcle : c ≤ 1 / 2 := (abs_le.mp hc).2
  have hcge : -(1 / 2 : ℝ) ≤ c := (abs_le.mp hc).1
  have h1 : TaperDrift.cgCoeff a μ k ≤ (3 + (k : ℝ) + M) ^ k :=
    cgCoeff_le_uniform k M hM ha ha1 hμ (le_refl k)
  have h2 : ((k.factorial : ℝ) / a ^ k) = (k.factorial : ℝ) * (1 / a) ^ k := by
    rw [one_div_pow]; ring
  have h3 : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.mpr ha1
  have h4 : Real.sqrt (Real.pi / a) ≤ Real.sqrt Real.pi * (1 / a) := by
    have hsplit : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * Real.sqrt (1 / a) := by
      rw [show Real.pi / a = Real.pi * (1 / a) by ring, Real.sqrt_mul Real.pi_pos.le]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hinv) (Real.sqrt_nonneg _)
  have hexpstep : ∀ d : ℝ, |d| ≤ 1 / 2 → d ^ 2 ≤ 1 / 4 →
      Real.exp ((d + a) ^ 2 / (4 * a)) ≤ Real.exp (1 / 2) * Real.exp (1 / (16 * a)) := by
    intro d hd hd2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hexpand : (d + a) ^ 2 / (4 * a) = d ^ 2 / (4 * a) + d / 2 + a / 4 := by
      field_simp; ring
    have hfirst : d ^ 2 / (4 * a) ≤ 1 / (16 * a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hd2, ha]
    have hdle : d ≤ 1 / 2 := (abs_le.mp hd).2
    rw [hexpand]
    linarith
  have h5 : Real.exp ((c + a) ^ 2 / (4 * a)) + Real.exp ((c - a) ^ 2 / (4 * a))
      ≤ 2 * Real.exp (1 / 2) * Real.exp (1 / (16 * a)) := by
    have hA := hexpstep c hc hcsq
    have hB : Real.exp ((c - a) ^ 2 / (4 * a)) ≤ Real.exp (1 / 2) * Real.exp (1 / (16 * a)) := by
      have := hexpstep (-c) (by rwa [abs_neg]) (by nlinarith [hcsq])
      have heq : (-c + a) ^ 2 = (c - a) ^ 2 := by ring
      rwa [heq] at this
    linarith
  have hcg0 : (0:ℝ) ≤ TaperDrift.cgCoeff a μ k := TaperDrift.cgCoeff_nonneg a μ k
  have hfac0 : (0:ℝ) ≤ (k.factorial : ℝ) / a ^ k := by positivity
  have hsq0 : (0:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
  have hbase0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k := by positivity
  have hinv0 : (0:ℝ) ≤ (1 / a) ^ k := by positivity
  calc TaperDrift.mainConst a μ c a k
      = TaperDrift.cgCoeff a μ k * ((k.factorial : ℝ) / a ^ k) * Real.exp a
          * Real.sqrt (Real.pi / a)
          * (Real.exp ((c + a) ^ 2 / (4 * a)) + Real.exp ((c - a) ^ 2 / (4 * a))) := rfl
    _ ≤ (3 + (k : ℝ) + M) ^ k * ((k.factorial : ℝ) * (1 / a) ^ k) * Real.exp 1
          * (Real.sqrt Real.pi * (1 / a))
          * (2 * Real.exp (1 / 2) * Real.exp (1 / (16 * a))) := by
        rw [h2] at *
        gcongr <;> positivity
    _ = ((3 + (k : ℝ) + M) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.sqrt Real.pi * 2
          * Real.exp (1 / 2)) * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a)) := by
        rw [pow_succ]; ring

/-- **The annulus leg's explicit majorant** at the `n := 1/a` dial, via
`TaperAssembly.annulusConst_le_at_inv_dial`. -/
theorem annulusConst_le_majorant (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) (hc : |c| ≤ 1 / 2)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n) :
    TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * (∑ j ∈ Finset.range (k + 1), Mt j)
          * Real.exp (1 / 4)) * (1 / a) ^ k * Real.exp (-(1 / (2 * a))) := by
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hbase1 : (1 : ℝ) ≤ 3 + (k : ℝ) + M := by
    have hk : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hB0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k := pow_nonneg (by linarith) k
  set Mtsum : ℝ := ∑ j ∈ Finset.range (k + 1), Mt j with hMtsum
  have hMtsum0 : 0 ≤ Mtsum := Finset.sum_nonneg fun j _ => hMt0 j
  have hMtle : ∀ j : ℕ, j ≤ k → Mt j ≤ Mtsum := by
    intro j hj
    refine Finset.single_le_sum (f := Mt) (fun i _ => hMt0 i) ?_
    exact Finset.mem_range.mpr (by omega)
  -- the coefficient sum
  have hsum : (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
      ≤ (2 : ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
    have hterm : ∀ i ∈ Finset.range k,
        (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i)
          ≤ (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have h1 : TaperDrift.cgCoeff a μ i ≤ (3 + (k : ℝ) + M) ^ k :=
        cgCoeff_le_uniform k M hM ha ha1 hμ hik
      have h2 : Mt (k - i) ≤ Mtsum := hMtle _ (by omega)
      have h3 : (0:ℝ) ≤ TaperDrift.cgCoeff a μ i := TaperDrift.cgCoeff_nonneg a μ i
      have h4 : (0:ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
      have h6 : (0:ℝ) ≤ Mt (k - i) := hMt0 _
      calc (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i)
          ≤ (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k) * Mt (k - i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h4) h6
        _ ≤ (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k) * Mtsum :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg h4 hB0)
        _ = (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by ring
    have hcard : (∑ i ∈ Finset.range k, (k.choose i : ℝ)) ≤ (2 : ℝ) ^ k := by
      have hfull : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
        have := Nat.sum_range_choose k
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) this
      have hsub : (∑ i ∈ Finset.range k, (k.choose i : ℝ))
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
        intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      linarith [hfull, hsub]
    calc (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
        ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * ((3 + (k : ℝ) + M) ^ k * Mtsum) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range k, (k.choose i : ℝ)) * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
          rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by
          refine mul_le_mul_of_nonneg_right hcard ?_
          exact mul_nonneg hB0 hMtsum0
  have hdial := TaperAssembly.annulusConst_le_at_inv_dial a μ c k Mt hMt0 ha
  have hgeom : ((3 : ℝ) / 2 + 1 / a) ^ k ≤ ((5 : ℝ) / 2) ^ k * (1 / a) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    nlinarith [hinv]
  have hexpc : Real.exp (|c| / 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
  have hexprate : Real.exp (-((1 - |c|) / a)) ≤ Real.exp (-(1 / (2 * a))) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (1 : ℝ) / (2 * a) ≤ (1 - |c|) / a := by
      rw [div_le_div_iff₀ (by linarith) ha]
      have := abs_nonneg c
      nlinarith [hc, ha]
    linarith
  have hpref : TaperAssembly.annulusPrefactor a μ c k Mt
      ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k := by
    unfold TaperAssembly.annulusPrefactor
    have hA : (0:ℝ) ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i) :=
      Finset.sum_nonneg fun i _ => by
        have := TaperDrift.cgCoeff_nonneg a μ i
        have := hMt0 (k - i)
        have : (0:ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
        positivity
    have hB : (0:ℝ) ≤ ((3:ℝ) / 2 + 1 / a) ^ k := by positivity
    have hstep : ((3 : ℝ) / 2 + 1 / a) ^ k * Real.exp (|c| / 2)
        ≤ ((5 : ℝ) / 2) ^ k * (1 / a) ^ k * Real.exp (1 / 4) := by
      have h1 : (0:ℝ) ≤ Real.exp (|c| / 2) := (Real.exp_pos _).le
      have h2 : (0:ℝ) ≤ ((5 : ℝ) / 2) ^ k * (1 / a) ^ k := by positivity
      nlinarith [hgeom, hexpc, hB, h1, h2]
    have hMain : (0:ℝ) ≤ (2:ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum) := by positivity
    calc (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
          * (((3:ℝ) / 2 + 1 / a) ^ k * Real.exp (|c| / 2))
        ≤ ((2:ℝ) ^ k * ((3 + (k : ℝ) + M) ^ k * Mtsum))
            * (((5 : ℝ) / 2) ^ k * (1 / a) ^ k * Real.exp (1 / 4)) := by
          refine mul_le_mul hsum hstep (by positivity) hMain
      _ = ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k := by
          rw [show ((5:ℝ)/2) ^ k = (5:ℝ)^k / (2:ℝ)^k by rw [div_pow]]
          field_simp
  have hprefnn : (0:ℝ) ≤ TaperAssembly.annulusPrefactor a μ c k Mt := by
    unfold TaperAssembly.annulusPrefactor
    have hA : (0:ℝ) ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i) :=
      Finset.sum_nonneg fun i _ => by
        have := TaperDrift.cgCoeff_nonneg a μ i
        have := hMt0 (k - i)
        have : (0:ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
        positivity
    positivity
  calc TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ TaperAssembly.annulusPrefactor a μ c k Mt * Real.exp (-((1 - |c|) / a)) := hdial
    _ ≤ (((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k)
          * Real.exp (-(1 / (2 * a))) := by
        refine mul_le_mul hpref hexprate (Real.exp_pos _).le ?_
        positivity
    _ = ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4)) * (1 / a) ^ k
          * Real.exp (-(1 / (2 * a))) := by ring

/-- The two majorants' shared coefficient — an explicit constant in `(k, M, Mtsum)` alone,
with NO `a`-dependence (contrast `KnifeT2Pow.mellinWindow_decay_uniform_pow`'s `∃C`). -/
noncomputable def decayCoeff (k : ℕ) (M Mtsum : ℝ) : ℝ :=
  (3 + (k : ℝ) + M) ^ k * (k.factorial : ℝ) * Real.exp 1 * Real.sqrt Real.pi * 2
      * Real.exp (1 / 2)
    + 2 * taperδ * ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))

theorem decayCoeff_nonneg (k : ℕ) (M Mtsum : ℝ) (hM : 0 ≤ M) (hMtsum : 0 ≤ Mtsum) :
    0 ≤ decayCoeff k M Mtsum := by
  unfold decayCoeff taperδ
  have hB0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k :=
    pow_nonneg (by have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) k
  have h1 : (0:ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have h2 : (0:ℝ) ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have h3 : (0:ℝ) < Real.exp 1 := Real.exp_pos _
  have h4 : (0:ℝ) < Real.exp (1/2) := Real.exp_pos _
  have h5 : (0:ℝ) < Real.exp (1/4) := Real.exp_pos _
  have h6 : (0:ℝ) ≤ (5:ℝ) ^ k := by positivity
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 h1) h3.le) h2)
      (by norm_num)) h4.le
  · refine mul_nonneg (by norm_num) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg h6 hB0) hMtsum) h5.le

/-- **The `L¹` drift bound's own `a`-rate, explicit** (both legs). -/
theorem drift_le_majorant (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M) (hc : |c| ≤ 1 / 2)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n) :
    TaperDrift.mainConst a μ c a k + 2 * taperδ * TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ decayCoeff k M (∑ j ∈ Finset.range (k + 1), Mt j) * (1 / a) ^ (k + 1)
        * Real.exp (1 / (16 * a)) := by
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hinv0 : (0:ℝ) < 1 / a := by linarith
  have hmain := mainConst_le_majorant k M hM a μ c ha ha1 hμ hc
  have hann := annulusConst_le_majorant k M hM a μ c ha ha1 hμ hc Mt hMt0
  set Mtsum : ℝ := ∑ j ∈ Finset.range (k + 1), Mt j with hMtsumdef
  have hMtsum0 : 0 ≤ Mtsum := Finset.sum_nonneg fun j _ => hMt0 j
  have hB0 : (0:ℝ) ≤ (3 + (k : ℝ) + M) ^ k :=
    pow_nonneg (by have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) k
  have hpowmono : (1 / a) ^ k ≤ (1 / a) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith [pow_nonneg hinv0.le k, one_le_pow₀ hinv (n := k)]
  have hexpmono : Real.exp (-(1 / (2 * a))) ≤ Real.exp (1 / (16 * a)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (0:ℝ) < 1 / (2 * a) := by positivity
    have h2 : (0:ℝ) < 1 / (16 * a) := by positivity
    linarith
  have hannscale : 2 * taperδ * TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ 2 * taperδ * (((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
        * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by unfold taperδ; norm_num)
    refine le_trans hann ?_
    have hc0 : (0:ℝ) ≤ (5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4) := by
      have h5 : (0:ℝ) ≤ (5:ℝ) ^ k := by positivity
      have := (Real.exp_pos (1/4 : ℝ)).le
      nlinarith [mul_nonneg (mul_nonneg h5 hB0) hMtsum0]
    have hstep1 : ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ k * Real.exp (-(1 / (2 * a)))
        ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ (k + 1) * Real.exp (1 / (16 * a)) := by
      have hA : (0:ℝ) ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ k := mul_nonneg hc0 (pow_nonneg hinv0.le k)
      have hB : (0:ℝ) ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ (k + 1) := mul_nonneg hc0 (pow_nonneg hinv0.le (k + 1))
      have hstep : ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ k ≤ ((5 : ℝ) ^ k * (3 + (k : ℝ) + M) ^ k * Mtsum * Real.exp (1 / 4))
          * (1 / a) ^ (k + 1) := mul_le_mul_of_nonneg_left hpowmono hc0
      have hexp0 : (0:ℝ) < Real.exp (-(1 / (2 * a))) := Real.exp_pos _
      nlinarith [hstep, hexpmono, hA, hB, hexp0]
    exact hstep1
  unfold decayCoeff
  have hexp0 : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
  have hpow0 : (0:ℝ) < (1 / a) ^ (k + 1) := pow_pos hinv0 _
  nlinarith [hmain, hannscale, hexp0, hpow0]

/-- **The `2m`-fold Mellin decay of the taper window, with its `a`-rate on the page.** -/
theorem norm_mellinWindow_taperWindow_pow_le_majorant
    (m : ℕ) (M : ℝ) (hM : 0 ≤ M) (a μ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (ρ : ℂ) (hstrip : |ρ.re - 1 / 2| ≤ 1 / 2) :
    ‖ρ - 1 / 2‖ ^ (2 * m)
        * ‖mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ‖
      ≤ decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) * (1 / a) ^ (2 * m + 1)
        * Real.exp (1 / (16 * a)) := by
  have hlog : Real.log (windowLevelAt (1 / a)) = 2 / a + 1 := by
    unfold windowLevelAt
    rw [Real.log_exp]
    field_simp
  have hLx : 2 * taperδ ≤ Real.log (windowLevelAt (1 / a)) := by
    rw [hlog]
    have : (0:ℝ) < 2 / a := by positivity
    unfold taperδ
    linarith
  have hbase := TaperAssembly.norm_mellinWindow_taperWindow_mul_pow_le a μ a m
    (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha) ρ ha ha hLx Mt hMt0 hMt
  rw [hlog] at hbase
  refine le_trans hbase ?_
  exact drift_le_majorant (2 * m) M hM a μ (ρ.re - 1 / 2) ha ha1 hμ hstrip Mt hMt0

/-! ## Part 5 — the per-zero far bound

Two regimes, split at the FIXED height `|γ'| = 1` (no `a`-dependent dial): below it the
annihilator polynomial is bounded by a constant and the far-zero envelope alone suffices;
above it the `2m`-fold decay (`m := 4·rs.length + 1`) beats the polynomial's `(1+γ'²)^{4n}`
growth with one power of `1+γ'²` to spare, matching the summable weight `m_ρ/‖ρ‖²`. The
ONE factor of `farSup` kept in the high regime is what pays the `exp(1/(16a))` ceiling. -/

theorem xiZero_re_mem (ρ' : XiZeros) : 0 < ρ'.val.re ∧ ρ'.val.re < 1 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have h2 : |ρ'.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h1 (by norm_num)
  rw [abs_lt] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem xiZero_norm_sq_pos (ρ' : XiZeros) : 0 < ‖ρ'.val‖ ^ 2 := by
  have h1 := (xiZero_re_mem ρ').1
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  nlinarith [sq_nonneg ρ'.val.im, heq, h1]

theorem xiZero_norm_sq_le (ρ' : XiZeros) : ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := by
  obtain ⟨h1, h2⟩ := xiZero_re_mem ρ'
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  nlinarith [heq, h1, h2]

theorem xiZero_abs_shift_le (ρ' : XiZeros) : |ρ'.val.re - 1 / 2| ≤ 1 / 2 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  exact (abs_lt_of_sq_lt_sq h1 (by norm_num)).le

/-- `‖ρ − ½‖² = (Re ρ − ½)² + (Im ρ)²`. -/
theorem norm_shift_sq (ρ : ℂ) : ‖ρ - 1 / 2‖ ^ 2 = (ρ.re - 1 / 2) ^ 2 + ρ.im ^ 2 := by
  have him : (ρ - 1 / 2).im = ρ.im := by simp
  have hre : (ρ - 1 / 2).re = ρ.re - 1 / 2 := by simp
  have heq := Complex.sq_norm_sub_sq_im (ρ - 1 / 2)
  rw [him, hre] at heq
  linarith

/-- The far-tail constant: the sum of the two regimes' constants. -/
noncomputable def farConst (a M : ℝ) (Mt : ℕ → ℝ) (rs : List ℂ) : ℝ :=
  2 * (annihilatorPolyBoundConst rs) ^ 2 * (8 : ℝ) ^ (4 * rs.length) * (farSup a (7 / 8)) ^ 2
    + (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * farSup a (7 / 8)
        * (decayCoeff (2 * (4 * rs.length + 1)) M
              (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * rs.length + 1) + 1) * Real.exp (1 / (16 * a)))

theorem farConst_nonneg (a M : ℝ) (hM : 0 ≤ M) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (rs : List ℂ) (ha : 0 < a) : 0 ≤ farConst a M Mt rs := by
  have hC := annihilatorPolyBoundConst_nonneg rs
  have hS := farSup_nonneg a (7 / 8)
  have hD := decayCoeff_nonneg (2 * (4 * rs.length + 1)) M
    (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j) hM
    (Finset.sum_nonneg fun j _ => hMt0 j)
  have hinv : (0:ℝ) < 1 / a := by positivity
  unfold farConst
  have h1 : (0:ℝ) ≤ 2 * (annihilatorPolyBoundConst rs) ^ 2 * (8 : ℝ) ^ (4 * rs.length)
      * (farSup a (7 / 8)) ^ 2 := by positivity
  have h2 : (0:ℝ) ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * farSup a (7 / 8)
        * (decayCoeff (2 * (4 * rs.length + 1)) M
              (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * rs.length + 1) + 1) * Real.exp (1 / (16 * a))) := by
    have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * (4 * rs.length + 1) + 1) := by positivity
    have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
    have hlast : (0:ℝ) ≤ decayCoeff (2 * (4 * rs.length + 1)) M
              (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * rs.length + 1) + 1) * Real.exp (1 / (16 * a)) :=
      mul_nonneg (mul_nonneg hD hpow) hexp.le
    have hfirst : (0:ℝ) ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * farSup a (7 / 8) := by positivity
    exact mul_nonneg hfirst hlast
  linarith

/-- **THE PER-ZERO FAR BOUND, weighted form.** -/
theorem far_key_bound
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (μ M : ℝ) (hM : 0 ≤ M) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (rs : List ℂ) (ρ' : XiZeros)
    (hfar1 : 7 / 8 ≤ |ρ'.val.im + μ|) (hfar2 : 7 / 8 ≤ |ρ'.val.im - μ|) :
    (1 + ρ'.val.im ^ 2)
        * |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ farConst a M Mt rs := by
  set n : ℕ := rs.length with hndef
  set m : ℕ := 4 * n + 1 with hmdef
  set g : ℝ → ℝ := taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)
    with hgdef
  have hwin : IsWindow (windowLevelAt (1 / a)) g := isWindow_taperWindow _ _ _ _
  set u : ℝ := 1 + ρ'.val.im ^ 2 with hudef
  have hu1 : (1:ℝ) ≤ u := by rw [hudef]; nlinarith [sq_nonneg ρ'.val.im]
  have hu0 : (0:ℝ) < u := by linarith
  set S : ℝ := farSup a (7 / 8) with hSdef
  have hS0 : 0 ≤ S := farSup_nonneg a (7 / 8)
  set Crs : ℝ := annihilatorPolyBoundConst rs with hCrsdef
  have hCrs0 : 0 ≤ Crs := annihilatorPolyBoundConst_nonneg rs
  -- the structural bridge
  have hstruct := zeroTransform_annihilator_dressed_bound hwin rs ρ'.val
  have hpoly := annihilatorPolyBound_sq_le rs ρ'
  rw [← hCrsdef, ← hndef, ← hudef] at hpoly
  -- the far-zero envelope
  have hstripsq := xiZero_shift_sq_lt_quarter ρ'
  have hsup : ‖mellinWindow g ρ'.val‖ ≤ S :=
    norm_mellinWindow_taperWindow_le_farSup a ha μ (7 / 8) (by norm_num) ρ'.val hstripsq
      hfar1 hfar2
  have hdecay0 := norm_mellinWindow_taperWindow_pow_le_majorant m M hM a μ ha ha1 hμ Mt hMt0 hMt
    ρ'.val (xiZero_abs_shift_le ρ')
  rw [← hgdef] at hdecay0
  clear_value n m g u S Crs
  have hMnn : (0:ℝ) ≤ ‖mellinWindow g ρ'.val‖ := norm_nonneg _
  have hpow0 : (0:ℝ) ≤ u ^ (4 * n) := by positivity
  by_cases hlow : ρ'.val.im ^ 2 ≤ 1
  · -- LOW regime: the polynomial is bounded outright
    have hu2 : u ≤ 2 := by rw [hudef]; linarith
    have hupow : u ^ (4 * n) ≤ (2:ℝ) ^ (4 * n) := pow_le_pow_left₀ (by linarith) hu2 _
    have hsq : ‖mellinWindow g ρ'.val‖ ^ 2 ≤ S ^ 2 := by
      nlinarith [hsup, hMnn, hS0]
    have hchain : |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2 := by
      refine le_trans hstruct ?_
      have hA : (annihilatorPolyBound rs ρ'.val) ^ 2
          ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) := by
        refine le_trans hpoly ?_
        have hbb : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) := by positivity
        exact mul_le_mul_of_nonneg_left hupow hbb
      have hB : (0:ℝ) ≤ (annihilatorPolyBound rs ρ'.val) ^ 2 := sq_nonneg _
      have hC : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) := by positivity
      have hsq0 : (0:ℝ) ≤ ‖mellinWindow g ρ'.val‖ ^ 2 := sq_nonneg _
      exact mul_le_mul hA hsq hsq0 hC
    have hfinal : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2 := by
      have habs0 : (0:ℝ) ≤ |(zeroTransform (annihilatorOp rs g) ρ'.val).re| := abs_nonneg _
      have h8 : (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) = (8:ℝ) ^ (4 * n) := by
        rw [← mul_pow]; norm_num
      have hstep : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
          ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) := by
        have h1 : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
            ≤ 2 * |(zeroTransform (annihilatorOp rs g) ρ'.val).re| :=
          mul_le_mul_of_nonneg_right hu2 habs0
        have h2 : (2:ℝ) * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
            ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) :=
          mul_le_mul_of_nonneg_left hchain (by norm_num)
        linarith
      calc u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
          ≤ 2 * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n) * S ^ 2) := hstep
        _ = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2 := by rw [← h8]; ring
    have hrest : (0:ℝ) ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S
        * (decayCoeff (2 * (4 * n + 1)) M (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j)
            * (1 / a) ^ (2 * (4 * n + 1) + 1) * Real.exp (1 / (16 * a))) := by
      have hD := decayCoeff_nonneg (2 * (4 * n + 1)) M
        (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j) hM (Finset.sum_nonneg fun j _ => hMt0 j)
      have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * (4 * n + 1) + 1) := by positivity
      have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
      have hfirst : (0:ℝ) ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S := by
        positivity
      exact mul_nonneg hfirst (mul_nonneg (mul_nonneg hD hpow) hexp.le)
    have hfc : farConst a M Mt rs
        = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2
          + Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n + 1) * S
            * (decayCoeff (2 * (4 * n + 1)) M (∑ j ∈ Finset.range (2 * (4 * n + 1) + 1), Mt j)
              * (1 / a) ^ (2 * (4 * n + 1) + 1) * Real.exp (1 / (16 * a))) := by
      rw [hCrsdef, hSdef, hndef]
      rfl
    rw [hfc]
    linarith [hfinal, hrest]
  · -- HIGH regime: the `2m`-fold decay
    have him1 : 1 < ρ'.val.im ^ 2 := by push_neg at hlow; linarith
    have hshift : u / 2 ≤ ‖ρ'.val - 1 / 2‖ ^ 2 := by
      rw [norm_shift_sq, hudef]
      nlinarith [sq_nonneg (ρ'.val.re - 1 / 2), him1]
    have hdecay := hdecay0
    set Dec : ℝ := decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j)
      * (1 / a) ^ (2 * m + 1) * Real.exp (1 / (16 * a)) with hDecdef
    have hDec0 : 0 ≤ Dec := by
      have hD := decayCoeff_nonneg (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) hM
        (Finset.sum_nonneg fun j _ => hMt0 j)
      have hpow : (0:ℝ) ≤ (1 / a) ^ (2 * m + 1) := by positivity
      have hexp : (0:ℝ) < Real.exp (1 / (16 * a)) := Real.exp_pos _
      rw [hDecdef]
      exact mul_nonneg (mul_nonneg hD hpow) hexp.le
    clear_value Dec
    -- transfer the decay to a bound on ‖M‖ itself
    have hpowu : (u / 2) ^ m ≤ ‖ρ'.val - 1 / 2‖ ^ (2 * m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hshift m
    have hMle : (u / 2) ^ m * ‖mellinWindow g ρ'.val‖ ≤ Dec := by
      refine le_trans ?_ hdecay
      exact mul_le_mul_of_nonneg_right hpowu hMnn
    -- assemble
    have hupos : (0:ℝ) < (u / 2) ^ m := by positivity
    have hkey : u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2
        ≤ (2:ℝ) ^ m * Dec * S / u := by
      have h1 : ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ ‖mellinWindow g ρ'.val‖ * S := by nlinarith [hsup, hMnn]
      have h2 : u ^ (4 * n) * (‖mellinWindow g ρ'.val‖ * S)
          ≤ u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) := by
        have hMdiv : ‖mellinWindow g ρ'.val‖ ≤ Dec / (u / 2) ^ m := by
          rw [le_div_iff₀ hupos]
          calc ‖mellinWindow g ρ'.val‖ * (u / 2) ^ m
              = (u / 2) ^ m * ‖mellinWindow g ρ'.val‖ := by ring
            _ ≤ Dec := hMle
        have := mul_le_mul_of_nonneg_right hMdiv hS0
        exact mul_le_mul_of_nonneg_left this hpow0
      have h3 : u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) = (2:ℝ) ^ m * Dec * S / u := by
        have hune : u ≠ 0 := ne_of_gt hu0
        have hupow_ne : u ^ (4 * n) ≠ 0 := pow_ne_zero _ hune
        rw [hmdef, div_pow, pow_succ, pow_succ]
        field_simp
      calc u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ u ^ (4 * n) * (‖mellinWindow g ρ'.val‖ * S) := mul_le_mul_of_nonneg_left h1 hpow0
        _ ≤ u ^ (4 * n) * ((Dec / (u / 2) ^ m) * S) := h2
        _ = (2:ℝ) ^ m * Dec * S / u := h3
    have hchain : |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u) := by
      refine le_trans hstruct ?_
      have hstep : (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n) * u ^ (4 * n)) * ‖mellinWindow g ρ'.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      have hcoef : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) := by positivity
      have hstep2 : (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * (u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2)
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * ((2:ℝ) ^ m * Dec * S / u) :=
        mul_le_mul_of_nonneg_left hkey hcoef
      calc (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow g ρ'.val‖ ^ 2
          ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n) * u ^ (4 * n)) * ‖mellinWindow g ρ'.val‖ ^ 2 := hstep
        _ = (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * (u ^ (4 * n) * ‖mellinWindow g ρ'.val‖ ^ 2) := by ring
        _ ≤ (Crs ^ 2 * (4:ℝ) ^ (4 * n)) * ((2:ℝ) ^ m * Dec * S / u) := hstep2
        _ = Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u) := by ring
    have hfinal : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
        ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
      have h1 : u * |(zeroTransform (annihilatorOp rs g) ρ'.val).re|
          ≤ u * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u)) :=
        mul_le_mul_of_nonneg_left hchain hu0.le
      have h2 : u * (Crs ^ 2 * (4:ℝ) ^ (4 * n) * ((2:ℝ) ^ m * Dec * S / u))
          = Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
        field_simp
      linarith [h1, h2]
    have hfirst : (0:ℝ) ≤ 2 * Crs ^ 2 * (8 : ℝ) ^ (4 * n) * S ^ 2 := by positivity
    have hfc : farConst a M Mt rs
        = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * S ^ 2
          + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ m * S * Dec := by
      rw [hCrsdef, hSdef, hDecdef, hmdef, hndef]
      unfold farConst
      ring
    rw [hfc]
    linarith [hfinal, hfirst]

/-! ## Part 6 — the far bound in the assembly's weighted shape, and its rate -/

/-- **The far-zero term, in `weilForm_neg_of_annihilated_near_of_dominated_far`'s shape.** -/
theorem far_term_le
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (μ M : ℝ) (hM : 0 ≤ M) (hμ : |μ| ≤ M)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n)
    (rs : List ℂ) (ρ' : XiZeros)
    (hfar1 : 7 / 8 ≤ |ρ'.val.im + μ|) (hfar2 : 7 / 8 ≤ |ρ'.val.im - μ|) :
    |(xiDivisor ρ'.val : ℝ)
        * (zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ farConst a M Mt rs * zeroWeight ρ' := by
  have hkey := far_key_bound a ha ha1 μ M hM hμ Mt hMt0 hMt rs ρ' hfar1 hfar2
  have hfc0 : 0 ≤ farConst a M Mt rs := farConst_nonneg a M hM Mt hMt0 rs ha
  have hm0 : (0:ℝ) ≤ (xiDivisor ρ'.val : ℝ) := xiDivisor_nonneg _
  have hu0 : (0:ℝ) < 1 + ρ'.val.im ^ 2 := by positivity
  have hn0 : (0:ℝ) < ‖ρ'.val‖ ^ 2 := xiZero_norm_sq_pos ρ'
  have hle : ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := xiZero_norm_sq_le ρ'
  have h1 : |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
        (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ farConst a M Mt rs / (1 + ρ'.val.im ^ 2) := by
    rw [le_div_iff₀ hu0]
    linarith [hkey]
  have h2 : farConst a M Mt rs / (1 + ρ'.val.im ^ 2) ≤ farConst a M Mt rs / ‖ρ'.val‖ ^ 2 :=
    div_le_div_of_nonneg_left hfc0 hn0 hle
  rw [abs_mul, abs_of_nonneg hm0]
  calc (xiDivisor ρ'.val : ℝ)
        * |(zeroTransform (annihilatorOp rs (taperWindow a μ (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha))) ρ'.val).re|
      ≤ (xiDivisor ρ'.val : ℝ) * (farConst a M Mt rs / ‖ρ'.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) hm0
    _ = farConst a M Mt rs * ((xiDivisor ρ'.val : ℝ) / ‖ρ'.val‖ ^ 2) := by ring
    _ = farConst a M Mt rs * zeroWeight ρ' := rfl

/-- The far-zero sup's own exponential rate: `exp(-(33/256)/a)` at `R = 7/8`. -/
theorem farSup_le_rate (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    farSup a (7 / 8)
      ≤ (2 * Real.sqrt Real.pi + 4 / 3) * ((1 / a) * Real.exp (-(33 / 256 * (1 / a)))) := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hexpeq : ((1:ℝ) / 4 - (7 / 8 : ℝ) ^ 2) / (4 * a) = -(33 / 256 * (1 / a)) := by
    field_simp
    ring
  have hE : (0:ℝ) < Real.exp (-(33 / 256 * (1 / a))) := Real.exp_pos _
  have hsq : Real.sqrt (Real.pi / a) ≤ Real.sqrt Real.pi * (1 / a) := by
    have hsplit : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * Real.sqrt (1 / a) := by
      rw [show Real.pi / a = Real.pi * (1 / a) by ring, Real.sqrt_mul Real.pi_pos.le]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hinv) (Real.sqrt_nonneg _)
  have h1 : 2 * Real.sqrt (Real.pi / a) * Real.exp (((1:ℝ) / 4 - (7 / 8 : ℝ) ^ 2) / (4 * a))
      ≤ 2 * Real.sqrt Real.pi * ((1 / a) * Real.exp (-(33 / 256 * (1 / a)))) := by
    rw [hexpeq]
    have hsqrt0 : (0:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
    nlinarith [hsq, hE, Real.sqrt_nonneg Real.pi, hsqrt0]
  have h2 : (4 / 3 : ℝ) * Real.exp (-(1 / (2 * a)))
      ≤ (4 / 3) * ((1 / a) * Real.exp (-(33 / 256 * (1 / a)))) := by
    have hstep : Real.exp (-(1 / (2 * a))) ≤ Real.exp (-(33 / 256 * (1 / a))) := by
      refine Real.exp_le_exp.mpr ?_
      have hrw : (1:ℝ) / (2 * a) = (1 / 2) * (1 / a) := by field_simp
      rw [hrw]
      nlinarith [hinv]
    nlinarith [hstep, hE, hinv]
  unfold farSup
  linarith

/-- The far-tail constant's own `a`-free coefficient. -/
noncomputable def farRateConst (M : ℝ) (Mt : ℕ → ℝ) (rs : List ℂ) : ℝ :=
  2 * (annihilatorPolyBoundConst rs) ^ 2 * (8 : ℝ) ^ (4 * rs.length)
      * (2 * Real.sqrt Real.pi + 4 / 3) ^ 2
    + (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
        * (2 : ℝ) ^ (4 * rs.length + 1) * (2 * Real.sqrt Real.pi + 4 / 3)
        * decayCoeff (2 * (4 * rs.length + 1)) M
            (∑ j ∈ Finset.range (2 * (4 * rs.length + 1) + 1), Mt j)

/-- **THE FAR-TAIL RATE.** The far constant is `O((1/a)^{2m+2}·exp(-(17/256)/a))` — the
resonance-suppressed envelope's `exp(-(33/256)/a)` (at `R = 7/8`) beating the `2m`-fold
decay's `exp(1/(16a)) = exp((16/256)/a)` ceiling with `17/256 > 0` to spare. This is the
inequality `TaperAssembly.margin_ceiling_lt_strip_cap` shows is UNAVAILABLE to any route
that discards the resonance factor. -/
theorem farConst_le_rate (M : ℝ) (hM : 0 ≤ M) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (rs : List ℂ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    farConst a M Mt rs
      ≤ farRateConst M Mt rs
        * ((1 / a) ^ (2 * (4 * rs.length + 1) + 2) * Real.exp (-(17 / 256 * (1 / a)))) := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hinv : (1:ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hinv0 : (0:ℝ) < 1 / a := by linarith
  set n : ℕ := rs.length with hndef
  set m : ℕ := 4 * n + 1 with hmdef
  set u : ℝ := 1 / a with hudef
  set P : ℝ := 2 * Real.sqrt Real.pi + 4 / 3 with hPdef
  have hP0 : (0:ℝ) < P := by
    rw [hPdef]; have := Real.sqrt_nonneg Real.pi; linarith
  set E : ℝ := Real.exp (-(17 / 256 * u)) with hEdef
  have hE0 : (0:ℝ) < E := Real.exp_pos _
  set Crs : ℝ := annihilatorPolyBoundConst rs with hCrsdef
  have hCrs0 : 0 ≤ Crs := annihilatorPolyBoundConst_nonneg rs
  set Dcoef : ℝ := decayCoeff (2 * m) M (∑ j ∈ Finset.range (2 * m + 1), Mt j) with hDcoefdef
  have hDcoef0 : 0 ≤ Dcoef :=
    decayCoeff_nonneg _ M _ hM (Finset.sum_nonneg fun j _ => hMt0 j)
  have hS0 : 0 ≤ farSup a (7 / 8) := farSup_nonneg a (7 / 8)
  have hSle : farSup a (7 / 8) ≤ P * (u * Real.exp (-(33 / 256 * u))) := farSup_le_rate a ha ha1
  have hupow : u ^ 2 ≤ u ^ (2 * m + 2) := by
    refine pow_le_pow_right₀ hinv ?_
    omega
  have hexp1 : Real.exp (-(33 / 256 * u)) * Real.exp (-(33 / 256 * u)) ≤ E := by
    rw [← Real.exp_add, hEdef]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hinv0]
  have hexp2 : Real.exp (-(33 / 256 * u)) * Real.exp (1 / (16 * a)) = E := by
    rw [← Real.exp_add, hEdef]
    congr 1
    rw [hudef]
    field_simp
    ring
  -- the squared (low-regime) leg
  have hT2 : (P * (u * Real.exp (-(33 / 256 * u)))) ^ 2 ≤ P ^ 2 * (u ^ (2 * m + 2) * E) := by
    have hexp0 : (0:ℝ) < Real.exp (-(33 / 256 * u)) := Real.exp_pos _
    have hstep : u ^ 2 * (Real.exp (-(33 / 256 * u)) * Real.exp (-(33 / 256 * u)))
        ≤ u ^ (2 * m + 2) * E := by
      have h1 : u ^ 2 * (Real.exp (-(33 / 256 * u)) * Real.exp (-(33 / 256 * u)))
          ≤ u ^ 2 * E := by
        exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      have h2 : u ^ 2 * E ≤ u ^ (2 * m + 2) * E := mul_le_mul_of_nonneg_right hupow hE0.le
      linarith
    nlinarith [hstep, sq_nonneg P, hP0]
  have hSsq : (farSup a (7 / 8)) ^ 2 ≤ P ^ 2 * (u ^ (2 * m + 2) * E) := by
    have hsq : (farSup a (7 / 8)) ^ 2 ≤ (P * (u * Real.exp (-(33 / 256 * u)))) ^ 2 := by
      have hnn : (0:ℝ) ≤ P * (u * Real.exp (-(33 / 256 * u))) := by
        have := (Real.exp_pos (-(33 / 256 * u))).le
        positivity
      exact pow_le_pow_left₀ hS0 hSle 2
    linarith [hsq, hT2]
  -- the mixed (high-regime) leg
  have hSD : farSup a (7 / 8) * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
      ≤ P * Dcoef * (u ^ (2 * m + 2) * E) := by
    have hDnn : (0:ℝ) ≤ Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)) := by
      have := (Real.exp_pos (1 / (16 * a))).le
      have hp : (0:ℝ) ≤ u ^ (2 * m + 1) := by positivity
      exact mul_nonneg (mul_nonneg hDcoef0 hp) this
    have hstep : farSup a (7 / 8) * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
        ≤ (P * (u * Real.exp (-(33 / 256 * u))))
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a))) :=
      mul_le_mul_of_nonneg_right hSle hDnn
    have heq : (P * (u * Real.exp (-(33 / 256 * u))))
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
        = P * Dcoef * (u ^ (2 * m + 2) * E) := by
      rw [← hexp2]
      rw [show (2 * m + 2) = (2 * m + 1) + 1 by omega, pow_succ]
      ring
    linarith [hstep, heq]
  -- assemble
  have hfc : farConst a M Mt rs
      = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (farSup a (7 / 8)) ^ 2
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * farSup a (7 / 8)
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a))) := by
    rw [hCrsdef, hDcoefdef, hudef, hmdef, hndef]
    rfl
  have hfrc : farRateConst M Mt rs
      = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * P ^ 2
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * P * Dcoef := by
    rw [hCrsdef, hDcoefdef, hPdef, hmdef, hndef]
    rfl
  rw [hfc, hfrc]
  have hA0 : (0:ℝ) ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) := by positivity
  have hB0 : (0:ℝ) ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) := by positivity
  have h1 : 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (farSup a (7 / 8)) ^ 2
      ≤ 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (P ^ 2 * (u ^ (2 * m + 2) * E)) :=
    mul_le_mul_of_nonneg_left hSsq hA0
  have h2 : Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * farSup a (7 / 8)
        * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
      ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * (P * Dcoef * (u ^ (2 * m + 2) * E)) := by
    have := mul_le_mul_of_nonneg_left hSD hB0
    calc Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * farSup a (7 / 8)
          * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))
        = Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1)
            * (farSup a (7 / 8) * (Dcoef * u ^ (2 * m + 1) * Real.exp (1 / (16 * a)))) := by ring
      _ ≤ Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * (P * Dcoef * (u ^ (2 * m + 2) * E)) :=
          this
  have hfinal : (2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * P ^ 2
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * P * Dcoef) * (u ^ (2 * m + 2) * E)
      = 2 * Crs ^ 2 * (8:ℝ) ^ (4 * n) * (P ^ 2 * (u ^ (2 * m + 2) * E))
        + Crs ^ 2 * (4:ℝ) ^ (4 * n) * (2:ℝ) ^ (4 * n + 1) * (P * Dcoef * (u ^ (2 * m + 2) * E)) := by
    ring
  rw [hfinal]
  linarith [h1, h2]

/-- **The far constant vanishes as `a → 0⁺`** — item (v)'s comparison, for the leg that wins. -/
theorem tendsto_farConst (M : ℝ) (hM : 0 ≤ M) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (rs : List ℂ) :
    Filter.Tendsto (fun a : ℝ => farConst a M Mt rs) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev0 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), (0:ℝ) < a :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => hx)
  have hev1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ 1 := by
    have h : Set.Iio (1:ℝ) ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds (by norm_num)
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => le_of_lt hx)
  have hrate := TaperAssembly.tendsto_annulusRate_atZero (2 * (4 * rs.length + 1) + 2) 0
    (show (0:ℝ) < 17 / 256 by norm_num)
  have hmul := hrate.const_mul (farRateConst M Mt rs)
  rw [mul_zero] at hmul
  simp only [zero_add] at hmul
  refine squeeze_zero' ?_ ?_ hmul
  · filter_upwards [hev0] with a h0
    exact farConst_nonneg a M hM Mt hMt0 rs h0
  · filter_upwards [hev0, hev1] with a h0 h1
    exact farConst_le_rate M hM Mt hMt0 rs a h0 h1

/-! ## Part 7 — the margin at `ρ₀`, on the taper carrier

`KnifeT7Margin.mellinWindow_cosGaussWin_margin_and_bounds` is CARRIER-FREE (it is a statement
about `cosGaussWin` alone), so the only thing that changes when the carrier moves from
`detunedWindow` to `taperWindow` is the cutoff-transfer error — supplied at the `n := 1/a`
dial by `TaperMarginRadius.mellinWindow_detunedWindow_error_bound_at_radius_taper`, whose
closed form `(2/(2−|σ₀|))·exp((|σ₀|−1)/a)` DECAYS (contrast `KnifeT7Margin.marginErrorBound`'s
`exp(σ₀²/(4a))`, which grows). -/

private lemma complex_sq_re' (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  rw [pow_two, Complex.mul_re]; ring

private lemma re_im_transfer' (D G : ℂ) (E : ℝ) (hDG : ‖D - G‖ ≤ E) :
    |D.re| ≤ |G.re| + E ∧ |G.im| - E ≤ |D.im| := by
  have h1 : |D.re| ≤ |G.re| + ‖D - G‖ := by
    have hre : (D - G).re = D.re - G.re := Complex.sub_re D G
    calc |D.re| = |G.re + (D - G).re| := by rw [hre]; ring_nf
      _ ≤ |G.re| + |(D - G).re| := abs_add_le _ _
      _ ≤ |G.re| + ‖D - G‖ := by linarith [Complex.abs_re_le_norm (D - G)]
  have h2 : |G.im| - ‖D - G‖ ≤ |D.im| := by
    have hh1 : |(D - G).im| ≤ ‖D - G‖ := Complex.abs_im_le_norm _
    have hh2 : |G.im| - |D.im| ≤ |G.im - D.im| := abs_sub_abs_le_abs_sub _ _
    have hh3 : |G.im - D.im| = |(D - G).im| := by rw [Complex.sub_im, abs_sub_comm]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma sq_transfer' (D G : ℂ) (E : ℝ) (hE : 0 ≤ E) (hDG : ‖D - G‖ ≤ E)
    (hGim : E ≤ |G.im|) :
    (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2 ≤ D.im ^ 2 - D.re ^ 2 := by
  obtain ⟨h1, h2⟩ := re_im_transfer' D G E hDG
  have hnn1 : (0 : ℝ) ≤ |G.im| - E := by linarith
  have hnn2 : (0 : ℝ) ≤ |D.re| := abs_nonneg _
  have hsq1 : (|G.im| - E) ^ 2 ≤ |D.im| ^ 2 := pow_le_pow_left₀ hnn1 h2 2
  have hsq2 : |D.re| ^ 2 ≤ (|G.re| + E) ^ 2 := pow_le_pow_left₀ hnn2 h1 2
  have heq1 : |D.im| ^ 2 = D.im ^ 2 := sq_abs _
  have heq2 : |D.re| ^ 2 = D.re ^ 2 := sq_abs _
  linarith [hsq1, hsq2, heq1, heq2]

/-- **The quantitative margin on the taper carrier.** -/
theorem neg_zeroTransform_taperWindow_ge (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (hstrip : |ρ₀.re - 1 / 2| < 2)
    (a : ℝ) (ha : 0 < a) (haT : a < tunedWidth ρ₀ / 2)
    (haγ : a ≤ ρ₀.im ^ 2 / (2 * Real.log 2))
    (hEim : marginErrorBoundAt ρ₀ a (1 / a)
        ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im|) :
    marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
        - 2 * marginErrorBoundAt ρ₀ a (1 / a) * marginP a
          * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a)
      ≤ -(zeroTransform (taperWindow a (resFreq ρ₀ a) (windowLevelAt (1 / a))
            (one_lt_windowLevelAt_inv a ha)) ρ₀).re := by
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set G : ℂ := mellinWindow (cosGaussWin a μ) ρ₀ with hGdef
  set E : ℝ := marginErrorBoundAt ρ₀ a (1 / a) with hEdef
  have hwin : IsWindow (windowLevelAt (1 / a))
      (taperWindow a μ (windowLevelAt (1 / a)) (one_lt_windowLevelAt_inv a ha)) :=
    isWindow_taperWindow _ _ _ _
  set D : ℂ := mellinWindow (taperWindow a μ (windowLevelAt (1 / a))
    (one_lt_windowLevelAt_inv a ha)) ρ₀ with hDdef
  have hn : |ρ₀.re - 1 / 2| / (2 * a) < 1 / a := lt_inv_of_abs_shift_lt_two a ha hstrip
  have hErr : ‖D - G‖ ≤ E :=
    mellinWindow_detunedWindow_error_bound_at_radius_taper ρ₀ a (1 / a) ha μ hn
      (one_lt_windowLevelAt_inv a ha)
  have hEnn : (0 : ℝ) ≤ E := by
    rw [hEdef]
    unfold marginErrorBoundAt
    have hd : 0 < a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a)) := mul_pos ha (by linarith [hn])
    have h1 : 0 < 1 / (a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a))) := by positivity
    exact le_of_lt (mul_pos (mul_pos h1 (Real.exp_pos _)) (Real.exp_pos _))
  have htransfer := sq_transfer' D G E hEnn hErr hEim
  have hzt : zeroTransform (taperWindow a μ (windowLevelAt (1 / a))
      (one_lt_windowLevelAt_inv a ha)) ρ₀ = D ^ 2 := by
    rw [hDdef]; exact zeroTransform_sq _ _ hwin ρ₀
  have hre2 : (zeroTransform (taperWindow a μ (windowLevelAt (1 / a))
      (one_lt_windowLevelAt_inv a ha)) ρ₀).re = D.re ^ 2 - D.im ^ 2 := by
    rw [hzt]; exact complex_sq_re' D
  obtain ⟨hmargin, hRebound, hImbound⟩ :=
    mellinWindow_cosGaussWin_margin_and_bounds ρ₀ hσ hγ a ha haT haγ
  rw [← hμdef, ← hGdef] at hmargin hRebound hImbound
  have h1 : |G.im| ^ 2 = G.im ^ 2 := sq_abs _
  have h2 : |G.re| ^ 2 = G.re ^ 2 := sq_abs _
  have hsplit : (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2
      = (G.im ^ 2 - G.re ^ 2) - 2 * E * (|G.im| + |G.re|) := by
    have hexp1 : (|G.im| - E) ^ 2 = |G.im| ^ 2 - 2 * E * |G.im| + E ^ 2 := by ring
    have hexp2 : (|G.re| + E) ^ 2 = |G.re| ^ 2 + 2 * E * |G.re| + E ^ 2 := by ring
    rw [hexp1, hexp2, h1, h2]; ring
  have hbound2 : |G.im| + |G.re| ≤ marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a) := by
    nlinarith [hRebound, hImbound]
  have hfinal : marginP a ^ 2 * (marginE0 ρ₀ a * (marginE0 ρ₀ a - 2 * marginEplus ρ₀ a))
      - 2 * E * marginP a * (2 * marginEplus ρ₀ a + marginE0 ρ₀ a)
    ≤ (|G.im| - E) ^ 2 - (|G.re| + E) ^ 2 := by
    rw [hsplit]
    nlinarith [hmargin, hbound2, hEnn]
  rw [hre2]
  linarith [hfinal, htransfer]

/-! ## Part 8 — the margin's asymptotics: the four explicit conditions -/

/-- The dial's error bound, majorized uniformly on the strip. -/
theorem marginErrorBoundAt_inv_le (ρ₀ : ℂ) (a : ℝ) (ha : 0 < a)
    (hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2) :
    marginErrorBoundAt ρ₀ a (1 / a) ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by
  have hc0 : (0:ℝ) ≤ |ρ₀.re - 1 / 2| := abs_nonneg _
  rw [marginErrorBoundAt_inv_eq ρ₀ a ha (by linarith)]
  have hfrac : 2 / (2 - |ρ₀.re - 1 / 2|) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hexp : Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) ≤ Real.exp (-(1 / (2 * a))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -(1 / (2 * a)) = (-(1/2)) / a by field_simp, div_le_div_iff_of_pos_right ha]
    linarith
  have hepos : (0:ℝ) < Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) := Real.exp_pos _
  calc 2 / (2 - |ρ₀.re - 1 / 2|) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a)
      ≤ (4 / 3) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) :=
        mul_le_mul_of_nonneg_right hfrac hepos.le
    _ ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := mul_le_mul_of_nonneg_left hexp (by norm_num)

/-- **The off-resonant/resonant ratio, in closed form**: `E₊ = E₀ · exp(πγ₀/σ₀ − γ₀²/a)`. -/
private lemma margin_exponent_identity (σ g a : ℝ) (hσ : σ ≠ 0) (ha : a ≠ 0) :
    (σ ^ 2 - (2 * g - Real.pi * a / σ) ^ 2) / (4 * a)
      = (σ ^ 2 - (Real.pi * a / σ) ^ 2) / (4 * a) + (Real.pi * g / σ - g ^ 2 / a) := by
  field_simp
  ring

theorem marginEplus_eq_mul (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (a : ℝ) (ha : 0 < a) :
    marginEplus ρ₀ a
      = marginE0 ρ₀ a
        * Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a) := by
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hane : a ≠ 0 := ne_of_gt ha
  unfold marginEplus marginE0 detuning
  rw [← Real.exp_add]
  congr 1
  exact margin_exponent_identity (ρ₀.re - 1 / 2) ρ₀.im a hσ0 hane

/-- `exp(-(K/a)) → 0` as `a → 0⁺`, for `K > 0`. -/
theorem tendsto_exp_neg_div_atZero {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (fun a : ℝ => Real.exp (-(K * (1 / a)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have h := TaperAssembly.tendsto_annulusRate_atZero 0 0 hK
  simpa using h

/-- `(1/a)·exp(-(K/a)) → 0` as `a → 0⁺`, for `K > 0`. -/
theorem tendsto_inv_mul_exp_neg_div_atZero {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (fun a : ℝ => (1 / a) * Real.exp (-(K * (1 / a))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := TaperAssembly.tendsto_annulusRate_atZero 1 0 hK
  simpa using h

/-- The eventual filter facts on `(0, ∞) ∋ a → 0⁺` used throughout Part 8. -/
theorem eventually_pos_le_one :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a ∧ a ≤ 1 := by
  have hev0 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), (0:ℝ) < a :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => hx)
  have hev1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ 1 := by
    have h : Set.Iio (1:ℝ) ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds (by norm_num)
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => le_of_lt hx)
  filter_upwards [hev0, hev1] with a h0 h1 using ⟨h0, h1⟩

/-- Eventually `a ≤ c` for any `c > 0`. -/
theorem eventually_le_const {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ c := by
  have h : Set.Iio c ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds hc
  exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => le_of_lt hx)

/-- Eventually `a < c` for any `c > 0`. -/
theorem eventually_lt_const {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < c := by
  have h : Set.Iio c ∈ nhds (0:ℝ) := isOpen_Iio.mem_nhds hc
  exact Filter.eventually_of_mem (nhdsWithin_le_nhds h) (fun x hx => hx)


/-- The margin's pure real arithmetic, on four opaque reals. -/
private lemma margin_arith (P E0 Ep Err : ℝ) (hP : 2 ≤ P) (hE0 : 1 ≤ E0) (hEp0 : 0 < Ep)
    (hEpq : Ep ≤ E0 / 4) (hErr0 : 0 ≤ Err) (hErrsmall : Err * P * E0 ≤ 1 / 12) :
    (2 : ℝ) ≤ P ^ 2 * (E0 * (E0 - 2 * Ep)) ∧ Err ≤ 1 / 24
      ∧ (1:ℝ) ≤ P ^ 2 * (E0 * (E0 - 2 * Ep)) - 2 * Err * P * (2 * Ep + E0) := by
  have hE00 : (0:ℝ) < E0 := by linarith
  have hP0 : (0:ℝ) < P := by linarith
  have hhalf : E0 / 2 ≤ E0 - 2 * Ep := by linarith
  have hX : (1:ℝ) / 2 ≤ E0 * (E0 - 2 * Ep) := by nlinarith
  have hPsq : (4:ℝ) ≤ P ^ 2 := by nlinarith
  have h1 : (2:ℝ) ≤ P ^ 2 * (E0 * (E0 - 2 * Ep)) := by nlinarith
  have hPE : (2:ℝ) ≤ P * E0 := by nlinarith
  have h2 : Err ≤ 1 / 24 := by nlinarith
  have hprod : Err * P * Ep ≤ Err * P * (E0 / 4) :=
    mul_le_mul_of_nonneg_left hEpq (mul_nonneg hErr0 hP0.le)
  have h3 : 2 * Err * P * (2 * Ep + E0) ≤ 1 / 4 := by nlinarith [hprod, hErrsmall]
  exact ⟨h1, h2, by linarith⟩

/-- **THE MARGIN, EVENTUALLY.** For every small enough width `a`, the taper window at the
resonant frequency has `Re (zeroTransform · ρ₀) ≤ −1` — a NEGATIVE, quantitative margin on
the taper carrier. -/
theorem eventually_taper_margin (ρ₀ : ℂ) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ hx : 1 < windowLevelAt (1 / a),
      (zeroTransform (taperWindow a (resFreq ρ₀ a) (windowLevelAt (1 / a)) hx) ρ₀).re ≤ -1 := by
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hσsq : (0:ℝ) < (ρ₀.re - 1 / 2) ^ 2 := by positivity
  have hγsq : (0:ℝ) < ρ₀.im ^ 2 := by positivity
  have hstripsq : (ρ₀.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hstrip
    nlinarith [this.1, this.2]
  -- (1) the resonant/off-resonant ratio vanishes
  have hratio : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a) ≤ 1 / 4 := by
    have hbase := (tendsto_exp_neg_div_atZero hγsq).const_mul
      (Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2)))
    rw [mul_zero] at hbase
    have hlt := hbase.eventually_lt_const (show (0:ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlt, eventually_pos_le_one] with a hA hB
    have hane : a ≠ 0 := ne_of_gt hB.1
    have heq : Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2)) *
        Real.exp (-(ρ₀.im ^ 2 * (1 / a)))
        = Real.exp (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [heq] at hA
    linarith
  -- (2) the error times the margin's own scale vanishes
  have hErrP : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a ≤ 1 / 12 := by
    have hbase := (tendsto_inv_mul_exp_neg_div_atZero
      (show (0:ℝ) < 7 / 16 by norm_num)).const_mul (2 * Real.sqrt Real.pi / 3)
    rw [mul_zero] at hbase
    have hlt := hbase.eventually_lt_const (show (0:ℝ) < 1 / 12 by norm_num)
    filter_upwards [hlt, eventually_pos_le_one] with a hA hB
    obtain ⟨h0, h1⟩ := hB
    have hane : a ≠ 0 := ne_of_gt h0
    have hinv : (1:ℝ) ≤ 1 / a := by rw [le_div_iff₀ h0]; linarith
    have hE0le : marginE0 ρ₀ a ≤ Real.exp (1 / (16 * a)) := by
      unfold marginE0
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [sq_nonneg (detuning ρ₀ a), hstripsq, h0]
    have hPle : marginP a ≤ Real.sqrt Real.pi / 2 * (1 / a) := by
      unfold marginP
      have hsplit : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * Real.sqrt (1 / a) := by
        rw [show Real.pi / a = Real.pi * (1 / a) by ring, Real.sqrt_mul Real.pi_pos.le]
      rw [hsplit]
      have := sqrt_le_self_of_one_le hinv
      nlinarith [Real.sqrt_nonneg Real.pi, this]
    have hexpprod : Real.exp (-(1 / (2 * a))) * Real.exp (1 / (16 * a))
        = Real.exp (-(7 / 16 * (1 / a))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hE00 : (0:ℝ) < marginE0 ρ₀ a := Real.exp_pos _
    have hP0 : (0:ℝ) < marginP a := by
      unfold marginP
      have : (0:ℝ) < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hchain : (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a
        ≤ 2 * Real.sqrt Real.pi / 3 * ((1 / a) * Real.exp (-(7 / 16 * (1 / a)))) := by
      have hstep1 : (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a
          ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
            * Real.exp (1 / (16 * a)) := by
        have hA1 : (0:ℝ) ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) := by positivity
        have h2 : (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a
            ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
              * marginE0 ρ₀ a := by
          have := mul_le_mul_of_nonneg_left hPle hA1
          nlinarith [this, hE00]
        have h3 : (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
              * marginE0 ρ₀ a
            ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
              * Real.exp (1 / (16 * a)) := by
          have hnn : (0:ℝ) ≤ (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a)) := by
            have := Real.sqrt_nonneg Real.pi
            have : (0:ℝ) ≤ 1 / a := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left hE0le hnn
        linarith
      have heq2 : (4 / 3) * Real.exp (-(1 / (2 * a))) * (Real.sqrt Real.pi / 2 * (1 / a))
            * Real.exp (1 / (16 * a))
          = 2 * Real.sqrt Real.pi / 3 * ((1 / a) * Real.exp (-(7 / 16 * (1 / a)))) := by
        rw [← hexpprod]; ring
      linarith [hstep1, heq2]
    linarith [hchain, hA]
  -- (3) the elementary thresholds
  have hT : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < tunedWidth ρ₀ / 2 := by
    refine eventually_lt_const ?_
    unfold tunedWidth
    have h1 : (0:ℝ) < |(ρ₀.re - 1/2) * ρ₀.im| := by
      refine abs_pos.mpr (mul_ne_zero hσ0 hγ)
    have := Real.pi_pos
    positivity
  have hγa : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ ρ₀.im ^ 2 / (2 * Real.log 2) := by
    refine eventually_le_const ?_
    have hlog : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hE0one : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 ≤ marginE0 ρ₀ a := by
    have hthr : (0:ℝ) < (ρ₀.re - 1 / 2) ^ 2 / Real.pi := by positivity
    filter_upwards [eventually_le_const hthr, eventually_pos_le_one] with a hA hB
    obtain ⟨h0, h1⟩ := hB
    unfold marginE0
    rw [Real.one_le_exp_iff]
    have hd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    have hdsq : (detuning ρ₀ a) ^ 2 ≤ (ρ₀.re - 1 / 2) ^ 2 := by
      rw [hd, div_pow]
      rw [div_le_iff₀ (by positivity)]
      have hπ := Real.pi_pos
      have hle : Real.pi * a ≤ (ρ₀.re - 1 / 2) ^ 2 := by
        rw [le_div_iff₀ hπ] at hA
        linarith [hA]
      have hpa : (0:ℝ) ≤ Real.pi * a := le_of_lt (mul_pos hπ h0)
      have hmul := mul_le_mul hle hle hpa (le_of_lt hσsq)
      nlinarith [hmul]
    have h4a : (0:ℝ) < 4 * a := by linarith
    exact div_nonneg (by linarith [hdsq]) (by linarith)
  have hPtwo : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 ≤ marginP a := by
    have hthr : (0:ℝ) < Real.pi / 16 := by have := Real.pi_pos; positivity
    filter_upwards [eventually_le_const hthr, eventually_pos_le_one] with a hA hB
    obtain ⟨h0, h1⟩ := hB
    unfold marginP
    have hge : (16:ℝ) ≤ Real.pi / a := by
      rw [le_div_iff₀ h0]
      have := Real.pi_pos
      nlinarith [hA]
    have h4 : (4:ℝ) ≤ Real.sqrt (Real.pi / a) := by
      have h16 : Real.sqrt (16:ℝ) ≤ Real.sqrt (Real.pi / a) := Real.sqrt_le_sqrt hge
      have : Real.sqrt (16:ℝ) = 4 := by
        rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [h16, this]
    linarith
  -- assemble
  filter_upwards [hratio, hErrP, hT, hγa, hE0one, hPtwo, eventually_pos_le_one]
    with a hrat hEP hTa hγaa hE01 hP2 hB
  obtain ⟨h0, h1⟩ := hB
  intro hx
  have hE00 : (0:ℝ) < marginE0 ρ₀ a := Real.exp_pos _
  have hEp0 : (0:ℝ) < marginEplus ρ₀ a := Real.exp_pos _
  have hP0 : (0:ℝ) < marginP a := by
    unfold marginP
    have : (0:ℝ) < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hEpq : marginEplus ρ₀ a ≤ marginE0 ρ₀ a / 4 := by
    rw [marginEplus_eq_mul ρ₀ hσ a h0]
    have hex := Real.exp_pos (Real.pi * ρ₀.im / (ρ₀.re - 1 / 2) - ρ₀.im ^ 2 / a)
    nlinarith [hrat, hE00, hex]
  have hErr := marginErrorBoundAt_inv_le ρ₀ a h0 hstrip
  have hErr0 : (0:ℝ) ≤ marginErrorBoundAt ρ₀ a (1 / a) := by
    have hn : |ρ₀.re - 1 / 2| / (2 * a) < 1 / a :=
      lt_inv_of_abs_shift_lt_two a h0 (by linarith [hstrip, abs_nonneg (ρ₀.re - 1/2)])
    unfold marginErrorBoundAt
    have hd : 0 < a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a)) := mul_pos h0 (by linarith [hn])
    have hone : 0 < 1 / (a * (1 / a - |ρ₀.re - 1 / 2| / (2 * a))) := by positivity
    exact le_of_lt (mul_pos (mul_pos hone (Real.exp_pos _)) (Real.exp_pos _))
  have hErrsmall : marginErrorBoundAt ρ₀ a (1 / a) * marginP a * marginE0 ρ₀ a ≤ 1 / 12 := by
    have hPE0 : (0:ℝ) < marginP a * marginE0 ρ₀ a := mul_pos hP0 hE00
    calc marginErrorBoundAt ρ₀ a (1 / a) * marginP a * marginE0 ρ₀ a
        = marginErrorBoundAt ρ₀ a (1 / a) * (marginP a * marginE0 ρ₀ a) := by ring
      _ ≤ ((4 / 3) * Real.exp (-(1 / (2 * a)))) * (marginP a * marginE0 ρ₀ a) :=
          mul_le_mul_of_nonneg_right hErr hPE0.le
      _ = (4 / 3) * Real.exp (-(1 / (2 * a))) * marginP a * marginE0 ρ₀ a := by ring
      _ ≤ 1 / 12 := hEP
  obtain ⟨harith1, harith2, harith3⟩ :=
    margin_arith (marginP a) (marginE0 ρ₀ a) (marginEplus ρ₀ a)
      (marginErrorBoundAt ρ₀ a (1 / a)) hP2 hE01 hEp0 hEpq hErr0 hErrsmall
  -- the phase hypothesis `hEim`
  obtain ⟨hmargin, hRebound, hImbound⟩ :=
    mellinWindow_cosGaussWin_margin_and_bounds ρ₀ hσ hγ a h0 hTa hγaa
  have hbig : (2:ℝ) ≤ (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im ^ 2 := by
    have hsqre : (0:ℝ) ≤ (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).re ^ 2 := sq_nonneg _
    linarith [hmargin, harith1, hsqre]
  have hEim : marginErrorBoundAt ρ₀ a (1 / a)
      ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| := by
    have habs : (1:ℝ) ≤ |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| := by
      have hsq : |(mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im| ^ 2
          = (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im ^ 2 := sq_abs _
      nlinarith [hbig, hsq, abs_nonneg (mellinWindow (cosGaussWin a (resFreq ρ₀ a)) ρ₀).im]
    linarith [harith2, habs]
  have hmain := neg_zeroTransform_taperWindow_ge ρ₀ hσ hγ
    (by linarith [hstrip] : |ρ₀.re - 1 / 2| < 2) a h0 hTa hγaa hEim
  linarith [le_trans harith3 hmain]

/-! ## Part 9 — the knife, assembled on the taper carrier -/

/-- The dressed transform vanishes at every annihilated point. -/
theorem mellinWindow_annihilatorOp_eq_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    {rs : List ℂ} {ρ' : ℂ} (hmem : ((ρ' - 1 / 2) ^ 2) ∈ rs) :
    mellinWindow (annihilatorOp rs g) ρ' = 0 := by
  rw [mellinWindow_annihilatorOp hg rs ρ']
  have hzero : (0 : ℂ) ∈ rs.map (fun r => ((ρ' - 1 / 2) ^ 2 - r)
      * ((ρ' - 1 / 2) ^ 2 - (starRingEnd ℂ) r)) :=
    List.mem_map.mpr ⟨(ρ' - 1 / 2) ^ 2, hmem, by rw [sub_self, zero_mul]⟩
  rw [List.prod_eq_zero hzero, zero_mul]

/-- Real-scalar dressing composes exactly (the `AnnihilatorTail.annihilatorPoly` twin of
`AnnihilatorAssembly.re_zeroTransform_annihilatorOp_of_real`). -/
theorem re_zeroTransform_annihilatorOp_of_real {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ₀ : ℂ) (hreal : (annihilatorPoly rs ρ₀).im = 0) :
    (zeroTransform (annihilatorOp rs g) ρ₀).re
      = (annihilatorPoly rs ρ₀).re ^ 2 * (zeroTransform g ρ₀).re := by
  have hmw : mellinWindow (annihilatorOp rs g) ρ₀ = annihilatorPoly rs ρ₀ * mellinWindow g ρ₀ :=
    mellinWindow_annihilatorOp hg rs ρ₀
  have hzt1 : zeroTransform (annihilatorOp rs g) ρ₀ = (mellinWindow (annihilatorOp rs g) ρ₀) ^ 2 :=
    zeroTransform_sq x _ (isWindow_annihilatorOp hg rs) ρ₀
  have hzt2 : zeroTransform g ρ₀ = (mellinWindow g ρ₀) ^ 2 := zeroTransform_sq x g hg ρ₀
  have hsq : (annihilatorPoly rs ρ₀) ^ 2 = (((annihilatorPoly rs ρ₀).re ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, hreal]
    · simp [pow_two, Complex.mul_im, hreal]
  rw [hzt1, hmw, mul_pow, hsq, hzt2, Complex.re_ofReal_mul]

/-- **ZONE 2, REBUILT ON THE TAPER CARRIER.** Given a root list that (i) makes the dressing
REAL and non-zero at `ρ₀` (the phantom-root construction) and (ii) annihilates every zero of
`ξ` in the radius-1 double band except `ρ₀`'s own Klein orbit, the annihilator-dressed
TAPER window at a small enough width makes the Weil form negative.

The window is chosen AFTER the comparison — the quantifier order that `TaperAssembly`'s
residue (1) identified as the source of the obstruction — and the far tail is paid by the
resonance-suppressed envelope (`farConst`, `tendsto_farConst`), never by the
`norm_mellinWindow_le_integral_abs_mul_exp` route the strip cap defeats. -/
theorem exists_window_weilForm_neg_taper
    (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ)
    (hreal : (annihilatorPoly rs ρ₀).im = 0)
    (hne : annihilatorPoly rs ρ₀ ≠ 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∉ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) →
        (|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) → ((ρ'.val - 1 / 2) ^ 2) ∈ rs) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0 := by
  classical
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2 := xiZero_abs_shift_le ρ₀'
  obtain ⟨Mt, hMt0, hMt⟩ := TaperDrift.taper_iteratedDeriv_uniform_bound
  set M : ℝ := |ρ₀.im| + 1 with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; have := abs_nonneg ρ₀.im; linarith
  set A₀ : ℝ := (annihilatorPoly rs ρ₀).re ^ 2 with hA₀def
  have hA₀pos : 0 < A₀ := by
    rw [hA₀def]
    have : (annihilatorPoly rs ρ₀).re ≠ 0 := by
      intro h0
      exact hne (Complex.ext h0 hreal)
    positivity
  set S : ℝ := ∑' ρ : XiZeros, zeroWeight ρ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg zeroWeight_nonneg
  -- the eventual conditions
  have hdel : (0:ℝ) < |ρ₀.re - 1 / 2| / (8 * Real.pi) := by
    have hπ := Real.pi_pos
    have : (0:ℝ) < |ρ₀.re - 1 / 2| := abs_pos.mpr hσ0
    positivity
  have hfarsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), farConst a M Mt rs * S < A₀ := by
    have hbase := (tendsto_farConst M hM Mt hMt0 rs).mul_const S
    rw [zero_mul] at hbase
    exact hbase.eventually_lt_const hA₀pos
  have hall := (eventually_taper_margin ρ₀ hσ hγ hstrip).and
    ((eventually_le_const hdel).and (eventually_pos_le_one.and hfarsmall))
  obtain ⟨a, hmarg, hadel, ⟨h0, h1⟩, hfs⟩ := hall.exists
  -- the window
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set x : ℝ := windowLevelAt (1 / a) with hxdef
  have hx1 : 1 < x := one_lt_windowLevelAt_inv a h0
  set g : ℝ → ℝ := taperWindow a μ x hx1 with hgdef
  have hgwin : IsWindow x g := isWindow_taperWindow _ _ _ _
  set G : ℝ → ℝ := annihilatorOp rs g with hGdef
  have hGwin : IsWindow x G := isWindow_annihilatorOp hgwin rs
  -- the detuning is small
  have hdetabs : |detuning ρ₀ a| ≤ 1 / 8 := by
    have hπ := Real.pi_pos
    have hdd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    rw [hdd, abs_div, abs_of_pos (by positivity : (0:ℝ) < Real.pi * a)]
    rw [div_le_iff₀ (abs_pos.mpr hσ0)]
    have hle : a ≤ |ρ₀.re - 1 / 2| / (8 * Real.pi) := hadel
    rw [le_div_iff₀ (by positivity)] at hle
    linarith [hle]
  have hμabs : |μ| ≤ M := by
    rw [hμdef, hMdef]
    have hres : resFreq ρ₀ a = ρ₀.im - detuning ρ₀ a := rfl
    rw [hres]
    calc |ρ₀.im - detuning ρ₀ a| ≤ |ρ₀.im| + |detuning ρ₀ a| := by
          simpa using abs_sub _ _
      _ ≤ |ρ₀.im| + 1 := by linarith [hdetabs]
  -- the margin at ρ₀, dressed
  have hzt_neg : (zeroTransform G ρ₀).re < 0 := by
    rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
    have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
    nlinarith [hA₀pos, hgneg]
  -- the far tail
  refine ⟨x, hx1, G, hGwin, ?_⟩
  refine weilForm_neg_of_annihilated_near_of_dominated_far x hx1 G hGwin ρ₀'
    {ρ' : XiZeros | |ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1}
    hzt_neg ?_ (farConst a M Mt rs) (farConst_nonneg a M hM Mt hMt0 rs h0) ?_ ?_
  · -- annihilated on the near set
    intro ρ' hnear horb
    exact mellinWindow_annihilatorOp_eq_zero hgwin (hann ρ' horb hnear)
  · -- dominated off the near set
    intro ρ' hnear
    have hnot : ¬(|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) := hnear
    push_neg at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hres : μ = ρ₀.im - detuning ρ₀ a := rfl
    have hfar1 : 7 / 8 ≤ |ρ'.val.im + μ| := by
      have hrw : ρ'.val.im + μ = (ρ'.val.im + ρ₀.im) - detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have := abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)
      have h2 : |(ρ'.val.im + ρ₀.im) - detuning ρ₀ a|
          ≥ |ρ'.val.im + ρ₀.im| - |detuning ρ₀ a| := by
        linarith [abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)]
      linarith [hn2, hdetabs, h2]
    have hfar2 : 7 / 8 ≤ |ρ'.val.im - μ| := by
      have hrw : ρ'.val.im - μ = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have h2 : |(ρ'.val.im - ρ₀.im) + detuning ρ₀ a|
          ≥ |ρ'.val.im - ρ₀.im| - |detuning ρ₀ a| := by
        have := abs_sub_abs_le_abs_sub (ρ'.val.im - ρ₀.im) (-(detuning ρ₀ a))
        rw [abs_neg] at this
        have heq : (ρ'.val.im - ρ₀.im) - (-(detuning ρ₀ a))
            = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by ring
        rw [heq] at this
        linarith [this]
      linarith [hn1, hdetabs, h2]
    exact far_term_le a h0 h1 μ M hM hμabs Mt hMt0 hMt rs ρ' hfar1 hfar2
  · -- the domination inequality
    have hdressed : (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re
        ≤ -A₀ := by
      have hdiv : (1:ℝ) ≤ (xiDivisor ρ₀'.val : ℝ) := by
        exact_mod_cast xiDivisor_pos_of_zero ρ₀'.property
      have hre : (zeroTransform G ρ₀'.val).re = A₀ * (zeroTransform g ρ₀).re := by
        rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
      have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
      rw [hre]
      nlinarith [hdiv, hA₀pos, hgneg]
    linarith [hfs, hdressed]

/-- `exists_window_weilForm_neg_taper` with the dressed window exposed: the negative window is `annihilatorOp rs g`. -/
theorem exists_window_weilForm_neg_taper_dressed
    (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ)
    (hreal : (annihilatorPoly rs ρ₀).im = 0)
    (hne : annihilatorPoly rs ρ₀ ≠ 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∉ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) →
        (|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) → ((ρ'.val - 1 / 2) ^ 2) ∈ rs) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x (annihilatorOp rs g) < 0 := by
  classical
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2 := xiZero_abs_shift_le ρ₀'
  obtain ⟨Mt, hMt0, hMt⟩ := TaperDrift.taper_iteratedDeriv_uniform_bound
  set M : ℝ := |ρ₀.im| + 1 with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; have := abs_nonneg ρ₀.im; linarith
  set A₀ : ℝ := (annihilatorPoly rs ρ₀).re ^ 2 with hA₀def
  have hA₀pos : 0 < A₀ := by
    rw [hA₀def]
    have : (annihilatorPoly rs ρ₀).re ≠ 0 := by
      intro h0
      exact hne (Complex.ext h0 hreal)
    positivity
  set S : ℝ := ∑' ρ : XiZeros, zeroWeight ρ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg zeroWeight_nonneg
  -- the eventual conditions
  have hdel : (0:ℝ) < |ρ₀.re - 1 / 2| / (8 * Real.pi) := by
    have hπ := Real.pi_pos
    have : (0:ℝ) < |ρ₀.re - 1 / 2| := abs_pos.mpr hσ0
    positivity
  have hfarsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), farConst a M Mt rs * S < A₀ := by
    have hbase := (tendsto_farConst M hM Mt hMt0 rs).mul_const S
    rw [zero_mul] at hbase
    exact hbase.eventually_lt_const hA₀pos
  have hall := (eventually_taper_margin ρ₀ hσ hγ hstrip).and
    ((eventually_le_const hdel).and (eventually_pos_le_one.and hfarsmall))
  obtain ⟨a, hmarg, hadel, ⟨h0, h1⟩, hfs⟩ := hall.exists
  -- the window
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set x : ℝ := windowLevelAt (1 / a) with hxdef
  have hx1 : 1 < x := one_lt_windowLevelAt_inv a h0
  set g : ℝ → ℝ := taperWindow a μ x hx1 with hgdef
  have hgwin : IsWindow x g := isWindow_taperWindow _ _ _ _
  set G : ℝ → ℝ := annihilatorOp rs g with hGdef
  have hGwin : IsWindow x G := isWindow_annihilatorOp hgwin rs
  -- the detuning is small
  have hdetabs : |detuning ρ₀ a| ≤ 1 / 8 := by
    have hπ := Real.pi_pos
    have hdd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    rw [hdd, abs_div, abs_of_pos (by positivity : (0:ℝ) < Real.pi * a)]
    rw [div_le_iff₀ (abs_pos.mpr hσ0)]
    have hle : a ≤ |ρ₀.re - 1 / 2| / (8 * Real.pi) := hadel
    rw [le_div_iff₀ (by positivity)] at hle
    linarith [hle]
  have hμabs : |μ| ≤ M := by
    rw [hμdef, hMdef]
    have hres : resFreq ρ₀ a = ρ₀.im - detuning ρ₀ a := rfl
    rw [hres]
    calc |ρ₀.im - detuning ρ₀ a| ≤ |ρ₀.im| + |detuning ρ₀ a| := by
          simpa using abs_sub _ _
      _ ≤ |ρ₀.im| + 1 := by linarith [hdetabs]
  -- the margin at ρ₀, dressed
  have hzt_neg : (zeroTransform G ρ₀).re < 0 := by
    rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
    have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
    nlinarith [hA₀pos, hgneg]
  -- the far tail
  refine ⟨x, hx1, g, hgwin, ?_⟩
  refine weilForm_neg_of_annihilated_near_of_dominated_far x hx1 G hGwin ρ₀'
    {ρ' : XiZeros | |ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1}
    hzt_neg ?_ (farConst a M Mt rs) (farConst_nonneg a M hM Mt hMt0 rs h0) ?_ ?_
  · -- annihilated on the near set
    intro ρ' hnear horb
    exact mellinWindow_annihilatorOp_eq_zero hgwin (hann ρ' horb hnear)
  · -- dominated off the near set
    intro ρ' hnear
    have hnot : ¬(|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) := hnear
    push_neg at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hres : μ = ρ₀.im - detuning ρ₀ a := rfl
    have hfar1 : 7 / 8 ≤ |ρ'.val.im + μ| := by
      have hrw : ρ'.val.im + μ = (ρ'.val.im + ρ₀.im) - detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have := abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)
      have h2 : |(ρ'.val.im + ρ₀.im) - detuning ρ₀ a|
          ≥ |ρ'.val.im + ρ₀.im| - |detuning ρ₀ a| := by
        linarith [abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)]
      linarith [hn2, hdetabs, h2]
    have hfar2 : 7 / 8 ≤ |ρ'.val.im - μ| := by
      have hrw : ρ'.val.im - μ = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have h2 : |(ρ'.val.im - ρ₀.im) + detuning ρ₀ a|
          ≥ |ρ'.val.im - ρ₀.im| - |detuning ρ₀ a| := by
        have := abs_sub_abs_le_abs_sub (ρ'.val.im - ρ₀.im) (-(detuning ρ₀ a))
        rw [abs_neg] at this
        have heq : (ρ'.val.im - ρ₀.im) - (-(detuning ρ₀ a))
            = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by ring
        rw [heq] at this
        linarith [this]
      linarith [hn1, hdetabs, h2]
    exact far_term_le a h0 h1 μ M hM hμabs Mt hMt0 hMt rs ρ' hfar1 hfar2
  · -- the domination inequality
    have hdressed : (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re
        ≤ -A₀ := by
      have hdiv : (1:ℝ) ≤ (xiDivisor ρ₀'.val : ℝ) := by
        exact_mod_cast xiDivisor_pos_of_zero ρ₀'.property
      have hre : (zeroTransform G ρ₀'.val).re = A₀ * (zeroTransform g ρ₀).re := by
        rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
      have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
      rw [hre]
      nlinarith [hdiv, hA₀pos, hgneg]
    linarith [hfs, hdressed]


/-! ## Axiom audit (project convention: printed in-file) -/

#print axioms weilForm_neg_of_annihilated_near_of_dominated_far
#print axioms cgCoeff_le
#print axioms norm_mellinWindow_taperWindow_le_farSup
#print axioms drift_le_majorant
#print axioms norm_mellinWindow_taperWindow_pow_le_majorant
#print axioms far_key_bound
#print axioms far_term_le
#print axioms farConst_le_rate
#print axioms tendsto_farConst
#print axioms neg_zeroTransform_taperWindow_ge
#print axioms eventually_taper_margin
#print axioms exists_window_weilForm_neg_taper

end RiemannHypothesis.ZoneTwoTaper
