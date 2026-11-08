-- VENDORED from intake/raw/plans_2026-11-07/fold_rungs/PrimePath.lean@a6d663e4 (whole file; commit a6d663e4, the path the primes take down the rungs: two copies of the primes per rung, their mirror and merge at rung 2, the summability edge sigma > 1, the photon eigenvalue and the Ramanujan edge): the module laid out at Gate A as Plans.Nov07.PrimePath, minus the
-- declarations frozen in ['Def_RH_Rung_PrimePath'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit49. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_FoldOrbits
import Definitions.Def_RH_Rung_PrimePath

/-!
# The path the primes take down the rungs

The rung function `M_D(w) = ζ(w) ζ(w − D/2 + 1)` carries two copies of the primes: where both Dirichlet series converge,
`−M_D'/M_D(w) = Σ Λ(n) n^{−w} + Σ Λ(n) n^{−(w − D/2 + 1)}`. On the rung's midline `w = D/4 + iτ` the two copies sit at real
parts `D/4` and `1 − D/4`, mirror images about `½`, and they merge exactly at rung 2, where `M_2 = ζ²` and the log-derivative
is twice `ζ`'s (the `2` of Weil's prime comb). The prime weights `Λ(n) n^{−σ}` are summable exactly when `σ > 1`: the first
copy converges on the midline exactly above rung 4, and the second copy never does for `D ≥ 0`. The photon's Hecke
eigenvalue at rung `D`, `p^{D/4} + p^{1−D/4}` (the Eisenstein eigenvalue at `s = D/4`), is `p + 1` at rung 4, at least
`2√p` everywhere, and equal to `2√p` (the Ramanujan edge) at rung 2.
-/

open Complex RH.FoldOrbits
open scoped ArithmeticFunction.vonMangoldt

namespace RH.PrimePath

/-- **Two copies of the primes in every rung.** Where both series converge (`Re w > 1`, `Re(w − D/2 + 1) > 1`),
`−M_D'/M_D(w) = L(Λ, w) + L(Λ, w − D/2 + 1)`. -/
theorem neg_logDeriv_rungM_vendored (D : ℝ) {w : ℂ} (h1 : 1 < w.re) (h2 : 1 < (w - (D : ℂ) / 2 + 1).re) :
    -logDeriv (rungM D) w =
      LSeries (fun n => (Λ n : ℂ)) w + LSeries (fun n => (Λ n : ℂ)) (w - (D : ℂ) / 2 + 1) := by
  have hz1 : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1.le
  have hz2 : riemannZeta (w - (D : ℂ) / 2 + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2.le
  have hne1 : w ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hne2 : w - (D : ℂ) / 2 + 1 ≠ 1 := by intro h; rw [h] at h2; simp at h2
  have hd1 : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hne1
  have hd2 : DifferentiableAt ℂ riemannZeta (w - (D : ℂ) / 2 + 1) := differentiableAt_riemannZeta hne2
  have hgd : DifferentiableAt ℂ (fun z : ℂ => z - (D : ℂ) / 2 + 1) w := by fun_prop
  have hg : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z - (D : ℂ) / 2 + 1)) w :=
    DifferentiableAt.comp w hd2 hgd
  have hlog2 : logDeriv (fun z : ℂ => riemannZeta (z - (D : ℂ) / 2 + 1)) w =
      logDeriv riemannZeta (w - (D : ℂ) / 2 + 1) := by
    have h := logDeriv_comp (f := riemannZeta) (g := fun z : ℂ => z - (D : ℂ) / 2 + 1) hd2 hgd
    have hderiv : deriv (fun z : ℂ => z - (D : ℂ) / 2 + 1) w = 1 := by
      rw [deriv_add_const, deriv_sub_const, deriv_id'']
    rw [hderiv, mul_one] at h
    exact h
  have hmul : rungM D = fun z : ℂ => riemannZeta z * riemannZeta (z - (D : ℂ) / 2 + 1) := by
    funext z; rfl
  rw [hmul, logDeriv_mul w hz1 hz2 hd1 hg, hlog2,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2, logDeriv_apply, logDeriv_apply]
  ring

/-- On the midline `w = D/4 + iτ` the second copy's exponent is `(1 − D/4) + iτ`. -/
theorem midline_second_copy_vendored (D τ : ℝ) :
    ((D : ℂ) / 4 + τ * I) - (D : ℂ) / 2 + 1 = ((1 - D / 4 : ℝ) : ℂ) + τ * I := by
  push_cast; ring

/-- The two copies' real parts `D/4` and `1 − D/4` are mirror images about `½`. -/
theorem copies_mirror_vendored (D : ℝ) : (D / 4 + (1 - D / 4)) / 2 = 1 / 2 := by ring

/-- **The two copies merge exactly at rung 2.** -/
theorem copies_merge_iff_vendored (D : ℝ) : D / 4 = 1 - D / 4 ↔ D = 2 := by
  constructor <;> intro h <;> linarith

/-- At rung 2 the rung function is `ζ²`. -/
theorem rungM_two_vendored (w : ℂ) : rungM 2 w = riemannZeta w ^ 2 := by
  unfold rungM
  have : w - ((2 : ℝ) : ℂ) / 2 + 1 = w := by push_cast; ring
  rw [this, sq]

/-- **At rung 2 the copies coincide: the log-derivative is twice `ζ`'s**, the `2` of Weil's prime comb. -/
theorem neg_logDeriv_rungM_two_vendored {w : ℂ} (h1 : 1 < w.re) :
    -logDeriv (rungM 2) w = 2 * LSeries (fun n => (Λ n : ℂ)) w := by
  have e : w - ((2 : ℝ) : ℂ) / 2 + 1 = w := by push_cast; ring
  have h := neg_logDeriv_rungM_vendored 2 h1 (by rw [e]; exact h1)
  rw [e] at h
  rw [h]; ring

/-- **The prime weights `Λ(n) n^{−σ}` are summable exactly when `σ > 1`.** -/
theorem summable_vonMangoldt_rpow_iff_vendored (σ : ℝ) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-σ)) ↔ 1 < σ := by
  constructor
  · intro hs
    by_contra hσ
    push_neg at hσ
    have hp : Summable (fun p : Nat.Primes => Λ p * ((p : ℕ) : ℝ) ^ (-σ)) :=
      hs.comp_injective Subtype.val_injective
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hq : Summable (fun p : Nat.Primes => Real.log 2 * (1 / ((p : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hp
      · have : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.pos
        positivity
      · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
        have hp1 : (1 : ℝ) ≤ (p : ℕ) := by linarith
        rw [ArithmeticFunction.vonMangoldt_apply_prime p.prop]
        have hlog : Real.log 2 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_le_log (by norm_num) hp2
        have hpow : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
        rw [Real.rpow_neg_one] at hpow
        have hpos : (0 : ℝ) < ((p : ℕ) : ℝ)⁻¹ := by positivity
        calc Real.log 2 * (1 / ((p : ℕ) : ℝ)) = Real.log 2 * ((p : ℕ) : ℝ)⁻¹ := by rw [one_div]
          _ ≤ Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) := by
            apply mul_le_mul hlog hpow hpos.le (Real.log_nonneg hp1)
    have := (hq.mul_left (Real.log 2)⁻¹)
    apply Nat.Primes.not_summable_one_div
    refine this.congr fun p => ?_
    field_simp
  · intro hσ
    have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
    have hn := (summable_norm_iff.mpr hL)
    refine hn.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [if_neg hn0.ne', Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- **The first copy converges on the midline exactly above rung 4.** -/
theorem first_copy_summable_iff_vendored (D : ℝ) :
    Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(D / 4))) ↔ 4 < D := by
  rw [summable_vonMangoldt_rpow_iff_vendored]; constructor <;> intro h <;> linarith

/-- **The second copy never converges on the midline of a rung `D ≥ 0`.** -/
theorem second_copy_not_summable_vendored {D : ℝ} (hD : 0 ≤ D) :
    ¬ Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-(1 - D / 4))) := by
  rw [summable_vonMangoldt_rpow_iff_vendored]; linarith




/-- At rung 4 the photon's eigenvalue is `p + 1`. -/
theorem photonEigen_four_vendored (p : ℕ) : photonEigen 4 p = p + 1 := by
  unfold photonEigen
  norm_num

/-- At rung 2 the photon's eigenvalue is `2√p`, the Ramanujan edge. -/
theorem photonEigen_two_vendored (p : ℕ) : photonEigen 2 p = 2 * Real.sqrt p := by
  unfold photonEigen
  rw [Real.sqrt_eq_rpow]
  norm_num
  ring

/-- **The photon's eigenvalue is at least the Ramanujan edge `2√p` at every rung.** -/
theorem two_sqrt_le_photonEigen_vendored (D : ℝ) {p : ℕ} (hp : 0 < p) : 2 * Real.sqrt p ≤ photonEigen D p := by
  unfold photonEigen
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set x := (p : ℝ) ^ (D / 4 - 1 / 2) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos hp' _
  have h1 : (p : ℝ) ^ (D / 4) = Real.sqrt p * x := by
    rw [Real.sqrt_eq_rpow, hx, ← Real.rpow_add hp']; ring_nf
  have h2 : (p : ℝ) ^ (1 - D / 4) = Real.sqrt p * x⁻¹ := by
    rw [Real.sqrt_eq_rpow, hx, ← Real.rpow_neg hp'.le, ← Real.rpow_add hp']; ring_nf
  rw [h1, h2]
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hamgm : 2 ≤ x + x⁻¹ := by
    have := sq_nonneg (x - 1)
    have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
    nlinarith [inv_pos.mpr hxpos]
  nlinarith

end RH.PrimePath
