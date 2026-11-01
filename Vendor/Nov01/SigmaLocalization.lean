-- VENDORED from intake/raw/plans_2026-11-01/hasse/SigmaLocalization.lean@8cebe31 (whole file; namespace ClassicalRH.SigmaLocalization): the module laid out at Gate A as Plans.Nov01.SigmaLocalization, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23. Do not edit; regenerate.
import Mathlib
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# σ-localization: L(σ₁, s) = ζ(s) · ζ(s-1)

The divisor function σ₁(n) = Σ_{d|n} d is the Dirichlet convolution
of the constant function 1 and the identity function id. Therefore:

  L(σ₁, s) = L(1, s) · L(id, s) = ζ(s) · ζ(s-1)

This connects the Eisenstein eigenvalues (ℓ+1) of the Hecke operator
to the Riemann zeta function, via the Eichler-Selberg trace formula.

All ingredients from Mathlib:
- `ArithmeticFunction.zeta_mul_pow_eq_sigma`: σ_k = ζ_arith * pow k
- `ArithmeticFunction.coe_mul`: convolution ⇑f ⇑g = ⇑(f * g)
- `LSeries_convolution'`: L(conv f g) = L(f) · L(g)
- `ArithmeticFunction.LSeries_zeta_eq_riemannZeta`: L(ζ_arith) = ζ
-/

namespace RH.Thesis.SigmaLocalization

open ArithmeticFunction Complex

/-- L(n ↦ n, s) = ζ(s-1) for Re(s) > 2. -/
theorem LSeries_id_eq_riemannZeta_sub_one_vendored {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (n : ℂ)) s = riemannZeta (s - 1) := by
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
    field_simp

/-- The σ-localization theorem: L(σ₁, s) = ζ(s) · ζ(s-1) for Re(s) > 2. -/
theorem sigma_localization_vendored {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) s =
    riemannZeta s * riemannZeta (s - 1) := by
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hsum_id : LSeriesSummable (fun n => (n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ))
      = ⇑(↑(ArithmeticFunction.pow 1) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => (n : ℂ)) = (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv, LSeries_convolution' hsum_zeta hsum_id,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1,
      LSeries_id_eq_riemannZeta_sub_one_vendored hs]

end RH.Thesis.SigmaLocalization
