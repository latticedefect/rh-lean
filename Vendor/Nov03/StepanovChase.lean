-- VENDORED from intake/raw/plans_2026-11-03/stepanov_chase/StepanovChase.lean@95891d37 (whole file; commit 95891d37, the curves-versus-zeta obstruction pieces): the module laid out at Gate A as Plans.Nov03.StepanovChase, minus the
-- declarations frozen in [], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib

/-!
# Why the curves proof of RH does not carry to ζ, and what replaces its one char-`p` lemma (2026-11-03)
Tom: "chase it please", "try it". The P2M Bombieri–Stepanov proof (`Vendor/P2M/Sol/S_WeilStepanov_weil_stepanov.lean`)
uses characteristic `p` in exactly one engine lemma, `hasseDeriv_X_pow_card_eq_zero` (l.534): `hasseDeriv b (X^q) = 0`
for `0 < b < q`, the collapse `(X+Y)^{jq} ≡ X^{jq} (mod Y^q)` that makes the auxiliary polynomial vanish to high order
for free (plus `FiniteField.pow_card`, Frobenius fixing the rational points). Here:
* `hasseDeriv_X_pow_ne_zero_charZero`: in characteristic 0 that lemma is false — the exact single obstruction.
* `adams_lifts_frobenius`, `adams_collapse_mod_p`: over ℤ the Adams operation `ψ^p = expand p` lifts Frobenius for
  every prime at once, and the collapse survives mod `p`.
Pure Mathlib, standard axioms (checked with `lean_run_code`). Intake (not built).
-/

open Polynomial

namespace RH.StepanovChase

/-- Stepanov's char-`p` collapse `hasseDeriv b (X^q) = 0` fails in characteristic 0 (for every `b ≤ q`). -/
theorem hasseDeriv_X_pow_ne_zero_charZero_vendored {F : Type*} [Field F] [CharZero F] {q b : ℕ} (hbq : b ≤ q) :
    hasseDeriv b ((X : F[X]) ^ q) ≠ 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial, mul_one]
  intro h
  have := congrArg (fun p => coeff p (q - b)) h
  simp only [coeff_monomial, coeff_zero] at this
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos hbq).ne') this

/-- The char-0 Frobenius lift (Adams operation `ψ^p = expand p`) keeps the collapse mod `p`. -/
theorem adams_collapse_mod_p_vendored (p n b : ℕ) [hp : Fact p.Prime] (hb0 : 0 < b) (hb : b < p ^ n) :
    (hasseDeriv b ((X : ℤ[X]) ^ (p ^ n))).map (Int.castRingHom (ZMod p)) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial, mul_one, Polynomial.map_monomial]
  have hdvd : p ∣ (p ^ n).choose b := hp.out.dvd_choose_pow (by omega) (by omega)
  have : (((p ^ n).choose b : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  simp [this]

/-- `ψ^p` lifts Frobenius: mod `p`, `expand p f = f^p` for every integer polynomial `f`. -/
theorem adams_lifts_frobenius_vendored (p : ℕ) [Fact p.Prime] (f : ℤ[X]) :
    (expand ℤ p f).map (Int.castRingHom (ZMod p)) = (f.map (Int.castRingHom (ZMod p))) ^ p := by
  rw [map_expand, ZMod.expand_card]

/-- The Adams operations form one commuting family over ℤ: `ψ^m ∘ ψ^n = ψ^{mn}` (all primes at once). -/
theorem adams_comp (m n : ℕ) (f : ℤ[X]) : expand ℤ m (expand ℤ n f) = expand ℤ (m * n) f := by
  rw [← expand_mul]

theorem adams_comm_vendored (m n : ℕ) (f : ℤ[X]) : expand ℤ m (expand ℤ n f) = expand ℤ n (expand ℤ m f) := by
  rw [← expand_mul, ← expand_mul, mul_comm]

/-- The product-formula step that would replace exact char-`p` vanishing in a characteristic-0 Stepanov count:
an integer divisible by `M` with archimedean size below `M` is zero. -/
theorem product_formula_step {M N : ℤ} (hdvd : M ∣ N) (hsmall : |N| < M) : N = 0 :=
  Int.eq_zero_of_abs_lt_dvd hdvd hsmall

end RH.StepanovChase
