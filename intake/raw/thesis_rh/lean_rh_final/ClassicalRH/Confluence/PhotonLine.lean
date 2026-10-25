import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import ClassicalRH.BrandtData

/-!
# `PhotonLine` — the Eisenstein direction's L-function and its Ward identity

Self-contained in the RH tree (Tom's rule, 2026-07-02: "keep everything in
RH — as its own thing"). Two facts, one line:

* `sigma_localization` — **L(σ₁, s) = ζ(s)·ζ(s−1)** for Re s > 2: the
  photon/Eisenstein direction's L-function IS the product of two zetas —
  pure Mathlib (Dirichlet convolution 1 ∗ id = σ₁), no external
  dependencies. (Also proved in the YM companion tree — concordant,
  independent compilations.)
* `ward_row_sums` — every row of THIS TREE's own Brandt literal `B167`
  sums to 3 = q + 1 = σ₁(2), by kernel `decide`: the photon eigenvalue as
  an exact integer identity on the operator whose windows the certified
  ladder measures.

Together: the direction the pole pays (the one ghost, C3/92/95/96) carries
the divisor eigenvalue σ₁(n) at every tooth (124: all n ≤ 30; kernel here
at n = 2), and its L-function is ζ(s)ζ(s−1) — the clock's spectrum is the
zeta pair, kernel-checked end to end inside one tree.
Statements fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.PhotonLine

open ArithmeticFunction

/-- Auxiliary: `L(id, s) = ζ(s − 1)` for `Re s > 2`. Twin of
`ClassicalRH.SigmaLocalization.LSeries_id_eq_riemannZeta_sub_one` in the YM
companion tree (`YMClay/SigmaLocalization.lean`) — reproduced here so this
tree stays self-contained; same Mathlib v4.28.0, same proof. -/
private theorem LSeries_id_eq_riemannZeta_sub_one {s : ℂ} (hs : 2 < s.re) :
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

/-- **The photon line's L-function**: `L(σ₁, s) = ζ(s)·ζ(s − 1)` for
`Re s > 2` — the Eisenstein direction's arithmetic is the zeta pair
(Dirichlet convolution `ζ ∗ id = σ₁`, pure Mathlib). Twin of
`ClassicalRH.SigmaLocalization.sigma_localization` in the YM companion tree
(`YMClay/SigmaLocalization.lean`, ~30 lines via `LSeries_convolution'` /
`ArithmeticFunction.LSeries_zeta_eq_riemannZeta` / `zeta_mul_pow_eq_sigma`) —
reproduced here (sanctioned twin, not re-derivation of package material) so
the RH tree is self-contained; concordant, independent compilations. -/
theorem sigma_localization {s : ℂ} (hs : 2 < s.re) :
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
      LSeries_id_eq_riemannZeta_sub_one hs]

/-- **The Ward identity on this tree's own operator**: every row of the
Brandt literal `B167` sums to `3 = q + 1 = σ₁(2)` — the photon eigenvalue
as a kernel-checked integer fact. -/
theorem ward_row_sums :
    ∀ i : Fin 15, ∑ j : Fin 15, ClassicalRH.BrandtData.B167 i j = 3 := by
  decide

end ClassicalRH.Confluence.PhotonLine
