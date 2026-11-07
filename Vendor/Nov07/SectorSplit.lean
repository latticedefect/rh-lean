-- VENDORED from intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean@38600b3c (whole file; commit 38600b3c, the Fourier-sector split of a projection commuting with a self-adjoint involution): the module laid out at Gate A as Plans.Nov07.SectorSplit, minus the
-- declarations frozen in ['Def_RH_Sonin_SectorSplit'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit47. Do not edit; regenerate.
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Definitions.Def_RH_Sonin_SectorSplit

/-!
# SectorSplit: a projection commuting with an involution splits into two sector projections

Tom: "please attempt in lean", "can you test in lean instead" (hints register H98; zq_switch amendment 2, item 1).

In a complex `*`-algebra, let `S` be a self-adjoint idempotent and `F` a self-adjoint involution (`F * F = 1`) with
`F * S = S * F`. Then `S (1 + F) / 2` and `S (1 - F) / 2` are self-adjoint idempotents, they sum to `S`, their product is
`0`, and in a star-ordered algebra every form `U P U*` with `P` one of them is nonnegative. With `S` the Sonin projection
`1 - P_Λ ∨ P̂_Λ` and `F` the semilocal Fourier transform (which swaps `P_Λ` and `P̂_Λ`), this is the exact Fourier-sector
split `G_cand = G⁺ + G⁻`, `G± ≥ 0`, of Connes's semilocal Sonin double.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean`.
Checked with the lean-lsp `lean_run_code` and `lake env lean` at the pin: every theorem below depends on at most
`[propext, Classical.choice, Quot.sound]`.
-/

namespace RH.Thesis.CC.Skel.FourierSector

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]







omit [StarRing A] [StarModule ℂ A] in
/-- The two sectors sum to `S`. This is `G_cand = G⁺ + G⁻` for the semilocal Sonin double. -/
theorem sector_add_vendored (S F : A) : sectorPlus S F + sectorMinus S F = S := by
  unfold sectorPlus sectorMinus
  rw [← smul_add, mul_add, mul_sub, mul_one]
  rw [show S + S * F + (S - S * F) = (2 : ℂ) • S by rw [two_smul]; abel]
  rw [smul_smul]; norm_num

/-- For `ε = ±1`, a self-adjoint idempotent `S` and a self-adjoint involution `F` commuting with it,
`(1/2) • (S * (1 + ε • F))` is a self-adjoint idempotent. Both Fourier sectors of the Sonin projection are projections. -/
theorem sector_isStarProjection_aux_vendored (S F : A) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hS : IsStarProjection S) (hF : IsSelfAdjoint F) (hFF : F * F = 1) (hc : F * S = S * F) :
    IsStarProjection ((1 / 2 : ℂ) • (S * (1 + ε • F))) := by
  have hεr : star ε = ε := by rcases hε with h | h <;> simp [h]
  have hSS : S * S = S := hS.isIdempotentElem
  have hSs : star S = S := hS.isSelfAdjoint
  have hFs : star F = F := hF
  have e0 : S * (1 + ε • F) = S + ε • (S * F) := by rw [mul_add, mul_one, mul_smul_comm]
  have e1 : S * (S * F) = S * F := by rw [← mul_assoc, hSS]
  have e2 : S * F * S = S * F := by rw [mul_assoc, hc, ← mul_assoc, hSS]
  have e3 : S * F * (S * F) = S := by rw [← mul_assoc, e2, mul_assoc, hFF, mul_one]
  rw [e0]
  constructor
  · show _ * _ = _
    rw [smul_mul_smul_comm]
    have : (S + ε • (S * F)) * (S + ε • (S * F)) = (2 : ℂ) • (S + ε • (S * F)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hSS, e1, e2, e3]
      rcases hε with rfl | rfl <;> module
    rw [this, smul_smul]; norm_num
  · show star _ = _
    rw [star_smul, star_add, star_smul, star_mul, hεr, hFs, hSs, ← hc]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [h12, show F * S = S * F from hc]

/-- The `+1` sector of a self-adjoint idempotent commuting with a self-adjoint involution is a self-adjoint idempotent. -/
theorem sectorPlus_isStarProjection_vendored (S F : A)
    (hS : IsStarProjection S) (hF : IsSelfAdjoint F) (hFF : F * F = 1) (hc : F * S = S * F) :
    IsStarProjection (sectorPlus S F) := by
  simpa [sectorPlus] using sector_isStarProjection_aux_vendored S F 1 (Or.inl rfl) hS hF hFF hc

/-- The `-1` sector of a self-adjoint idempotent commuting with a self-adjoint involution is a self-adjoint idempotent. -/
theorem sectorMinus_isStarProjection_vendored (S F : A)
    (hS : IsStarProjection S) (hF : IsSelfAdjoint F) (hFF : F * F = 1) (hc : F * S = S * F) :
    IsStarProjection (sectorMinus S F) := by
  simpa [sectorMinus, sub_eq_add_neg] using
    sector_isStarProjection_aux_vendored S F (-1) (Or.inr rfl) hS hF hFF hc

omit [StarModule ℂ A] in
/-- The two sectors are orthogonal: `sectorPlus S F * sectorMinus S F = 0`. -/
theorem sector_mul_vendored (S F : A) (hS : IsStarProjection S) (hFF : F * F = 1) (hc : F * S = S * F) :
    sectorPlus S F * sectorMinus S F = 0 := by
  unfold sectorPlus sectorMinus
  rw [smul_mul_smul_comm]
  have hSS : S * S = S := hS.isIdempotentElem
  have : S * (1 + F) * (S * (1 - F)) = 0 := by
    rw [mul_assoc, ← mul_assoc (1 + F), show (1 + F) * S = S * (1 + F) by
      rw [add_mul, mul_add, one_mul, mul_one, hc], mul_assoc, ← mul_assoc S S, hSS]
    rw [show (1 + F) * (1 - F) = 1 - F * F by noncomm_ring, hFF, sub_self]; simp
  rw [this, smul_zero]

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- For a self-adjoint idempotent `P`, `U * P * star U` is nonnegative. Applied to the two sectors, both sector forms
`G±` of the Sonin double are nonnegative. -/
theorem sector_form_nonneg_vendored [PartialOrder A] [StarOrderedRing A] (P U : A) (hP : IsStarProjection P) :
    0 ≤ U * P * star U := by
  have : U * P * star U = (U * P) * star (U * P) := by
    rw [star_mul, hP.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc U P P, hP.isIdempotentElem]
  rw [this]; exact mul_star_self_nonneg _

omit [StarRing A] [StarModule ℂ A] in
/-- The sector forms add up: `U S⁺ V + U S⁻ V = U S V`. This is `G⁺ + G⁻ = G_cand` on window forms. -/
theorem sector_form_add_vendored (S F U V : A) :
    U * sectorPlus S F * V + U * sectorMinus S F * V = U * S * V := by
  rw [← add_mul, ← mul_add, sector_add_vendored]

end RH.Thesis.CC.Skel.FourierSector
