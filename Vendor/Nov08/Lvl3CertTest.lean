-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/CertTest.lean@ad79f0d8 (whole file; commit ad79f0d8, the decide +kernel checks of the certificate tables): the module laid out at Gate A as Plans.Nov08.Lvl3CertTest, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3CertData

/-!
# CertTest — the kernel checks of the level-3 block certificate on the tables of `CertData`

Runs every Bool check of `Cert.certCheck` on `CertData.tables`, `CertData.mu`, `CertData.sup` by `decide +kernel` (the row checks
in chunks of ten rows), assembles `certCheck`, and instantiates `Cert.block_psd_of_checks`: positivity of the block for any
minorant `ℓ` that is integrable on `(0, 70]`, bounded there by `sup` and has the moments `mu`. `CertReal` supplies those three
facts for the minorant of `MinorantData` from `Moments`.
-/

namespace RH.LevelThree.KernelBlock.CertTest

open RH.LevelThree.KernelBlock RH.LevelThree.KernelBlock.CertData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem global_ok : ckGlobal tables sup = true := by decide +kernel
theorem cols_ok : ckCols tables = true := by decide +kernel
theorem H_ok : ckH tables mu = true := by decide +kernel

theorem chkA0 : ckAll (rowAOK tables) 0 rowsC0 = true := by decide +kernel
theorem chkA1 : ckAll (rowAOK tables) 10 rowsC1 = true := by decide +kernel
theorem chkA2 : ckAll (rowAOK tables) 20 rowsC2 = true := by decide +kernel
theorem chkA3 : ckAll (rowAOK tables) 30 rowsC3 = true := by decide +kernel
theorem chkA4 : ckAll (rowAOK tables) 40 rowsC4 = true := by decide +kernel
theorem chkA5 : ckAll (rowAOK tables) 50 rowsC5 = true := by decide +kernel
theorem chkA6 : ckAll (rowAOK tables) 60 rowsC6 = true := by decide +kernel

theorem chkY0 : ckAll (rowYOK tables) 0 rowsC0 = true := by decide +kernel
theorem chkY1 : ckAll (rowYOK tables) 10 rowsC1 = true := by decide +kernel
theorem chkY2 : ckAll (rowYOK tables) 20 rowsC2 = true := by decide +kernel
theorem chkY3 : ckAll (rowYOK tables) 30 rowsC3 = true := by decide +kernel
theorem chkY4 : ckAll (rowYOK tables) 40 rowsC4 = true := by decide +kernel
theorem chkY5 : ckAll (rowYOK tables) 50 rowsC5 = true := by decide +kernel
theorem chkY6 : ckAll (rowYOK tables) 60 rowsC6 = true := by decide +kernel

theorem chkE0 : ckAll (rowEOK tables) 0 rowsC0 = true := by decide +kernel
theorem chkE1 : ckAll (rowEOK tables) 10 rowsC1 = true := by decide +kernel
theorem chkE2 : ckAll (rowEOK tables) 20 rowsC2 = true := by decide +kernel
theorem chkE3 : ckAll (rowEOK tables) 30 rowsC3 = true := by decide +kernel
theorem chkE4 : ckAll (rowEOK tables) 40 rowsC4 = true := by decide +kernel
theorem chkE5 : ckAll (rowEOK tables) 50 rowsC5 = true := by decide +kernel
theorem chkE6 : ckAll (rowEOK tables) 60 rowsC6 = true := by decide +kernel

theorem chkD0 : ckAll (rowDOK tables) 0 rowsC0 = true := by decide +kernel
theorem chkD1 : ckAll (rowDOK tables) 10 rowsC1 = true := by decide +kernel
theorem chkD2 : ckAll (rowDOK tables) 20 rowsC2 = true := by decide +kernel
theorem chkD3 : ckAll (rowDOK tables) 30 rowsC3 = true := by decide +kernel
theorem chkD4 : ckAll (rowDOK tables) 40 rowsC4 = true := by decide +kernel
theorem chkD5 : ckAll (rowDOK tables) 50 rowsC5 = true := by decide +kernel
theorem chkD6 : ckAll (rowDOK tables) 60 rowsC6 = true := by decide +kernel

theorem len0 : rowsC0.length = 10 := rfl
theorem len1 : rowsC1.length = 10 := rfl
theorem len2 : rowsC2.length = 10 := rfl
theorem len3 : rowsC3.length = 10 := rfl
theorem len4 : rowsC4.length = 10 := rfl
theorem len5 : rowsC5.length = 10 := rfl

theorem rows_eq : tables.rows = rowsC0 ++ rowsC1 ++ rowsC2 ++ rowsC3 ++ rowsC4 ++ rowsC5 ++ rowsC6 := rfl

theorem rowsA_ok : ckRowsA tables = true := by
  rw [ckRowsA, rows_eq]
  simp only [ckAll_append, List.length_append, len0, len1, len2, len3, len4, len5, zero_add, Nat.reduceAdd,
    chkA0, chkA1, chkA2, chkA3, chkA4, chkA5, chkA6, Bool.and_self]

theorem rowsY_ok : ckRowsY tables = true := by
  rw [ckRowsY, rows_eq]
  simp only [ckAll_append, List.length_append, len0, len1, len2, len3, len4, len5, zero_add, Nat.reduceAdd,
    chkY0, chkY1, chkY2, chkY3, chkY4, chkY5, chkY6, Bool.and_self]

theorem entries_ok : ckEntries tables = true := by
  rw [ckEntries, rows_eq]
  simp only [ckAll_append, List.length_append, len0, len1, len2, len3, len4, len5, zero_add, Nat.reduceAdd,
    chkE0, chkE1, chkE2, chkE3, chkE4, chkE5, chkE6, Bool.and_self]

theorem dom_ok : ckDom tables = true := by
  rw [ckDom, rows_eq]
  simp only [ckAll_append, List.length_append, len0, len1, len2, len3, len4, len5, zero_add, Nat.reduceAdd,
    chkD0, chkD1, chkD2, chkD3, chkD4, chkD5, chkD6, Bool.and_self]

theorem cert_ok : certCheck tables sup mu = true :=
  certCheck_of global_ok cols_ok rowsA_ok rowsY_ok H_ok entries_ok dom_ok

/-- The block is positive for every minorant `ℓ` that is integrable on `(0, 70]`, bounded by `sup` there and has the moments
`mu`; the tables' checks are discharged by the kernel above. -/
theorem block_psd_tables {ℓ : ℝ → ℝ} (hint : MeasureTheory.IntegrableOn ℓ (Set.Ioc (0 : ℝ) 70))
    (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 70, |ℓ τ| ≤ (sup : ℝ))
    (hμ : ∀ s < 319, ∫ τ in (0 : ℝ)..70, τ ^ (2 * s) * ℓ τ = ((mu.getD s 0 : ℚ) : ℝ)) :
    ∀ d : Fin 70 → ℝ, 0 ≤ ∑ i, ∑ k, d i * d k *
      blockB ℓ (RiemannHypothesis.WindowL2.halfWidth (7 / 2)) (161783327270 / 10 ^ 12) (1 / 10 ^ 12) i k :=
  block_psd_of_checks tables sup mu hint hsup hμ cert_ok

end RH.LevelThree.KernelBlock.CertTest
