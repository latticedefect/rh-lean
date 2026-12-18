import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Vendor.Whole.Dec18.TurokCmHartnollMp.SheetSwap

/-!
# The supersingular `j`-invariants mod 167: the Brandt matrix is `T₂` and the Frobenius swap is `j ↦ j¹⁶⁷`

`𝔽₁₆₇² = 𝔽₁₆₇[i]`, `i² = −1` (Mathlib's `QuadraticAlgebra (ZMod 167) (-1) 0`, a field since `−1` is not a square mod
167). The fifteen supersingular `j`-invariants, listed in the tree's cell order (`jss`), with `jss 0 = 1728`,
`jss 1 = 287496`, `jss 11 = 0`, `jss 12 = −3375`, `jss 14 = 8000`, eleven in `𝔽₁₆₇` and the conjugate pairs
`88 ± 22i` (cells 4, 6) and `79 ± 27i` (cells 7, 8). For each cell `i`, the level-2 modular polynomial `Φ₂(jᵢ, Y)`
splits over `𝔽₁₆₇²` with roots among the fifteen, each `jₖ` with multiplicity `B₂(167)ᵢₖ` (`brandt167`): the tree's
Brandt matrix is the Hecke operator `T₂` on the supersingular locus. And `jᵢ¹⁶⁷ = j_{F(i)}` for the tree's Frobenius
swap `F = frob167`, so the swap, which fixes eleven cells, is the Frobenius of `𝔽₁₆₇²/𝔽₁₆₇`.
-/

namespace RH.SupersingularJ

open RH.Connect.BrandtGolden

/-- `𝔽₁₆₇² = 𝔽₁₆₇[i]`. -/
abbrev F := QuadraticAlgebra (ZMod 167) (-1) 0

/-- `−1` is not a square mod 167, so `F` is a field. -/
instance factNotSq : Fact (∀ r : ZMod 167, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

/-- The fifteen supersingular `j`-invariants, in the tree's cell order. -/
def jss : Fin 15 → F := ![⟨58, 0⟩, ⟨89, 0⟩, ⟨59, 0⟩, ⟨131, 0⟩, ⟨88, 22⟩, ⟨30, 0⟩, ⟨88, 145⟩, ⟨79, 140⟩, ⟨79, 27⟩, ⟨112, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨132, 0⟩, ⟨27, 0⟩, ⟨151, 0⟩]
def rt : Fin 15 → Fin 3 → F := ![![⟨58, 0⟩, ⟨89, 0⟩, ⟨89, 0⟩],
    ![⟨58, 0⟩, ⟨59, 0⟩, ⟨131, 0⟩],
    ![⟨0, 0⟩, ⟨89, 0⟩, ⟨112, 0⟩],
    ![⟨88, 22⟩, ⟨88, 145⟩, ⟨89, 0⟩],
    ![⟨30, 0⟩, ⟨79, 27⟩, ⟨131, 0⟩],
    ![⟨15, 0⟩, ⟨88, 22⟩, ⟨88, 145⟩],
    ![⟨30, 0⟩, ⟨79, 140⟩, ⟨131, 0⟩],
    ![⟨27, 0⟩, ⟨79, 27⟩, ⟨88, 145⟩],
    ![⟨27, 0⟩, ⟨79, 140⟩, ⟨88, 22⟩],
    ![⟨15, 0⟩, ⟨59, 0⟩, ⟨132, 0⟩],
    ![⟨30, 0⟩, ⟨112, 0⟩, ⟨151, 0⟩],
    ![⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩],
    ![⟨112, 0⟩, ⟨132, 0⟩, ⟨132, 0⟩],
    ![⟨79, 27⟩, ⟨79, 140⟩, ⟨151, 0⟩],
    ![⟨15, 0⟩, ⟨27, 0⟩, ⟨151, 0⟩]]

/-- The fifteen are distinct. -/
theorem jss_injective : ∀ a b : Fin 15, jss a = jss b → a = b := by decide

/-- **The CM cells' `j`-invariants**: `1728` (cell 0), its `T₂` neighbour `287496` (cell 1), `0` (cell 11),
`−3375` (cell 12), `8000` (cell 14). -/
theorem jss_cm : jss 0 = 1728 ∧ jss 1 = 287496 ∧ jss 11 = 0 ∧ jss 12 = -3375 ∧ jss 14 = 8000 := by decide

/-- Vieta for the roots of `Φ₂(jᵢ, Y)`. -/
theorem vieta (i : Fin 15) :
    rt i 0 + rt i 1 + rt i 2 = jss i ^ 2 - 1488 * jss i + 162000 ∧
      rt i 0 * rt i 1 + rt i 0 * rt i 2 + rt i 1 * rt i 2 = 1488 * jss i ^ 2 + 40773375 * jss i + 8748000000 ∧
      rt i 0 * rt i 1 * rt i 2 = -(jss i ^ 3 - 162000 * jss i ^ 2 + 8748000000 * jss i - 157464000000000) := by
  revert i
  decide +kernel

/-- `Φ₂` as a monic cubic in its second variable. -/
lemma phi2_cubic {K : Type*} [Field K] (X Y : K) :
    RH.SheetSwap.phi2 X Y = Y ^ 3 + (-X ^ 2 + 1488 * X - 162000) * Y ^ 2 +
      (1488 * X ^ 2 + 40773375 * X + 8748000000) * Y + (X ^ 3 - 162000 * X ^ 2 + 8748000000 * X - 157464000000000) := by
  unfold RH.SheetSwap.phi2
  ring

/-- **`Φ₂(jᵢ, Y)` splits over `𝔽₁₆₇²`** into the three roots `rt i`. -/
theorem phi2_splits (i : Fin 15) (y : F) :
    RH.SheetSwap.phi2 (jss i) y = (y - rt i 0) * (y - rt i 1) * (y - rt i 2) := by
  obtain ⟨h1, h2, h3⟩ := vieta i
  rw [phi2_cubic]
  linear_combination y ^ 2 * h1 - y * h2 + h3

/-- Every root is one of the fifteen. -/
theorem rt_mem : ∀ i : Fin 15, ∀ m : Fin 3, ∃ k : Fin 15, rt i m = jss k := by decide

/-- **The Brandt matrix is `T₂`**: `jₖ` occurs among the roots of `Φ₂(jᵢ, Y)` exactly `B₂(167)ᵢₖ` times. -/
theorem brandt_eq_T2_mat :
    Matrix.of (fun i k : Fin 15 => (((List.ofFn (rt i)).count (jss k) : ℕ) : ℤ)) = brandt167 := by
  decide +kernel

theorem brandt_eq_T2 (i k : Fin 15) : (((List.ofFn (rt i)).count (jss k) : ℕ) : ℤ) = brandt167 i k :=
  congrFun (congrFun brandt_eq_T2_mat i) k

/-- **The zeros of `Φ₂(jᵢ, ·)` in `𝔽₁₆₇²` are the three roots**, so the fifteen are closed under 2-isogeny. -/
theorem phi2_root_iff (i : Fin 15) (y : F) : RH.SheetSwap.phi2 (jss i) y = 0 ↔ ∃ m : Fin 3, y = rt i m := by
  rw [phi2_splits, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨m, rfl⟩
    fin_cases m <;> simp

theorem closed (i : Fin 15) (y : F) (h : RH.SheetSwap.phi2 (jss i) y = 0) : ∃ k : Fin 15, y = jss k := by
  obtain ⟨m, rfl⟩ := (phi2_root_iff i y).1 h
  exact rt_mem i m

/-- **The Frobenius swap is `j ↦ j¹⁶⁷`**: `jᵢ¹⁶⁷ = j_{F(i)}` for every cell. -/
theorem frob_pow : ∀ i : Fin 15, jss i ^ 167 = jss (frob167 i) := by decide +kernel

/-- **Eleven cells are `𝔽₁₆₇`-rational**: the fixed points of the swap (Deuring's count, `Tr W = 11`). -/
theorem rational_cells : (Finset.univ.filter (fun i : Fin 15 => (jss i).im = 0)).card = 11 ∧
    ∀ i : Fin 15, (jss i).im = 0 ↔ frob167 i = i := by
  constructor <;> decide

/-- **The sheet swap is the Frobenius, and the Brandt matrix is `T₂`, on the supersingular locus.** Over `𝔽₁₆₇²` the
fifteen cells are the supersingular `j`-invariants (`1728` at cell 0, `0` at cell 11); `Φ₂(jᵢ, ·)` vanishes exactly at
the three roots `rt i`, among which `jₖ` occurs `Bᵢₖ` times; `jᵢ¹⁶⁷ = j_{F(i)}`; `F` commutes with `B` and its odd part
is the golden plane. -/
theorem frobenius_seam :
    (jss 0 = 1728 ∧ jss 11 = 0) ∧
      (∀ i : Fin 15, ∀ y : F, RH.SheetSwap.phi2 (jss i) y = 0 ↔ ∃ m : Fin 3, y = rt i m) ∧
      (∀ i k : Fin 15, (((List.ofFn (rt i)).count (jss k) : ℕ) : ℤ) = brandt167 i k) ∧
      (∀ i : Fin 15, jss i ^ 167 = jss (frob167 i)) ∧
      (∀ i j : Fin 15, brandt167 (frob167 i) (frob167 j) = brandt167 i j) ∧
      (∀ v : Fin 15 → ℚ, swapVec v = -v ↔ ∃ c₁ c₂ : ℚ, v = fun i => c₁ * gold1 i + c₂ * gold2 i) :=
  ⟨⟨jss_cm.1, jss_cm.2.2.1⟩, phi2_root_iff, brandt_eq_T2, frob_pow, RH.SheetSwap.frob_commutes,
    RH.SheetSwap.odd_iff_golden⟩

end RH.SupersingularJ
