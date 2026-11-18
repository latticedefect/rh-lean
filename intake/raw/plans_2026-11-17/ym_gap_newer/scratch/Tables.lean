import LatticeClasses
import Level23
import Definitions.Def_RH_Thesis_Ramanujan167
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Nov07.MonsterFlip

/-! Quick test (rh-lean, 2026-11-17): are ym_gap's tables rh-lean's frozen matrices, in the same order of the classes?
Compile after the folder's modules, from the repository root, with the LEAN_PATH of `test.sh` and no `-o` (see `NOTES.md`). -/

namespace RH.YMGapNewer.Scratch

/-- ym_gap's `B₂(167)` is rh-lean's frozen `RH.Thesis.Ramanujan167.brandt167`, entry by entry. -/
theorem brandt167_eq_frozen :
    Matrix.of (fun i j : Fin 15 => ((YangMills.brandt167 i j : ℕ) : ℤ)) = RH.Thesis.Ramanujan167.brandt167 := by decide +kernel

/-- ym_gap's masses at 167 are rh-lean's frozen `RH.Thesis.Ramanujan167.mass167`. -/
theorem mass167_eq_frozen : ∀ i, (YangMills.mass167 i : ℤ) = RH.Thesis.Ramanujan167.mass167 i := by
  decide +kernel

/-- ym_gap's `B₂(167)` against the thesis framework's frozen `RH.Thesis.Framework.Brandt.B167`. -/
theorem brandt167_eq_framework :
    Matrix.of (fun i j : Fin 15 => ((YangMills.brandt167 i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B167 := by decide +kernel

/-- ym_gap's `B₃(167)` against the sealed `RH.Thesis.Framework.Brandt.B3_167`. -/
theorem brandt167_three_eq_sealed :
    Matrix.of (fun i j : Fin 15 => ((YangMills.brandt167_three i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B3_167 := by decide +kernel

/-- ym_gap's `B₂(23)` against the sealed `MonsterFlip` table. -/
theorem brandt23_eq_sealed :
    Matrix.of (fun i j : Fin 3 => ((YangMills.Level23.brandt23 i j : ℕ) : ℤ)) = RH.MonsterFlip.brandt23 := by decide +kernel

end RH.YMGapNewer.Scratch

#print axioms RH.YMGapNewer.Scratch.brandt167_eq_frozen
#print axioms RH.YMGapNewer.Scratch.mass167_eq_frozen
#print axioms RH.YMGapNewer.Scratch.brandt167_eq_framework
#print axioms RH.YMGapNewer.Scratch.brandt167_three_eq_sealed
#print axioms RH.YMGapNewer.Scratch.brandt23_eq_sealed
