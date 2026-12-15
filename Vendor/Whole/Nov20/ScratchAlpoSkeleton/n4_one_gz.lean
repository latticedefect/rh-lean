-- MOVED from intake/raw/plans_2026-11-20/alpo_skeleton/scratch/n4_one_gz.lean@3844aae6e (whole file, raw; scratch-only result).
import Vendor.Whole.Dec12.OpenaiErh.AlpoLevel
open RH.AlpoSkeleton

/-- Quick test: at the trivial character the level's `Gm` is `Gz`. -/
theorem cyc_one_Gm (x : ℝ) : (Level.cyc PChar.one).Gm x = RH.GzDoor.Gz x := by
  classical
  have hK : (Level.cyc PChar.one).KEPT = {PChar.one} := by
    ext φ
    simp only [Level.cyc, Level.ofSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨χ, -, rfl⟩
      have : χ = 1 := DirichletCharacter.level_one' _ rfl
      subst this; exact PChar.of_one _
    · rintro rfl; exact ⟨1, Subgroup.one_mem _, PChar.of_one _⟩
  have hN : (Level.cyc PChar.one).Nt = ∅ := by
    simp [Level.Nt, hK]
  simp [Level.Gm, hN]
