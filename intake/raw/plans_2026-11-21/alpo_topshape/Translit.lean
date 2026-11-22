import Formalism.SharpRestriction.RamificationFrobenius.TotientGaloisClasses.ExplicitFormulaErrorOfHostConditions
import Formalism.StatementOC
import Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis
import Formalism.SharpRestriction.RamificationFrobenius.TotientGaloisClasses.Window
import Skeleton

/-!
# AlpoTranslit — the skeleton's objects against the compiled outside definitions

The skeleton (`plans_2026-11-20/alpo_skeleton/Skeleton.lean`) restated the outside tree's objects on ours from their text. With
their modules compiled here, each restatement is checked by Lean:

* `gz_eq`, `logDerivativeAtOne_eq`, `G_eq`, `sumLamChi_eq`, `gChi_eq`: the functions, by `rfl`;
* `toTheirs`, `toTheirs_injective`, `toTheirs_of`, `toTheirs_one`: our primitive characters are theirs;
* `zeroFreeAll_iff`: our `ZeroFreeAll` is theirs;
* `Gm_cyc_eq`: the skeleton's N4 quantity `(Level.cyc ψ).Gm` is their `(Level.cyc ψ).Gm`.
-/

set_option autoImplicit false

namespace RH.AlpoTranslit

/-- The Guinand–Weil sum: ours is theirs. -/
theorem gz_eq (x : ℝ) : RH.GzDoor.Gz x = Formalism.Gz x := rfl

theorem logDerivativeAtOne_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    RH.AlpoSkeleton.logDerivativeAtOne χ = Formalism.HC.An.logDerivativeAtOne χ := rfl

theorem G_eq (y : ℝ) : RH.AlpoSkeleton.Gl y = Formalism.HC.An.G y := rfl

theorem sumLamChi_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) :
    RH.AlpoSkeleton.sumLamChi χ y = Formalism.HC.An.sumLamChi χ y := rfl

/-- The character's Riesz sum with its main term: ours is theirs. -/
theorem gChi_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    RH.AlpoSkeleton.gChiL χ y = Formalism.HC.An.gChi χ y := rfl

/-- Our primitive character as theirs. -/
def toTheirs (ψ : RH.AlpoSkeleton.PChar) : Formalism.HC.PChar := ⟨ψ.N, ψ.χ, ψ.prim⟩

/-- Their primitive character as ours. -/
def ofTheirs (θ : Formalism.HC.PChar) : RH.AlpoSkeleton.PChar := ⟨θ.N, θ.χ, θ.prim⟩

theorem ofTheirs_toTheirs (ψ : RH.AlpoSkeleton.PChar) : ofTheirs (toTheirs ψ) = ψ := rfl

theorem toTheirs_injective : Function.Injective toTheirs :=
  Function.LeftInverse.injective ofTheirs_toTheirs

theorem toTheirs_of {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    toTheirs (RH.AlpoSkeleton.PChar.of χ) = Formalism.HC.PChar.of χ := rfl

theorem toTheirs_one : toTheirs RH.AlpoSkeleton.PChar.one = Formalism.HC.PChar.one := rfl

/-- **Zero-freeness of every primitive character: ours is theirs.** -/
theorem zeroFreeAll_iff : RH.AlpoSkeleton.ZeroFreeAll ↔ Formalism.HC.ZeroFreeAll := by
  constructor
  · intro h ψ _ s hs
    exact h ⟨ψ.N, ψ.χ, ψ.prim⟩ s hs
  · intro h ψ s hs
    exact h (toTheirs ψ) trivial s hs

open Classical in
/-- **The skeleton's N4 quantity is theirs**: `(Level.cyc ψ).Gm y` is their `(Level.cyc ψ).Gm y` at the same character. -/
theorem Gm_cyc_eq (ψ : RH.AlpoSkeleton.PChar) (y : ℝ) :
    (RH.AlpoSkeleton.Level.cyc ψ).Gm y = (Formalism.HC.Level.cyc (toTheirs ψ)).Gm y := by
  have hK : (Formalism.HC.Level.cyc (toTheirs ψ)).KEPT = (RH.AlpoSkeleton.Level.cyc ψ).KEPT.image toTheirs := by
    simp only [Formalism.HC.Level.cyc, Formalism.HC.Level.ofSub, RH.AlpoSkeleton.Level.cyc,
      RH.AlpoSkeleton.Level.ofSub, Finset.image_image]
    rfl
  have hNt : (Formalism.HC.Level.cyc (toTheirs ψ)).Nt = (RH.AlpoSkeleton.Level.cyc ψ).Nt.image toTheirs := by
    unfold Formalism.HC.Level.Nt RH.AlpoSkeleton.Level.Nt
    rw [hK, ← toTheirs_one, Finset.image_erase toTheirs_injective]
  unfold Formalism.HC.Level.Gm RH.AlpoSkeleton.Level.Gm
  rw [hNt, Finset.sum_image (fun a _ b _ h => toTheirs_injective h)]
  congr 1

/-- **The size windows are theirs.** -/
theorem sizeWindows_eq :
    RH.StepanovWindows.SizeWindows = Formalism.LFunctionChainParameters.ThickSetMeanBounds.SizeWindows := rfl

/-- **Our size bound proves their `GrowthSizeBound`** (their `proposition_size_bound`'s statement). -/
theorem growthSizeBound_of_ours : Formalism.LFunctionChainParameters.ThickSetMeanBounds.GrowthSizeBound :=
  RH.StepanovWindows.size_bound

/-- **The windows are theirs.** -/
theorem hasWindows_eq : RH.AlpoSkeleton.HasWindows = Formalism.HC.HasWindows := rfl

end RH.AlpoTranslit

#print axioms RH.AlpoTranslit.gz_eq
#print axioms RH.AlpoTranslit.logDerivativeAtOne_eq
#print axioms RH.AlpoTranslit.G_eq
#print axioms RH.AlpoTranslit.sumLamChi_eq
#print axioms RH.AlpoTranslit.gChi_eq
#print axioms RH.AlpoTranslit.toTheirs_injective
#print axioms RH.AlpoTranslit.toTheirs_of
#print axioms RH.AlpoTranslit.zeroFreeAll_iff
#print axioms RH.AlpoTranslit.Gm_cyc_eq
#print axioms RH.AlpoTranslit.sizeWindows_eq
#print axioms RH.AlpoTranslit.growthSizeBound_of_ours
#print axioms RH.AlpoTranslit.hasWindows_eq
