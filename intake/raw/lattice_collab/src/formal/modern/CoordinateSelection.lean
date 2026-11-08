import EnvelopePolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace DesertOctavian.V168

/-- Projection onto literal original input/output pair coordinates. -/
noncomputable def originalProjection (I : Finset V164.PairCoord) :
    V164.PairR →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p i => V164.pairCoordinates p i.val
      map_add' := by
        intro p q
        funext i
        change V164.pairCoordinates (p + q) i.val =
          V164.pairCoordinates p i.val + V164.pairCoordinates q i.val
        rcases i.val with j | j <;> rfl
      map_smul' := by
        intro c p
        funext i
        change V164.pairCoordinates (c • p) i.val = c • V164.pairCoordinates p i.val
        rcases i.val with j | j <;> rfl }

@[simp] theorem originalProjection_apply (I : Finset V164.PairCoord)
    (p : V164.PairR) (i : I) :
    originalProjection I p i = V164.pairCoordinates p i.val := rfl

/-- Any subspace is separated by at most its dimension many original axes.
The zero subspace is included, and the chosen set may be empty. -/
theorem exists_original_projection (T : Submodule ℝ V164.PairR) :
    ∃ I : Finset V164.PairCoord, I.card ≤ Module.finrank ℝ T ∧
      Function.Injective (fun x : T => originalProjection I x) := by
  classical
  let f : V164.PairCoord → Module.Dual ℝ T := fun i =>
    { toFun := fun x => V164.pairCoordinates x.val i
      map_add' := by intro x y; cases i <;> rfl
      map_smul' := by intro c x; cases i <;> rfl }
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℝ f
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let I : Finset V164.PairCoord := Finset.univ.image a
  refine ⟨I, ?_, ?_⟩
  · calc
      I.card ≤ Fintype.card κ := by simpa [I] using Finset.card_image_le (s := Finset.univ) (f := a)
      _ ≤ Module.finrank ℝ (Module.Dual ℝ T) := hlin.fintype_card_le_finrank
      _ = Module.finrank ℝ T := Subspace.dual_finrank_eq
  · intro x y hxy
    have hselected (j : κ) : f (a j) x = f (a j) y := by
      have hj : a j ∈ I := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      exact congrFun hxy ⟨a j, hj⟩
    have hequal (l : Module.Dual ℝ T)
        (hl : l ∈ Submodule.span ℝ (Set.range (f ∘ a))) : l x = l y := by
      induction hl using Submodule.span_induction with
      | mem l hl =>
          obtain ⟨j, rfl⟩ := hl
          exact hselected j
      | zero => rfl
      | add l m _ _ hl hm => simp only [LinearMap.add_apply, hl, hm]
      | smul c l _ hl => simp only [LinearMap.smul_apply, hl]
    have hcoordinates (i : V164.PairCoord) : f i x = f i y := by
      apply hequal
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    apply Subtype.ext
    apply Prod.ext
    · funext j
      exact hcoordinates (Sum.inl j)
    · funext j
      exact hcoordinates (Sum.inr j)

end DesertOctavian.V168
