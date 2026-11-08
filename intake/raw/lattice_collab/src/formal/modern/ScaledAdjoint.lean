import FullKernel

namespace DesertOctavian.V151

variable {R : Type*} [CommRing R]

/-- Literal ordered factors retain their exact weighted symmetric scalar under scaling. -/
theorem scaled_pair_symmetric_part (c : R) (i j v z : Fin 8 → R) :
    V133.weightedInner (c • star j (star i v)) z +
      V133.weightedInner v (c • star j (star i z)) =
        (c * (2 * V133.weightedInner j (octConj i))) * V133.weightedInner v z := by
  rw [V133.weightedInner_smul_left, V133.weightedInner_smul_right, ← mul_add]
  have h := V133.pairOperator_symmetric_part j (octConj i) v z
  simpa only [V133.pairOperator_apply, octConj_involutive, mul_assoc] using
    congrArg (fun x => c * x) h

/-- A necessary admission condition for every represented scaled ordered pair. -/
theorem scaled_pair_scalarSymmetric (c : R) (i j : Fin 8 → R) :
    V138.ScalarSymmetric (fun v => c • star j (star i v)) :=
  ⟨c * (2 * V133.weightedInner j (octConj i)), scaled_pair_symmetric_part c i j⟩

end DesertOctavian.V151
