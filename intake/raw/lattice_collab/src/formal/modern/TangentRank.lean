import ActualRank
import EnvelopeCore
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace DesertOctavian.V167
open V133

/-- Algebraic rank bound for a linearized pair space. The multiplier image is
orthogonal to a unit vector in the at-most-four-dimensional admission space.
Its zero fiber is the represented plane cut by the input sphere tangent, with
the output forced. These hypotheses are explicit; no derivative is assumed. -/
theorem linearized_pair_finrank_le_four
    (K : Submodule ℝ VecR) (T : Submodule ℝ V164.PairR)
    (a u v : VecR) (A : V164.PairR →ₗ[ℝ] VecR) (L : VecR →ₗ[ℝ] VecR)
    (haK : a ∈ K) (ha : normSq a = 1) (hu : normSq u = 1)
    (hK : Module.finrank ℝ K ≤ 4)
    (hAK : ∀ h ∈ T, A h ∈ K)
    (haA : ∀ h ∈ T, weightedInner a (A h) = 0)
    (huH : ∀ h ∈ T, weightedInner u h.1 = 0)
    (hplane : ∀ h ∈ T, A h = 0 →
      ∃ r s : ℝ, h.1 = r • octConj v + s • u)
    (houtput : ∀ h ∈ T, A h = 0 → h.2 = L h.1) :
    Module.finrank ℝ T ≤ 4 := by
  let f : T →ₗ[ℝ] VecR := A.comp T.subtype
  have hrangeK : LinearMap.range f ≤ K := by
    rintro _ ⟨h, rfl⟩
    exact hAK h h.property
  have hnotrange : a ∉ LinearMap.range f := by
    rintro ⟨h, hh⟩
    have hz := haA h h.property
    change weightedInner a (f h) = 0 at hz
    rw [hh, weightedInner_self, ha] at hz
    norm_num at hz
  have hrangeLt : LinearMap.range f < K := by
    refine lt_of_le_of_ne hrangeK ?_
    intro heq
    exact hnotrange (heq ▸ haK)
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 3 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hrangeLt
    omega
  let w : VecR := octConj v - weightedInner u (octConj v) • u
  let g : V164.PairR := (w, L w)
  have hspan (h : T) (hz : f h = 0) :
      h.val ∈ Submodule.span ℝ ({g} : Set V164.PairR) := by
    have hAz : A h.val = 0 := hz
    obtain ⟨r, s, hrs⟩ := hplane h h.property hAz
    have hi := huH h h.property
    rw [hrs, weightedInner_add_right, weightedInner_smul_right,
      weightedInner_smul_right, weightedInner_self, hu, mul_one] at hi
    have hs : s = -(r * weightedInner u (octConj v)) := by linarith
    have hfst : h.val.1 = r • w := by
      rw [hrs, hs]
      simp only [w, sub_eq_add_neg, smul_add, smul_neg, smul_smul, neg_smul]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r, ?_⟩
    apply Prod.ext
    · exact hfst.symm
    · change r • L w = h.val.2
      rw [houtput h h.property hAz, hfst, L.map_smul]
  let j : LinearMap.ker f →ₗ[ℝ] Submodule.span ℝ ({g} : Set V164.PairR) :=
    { toFun := fun h => ⟨h.val.val, hspan h.val h.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hj : Function.Injective j := by
    intro x y hxy
    have hv : (j x).val = (j y).val := congrArg Subtype.val hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hv
  have hker : Module.finrank ℝ (LinearMap.ker f) ≤ 1 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hj
    have hspanle : Module.finrank ℝ (Submodule.span ℝ ({g} : Set V164.PairR)) ≤ 1 := by
      simpa using (finrank_span_le_card ({g} : Set V164.PairR))
    exact hle.trans hspanle
  have hdim := f.finrank_range_add_finrank_ker
  omega

end DesertOctavian.V167
