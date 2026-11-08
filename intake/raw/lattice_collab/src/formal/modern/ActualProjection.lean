import CoordinateSelection
import LocalProjection
import ActualDifferential

namespace DesertOctavian.V168

/-- At every exact branch point, at most four original input/output coordinates
determine the pair locally. No manifold or regular-stratum premise is used. -/
theorem branch_local_original_projection (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    ∃ I : Finset V164.PairCoord, I.card ≤ 4 ∧
      ∃ U : Set V164.PairR, IsOpen U ∧ p ∈ U ∧
        Set.InjOn (originalProjection I) (V164.branchEnvelope b e d k ∩ U) := by
  let C := V167.actualIncidenceResidual b e d k
  let D := V167.actualIncidenceDerivative b e d k p
  let T := LinearMap.ker D.toLinearMap
  obtain ⟨I, hI, hsep⟩ := exists_original_projection T
  let P := originalProjection I
  have hDP : Function.Injective (D.prod P) := by
    intro x y hxy
    have hxy' : (D x, P x) = (D y, P y) := hxy
    have hDxy : D x = D y := congrArg Prod.fst hxy'
    have hPxy : P x = P y := congrArg Prod.snd hxy'
    have hmem : x - y ∈ T := by
      change D (x - y) = 0
      simp only [map_sub, hDxy, sub_self]
    have hz : (⟨x - y, hmem⟩ : T) = 0 := hsep (by
      change P (x - y) = P 0
      simp only [map_sub, hPxy, sub_self, map_zero])
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  have hstrict : HasStrictFDerivAt (fun q => (C q, P q)) (D.prod P) p :=
    (V167.actual_incidence_hasStrictFDerivAt b e d k p).prodMk
      (P.hasStrictFDerivAt (x := p))
  obtain ⟨U, hU, hpU, hinj⟩ :=
    exists_isOpen_injOn_of_strict_derivative (fun q => (C q, P q)) (D.prod P) p
      hstrict hDP
  refine ⟨I, hI.trans (V167.actual_incidence_kernel_finrank_le_four
    b hb e d k houter p hp), U, hU, hpU, ?_⟩
  intro x hx y hy hxy
  apply hinj hx.2 hy.2
  apply Prod.ext
  · exact (V167.actual_incidence_zero_on_branch b hb e d k x hx.1).trans
      (V167.actual_incidence_zero_on_branch b hb e d k y hy.1).symm
  · exact hxy

end DesertOctavian.V168
