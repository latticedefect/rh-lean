import OuterKernel

namespace DesertOctavian.V152
open V134 V138 V133

/-- A rational outer point outside the previously classified balanced family. -/
def witnessOuter : VecQ := ![1,1,1,0,0,0,0,0]

def witnessUnit : VecQ := identityMultiplier (1/2) (1/2)

private theorem witness_values :
    witnessOuter 0=1 ∧ witnessOuter 1=1 ∧ witnessOuter 2=1 ∧ witnessOuter 3=0 ∧
    witnessOuter 4=0 ∧ witnessOuter 5=0 ∧ witnessOuter 6=0 ∧ witnessOuter 7=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem witness_norm : normSq witnessOuter=6 := by
  rcases witness_values with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  norm_num [normSq,h0,h1,h2,h3,h4,h5,h6,h7]

theorem witness_hypotheses :
    witnessOuter 4=0 ∧ witnessOuter 0≠0 ∧ witnessOuter 2≠0 ∧
    radialImbalance witnessOuter≠0 ∧ transverseSum witnessOuter≠0 ∧
    normSq witnessOuter≠0 := by
  rcases witness_values with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  norm_num [radialImbalance,transverseSum,witness_norm,h0,h1,h2,h3,h4,h5,h6,h7]

theorem witness_outside_balanced : ¬Balanced witnessOuter := by
  intro hb
  have hh := hb.1
  change (1 : ℚ)=0 at hh
  norm_num at hh

/-- The new component has an actual rational full field unit and scalar-adjoint operator. -/
theorem witness_admission :
    ScalarSymmetric (V151.admissionOperator witnessOuter witnessUnit true true true) ∧
      FieldUnit witnessUnit := by
  rcases witness_hypotheses with ⟨hb,h0,h2,ha,hu,hq⟩
  apply (actual_identity_fieldUnit_iff witnessOuter witnessUnit hb h0 h2 ha hu hq).mpr
  exact ⟨1/2,1/2,rfl,by norm_num⟩

theorem witness_symmetric_scalar (v z : VecQ) :
    weightedInner (V151.admissionOperator witnessOuter witnessUnit true true true v) z+
      weightedInner v (V151.admissionOperator witnessOuter witnessUnit true true true z)=
      weightedInner v z := by
  have hh := actual_identity_symmetric_formula witnessOuter v z (1/2) (1/2)
    witness_hypotheses.1
  have hq := witness_norm
  have h0 : witnessOuter 0 = 1 := rfl
  have h2 : witnessOuter 2 = 1 := rfl
  norm_num only [hq, h0, h2] at hh
  simpa only [witnessUnit, one_mul] using hh

end DesertOctavian.V152
