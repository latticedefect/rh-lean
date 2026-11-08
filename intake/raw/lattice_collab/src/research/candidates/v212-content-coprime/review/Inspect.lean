import ContentCoprime

/-! Independent reviewer inspection of frozen V212 ContentCoprime (not author code).
Prints fully qualified elaborated statements and definitions, audits endpoint and
supplier axioms, and checks non-vacuity / proof-irrelevance / literal smul by proofs. -/

set_option pp.fullNames true

#check @DesertOctavian.V212.actual_content_coprime_profile_obstruction
#check @DesertOctavian.V212.actual_content_coprime_odd_profile_obstruction
#check @DesertOctavian.V210.actual_profile_primitive_coprime_obstruction
#print DesertOctavian.V212.unitResidual
#print DesertOctavian.V212.knownPlane_smul
#print DesertOctavian.V206.knownPlane
#print DesertOctavian.V206.inA
#print DesertOctavian.V206.inB
#print DesertOctavian.V211.PPrimitive
#print DesertOctavian.V211.ContentIndex
#print DesertOctavian.V211.residualShell
#print DesertOctavian.V211.assemble
#print DesertOctavian.V211.assembleCoefficient
#print DesertOctavian.V171.coefficientShellEquiv
#print DesertOctavian.V171.CoefficientShell
#print DesertOctavian.ShellIndex
#print DesertOctavian.physicalVec
#print DesertOctavian.castZ
#print DesertOctavian.V158.shellMap
#print DesertOctavian.sphereFieldNorm
#print DesertOctavian.ClockSphere

#print axioms DesertOctavian.V212.actual_content_coprime_profile_obstruction
#print axioms DesertOctavian.V212.actual_content_coprime_odd_profile_obstruction
#print axioms DesertOctavian.V212.unitResidual
#print axioms DesertOctavian.V212.knownPlane_smul
#print axioms DesertOctavian.V210.actual_profile_primitive_coprime_obstruction
#print axioms DesertOctavian.V211.content_profile
#print axioms DesertOctavian.V211.contentShellEquiv
#print axioms DesertOctavian.V211.assemble_physical
#print axioms DesertOctavian.V211.latticeVec_zsmul

namespace V212ReviewCheck
open DesertOctavian

/-- Proof irrelevance: the endpoint applies with any proof of `1 ≤ p ^ e` in the
profile hypothesis, so the fixed V211 positivity term is no restriction. -/
example (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hn : 1 ≤ p ^ e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p ^ e) m) (i : ShellIndex (p ^ e)) (j : ShellIndex m)
    (h : ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (p ^ e) hn i y) = sphereFieldNorm (V158.shellMap m hm j y)) :
    V206.knownPlane (physicalVec i.val) ∨
      (Even e ∧ ∃ u : ShellIndex 1, i.val = (p : ℤ) ^ (e / 2) • u.val) :=
  V212.actual_content_coprime_profile_obstruction p e m hp hp2 hp3 hm hcop i j h

/-- The smul in the conclusion is the literal coordinatewise ℤ-action on `VecZ`. -/
example (a : ℤ) (v : VecZ) (k : Fin 8) : (a • v) k = a * v k := rfl

/-- Non-vacuity: the full hypothesis set is satisfiable (p = 5, e = 0, m = 1, i = j). -/
example : ∃ (i : ShellIndex (5 ^ 0)) (j : ShellIndex 1),
    Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ (5 : ℕ) ≠ 3 ∧ Nat.Coprime (5 ^ 0) 1 ∧
    ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (5 ^ 0) (V211.primePower_one_le 5 (by norm_num) 0) i y) =
      sphereFieldNorm (V158.shellMap 1 le_rfl j y) := by
  obtain ⟨j⟩ := shellIndex_nonempty 1
  have hmem : j.val ∈ shell (5 ^ 0) := by
    rw [pow_zero]
    exact j.property
  refine ⟨⟨j.val, hmem⟩, j, by norm_num, by norm_num, by norm_num, by norm_num, fun y => ?_⟩
  rw [V211.actual_shellMap_of_pos_proportional (5 ^ 0) 1
    (V211.primePower_one_le 5 (by norm_num) 0) le_rfl ⟨j.val, hmem⟩ j 1 one_pos
    (by rw [one_smul])]

/-- The norm-one alternative is genuinely attained by the hypotheses at e = 2, m = 1:
`i = 5 • u` and `j = u` have equal whole-sphere profiles, coprime norms 25 and 1. -/
example (u : ShellIndex 1) : ∃ (i : ShellIndex (5 ^ 2)),
    i.val = (5 : ℤ) ^ (2 / 2) • u.val ∧
    ∀ y : ClockSphere,
      sphereFieldNorm (V158.shellMap (5 ^ 2) (V211.primePower_one_le 5 (by norm_num) 2) i y) =
      sphereFieldNorm (V158.shellMap 1 le_rfl u y) := by
  obtain ⟨c, hc⟩ : ∃ c : V171.CoefficientShell 1, V171.coefficientShellEquiv 1 c = u :=
    (V171.coefficientShellEquiv 1).surjective u
  have hnorm : latticeN ((5 : ℤ) • c.val) = (((5 ^ 2 : ℕ)) : ℤ) := by
    rw [V211.latticeN_zsmul, c.property]
    norm_num
  let i : ShellIndex (5 ^ 2) := V171.coefficientShellEquiv (5 ^ 2) ⟨(5 : ℤ) • c.val, hnorm⟩
  have hi : i.val = (5 : ℤ) • u.val := by
    rw [← hc]
    exact V211.latticeVec_zsmul 5 c.val
  refine ⟨i, by rw [hi]; norm_num, fun y => ?_⟩
  have hphys : physicalVec i.val = ((5 : ℝ)) • physicalVec u.val := by
    rw [← hc]
    exact_mod_cast V211.physical_lattice_zsmul 5 c.val
  rw [V211.actual_shellMap_of_pos_proportional (5 ^ 2) 1
    (V211.primePower_one_le 5 (by norm_num) 2) le_rfl i u 5 (by norm_num) hphys]

end V212ReviewCheck
