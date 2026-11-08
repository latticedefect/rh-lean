import ResidueCertificates

namespace DesertOctavian

/- Each private kernel decision covers exactly 243 coefficient assignments.
The 27 prefix cases exhaust all 3^8 assignments at ordinary limits. -/
private theorem residue_case_000 : ∀ d e f g h : ZMod 3,
    residueTests ![0,0,0,d,e,f,g,h] → sevenResidues ![0,0,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_001 : ∀ d e f g h : ZMod 3,
    residueTests ![0,0,1,d,e,f,g,h] → sevenResidues ![0,0,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_002 : ∀ d e f g h : ZMod 3,
    residueTests ![0,0,2,d,e,f,g,h] → sevenResidues ![0,0,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_010 : ∀ d e f g h : ZMod 3,
    residueTests ![0,1,0,d,e,f,g,h] → sevenResidues ![0,1,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_011 : ∀ d e f g h : ZMod 3,
    residueTests ![0,1,1,d,e,f,g,h] → sevenResidues ![0,1,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_012 : ∀ d e f g h : ZMod 3,
    residueTests ![0,1,2,d,e,f,g,h] → sevenResidues ![0,1,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_020 : ∀ d e f g h : ZMod 3,
    residueTests ![0,2,0,d,e,f,g,h] → sevenResidues ![0,2,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_021 : ∀ d e f g h : ZMod 3,
    residueTests ![0,2,1,d,e,f,g,h] → sevenResidues ![0,2,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_022 : ∀ d e f g h : ZMod 3,
    residueTests ![0,2,2,d,e,f,g,h] → sevenResidues ![0,2,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_100 : ∀ d e f g h : ZMod 3,
    residueTests ![1,0,0,d,e,f,g,h] → sevenResidues ![1,0,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_101 : ∀ d e f g h : ZMod 3,
    residueTests ![1,0,1,d,e,f,g,h] → sevenResidues ![1,0,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_102 : ∀ d e f g h : ZMod 3,
    residueTests ![1,0,2,d,e,f,g,h] → sevenResidues ![1,0,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_110 : ∀ d e f g h : ZMod 3,
    residueTests ![1,1,0,d,e,f,g,h] → sevenResidues ![1,1,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_111 : ∀ d e f g h : ZMod 3,
    residueTests ![1,1,1,d,e,f,g,h] → sevenResidues ![1,1,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_112 : ∀ d e f g h : ZMod 3,
    residueTests ![1,1,2,d,e,f,g,h] → sevenResidues ![1,1,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_120 : ∀ d e f g h : ZMod 3,
    residueTests ![1,2,0,d,e,f,g,h] → sevenResidues ![1,2,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_121 : ∀ d e f g h : ZMod 3,
    residueTests ![1,2,1,d,e,f,g,h] → sevenResidues ![1,2,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_122 : ∀ d e f g h : ZMod 3,
    residueTests ![1,2,2,d,e,f,g,h] → sevenResidues ![1,2,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_200 : ∀ d e f g h : ZMod 3,
    residueTests ![2,0,0,d,e,f,g,h] → sevenResidues ![2,0,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_201 : ∀ d e f g h : ZMod 3,
    residueTests ![2,0,1,d,e,f,g,h] → sevenResidues ![2,0,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_202 : ∀ d e f g h : ZMod 3,
    residueTests ![2,0,2,d,e,f,g,h] → sevenResidues ![2,0,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_210 : ∀ d e f g h : ZMod 3,
    residueTests ![2,1,0,d,e,f,g,h] → sevenResidues ![2,1,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_211 : ∀ d e f g h : ZMod 3,
    residueTests ![2,1,1,d,e,f,g,h] → sevenResidues ![2,1,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_212 : ∀ d e f g h : ZMod 3,
    residueTests ![2,1,2,d,e,f,g,h] → sevenResidues ![2,1,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_220 : ∀ d e f g h : ZMod 3,
    residueTests ![2,2,0,d,e,f,g,h] → sevenResidues ![2,2,0,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_221 : ∀ d e f g h : ZMod 3,
    residueTests ![2,2,1,d,e,f,g,h] → sevenResidues ![2,2,1,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_case_222 : ∀ d e f g h : ZMod 3,
    residueTests ![2,2,2,d,e,f,g,h] → sevenResidues ![2,2,2,d,e,f,g,h] := by
  unfold residueTests sevenResidues
  decide

private theorem residue_cases (a b c d e f g h : ZMod 3) :
    residueTests ![a,b,c,d,e,f,g,h] → sevenResidues ![a,b,c,d,e,f,g,h] := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact residue_case_000 d e f g h
  · exact residue_case_001 d e f g h
  · exact residue_case_002 d e f g h
  · exact residue_case_010 d e f g h
  · exact residue_case_011 d e f g h
  · exact residue_case_012 d e f g h
  · exact residue_case_020 d e f g h
  · exact residue_case_021 d e f g h
  · exact residue_case_022 d e f g h
  · exact residue_case_100 d e f g h
  · exact residue_case_101 d e f g h
  · exact residue_case_102 d e f g h
  · exact residue_case_110 d e f g h
  · exact residue_case_111 d e f g h
  · exact residue_case_112 d e f g h
  · exact residue_case_120 d e f g h
  · exact residue_case_121 d e f g h
  · exact residue_case_122 d e f g h
  · exact residue_case_200 d e f g h
  · exact residue_case_201 d e f g h
  · exact residue_case_202 d e f g h
  · exact residue_case_210 d e f g h
  · exact residue_case_211 d e f g h
  · exact residue_case_212 d e f g h
  · exact residue_case_220 d e f g h
  · exact residue_case_221 d e f g h
  · exact residue_case_222 d e f g h

/-- Exhaustive standalone predicate over the original coefficients modulo three. -/
theorem residueTests_seven (c : Vec3) (h : residueTests c) : sevenResidues c := by
  have hc : c = ![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7] := by
    funext i
    fin_cases i <;> rfl
  rw [hc] at h ⊢
  exact residue_cases _ _ _ _ _ _ _ _ h

/-- Intended integer endpoint: all eight original coefficient-basis inputs are tested.
No shell enumeration, external certificate, or profile premise is assumed. -/
theorem standalone_normThree_residues (c : VecZ) (hN : 3 ∣ latticeN c)
    (h : ∀ j : Fin 8,
      3 ∣ latticeQ (latticeProduct c (coefficientBasis j)) ∧
      3 ∣ latticeC (latticeProduct c (coefficientBasis j)) ∧
      3 ∣ latticeE (latticeProduct c (coefficientBasis j))) :
    sevenResidues (fun i => (c i : ZMod 3)) := by
  apply residueTests_seven
  unfold residueTests
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [residueNorm_reduced, residueN_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (latticeN c) 3).mpr hN
  · rw [basisQ0_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 0).1
  · rw [basisC0_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 0).2.1
  · rw [basisE0_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 0).2.2
  · rw [basisQ1_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 1).1
  · rw [basisC1_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 1).2.1
  · rw [basisE1_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 1).2.2
  · rw [basisQ2_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 2).1
  · rw [basisC2_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 2).2.1
  · rw [basisE2_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 2).2.2
  · rw [basisQ3_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 3).1
  · rw [basisC3_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 3).2.1
  · rw [basisE3_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 3).2.2
  · rw [basisQ4_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 4).1
  · rw [basisC4_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 4).2.1
  · rw [basisE4_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 4).2.2
  · rw [basisQ5_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 5).1
  · rw [basisC5_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 5).2.1
  · rw [basisE5_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 5).2.2
  · rw [basisQ6_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 6).1
  · rw [basisC6_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 6).2.1
  · rw [basisE6_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 6).2.2
  · rw [basisQ7_eq, residueProduct_cast, residueQ_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 7).1
  · rw [basisC7_eq, residueProduct_cast, residueC_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 7).2.1
  · rw [basisE7_eq, residueProduct_cast, residueE_cast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h 7).2.2

end DesertOctavian
