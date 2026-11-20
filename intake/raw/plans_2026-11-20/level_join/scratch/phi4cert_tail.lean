
/-! ## §5 Readouts -/

/-- At level 251 the golden sector has dimension 4. -/
theorem finrank_goldenSector_251 : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (goldR c251.B))) = 4 :=
  finrank_goldenSector _ _ goldenSector_251

/-- At level 23 the golden sector has dimension 2. -/
theorem finrank_goldenSector_23 : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (goldR c23.B))) = 2 :=
  finrank_goldenSector _ _ goldenSector_23

/-- At level 13 (no cusp form) the Hecke-2 part of `Tr Z² − e²` is `0`. -/
theorem qeTwo_13 (a : ℝ) : qeTwo (toM c13.B) (massR c13) a = 0 := by
  rw [qeTwo_cert c13 (by decide +kernel) a]
  have : trBSq c13 = 9 := by decide +kernel
  rw [this]; norm_num

/-- At level 19 the Hecke-2 part of `Tr Z² − e²` is also `0`: the cusp form there has Hecke-2 eigenvalue `0`. -/
theorem qeTwo_19 (a : ℝ) : qeTwo (toM c19.B) (massR c19) a = 0 := by
  rw [qeTwo_cert c19 (by decide +kernel) a]
  have : trBSq c19 = 9 := by decide +kernel
  rw [this]; norm_num

end RH.LevelJoin.Phi4Cert

#print axioms RH.LevelJoin.Phi4Cert.gold_mulVec_eq_zero
#print axioms RH.LevelJoin.Phi4Cert.noGolden_of_inv
#print axioms RH.LevelJoin.Phi4Cert.goldenSectorSpan_of_cert
#print axioms RH.LevelJoin.Phi4Cert.finrank_goldenSector
#print axioms RH.LevelJoin.Phi4Cert.trace_symm_sq
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_eq
#print axioms RH.LevelJoin.Phi4Cert.goldenSector_251
#print axioms RH.LevelJoin.Phi4Cert.finrank_goldenSector_251
#print axioms RH.LevelJoin.Phi4Cert.goldenSector_23
#print axioms RH.LevelJoin.Phi4Cert.noGolden_293
#print axioms RH.LevelJoin.Phi4Cert.noGolden_269
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_nonneg_293
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_13
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_19
