import MPMCoordinates
import PrimePowerBlock

namespace DesertOctavian.V206
noncomputable section

/-- Integer diagonal coordinates on the A cut, in original coefficients. -/
def latticeDiagA (c : VecZ) : Fin 4 → ℤ :=
  ![c 0, 5*c 3+2*c 7, c 0+6*c 3+2*c 6, c 0+5*c 3+2*c 6]

/-- The B plane's integral h coordinate, without dividing by three. -/
def latticeBH (c : VecZ) : ℤ := 3*c 2-c 5+2*c 7-c 1

def latticeDiagB (c : VecZ) : Fin 4 → ℤ :=
  ![c 5-6*c 1+48*latticeBH c,
    c 1-(c 5-6*c 1+48*latticeBH c),
    c 4+3*latticeBH c, c 4+latticeBH c]

/-- Twice the original coefficient vector recovered from A diagonal coordinates. -/
def recoverA (z : Fin 4 → ℤ) : VecZ :=
  ![2*z 0, 0, 0, 2*(z 2-z 3), 0, -8*(z 2-z 3),
    z 3-z 0-5*(z 2-z 3), z 1-5*(z 2-z 3)]

/-- Twice the original coefficient vector recovered from B diagonal coordinates. -/
def recoverB (z : Fin 4 → ℤ) : VecZ :=
  ![0, 2*z 0+2*z 1, 3*(z 2-z 3),
    -3*(z 0+z 1)+12*(z 2-z 3), -z 2+3*z 3,
    14*z 0+12*z 1-48*(z 2-z 3),
    8*z 0+8*z 1-30*(z 2-z 3),
    8*z 0+7*z 1-28*(z 2-z 3)]

theorem latticeDiagA_physical (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) :
    diagA (physicalVec (latticeVec c)) = fun i => (latticeDiagA c i : ℝ) := by
  rcases hx with ⟨h1,h2,h4,h5⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h1 h2 h4 h5
  push_cast at h1 h2 h4 h5
  funext i
  fin_cases i <;>
    norm_num [diagA,latticeDiagA,physicalVec,castZ,Pi.smul_apply,smul_eq_mul,
      latticeVec_apply,Generations.octB,Matrix.cons_val] <;>
    push_cast <;> linarith

theorem latticeDiagB_physical (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) :
    diagB (physicalVec (latticeVec c)) = fun i => (latticeDiagB c i : ℝ) := by
  rcases hx with ⟨h0,h3,h6,h7⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h0 h3 h6 h7
  push_cast at h0 h3 h6 h7
  funext i
  fin_cases i <;>
    norm_num [diagB,latticeDiagB,latticeBH,physicalVec,castZ,Pi.smul_apply,smul_eq_mul,
      latticeVec_apply,Generations.octB,Matrix.cons_val] <;>
    push_cast <;> linarith

theorem two_coefficients_A (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) (i : Fin 8) :
    2*c i = recoverA (latticeDiagA c) i := by
  rcases hx with ⟨h1,h2,h4,h5⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h1 h2 h4 h5
  push_cast at h1 h2 h4 h5
  have h1z : c 1 = 0 := by exact_mod_cast (show (c 1 : ℝ) = 0 by linarith)
  have h2z : c 2 = 0 := by exact_mod_cast (show (c 2 : ℝ) = 0 by linarith)
  have h4z : c 4 = 0 := by exact_mod_cast (show (c 4 : ℝ) = 0 by linarith)
  have h5z : c 5 = -4*c 3 := by
    exact_mod_cast (show (c 5 : ℝ) = -4*(c 3 : ℝ) by linarith)
  fin_cases i
  · change 2*c 0 = 2*(c 0)
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 1 = 0
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 2 = 0
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 3 = 2*((c 0+6*c 3+2*c 6)-(c 0+5*c 3+2*c 6))
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 4 = 0
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 5 = -8*((c 0+6*c 3+2*c 6)-(c 0+5*c 3+2*c 6))
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 6 = (c 0+5*c 3+2*c 6)-(c 0)-5*((c 0+6*c 3+2*c 6)-(c 0+5*c 3+2*c 6))
    linarith only [h1z,h2z,h4z,h5z]
  · change 2*c 7 = (5*c 3+2*c 7)-5*((c 0+6*c 3+2*c 6)-(c 0+5*c 3+2*c 6))
    linarith only [h1z,h2z,h4z,h5z]

theorem two_coefficients_B (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) (i : Fin 8) :
    2*c i = recoverB (latticeDiagB c) i := by
  rcases hx with ⟨h0,h3,h6,h7⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h0 h3 h6 h7
  push_cast at h0 h3 h6 h7
  have h0z : c 0 = 0 := by exact_mod_cast (show (c 0 : ℝ) = 0 by linarith)
  have h3z : 3*c 1-8*c 2+2*c 3 = 0 := by
    exact_mod_cast (show 3*(c 1 : ℝ)-8*(c 2 : ℝ)+2*(c 3 : ℝ) = 0 by linarith)
  have h6z : 6*c 0-8*c 2+32*c 3+12*c 6 = 0 := by
    exact_mod_cast (show 6*(c 0 : ℝ)-8*(c 2 : ℝ)+32*(c 3 : ℝ)+12*(c 6 : ℝ) = 0 by linarith)
  have h7z : 3*c 1-8*c 2+6*c 3-6*c 5+12*c 7 = 0 := by
    exact_mod_cast (show 3*(c 1 : ℝ)-8*(c 2 : ℝ)+6*(c 3 : ℝ)-6*(c 5 : ℝ)+12*(c 7 : ℝ) = 0 by linarith)
  fin_cases i
  · change 2*c 0 = 0
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 1 = 2*(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1))+2*(c 1-(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1)))
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 2 = 3*((c 4+3*(3*c 2-c 5+2*c 7-c 1))-(c 4+(3*c 2-c 5+2*c 7-c 1)))
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 3 = -3*((c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1))+(c 1-(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1))))+12*((c 4+3*(3*c 2-c 5+2*c 7-c 1))-(c 4+(3*c 2-c 5+2*c 7-c 1)))
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 4 = -(c 4+3*(3*c 2-c 5+2*c 7-c 1))+3*(c 4+(3*c 2-c 5+2*c 7-c 1))
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 5 = 14*(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1))+12*(c 1-(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1)))-48*((c 4+3*(3*c 2-c 5+2*c 7-c 1))-(c 4+(3*c 2-c 5+2*c 7-c 1)))
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 6 = 8*(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1))+8*(c 1-(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1)))-30*((c 4+3*(3*c 2-c 5+2*c 7-c 1))-(c 4+(3*c 2-c 5+2*c 7-c 1)))
    linarith only [h0z,h3z,h6z,h7z]
  · change 2*c 7 = 8*(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1))+7*(c 1-(c 5-6*c 1+48*(3*c 2-c 5+2*c 7-c 1)))-28*((c 4+3*(3*c 2-c 5+2*c 7-c 1))-(c 4+(3*c 2-c 5+2*c 7-c 1)))
    linarith only [h0z,h3z,h6z,h7z]

theorem recoverA_dvd (p : ℤ) (z : Fin 4 → ℤ) (hz : ∀ i, p ∣ z i) :
    ∀ i, p ∣ recoverA z i := by
  choose w hw using hz
  intro i
  refine ⟨recoverA w i, ?_⟩
  fin_cases i <;> norm_num [recoverA,hw] <;> ring

theorem recoverB_dvd (p : ℤ) (z : Fin 4 → ℤ) (hz : ∀ i, p ∣ z i) :
    ∀ i, p ∣ recoverB z i := by
  choose w hw using hz
  intro i
  refine ⟨recoverB w i, ?_⟩
  fin_cases i <;> norm_num [recoverB,hw] <;> ring

/-- Primitivity is imposed in the original coefficient lattice. -/
theorem latticeDiagA_prime_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (c : VecZ) (hx : inA (physicalVec (latticeVec c)))
    (hc : ∃ i, ¬ (p : ℤ) ∣ c i) : ∃ i, ¬ (p : ℤ) ∣ latticeDiagA c i := by
  by_contra hn
  push_neg at hn
  rcases hc with ⟨i,hi⟩
  apply hi
  apply prime_dvd_of_dvd_two_mul p hp hp2
  rw [two_coefficients_A c hx i]
  exact recoverA_dvd p (latticeDiagA c) hn i

theorem latticeDiagB_prime_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (c : VecZ) (hx : inB (physicalVec (latticeVec c)))
    (hc : ∃ i, ¬ (p : ℤ) ∣ c i) : ∃ i, ¬ (p : ℤ) ∣ latticeDiagB c i := by
  by_contra hn
  push_neg at hn
  rcases hc with ⟨i,hi⟩
  apply hi
  apply prime_dvd_of_dvd_two_mul p hp hp2
  rw [two_coefficients_B c hx i]
  exact recoverB_dvd p (latticeDiagB c) hn i

end
end DesertOctavian.V206
