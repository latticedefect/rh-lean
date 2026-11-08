import MMPCoordinates
import PrimePowerBlock

/-! Integral split coordinates on the actual physical octB lattice for the
(-,-,+) cut. Recovery retains the original coefficient witness. -/
namespace DesertOctavian.V208
noncomputable section

/-- Integral A-cut split coordinates in the original lattice coefficients. -/
def latticeSplitA (c : VecZ) : Fin 4 → ℤ :=
  ![4*c 1-c 6, -c 1-c 5+2*c 7, -6*c 1+c 5, 7*c 1-c 5]

/-- Integral B-cut split coordinates in the original lattice coefficients. -/
def latticeSplitB (c : VecZ) : Fin 4 → ℤ :=
  ![c 2+c 4, c 4, -4*c 2+6*c 3+2*c 6, 5*c 3+2*c 6]

/-- Twice the original coefficients recovered on the A cut. -/
def recoverA (z : Fin 4 → ℤ) : VecZ :=
  ![4*z 0, 2*z 2+2*z 3, 0, -3*z 2-3*z 3, 0, 14*z 2+12*z 3,
    -2*z 0+8*z 2+8*z 3, z 1+8*z 2+7*z 3]

/-- Six times the original coefficients recovered on the B cut. -/
def recoverB (z : Fin 4 → ℤ) : VecZ :=
  ![0, 0, 6*(z 0-z 1), 24*(z 0-z 1)+6*(z 2-z 3), 6*z 1,
    -96*(z 0-z 1)-24*(z 2-z 3), -60*(z 0-z 1)-15*z 2+18*z 3,
    -56*(z 0-z 1)-15*(z 2-z 3)]

theorem latticeSplitA_physical (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) :
    splitA (physicalVec (latticeVec c)) = fun i => (latticeSplitA c i : ℝ) := by
  rcases hx with ⟨h2,h3,h4,h6⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h2 h3 h4 h6
  push_cast at h2 h3 h4 h6
  funext i
  fin_cases i <;>
    norm_num [splitA,latticeSplitA,physicalVec,castZ,Pi.smul_apply,smul_eq_mul,
      latticeVec_apply,Generations.octB,Matrix.cons_val] <;>
    push_cast <;> linarith

theorem latticeSplitB_physical (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) :
    splitB (physicalVec (latticeVec c)) = fun i => (latticeSplitB c i : ℝ) := by
  rcases hx with ⟨h0,h1,h5,h7⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h0 h1 h5 h7
  push_cast at h0 h1 h5 h7
  funext i
  fin_cases i <;>
    norm_num [splitB,latticeSplitB,physicalVec,castZ,Pi.smul_apply,smul_eq_mul,
      latticeVec_apply,Generations.octB,Matrix.cons_val] <;>
    push_cast <;> linarith

theorem two_coefficients_A (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) (i : Fin 8) :
    2*c i = recoverA (latticeSplitA c) i := by
  rcases hx with ⟨h2,h3,h4,h6⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h2 h3 h4 h6
  push_cast at h2 h3 h4 h6
  have h2z : c 2 = 0 := by exact_mod_cast (show (c 2 : ℝ) = 0 by linarith)
  have h3z : 3*c 1+2*c 3 = 0 := by
    exact_mod_cast (show 3*(c 1 : ℝ)+2*(c 3 : ℝ) = 0 by linarith)
  have h4z : c 4 = 0 := by exact_mod_cast (show (c 4 : ℝ) = 0 by linarith)
  have h6z : c 0 = 8*c 1-2*c 6 := by
    exact_mod_cast (show (c 0 : ℝ) = 8*(c 1 : ℝ)-2*(c 6 : ℝ) by linarith)
  fin_cases i
  · change 2*c 0 = 4*(4*c 1-c 6)
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 1 = 2*(-6*c 1+c 5)+2*(7*c 1-c 5)
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 2 = 0
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 3 = -3*(-6*c 1+c 5)-3*(7*c 1-c 5)
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 4 = 0
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 5 = 14*(-6*c 1+c 5)+12*(7*c 1-c 5)
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 6 = -2*(4*c 1-c 6)+8*(-6*c 1+c 5)+8*(7*c 1-c 5)
    linarith only [h2z,h3z,h4z,h6z]
  · change 2*c 7 = (-c 1-c 5+2*c 7)+8*(-6*c 1+c 5)+7*(7*c 1-c 5)
    linarith only [h2z,h3z,h4z,h6z]

theorem six_coefficients_B (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) (i : Fin 8) :
    6*c i = recoverB (latticeSplitB c) i := by
  rcases hx with ⟨h0,h1,h5,h7⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h0 h1 h5 h7
  push_cast at h0 h1 h5 h7
  have h0z : c 0 = 0 := by exact_mod_cast (show (c 0 : ℝ) = 0 by linarith)
  have h1z : c 1 = 0 := by exact_mod_cast (show (c 1 : ℝ) = 0 by linarith)
  have h5z : c 5 = -4*c 3 := by
    exact_mod_cast (show (c 5 : ℝ) = -4*(c 3 : ℝ) by linarith)
  have h7z : 6*c 7 = 4*c 2-15*c 3 := by
    exact_mod_cast (show 6*(c 7 : ℝ) = 4*(c 2 : ℝ)-15*(c 3 : ℝ) by linarith)
  fin_cases i
  · change 6*c 0 = 0
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 1 = 0
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 2 = 6*((c 2+c 4)-c 4)
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 3 = 24*((c 2+c 4)-c 4)+6*((-4*c 2+6*c 3+2*c 6)-(5*c 3+2*c 6))
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 4 = 6*c 4
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 5 = -96*((c 2+c 4)-c 4)-24*((-4*c 2+6*c 3+2*c 6)-(5*c 3+2*c 6))
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 6 = -60*((c 2+c 4)-c 4)-15*(-4*c 2+6*c 3+2*c 6)+18*(5*c 3+2*c 6)
    linarith only [h0z,h1z,h5z,h7z]
  · change 6*c 7 = -56*((c 2+c 4)-c 4)-15*((-4*c 2+6*c 3+2*c 6)-(5*c 3+2*c 6))
    linarith only [h0z,h1z,h5z,h7z]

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

/-- Cancel the B-cut recovery multiplier at primes other than two and three. -/
theorem prime_dvd_of_dvd_six_mul (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (z : ℤ) (hz : (p : ℤ) ∣ 6*z) :
    (p : ℤ) ∣ z := by
  have hz3 : (p : ℤ) ∣ 3*z := by
    apply V206.prime_dvd_of_dvd_two_mul p hp hp2
    convert hz using 1; ring
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hz3
  change Nat.gcd p 3 = 1
  exact (Nat.coprime_primes hp Nat.prime_three).mpr hp3

/-- Original coefficient nondivisibility survives the A split at odd primes. -/
theorem latticeSplitA_prime_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (c : VecZ) (hx : inA (physicalVec (latticeVec c)))
    (hc : ∃ i, ¬ (p : ℤ) ∣ c i) : ∃ i, ¬ (p : ℤ) ∣ latticeSplitA c i := by
  by_contra hn
  push_neg at hn
  rcases hc with ⟨i,hi⟩
  apply hi
  apply V206.prime_dvd_of_dvd_two_mul p hp hp2
  rw [two_coefficients_A c hx i]
  exact recoverA_dvd p (latticeSplitA c) hn i

/-- Original coefficient nondivisibility survives the B split away from two and three. -/
theorem latticeSplitB_prime_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (c : VecZ) (hx : inB (physicalVec (latticeVec c)))
    (hc : ∃ i, ¬ (p : ℤ) ∣ c i) : ∃ i, ¬ (p : ℤ) ∣ latticeSplitB c i := by
  by_contra hn
  push_neg at hn
  rcases hc with ⟨i,hi⟩
  apply hi
  apply prime_dvd_of_dvd_six_mul p hp hp2 hp3
  rw [six_coefficients_B c hx i]
  exact recoverB_dvd p (latticeSplitB c) hn i

end
end DesertOctavian.V208
