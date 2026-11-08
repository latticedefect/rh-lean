import PMMCoordinates
import PrimePowerBlock

/-! Integral split coordinates on the actual physical octB lattice for the
(+,-,-) cut. Recovery uses the original coefficient witness. -/
namespace DesertOctavian.V207
noncomputable section

/-- Integral A-cut split coordinates in the original lattice coefficients. -/
def latticeSplitA (c : VecZ) : Fin 4 → ℤ :=
  ![-10*c 2-c 6, 28*c 2+3*c 7, c 2+c 4, c 4]

/-- Integral B-cut split coordinates in the original lattice coefficients. -/
def latticeSplitB (c : VecZ) : Fin 4 → ℤ :=
  ![4*c 3+c 5, c 1-4*c 3-c 5, c 1+6*c 3+2*c 6,
    6*c 3-c 5+2*c 6+2*c 7]

/-- Three times the original coefficients recovered on the A cut. -/
def recoverA (z : Fin 4 → ℤ) : VecZ :=
  ![6*z 0, 0, 3*(z 2-z 3), 12*(z 2-z 3), 3*z 3,
    -48*(z 2-z 3), -3*z 0-30*(z 2-z 3), z 1-28*(z 2-z 3)]

/-- Twice the original coefficients recovered on the B cut. -/
def recoverB (z : Fin 4 → ℤ) : VecZ :=
  ![0, 2*z 0+2*z 1, 0, 2*(z 2-z 3)-3*(z 0+z 1), 0,
    14*z 0+12*z 1-8*z 2+8*z 3, 8*z 0+8*z 1-5*z 2+6*z 3,
    8*z 0+7*z 1-5*z 2+5*z 3]

theorem latticeSplitA_physical (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) :
    splitA (physicalVec (latticeVec c)) = fun i => (latticeSplitA c i : ℝ) := by
  rcases hx with ⟨h1,h3,h5,h6⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h1 h3 h5 h6
  push_cast at h1 h3 h5 h6
  funext i
  fin_cases i <;>
    norm_num [splitA,latticeSplitA,physicalVec,castZ,Pi.smul_apply,smul_eq_mul,
      latticeVec_apply,Generations.octB,Matrix.cons_val] <;>
    push_cast <;> linarith

theorem latticeSplitB_physical (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) :
    splitB (physicalVec (latticeVec c)) = fun i => (latticeSplitB c i : ℝ) := by
  rcases hx with ⟨h0,h2,h4,h7⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h0 h2 h4 h7
  push_cast at h0 h2 h4 h7
  funext i
  fin_cases i <;>
    norm_num [splitB,latticeSplitB,physicalVec,castZ,Pi.smul_apply,smul_eq_mul,
      latticeVec_apply,Generations.octB,Matrix.cons_val] <;>
    push_cast <;> linarith

theorem three_coefficients_A (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) (i : Fin 8) :
    3*c i = recoverA (latticeSplitA c) i := by
  rcases hx with ⟨h1,h3,h5,h6⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h1 h3 h5 h6
  push_cast at h1 h3 h5 h6
  have h1z : c 1 = 0 := by exact_mod_cast (show (c 1 : ℝ) = 0 by linarith)
  have h3z : c 3 = 4*c 2 := by
    exact_mod_cast (show (c 3 : ℝ) = 4*(c 2 : ℝ) by linarith)
  have h5z : c 5 = -16*c 2 := by
    exact_mod_cast (show (c 5 : ℝ) = -16*(c 2 : ℝ) by linarith)
  have h6z : c 0 = -20*c 2-2*c 6 := by
    exact_mod_cast (show (c 0 : ℝ) = -20*(c 2 : ℝ)-2*(c 6 : ℝ) by linarith)
  fin_cases i
  · change 3*c 0 = 6*(-10*c 2-c 6)
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 1 = 0
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 2 = 3*((c 2+c 4)-(c 4))
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 3 = 12*((c 2+c 4)-(c 4))
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 4 = 3*(c 4)
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 5 = -48*((c 2+c 4)-(c 4))
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 6 = -3*(-10*c 2-c 6)-30*((c 2+c 4)-(c 4))
    linarith only [h1z,h3z,h5z,h6z]
  · change 3*c 7 = (28*c 2+3*c 7)-28*((c 2+c 4)-(c 4))
    linarith only [h1z,h3z,h5z,h6z]

theorem two_coefficients_B (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) (i : Fin 8) :
    2*c i = recoverB (latticeSplitB c) i := by
  rcases hx with ⟨h0,h2,h4,h7⟩
  norm_num [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
    Generations.octB,Matrix.cons_val] at h0 h2 h4 h7
  push_cast at h0 h2 h4 h7
  have h0z : c 0 = 0 := by exact_mod_cast (show (c 0 : ℝ) = 0 by linarith)
  have h2z : c 2 = 0 := by exact_mod_cast (show (c 2 : ℝ) = 0 by linarith)
  have h4z : c 4 = 0 := by exact_mod_cast (show (c 4 : ℝ) = 0 by linarith)
  have h7z : c 1+2*c 3-2*c 5+4*c 7 = 0 := by
    exact_mod_cast (show (c 1 : ℝ)+2*(c 3 : ℝ)-2*(c 5 : ℝ)+4*(c 7 : ℝ) = 0 by linarith)
  fin_cases i
  · change 2*c 0 = 0
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 1 = 2*(4*c 3+c 5)+2*(c 1-4*c 3-c 5)
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 2 = 0
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 3 = 2*((c 1+6*c 3+2*c 6)-(6*c 3-c 5+2*c 6+2*c 7))-3*((4*c 3+c 5)+(c 1-4*c 3-c 5))
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 4 = 0
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 5 = 14*(4*c 3+c 5)+12*(c 1-4*c 3-c 5)-8*(c 1+6*c 3+2*c 6)+8*(6*c 3-c 5+2*c 6+2*c 7)
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 6 = 8*(4*c 3+c 5)+8*(c 1-4*c 3-c 5)-5*(c 1+6*c 3+2*c 6)+6*(6*c 3-c 5+2*c 6+2*c 7)
    linarith only [h0z,h2z,h4z,h7z]
  · change 2*c 7 = 8*(4*c 3+c 5)+7*(c 1-4*c 3-c 5)-5*(c 1+6*c 3+2*c 6)+5*(6*c 3-c 5+2*c 6+2*c 7)
    linarith only [h0z,h2z,h4z,h7z]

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

/-- Cancel the A-cut recovery multiplier at any prime other than three. -/
theorem prime_dvd_of_dvd_three_mul (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (z : ℤ) (hz : (p : ℤ) ∣ 3 * z) : (p : ℤ) ∣ z := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hz
  change Nat.gcd p 3 = 1
  exact (Nat.coprime_primes hp Nat.prime_three).mpr hp3

/-- Original coefficient nondivisibility survives the A split away from three. -/
theorem latticeSplitA_prime_unit (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (c : VecZ) (hx : inA (physicalVec (latticeVec c)))
    (hc : ∃ i, ¬ (p : ℤ) ∣ c i) : ∃ i, ¬ (p : ℤ) ∣ latticeSplitA c i := by
  by_contra hn
  push_neg at hn
  rcases hc with ⟨i,hi⟩
  apply hi
  apply prime_dvd_of_dvd_three_mul p hp hp3
  rw [three_coefficients_A c hx i]
  exact recoverA_dvd p (latticeSplitA c) hn i

/-- Original coefficient nondivisibility survives the B split at odd primes. -/
theorem latticeSplitB_prime_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (c : VecZ) (hx : inB (physicalVec (latticeVec c)))
    (hc : ∃ i, ¬ (p : ℤ) ∣ c i) : ∃ i, ¬ (p : ℤ) ∣ latticeSplitB c i := by
  by_contra hn
  push_neg at hn
  rcases hc with ⟨i,hi⟩
  apply hi
  apply V206.prime_dvd_of_dvd_two_mul p hp hp2
  rw [two_coefficients_B c hx i]
  exact recoverB_dvd p (latticeSplitB c) hn i

end
end DesertOctavian.V207
