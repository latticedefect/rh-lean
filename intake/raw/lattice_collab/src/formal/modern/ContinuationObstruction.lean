import QuarterOrientation

/-! One ordinary common left octavian continuation separates two actual inputs
with identical full field modulus. The constants are the exact V129 root
certificate, checked here against the original imported multiplication/lattice.
This is not equality of full endpoint operators, nor a minimal-memory theorem. -/
namespace DesertOctavian.V129

def modulusState (u : VecR) : ℝ × ℝ × ℝ × ℝ :=
  (normSq u, cm2 u, cm3 u, cm6 u)

theorem sameQuarterFiber_of_modulusState_eq {u v : VecR}
    (h : modulusState u = modulusState v) : SameQuarterFiber u v := by
  obtain ⟨hn, hrest⟩ := Prod.mk.inj h
  obtain ⟨h2, hrest⟩ := Prod.mk.inj hrest
  obtain ⟨h3, h6⟩ := Prod.mk.inj hrest
  exact ⟨hn, by simp only [quarterTwo, hn, h2],
    by simp only [quarterThree, hn, h3], by simp only [quarterSix, hn, h6]⟩

def continuationU : VecZ := ![1, 1, 1, 0, 0, 0, 0, 0]
def continuationV : VecZ := ![0, 0, 0, 0, 1, 1, 1, 0]
def continuationA : VecZ := ![1, 1, 0, 0, 1, 0, 0, 0]
def continuationAU : VecZ := ![-1, 2, 1, -1, 1, 1, -1, 0]
def continuationAV : VecZ := ![-1, -1, 1, 0, 3, 0, 1, 1]

def continuationUCoefficients : VecZ := ![2, 4, 6, 18, -3, -70, -45, -41]
def continuationVCoefficients : VecZ := ![0, 0, 0, 0, 1, 2, 1, 1]
def continuationACoefficients : VecZ := ![2, 4, 0, -6, 1, 26, 15, 15]
def continuationAUCoefficients : VecZ := ![-2, 8, 6, 6, -2, -18, -12, -10]
def continuationAVCoefficients : VecZ := ![-2, -4, 6, 30, 0, -122, -74, -70]

theorem physicalVec_twelve (u : VecZ) : physicalVec ((12 : ℤ) • u) = castZ u := by
  funext i
  simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring

theorem continuation_lattice :
    latticeVec continuationUCoefficients = (12 : ℤ) • continuationU ∧
    latticeVec continuationVCoefficients = (12 : ℤ) • continuationV ∧
    latticeVec continuationACoefficients = (12 : ℤ) • continuationA ∧
    latticeVec continuationAUCoefficients = (12 : ℤ) • continuationAU ∧
    latticeVec continuationAVCoefficients = (12 : ℤ) • continuationAV := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide

theorem continuation_physical :
    physicalVec (latticeVec continuationUCoefficients) = castZ continuationU ∧
    physicalVec (latticeVec continuationVCoefficients) = castZ continuationV ∧
    physicalVec (latticeVec continuationACoefficients) = castZ continuationA ∧
    physicalVec (latticeVec continuationAUCoefficients) = castZ continuationAU ∧
    physicalVec (latticeVec continuationAVCoefficients) = castZ continuationAV := by
  rcases continuation_lattice with ⟨hu, hv, ha, hau, hav⟩
  simp only [hu, hv, ha, hau, hav, physicalVec_twelve, and_self]

theorem continuation_in_actual_shells :
    (12 : ℤ) • continuationU ∈ shell 6 ∧
    (12 : ℤ) • continuationV ∈ shell 6 ∧
    (12 : ℤ) • continuationA ∈ shell 4 ∧
    (12 : ℤ) • continuationAU ∈ shell 24 ∧
    (12 : ℤ) • continuationAV ∈ shell 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [mem_shell]
  · exact ⟨⟨continuationUCoefficients, continuation_lattice.1⟩, by decide⟩
  · exact ⟨⟨continuationVCoefficients, continuation_lattice.2.1⟩, by decide⟩
  · exact ⟨⟨continuationACoefficients, continuation_lattice.2.2.1⟩, by decide⟩
  · exact ⟨⟨continuationAUCoefficients, continuation_lattice.2.2.2.1⟩, by decide⟩
  · exact ⟨⟨continuationAVCoefficients, continuation_lattice.2.2.2.2⟩, by decide⟩

theorem continuation_star_integer :
    star continuationA continuationU = continuationAU ∧
    star continuationA continuationV = continuationAV := by
  constructor <;> funext i <;> fin_cases i <;> decide

theorem continuation_star_physical :
    star (castZ continuationA) (castZ continuationU) = castZ continuationAU ∧
    star (castZ continuationA) (castZ continuationV) = castZ continuationAV := by
  constructor
  · change starR (castZ continuationA) (castZ continuationU) = _
    rw [star_intCast, ← star_int_eq, continuation_star_integer.1]
  · change starR (castZ continuationA) (castZ continuationV) = _
    rw [star_intCast, ← star_int_eq, continuation_star_integer.2]

theorem continuation_moduli :
    modulusState (castZ continuationU) = (6, 2, 2, 2) ∧
    modulusState (castZ continuationV) = (6, 2, 2, 2) ∧
    modulusState (castZ continuationA) = (4, 2, 0, 0) ∧
    modulusState (castZ continuationAU) = (24, -8, -12, 4) ∧
    modulusState (castZ continuationAV) = (24, 8, 4, 4) := by
  simp only [modulusState, castZ, normSq, cm2, cm3, cm6,
    continuationU, continuationV, continuationA, continuationAU, continuationAV,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem continuation_integer_values :
    latticeFieldInteger continuationUCoefficients = 576 ∧
    latticeFieldInteger continuationVCoefficients = 576 ∧
    latticeFieldInteger continuationAUCoefficients = 112896 ∧
    latticeFieldInteger continuationAVCoefficients = 1329408 := by
  decide

theorem continuation_actual_scaled_field_norms :
    9 * fieldNormPoly (castZ continuationU) = 576 ∧
    9 * fieldNormPoly (castZ continuationV) = 576 ∧
    9 * fieldNormPoly (castZ continuationAU) = 112896 ∧
    9 * fieldNormPoly (castZ continuationAV) = 1329408 := by
  rcases continuation_physical with ⟨hu, hv, _, hau, hav⟩
  rw [← hu, ← hv, ← hau, ← hav]
  simp only [latticeFieldInteger_eval,
    continuation_integer_values.1, continuation_integer_values.2.1,
    continuation_integer_values.2.2.1, continuation_integer_values.2.2.2]
  norm_num

/-- Full field-modulus equality on two actual inputs is not preserved by this
one ordinary common left multiplication, even at the integer readout level. -/
theorem continuation_same_modulus_distinct_integer :
    modulusState (physicalVec (latticeVec continuationUCoefficients)) =
      modulusState (physicalVec (latticeVec continuationVCoefficients)) ∧
    9 * fieldNormPoly (star (physicalVec (latticeVec continuationACoefficients))
      (physicalVec (latticeVec continuationUCoefficients))) = 112896 ∧
    9 * fieldNormPoly (star (physicalVec (latticeVec continuationACoefficients))
      (physicalVec (latticeVec continuationVCoefficients))) = 1329408 := by
  rcases continuation_physical with ⟨hu, hv, ha, _, _⟩
  rw [hu, hv, ha, continuation_star_physical.1, continuation_star_physical.2]
  exact ⟨continuation_moduli.1.trans continuation_moduli.2.1.symm,
    continuation_actual_scaled_field_norms.2.2.1,
    continuation_actual_scaled_field_norms.2.2.2⟩

theorem continuation_input_integer_invariants :
    latticeN continuationUCoefficients = 6 ∧
    latticeOrientation continuationUCoefficients = 288 ∧
    latticeOrientation continuationVCoefficients = 288 ∧
    latticeFieldInteger continuationUCoefficients -
      24 * latticeN continuationUCoefficients * latticeOrientation continuationUCoefficients =
        -40896 := by
  decide

/-- The complete actual quarter fiber of this input has just one present
integer, although the common continuation separates two inputs in that fiber. -/
theorem continuation_input_fiber_singleton {c : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c))
      (physicalVec (latticeVec continuationUCoefficients))) :
    latticeFieldInteger c = 576 := by
  have hneg : latticeFieldInteger continuationUCoefficients -
      24 * latticeN continuationUCoefficients * latticeOrientation continuationUCoefficients < 0 := by
    rw [continuation_input_integer_invariants.2.2.2]
    norm_num
  rw [sameQuarterFiber_single_of_reflected_negative h hneg, continuation_integer_values.1]

theorem continuation_inputs_same_quarter :
    SameQuarterFiber (physicalVec (latticeVec continuationUCoefficients))
      (physicalVec (latticeVec continuationVCoefficients)) :=
  sameQuarterFiber_of_modulusState_eq continuation_same_modulus_distinct_integer.1

/-- Even for one fixed actual norm-four left factor, no function of the full
input modulus alone can compute the scaled field norm for every lattice input. -/
theorem no_full_modulus_left_reader :
    ¬ ∃ F : (ℝ × ℝ × ℝ × ℝ) → ℝ, ∀ c : VecZ,
      9 * fieldNormPoly (star (physicalVec (latticeVec continuationACoefficients))
        (physicalVec (latticeVec c))) =
          F (modulusState (physicalVec (latticeVec c))) := by
  rintro ⟨F, hF⟩
  have hu := hF continuationUCoefficients
  have hv := hF continuationVCoefficients
  rcases continuation_same_modulus_distinct_integer with ⟨hm, hju, hjv⟩
  rw [hju, hm] at hu
  rw [hjv] at hv
  linarith

end DesertOctavian.V129
