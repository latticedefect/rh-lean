import UnitCompensation
import MixedProfile

/-! Four representative actual histories: a,b; a',c; e,a'; e,a.
The two positive endpoints equal the two negative endpoints as maps, while
interior insertion of the actual unit i separates their field-norm values. -/
noncomputable section
namespace DesertOctavian
open scoped BigOperators

/-- a, a', b, c, e in the original field coordinates. -/
def historyVec : Fin 5 → VecR :=
  ![![1,0,0,0,1,0,0,0], ![1,0,0,0,-1,0,0,0],
    ![0,1,0,0,1,0,0,0], ![0,1,0,0,-1,0,0,0], ![-1,1,0,0,0,0,0,0]]

def history12 : Fin 5 → VecZ :=
  ![![12,0,0,0,12,0,0,0], ![12,0,0,0,-12,0,0,0],
    ![0,12,0,0,12,0,0,0], ![0,12,0,0,-12,0,0,0], ![-12,12,0,0,0,0,0,0]]

def historyCoefficients : Fin 5 → VecZ :=
  ![![2,0,0,0,1,0,-1,0], ![2,0,0,0,-1,0,-1,0],
    ![0,4,0,-6,1,26,16,15], ![0,4,0,-6,-1,26,16,15],
    ![-2,4,0,-6,0,26,17,15]]

def historyNorm : Fin 5 → ℕ := ![2,2,3,3,3]

theorem history12_isOctavian (j : Fin 5) : IsOctavian (history12 j) := by
  refine ⟨historyCoefficients j, ?_⟩
  fin_cases j <;> decide

theorem history12_mem_shell (j : Fin 5) : history12 j ∈ shell (historyNorm j) := by
  rw [mem_shell]
  refine ⟨history12_isOctavian j, ?_⟩
  fin_cases j <;> decide

theorem historyVec_physical (j : Fin 5) : physicalVec (history12 j) = historyVec j := by
  funext k
  fin_cases j <;> fin_cases k <;>
    norm_num [history12, historyVec, physicalVec, castZ, Fin.reduceFinMk]

theorem historyVec_norm (j : Fin 5) : normSq (historyVec j) = (historyNorm j : ℝ) := by
  rw [← historyVec_physical, physicalVec_norm_shell (history12_mem_shell j)]

theorem historyVec_norm_pos (j : Fin 5) : 0 < normSq (historyVec j) := by
  rw [historyVec_norm]
  fin_cases j <;> norm_num [historyNorm, Fin.reduceFinMk]

theorem history_raw_pair_one (v : VecR) :
    star (historyVec 2) (star (historyVec 0) v) =
      star (historyVec 1) (star (historyVec 4) v) := by
  funext j
  fin_cases j <;>
    simp only [historyVec, star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem history_raw_pair_two (v : VecR) :
    star (historyVec 3) (star (historyVec 1) v) =
      star (historyVec 0) (star (historyVec 4) v) := by
  funext j
  fin_cases j <;>
    simp only [historyVec, star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem history_pair_one (v : VecR) :
    leftRotate (historyVec 2) (leftRotate (historyVec 0) v) =
      leftRotate (historyVec 1) (leftRotate (historyVec 4) v) := by
  simp only [leftRotate, star_smul_right, historyVec_norm, historyNorm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [history_raw_pair_one]
  exact smul_comm _ _ _

theorem history_pair_two (v : VecR) :
    leftRotate (historyVec 3) (leftRotate (historyVec 1) v) =
      leftRotate (historyVec 0) (leftRotate (historyVec 4) v) := by
  simp only [leftRotate, star_smul_right, historyVec_norm, historyNorm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [history_raw_pair_two]
  exact smul_comm _ _ _

def historyRotation (j : Fin 5) : ClockSphere ≃ₜ ClockSphere :=
  sphereRotation (clockRotation (historyVec j) (historyVec_norm_pos j))

theorem unweigh_historyRotation (j : Fin 5) (y : ClockSphere) :
    unweigh (historyRotation j y) = leftRotate (historyVec j) (unweigh y) :=
  unweigh_clockRotation _ _ _

theorem history_sphere_pair_one (y : ClockSphere) :
    historyRotation 2 (historyRotation 0 y) = historyRotation 1 (historyRotation 4 y) := by
  apply Subtype.ext
  apply coordinateEquiv.symm.injective
  change unweigh (historyRotation 2 (historyRotation 0 y)) =
    unweigh (historyRotation 1 (historyRotation 4 y))
  simp only [unweigh_historyRotation, history_pair_one]

theorem history_sphere_pair_two (y : ClockSphere) :
    historyRotation 3 (historyRotation 1 y) = historyRotation 0 (historyRotation 4 y) := by
  apply Subtype.ext
  apply coordinateEquiv.symm.injective
  change unweigh (historyRotation 3 (historyRotation 1 y)) =
    unweigh (historyRotation 0 (historyRotation 4 y))
  simp only [unweigh_historyRotation, history_pair_two]

/-- Pointwise paired endpoint measures cancel under every common exterior context. -/
theorem history_exterior_cancellation (A B : ClockSphere → ClockSphere)
    (f : ClockSphere → ℂ) (y : ClockSphere) :
    f (A (historyRotation 2 (historyRotation 0 (B y)))) +
    f (A (historyRotation 3 (historyRotation 1 (B y)))) -
    f (A (historyRotation 1 (historyRotation 4 (B y)))) -
    f (A (historyRotation 0 (historyRotation 4 (B y)))) = 0 := by
  rw [history_sphere_pair_one, history_sphere_pair_two]
  ring

def memoryYRaw : VecR := ![1,1,1,0,0,0,0,0]
def memoryY12 : VecZ := ![12,12,12,0,0,0,0,0]

theorem memoryY12_mem_shell : memoryY12 ∈ shell 6 := by
  rw [mem_shell]
  refine ⟨⟨![2,4,6,18,-3,-70,-45,-41], ?_⟩, ?_⟩ <;> decide

theorem memoryYRaw_physical : physicalVec memoryY12 = memoryYRaw := by
  funext j; fin_cases j <;> norm_num [memoryY12, memoryYRaw, physicalVec, castZ, Fin.reduceFinMk]

theorem memoryYRaw_norm : normSq memoryYRaw = 6 := by
  simp only [normSq, memoryYRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem memoryY_normalized_norm : ‖weigh ((Real.sqrt 6)⁻¹ • memoryYRaw)‖ = 1 := by
  have h := weigh_normSq ((Real.sqrt 6)⁻¹ • memoryYRaw)
  rw [normSq_smul, memoryYRaw_norm, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at h
  have hsq : ‖weigh ((Real.sqrt 6)⁻¹ • memoryYRaw)‖ ^ 2 = 1 := by
    calc
      _ = (6 : ℝ)⁻¹ * 6 := h
      _ = 1 := by norm_num
  nlinarith [norm_nonneg (weigh ((Real.sqrt 6)⁻¹ • memoryYRaw))]

def memoryY : ClockSphere := ⟨weigh ((Real.sqrt 6)⁻¹ • memoryYRaw), by
  simpa only [Metric.mem_sphere, dist_zero_right] using memoryY_normalized_norm⟩

theorem unweigh_memoryY : unweigh (memoryY : ClockEuclidean) =
    (Real.sqrt 6)⁻¹ • memoryYRaw := unweigh_weigh _

theorem inserted_fieldNorm_formula (x z y : VecR) (hx : 0 < normSq x)
    (hz : 0 < normSq z) (a : ℝ) :
    fieldNormPoly (leftRotate z (leftRotate unitI (leftRotate x (a • y)))) =
      a ^ 8 * fieldNormPoly (star z (star unitI (star x y))) /
        (normSq z ^ 4 * normSq x ^ 4) := by
  have h8 : (Real.sqrt (normSq x)) ^ 8 = normSq x ^ 4 := by
    calc
      _ = ((Real.sqrt (normSq x)) ^ 2) ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hx.le]
  rw [fieldNormPoly_leftRotate z _ hz, leftRotate_unitI, leftRotate,
    star_smul_right]
  simp only [star_smul_right, fieldNormPoly_smul, inv_pow, h8]
  ring

private theorem memory_scale8 : ((Real.sqrt 6)⁻¹ : ℝ) ^ 8 = 1 / 1296 := by
  have h : (Real.sqrt 6 : ℝ)^8 = 1296 := by
    calc
      _ = ((Real.sqrt 6)^2)^4 := by ring
      _ = 1296 := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  rw [inv_pow, h]; norm_num

private def historyInteger : Fin 5 → VecZ :=
  ![![1,0,0,0,1,0,0,0], ![1,0,0,0,-1,0,0,0],
    ![0,1,0,0,1,0,0,0], ![0,1,0,0,-1,0,0,0], ![-1,1,0,0,0,0,0,0]]
private def iInteger : VecZ := ![0,0,0,0,1,0,0,0]
private def yInteger : VecZ := ![1,1,1,0,0,0,0,0]

private theorem historyInteger_cast (j : Fin 5) : castZ (historyInteger j) = historyVec j := by
  funext k; fin_cases j <;> fin_cases k <;>
    norm_num [historyInteger, historyVec, castZ, Fin.reduceFinMk]
private theorem iInteger_cast : castZ iInteger = unitI := by
  funext k; fin_cases k <;> norm_num [iInteger, unitI, castZ, Fin.reduceFinMk]
private theorem yInteger_cast : castZ yInteger = memoryYRaw := by
  funext k; fin_cases k <;> norm_num [yInteger, memoryYRaw, castZ, Fin.reduceFinMk]

private theorem memory_raw_cast (f s : Fin 5) :
    fieldNormPoly (star (historyVec s) (star unitI (star (historyVec f) memoryYRaw))) =
      (fieldNormPoly (star (historyInteger s)
        (star iInteger (star (historyInteger f) yInteger))) : ℤ) := by
  rw [← historyInteger_cast s, ← historyInteger_cast f, ← iInteger_cast, ← yInteger_cast]
  have hs1 := star_intCast (historyInteger f) yInteger
  have hs2 := star_intCast iInteger (star (historyInteger f) yInteger)
  have hs3 := star_intCast (historyInteger s) (star iInteger (star (historyInteger f) yInteger))
  change star (castZ (historyInteger f)) (castZ yInteger) = castZ (star (historyInteger f) yInteger) at hs1
  change star (castZ iInteger) (castZ (star (historyInteger f) yInteger)) = castZ (star iInteger (star (historyInteger f) yInteger)) at hs2
  change star (castZ (historyInteger s)) (castZ (star iInteger (star (historyInteger f) yInteger))) = castZ (star (historyInteger s) (star iInteger (star (historyInteger f) yInteger))) at hs3
  rw [hs1, hs2, hs3]
  exact fieldNormPoly_intCast _

private theorem memory_raw_one :
    fieldNormPoly (star (historyInteger 2)
      (star iInteger (star (historyInteger 0) yInteger))) = (246016 : ℤ) := by decide
private theorem memory_raw_two :
    fieldNormPoly (star (historyInteger 3)
      (star iInteger (star (historyInteger 1) yInteger))) = (246016 : ℤ) := by decide
private theorem memory_raw_three :
    fieldNormPoly (star (historyInteger 1)
      (star iInteger (star (historyInteger 4) yInteger))) = (1016064 : ℤ) := by decide
private theorem memory_raw_four :
    fieldNormPoly (star (historyInteger 0)
      (star iInteger (star (historyInteger 4) yInteger))) = (1016064 : ℤ) := by decide

/-- Four raw inserted field norms, before the exact common scale 6^-8. -/
theorem memory_raw_values :
    fieldNormPoly (star (historyVec 2) (star unitI (star (historyVec 0) memoryYRaw))) = 246016 ∧
    fieldNormPoly (star (historyVec 3) (star unitI (star (historyVec 1) memoryYRaw))) = 246016 ∧
    fieldNormPoly (star (historyVec 1) (star unitI (star (historyVec 4) memoryYRaw))) = 1016064 ∧
    fieldNormPoly (star (historyVec 0) (star unitI (star (historyVec 4) memoryYRaw))) = 1016064 := by
  simp only [memory_raw_cast, memory_raw_one, memory_raw_two, memory_raw_three, memory_raw_four]
  norm_num

def insertedHistoryValue (first second : Fin 5) : ℝ :=
  sphereFieldNorm (historyRotation second (unitISphere (historyRotation first memoryY)))

theorem insertedHistoryValue_formula (first second : Fin 5) :
    insertedHistoryValue first second =
      (1 / 1296 : ℝ) * fieldNormPoly
        (star (historyVec second) (star unitI (star (historyVec first) memoryYRaw))) /
        ((historyNorm second : ℝ)^4 * (historyNorm first : ℝ)^4) := by
  unfold insertedHistoryValue sphereFieldNorm
  rw [unweigh_historyRotation, unweigh_unitISphere, unweigh_historyRotation,
    unweigh_memoryY, ← leftRotate_unitI,
    inserted_fieldNorm_formula _ _ _ (historyVec_norm_pos _) (historyVec_norm_pos _),
    memory_scale8, historyVec_norm, historyVec_norm]

theorem memory_inserted_values :
    insertedHistoryValue 0 2 = 961/6561 ∧ insertedHistoryValue 1 3 = 961/6561 ∧
    insertedHistoryValue 4 1 = 49/81 ∧ insertedHistoryValue 4 0 = 49/81 := by
  rcases memory_raw_values with ⟨h1,h2,h3,h4⟩
  simp only [insertedHistoryValue_formula, h1, h2, h3, h4,
    historyNorm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem memory_inserted_signed_value :
    insertedHistoryValue 0 2 + insertedHistoryValue 1 3 -
      insertedHistoryValue 4 1 - insertedHistoryValue 4 0 = -(6016/6561 : ℝ) := by
  rcases memory_inserted_values with ⟨h1,h2,h3,h4⟩
  rw [h1,h2,h3,h4]
  norm_num

theorem memory_insertion_nonzero :
    insertedHistoryValue 0 2 + insertedHistoryValue 1 3 -
      insertedHistoryValue 4 1 - insertedHistoryValue 4 0 ≠ 0 := by
  rw [memory_inserted_signed_value]
  norm_num

end DesertOctavian
