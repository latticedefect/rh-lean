import BoundaryCoordinates
import BoundaryRankOne

namespace DesertOctavian.V139
open V133 V134 V135 V137 V138

/-- The rational embedding preserves the literal original outer factor. -/
theorem planeRatCast_quaternion (u t w : ℚ) :
    planeRatCast (quaternion 0 u t w) = quaternion 0 (u:ℝ) (t:ℝ) (w:ℝ) := by
  funext n
  fin_cases n <;> simp [planeRatCast,quaternion]

/-- The full multiplier is cast before applying its real operator. -/
theorem planeRatCast_multiplier (u w p0 p1 q0 q1 : ℚ) :
    planeRatCast (planeMultiplier u w p0 p1 q0 q1) =
      planeMultiplier (u:ℝ) (w:ℝ) (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) := by
  funext n
  fin_cases n <;> simp [planeRatCast,planeMultiplier,boundaryS]

/-- Every nonzero rational swap ratio has signed coprime labels with a
positive denominator; its quadratic balance is retained over the integers. -/
theorem rational_reduced_balance (F G : ℤ) (c : ℚ)
    (hF : 0 < F) (hu : c^2*(F:ℚ)*(G:ℚ)=1) :
    ∃ N d : ℤ, Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧ F*d^2=G*N^2 ∧
      (N:ℚ)/d=c*(F:ℚ) := by
  let r : ℚ := c*(F:ℚ)
  have hF0 : (F:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hF)
  have hc0 : c ≠ 0 := by intro hc; simp [hc] at hu
  have hr0 : r ≠ 0 := mul_ne_zero hc0 hF0
  have hr : r^2*(G:ℚ)=(F:ℚ) := by
    dsimp [r]
    linear_combination (F:ℚ)*hu
  have hred : Int.gcd r.num (r.den:ℤ)=1 := by
    simpa only [Int.gcd,Int.natAbs_natCast] using r.reduced
  have hn : r.num ≠ 0 := by
    intro hh
    apply hr0
    rw [← Rat.num_div_den r,hh]
    simp
  have hd : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have hd0 : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : (r.num:ℚ)/(r.den:ℤ)=r := by simpa using Rat.num_div_den r
  have hbal : F*(r.den:ℤ)^2=G*r.num^2 := by
    have hh := hr
    rw [← Rat.num_div_den r] at hh
    field_simp at hh
    exact_mod_cast (by nlinarith [hh] : (F:ℚ)*(r.den:ℚ)^2=(G:ℚ)*(r.num:ℚ)^2)
  exact ⟨r.num,r.den,hred,hn,hd,hbal,he⟩

/-- Every actual rational s=0 boundary field-unit operator has primitive
original-lattice axes and a reduced signed rational swap ratio. All axes and
ratios are extracted from the actual scalar-symmetry and field-unit premises. -/
theorem actual_boundary_primitive_normalization (u t w : ℚ) (a : Fin 8 → ℚ)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion 0 u t w) a))
    (ha : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      pNorm A C*d^2=qNorm B D*N^2 ∧ ∃ c : ℝ,
      c^2*(pNorm A C:ℝ)*(qNorm B D:ℝ)=1 ∧
      (N:ℝ)/d=c*(pNorm A C:ℝ) ∧
      ∀ v : VecR, normalizedConjugateOperator
        (planeRatCast (quaternion 0 u t w)) (planeRatCast a) v =
        c • star (primitiveP A C) (star (primitiveQ B D) v) := by
  obtain ⟨p0,p1,q0,q1,he,hu⟩ := actual_boundary_factorization u t w a hb hU hs ha
  obtain ⟨hp,hq⟩ := plane_factors_nonzero t p0 p1 q0 q1 hu
  obtain ⟨A,C,hAC,r,hr,hp0,hp1⟩ := rational_p_normalization p0 p1 hp
  obtain ⟨B,D,hBD,s,hs0,hq0,hq1⟩ := rational_q_normalization q0 q1 hq
  let c : ℚ := (t/2)*r*s
  have hP : normSq (planeP p0 p1)=r^2*(pNorm A C:ℚ) := by
    rw [planeP_norm,hp0,hp1]
    simp only [pNorm]
    push_cast
    ring
  have hQ : normSq (planeQ q0 q1)=s^2*(qNorm B D:ℚ) := by
    rw [planeQ_norm,hq0,hq1]
    simp only [qNorm]
    push_cast
    ring
  have hc : c^2*(pNorm A C:ℚ)*(qNorm B D:ℚ)=1 := by
    calc
      c^2*(pNorm A C:ℚ)*(qNorm B D:ℚ) =
          (t/2)^2*(r^2*(pNorm A C:ℚ))*(s^2*(qNorm B D:ℚ)) := by dsimp [c]; ring
      _ = 1 := by rw [← hP,← hQ]; exact hu
  obtain ⟨N,d,hNd,hN,hd,hbal,hratio⟩ :=
    rational_reduced_balance (pNorm A C) (qNorm B D) c (pNorm_positive A C hAC) hc
  refine ⟨A,C,B,D,N,d,hAC,hBD,hNd,hN,hd,hbal,(c:ℝ),?_,?_,?_⟩
  · exact_mod_cast hc
  · exact_mod_cast hratio
  · intro v
    have hb' : (t:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by exact_mod_cast hb
    have hU' : (u:ℝ)^2+(w:ℝ)^2 ≠ 0 := by exact_mod_cast hU
    have hPr : planeP (p0:ℝ) (p1:ℝ)=(r:ℝ) • primitiveP A C := by
      funext n
      fin_cases n <;> simp [planeP,primitiveP,boundarySlice,hp0,hp1]
      ring
    have hQr : planeQ (q0:ℝ) (q1:ℝ)=(s:ℝ) • primitiveQ B D := by
      funext n
      fin_cases n <;> simp [planeQ,primitiveQ,boundarySlice,hq0,hq1]
      ring
    rw [he,planeRatCast_quaternion,planeRatCast_multiplier,
      boundary_operator_factor _ _ _ _ _ _ _ v hb' hU',hPr,hQr]
    simp only [star_smul_left,star_smul_right,smul_smul]
    congr 1
    simp [c]
    ring

#print axioms planeRatCast_quaternion
#print axioms planeRatCast_multiplier
#print axioms rational_reduced_balance
#print axioms actual_boundary_primitive_normalization

end DesertOctavian.V139
