import TLattice
import TRankOne
import BoundaryNormalization

namespace DesertOctavian.V140
open V133 V134 V135 V137 V138 V139

/-- The rational embedding preserves the original t=0 outer factor. -/
theorem tRatCast_quaternion (s u w : ℚ) :
    tRatCast (quaternion s u 0 w) = quaternion (s:ℝ) (u:ℝ) 0 (w:ℝ) := by
  funext n
  fin_cases n <;> simp [tRatCast,quaternion]

theorem tRatCast_multiplier (u w p0 p1 q0 q1 : ℚ) :
    tRatCast (tMultiplier u w p0 p1 q0 q1) =
      tMultiplier (u:ℝ) (w:ℝ) (p0:ℝ) (p1:ℝ) (q0:ℝ) (q1:ℝ) := by
  funext n
  fin_cases n <;> simp [tRatCast,tMultiplier,boundaryT]

theorem tPrimitiveP_norm (A C : ℤ) : normSq (tPrimitiveP A C) = (tPNorm A C : ℝ) := by
  simpa using t_primitive_plane_norm A C 0 0 1 0

theorem tPrimitiveQ_norm (B D : ℤ) : normSq (tPrimitiveQ B D) = (tQNorm B D : ℝ) := by
  simpa using t_primitive_plane_norm 0 0 B D 0 1

theorem tPNorm_positive (A C : ℤ) (hAC : Int.gcd A C = 1) : 0 < tPNorm A C :=
  qNorm_positive A C hAC

theorem tQNorm_positive (B D : ℤ) (hBD : Int.gcd B D = 1) : 0 < tQNorm B D := by
  by_contra hn
  have hn' : B^2+6*D^2 ≤ 0 := le_of_not_gt hn
  have hB2 : B^2=0 := by nlinarith [sq_nonneg B,sq_nonneg D]
  have hD2 : D^2=0 := by nlinarith [sq_nonneg B,sq_nonneg D]
  have hB : B=0 := eq_zero_of_pow_eq_zero hB2
  have hD : D=0 := eq_zero_of_pow_eq_zero hD2
  simp [hB,hD] at hBD

/-- Nonzero rational P directions use the actual third-integral lattice axis. -/
theorem t_rational_p_normalization (p0 p1 : ℚ) (hp : p0 ≠ 0 ∨ p1 ≠ 0) :
    ∃ A C : ℤ, Int.gcd A C = 1 ∧ ∃ r : ℚ, r ≠ 0 ∧
      p0=r*(A:ℚ)/3 ∧ p1=r*((C:ℚ)-2*(A:ℚ)/3) :=
  rational_q_normalization p0 p1 hp

/-- The Q axis includes its scalar coordinate; the signed rational scale is retained. -/
theorem t_rational_q_normalization (q0 q1 : ℚ) (hq : q0 ≠ 0 ∨ q1 ≠ 0) :
    ∃ B D : ℤ, Int.gcd B D = 1 ∧ ∃ r : ℚ, r ≠ 0 ∧
      q0=r*(B:ℚ) ∧ q1=r*(D:ℚ) :=
  rational_primitive_pair q0 q1 hq

/-- Every actual rational t=0 scalar-adjoint field-unit multiplier admits
primitive original-lattice axes and a signed reduced rational swap ratio.
All coordinates and the operator scale are rational; no axis label is assumed nonzero. -/
theorem t_actual_primitive_normalization (s u w : ℚ) (a : Fin 8 → ℚ)
    (hb : s^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion s u 0 w) a))
    (ha : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      tPNorm A C*d^2=tQNorm B D*N^2 ∧ ∃ c : ℚ,
      c^2*(tPNorm A C:ℚ)*(tQNorm B D:ℚ)=1 ∧
      (N:ℚ)/d=c*(tPNorm A C:ℚ) ∧
      ∀ v : VecR, normalizedConjugateOperator
        (tRatCast (quaternion s u 0 w)) (tRatCast a) v =
        (c:ℝ) • star (tPrimitiveP A C) (star (tPrimitiveQ B D) v) := by
  obtain ⟨p0,p1,q0,q1,he,hu⟩ := t_actual_factorization s u w a hb hU hs ha
  obtain ⟨hp,hq⟩ := t_factors_nonzero s p0 p1 q0 q1 hu
  obtain ⟨A,C,hAC,r,hr,hp0,hp1⟩ := t_rational_p_normalization p0 p1 hp
  obtain ⟨B,D,hBD,z,hz,hq0,hq1⟩ := t_rational_q_normalization q0 q1 hq
  let c : ℚ := (s/2)*r*z
  have hP : normSq (tP p0 p1)=r^2*(tPNorm A C:ℚ) := by
    rw [tP_norm,hp0,hp1]
    simp only [tPNorm]
    push_cast
    ring
  have hQ : normSq (tQ q0 q1)=z^2*(tQNorm B D:ℚ) := by
    rw [tQ_norm,hq0,hq1]
    simp only [tQNorm]
    push_cast
    ring
  have hc : c^2*(tPNorm A C:ℚ)*(tQNorm B D:ℚ)=1 := by
    calc
      c^2*(tPNorm A C:ℚ)*(tQNorm B D:ℚ) =
          (s/2)^2*(r^2*(tPNorm A C:ℚ))*(z^2*(tQNorm B D:ℚ)) := by dsimp [c]; ring
      _ = 1 := by rw [← hP,← hQ]; exact hu
  obtain ⟨N,d,hNd,hN,hd,hbal,hratio⟩ :=
    rational_reduced_balance (tPNorm A C) (tQNorm B D) c (tPNorm_positive A C hAC) hc
  refine ⟨A,C,B,D,N,d,hAC,hBD,hNd,hN,hd,hbal,c,hc,hratio,?_⟩
  intro v
  have hb' : (s:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by exact_mod_cast hb
  have hU' : (u:ℝ)^2+(w:ℝ)^2 ≠ 0 := by exact_mod_cast hU
  have hPr : tP (p0:ℝ) (p1:ℝ)=(r:ℝ) • tPrimitiveP A C := by
    funext n
    fin_cases n <;> simp [tP,tPrimitiveP,tSlice,hp0,hp1]
    ring
  have hQr : tQ (q0:ℝ) (q1:ℝ)=(z:ℝ) • tPrimitiveQ B D := by
    funext n
    fin_cases n <;> simp [tQ,tPrimitiveQ,tSlice,hq0,hq1]
  rw [he,tRatCast_quaternion,tRatCast_multiplier,
    t_operator_factor _ _ _ _ _ _ _ v hb' hU',hPr,hQr]
  simp only [star_smul_left,star_smul_right,smul_smul]
  congr 1
  simp [c]
  ring

end DesertOctavian.V140
