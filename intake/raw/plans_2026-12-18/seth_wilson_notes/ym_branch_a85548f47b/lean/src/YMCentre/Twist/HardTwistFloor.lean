import YMCentre.Twist.SU2Realization
import YMIRBasin.ConcreteHaarSU2

/-! # Quantitative `1^4` Twisted `SU(2)` Wilson Frustration Bounds (`HardTwistFloor.lean`)
**Status:** `[UNREFEREED — solo-driver mode]` (`T8-3`, `< 240` lines, `clay_complete = false`, `0` Clay seams `PROVED`).
Method note: certificate-first workflow (`[SOURCE-READING ONLY — NOT KERNEL-VERIFIED]`, `PREREG-T8-HARDTWIST-SOS-V1`). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Twist
open StatementsV3 ComplexConjugate

def commPlaq (A B : SUN 2) : SUN 2 := A * B * A⁻¹ * B⁻¹
def twistedUnitAction (n : Tw) (U : Fin 4 → SUN 2) : ℝ :=
  ∑ p : Fin 6, (1 - (-1 : ℝ) ^ (n p).val *
    ((Matrix.trace ((commPlaq (U (ends p).1) (U (ends p).2)) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2))

def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def normSq3 (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
def crossSq (u v : Fin 3 → ℝ) : ℝ :=
  (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2
theorem normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  unfold normSq3; linarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
theorem crossSq_nonneg (u v : Fin 3 → ℝ) : 0 ≤ crossSq u v := by
  unfold crossSq; linarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
theorem crossSq_eq (u v : Fin 3 → ℝ) : crossSq u v = normSq3 u * normSq3 v - dot3 u v ^ 2 := by
  unfold crossSq normSq3 dot3; ring

def quatMat (a : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ) + (v 0 : ℂ) * Complex.I, -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
     (v 1 : ℂ) + (v 2 : ℂ) * Complex.I, (a : ℂ) - (v 0 : ℂ) * Complex.I]
def quatScalar (U : SUN 2) : ℝ := ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
def quatVec (U : SUN 2) : Fin 3 → ℝ :=
  ![((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im, ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re, ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im]
def quatMulVec (a : ℝ) (u : Fin 3 → ℝ) (b : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a * v 0 + b * u 0 - (u 1 * v 2 - u 2 * v 1), a * v 1 + b * u 1 - (u 2 * v 0 - u 0 * v 2), a * v 2 + b * u 2 - (u 0 * v 1 - u 1 * v 0)]
theorem coe_eq_quatMat (U : SUN 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) = quatMat (quatScalar U) (quatVec U) ∧ quatScalar U ^ 2 + normSq3 (quatVec U) = 1 := by
  obtain ⟨z, w, hU, hzw⟩ := YMIRBasin.ConcreteHaar.exists_explicit_form U
  have hz : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = z := by simp [hU]
  have hw : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = w := by simp [hU]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [hU, quatMat, quatScalar, quatVec, hz, hw]), ?_⟩
  dsimp [quatScalar, quatVec, normSq3]; rw [hz, hw]; simp only [Complex.normSq_apply] at hzw
  linarith [hzw, show z.re * z.re = z.re ^ 2 by ring, show z.im * z.im = z.im ^ 2 by ring,
    show w.re * w.re = w.re ^ 2 by ring, show w.im * w.im = w.im ^ 2 by ring]
theorem quatMat_mem (a : ℝ) (v : Fin 3 → ℝ) (h : a ^ 2 + normSq3 v = 1) : quatMat a v ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold normSq3 at h; refine su2_mk (fun i j => by fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> ring_nf <;> linarith [h])) ?_
  rw [Matrix.det_fin_two]; apply Complex.ext <;> simp [quatMat] <;> ring_nf; linarith [h]
theorem quatMat_mul (a : ℝ) (u : Fin 3 → ℝ) (b : ℝ) (v : Fin 3 → ℝ) :
    quatMat a u * quatMat b v = quatMat (a * b - dot3 u v) (quatMulVec a u b v) := by
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [quatMat, dot3, quatMulVec, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
theorem star_quatMat (a : ℝ) (u : Fin 3 → ℝ) : star (quatMat a u) = quatMat a ![-u 0, -u 1, -u 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [quatMat, Matrix.star_apply])
theorem halfReTr_quatMat (a : ℝ) (v : Fin 3 → ℝ) : (Matrix.trace (quatMat a v)).re / 2 = a := by
  rw [Matrix.trace_fin_two]; have h : (quatMat a v 0 0 + quatMat a v 1 1).re = 2 * a := by simp [quatMat]; ring
  linarith [h]
theorem abs_halfReTr_le_one (P : SUN 2) : |(Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re / 2| ≤ 1 := by
  have h := abs_le.mp (YMIRBasin.ConcreteHaar.abs_re_trace_le_two P); exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem plaq_term_sos (s : ZMod 2) (P : SUN 2) :
    2 * (1 - (-1 : ℝ) ^ s.val * ((Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)) =
      (quatScalar P - (-1 : ℝ) ^ s.val) ^ 2 + normSq3 (quatVec P) := by
  rw [show (Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = quatScalar P by rw [(coe_eq_quatMat P).1, halfReTr_quatMat]]
  have hs2 : ((-1 : ℝ) ^ s.val) ^ 2 = 1 := by
    rcases zmod2_cases s with rfl | rfl <;> simp [ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]
  linear_combination -(coe_eq_quatMat P).2 - hs2
theorem plaq_term_nonneg (s : ZMod 2) (P : SUN 2) :
    0 ≤ 1 - (-1 : ℝ) ^ s.val * ((Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) := by
  linarith [plaq_term_sos s P, sq_nonneg (quatScalar P - (-1 : ℝ) ^ s.val), normSq3_nonneg (quatVec P)]
private lemma eq_zero_of_sum_four_sq {a b c d : ℝ} (h : 0 = a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have z (x : ℝ) (hx : x ^ 2 ≤ 0) : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))
  exact ⟨z a (by linarith [h, sq_nonneg b, sq_nonneg c, sq_nonneg d]), z b (by linarith [h, sq_nonneg a, sq_nonneg c, sq_nonneg d]),
    z c (by linarith [h, sq_nonneg a, sq_nonneg b, sq_nonneg d]), z d (by linarith [h, sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩
theorem plaq_term_eq_zero_iff (s : ZMod 2) (P : SUN 2) :
    1 - (-1 : ℝ) ^ s.val * ((Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) = 0 ↔
      (P : Matrix (Fin 2) (Fin 2) ℂ) = ((-1 : ℂ) ^ s.val) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun h0 => ?_, fun hP => ?_⟩
  · have hsos := plaq_term_sos s P; rw [h0, mul_zero] at hsos; unfold normSq3 at hsos
    obtain ⟨ha0, hv0, hv1, hv2⟩ := eq_zero_of_sum_four_sq hsos; rw [(coe_eq_quatMat P).1, sub_eq_zero.mp ha0]
    rcases zmod2_cases s with rfl | rfl <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [quatMat, hv0, hv1, hv2, ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]))
  · rcases zmod2_cases s with rfl | rfl <;> (rw [hP]; simp [ZMod.val_zero,
      show (1 : ZMod 2).val = 1 by decide, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin])
theorem commPlaq_eq_sign_iff (s : ZMod 2) (A B : SUN 2) :
    ((commPlaq A B) : Matrix (Fin 2) (Fin 2) ℂ) = ((-1 : ℂ) ^ s.val) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ↔
      (A : Matrix (Fin 2) (Fin 2) ℂ) * B = ((-1 : ℂ) ^ s.val) • ((B : Matrix (Fin 2) (Fin 2) ℂ) * A) := by
  refine ⟨fun hc => ?_, fun hAB => ?_⟩
  · have hgrp : commPlaq A B * (B * A) = A * B := by
      unfold commPlaq
      rw [mul_assoc (A * B * A⁻¹) B⁻¹ (B * A), ← mul_assoc B⁻¹ B A, inv_mul_cancel, one_mul,
        mul_assoc (A * B) A⁻¹ A, inv_mul_cancel, mul_one]
    calc A.1 * B.1 = (commPlaq A B : SUN 2).1 * (B.1 * A.1) := (congrArg Subtype.val hgrp).symm
      _ = ((-1 : ℂ) ^ s.val) • (B.1 * A.1) := by rw [hc, smul_mul_assoc, one_mul]
  · change ((A.1 * B.1) * (A⁻¹ : SUN 2).1) * (B⁻¹ : SUN 2).1 = _
    rw [hAB, smul_mul_assoc, smul_mul_assoc, mul_assoc B.1 A.1, mul_coe_inv_sun, mul_one, mul_coe_inv_sun]
theorem twistedUnitAction_nonneg (n : Tw) (U : Fin 4 → SUN 2) : 0 ≤ twistedUnitAction n U :=
  Finset.sum_nonneg fun p _ => plaq_term_nonneg (n p) _
theorem twistedUnitAction_eq_zero_iff_twistEater (n : Tw) (U : Fin 4 → SUN 2) :
    twistedUnitAction n U = 0 ↔ IsFlatSU2TwistEater n U := by
  unfold twistedUnitAction IsFlatSU2TwistEater; rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ => plaq_term_nonneg (n p) _)]
  exact ⟨fun h p => (commPlaq_eq_sign_iff (n p) _ _).mp ((plaq_term_eq_zero_iff (n p) _).mp (h p (Finset.mem_univ p))),
    fun h p _ => (plaq_term_eq_zero_iff (n p) _).mpr ((commPlaq_eq_sign_iff (n p) _ _).mpr (h p))⟩

theorem commPlaq_halfReTr_of_quat {A B : SUN 2} {a b : ℝ} {vA vB : Fin 3 → ℝ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = quatMat a vA) (hB : (B : Matrix (Fin 2) (Fin 2) ℂ) = quatMat b vB)
    (ha : a ^ 2 + normSq3 vA = 1) (hb : b ^ 2 + normSq3 vB = 1) :
    (Matrix.trace ((commPlaq A B) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1 - 2 * crossSq vA vB := by
  have hcoe : ((commPlaq A B) : Matrix (Fin 2) (Fin 2) ℂ) = (quatMat a vA * quatMat b vB) * star (quatMat b vB * quatMat a vA) := by
    change (A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) * star (A : Matrix (Fin 2) (Fin 2) ℂ) *
      star (B : Matrix (Fin 2) (Fin 2) ℂ) = _; rw [hA, hB, star_mul]; simp only [mul_assoc]
  rw [hcoe, quatMat_mul a vA b vB, quatMat_mul b vB a vA, star_quatMat, quatMat_mul, halfReTr_quatMat]; dsimp [dot3, quatMulVec]
  calc _ = (a ^ 2 + normSq3 vA) * (b ^ 2 + normSq3 vB) - 2 * crossSq vA vB := by unfold normSq3 crossSq; ring
    _ = 1 - 2 * crossSq vA vB := by rw [ha, hb, one_mul]
theorem commPlaq_halfReTr_eq (A B : SUN 2) :
    (Matrix.trace ((commPlaq A B) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1 - 2 * crossSq (quatVec A) (quatVec B) :=
  commPlaq_halfReTr_of_quat (coe_eq_quatMat A).1 (coe_eq_quatMat B).1 (coe_eq_quatMat A).2 (coe_eq_quatMat B).2
theorem twistedUnitAction_eq_crossSq (n : Tw) (U : Fin 4 → SUN 2) :
    twistedUnitAction n U = ∑ p : Fin 6, (1 - (-1 : ℝ) ^ (n p).val * (1 - 2 * crossSq (quatVec (U (ends p).1)) (quatVec (U (ends p).2)))) :=
  Finset.sum_congr rfl fun p _ => by rw [commPlaq_halfReTr_eq]

private def sym3Tr (D : Fin 3 → Fin 3 → ℝ) : ℝ := D 0 0 + D 1 1 + D 2 2
private def sym3Sq (D : Fin 3 → Fin 3 → ℝ) : ℝ := D 0 0 ^ 2 + D 1 1 ^ 2 + D 2 2 ^ 2 + 2 * (D 0 1 ^ 2 + D 0 2 ^ 2 + D 1 2 ^ 2)
private def sym3Quad (D : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  D 0 0 * w 0 ^ 2 + D 1 1 * w 1 ^ 2 + D 2 2 * w 2 ^ 2 + 2 * D 0 1 * w 0 * w 1 + 2 * D 0 2 * w 0 * w 2 + 2 * D 1 2 * w 1 * w 2
theorem hard_allOne_floor_four_thirds (U : Fin 4 → SUN 2) : (4 / 3 : ℝ) ≤ twistedUnitAction (![1, 1, 1, 1, 1, 1]) U := by
  let v : Fin 4 → Fin 3 → ℝ := fun i => quatVec (U i)
  let M : Fin 3 → Fin 3 → ℝ := fun α β => v 0 α * v 0 β + v 1 α * v 1 β + v 2 α * v 2 β + v 3 α * v 3 β
  have hexp : twistedUnitAction (![1, 1, 1, 1, 1, 1]) U = 12 - (sym3Tr M ^ 2 - sym3Sq M) := by
    rw [twistedUnitAction_eq_crossSq, Fin.sum_univ_six]; dsimp [ends, v, M, sym3Tr, sym3Sq, crossSq]
    rw [show (1 : ZMod 2).val = 1 by decide]; ring
  have hTr : sym3Tr M = normSq3 (v 0) + normSq3 (v 1) + normSq3 (v 2) + normSq3 (v 3) := by dsimp only [M, sym3Tr, normSq3]; ring
  have hs : ∀ i : Fin 4, 0 ≤ normSq3 (v i) ∧ normSq3 (v i) ≤ 1 := fun i =>
    ⟨normSq3_nonneg (v i), by linarith [(coe_eq_quatMat (U i)).2, sq_nonneg (quatScalar (U i))]⟩
  have hp := mul_nonneg (by linarith [hTr, (hs 0).2, (hs 1).2, (hs 2).2, (hs 3).2] : 0 ≤ 4 - sym3Tr M)
    (by linarith [hTr, (hs 0).1, (hs 1).1, (hs 2).1, (hs 3).1] : 0 ≤ 4 + sym3Tr M)
  have hT2 : sym3Tr M ^ 2 ≤ 16 := by linarith [hp, show (4 - sym3Tr M) * (4 + sym3Tr M) = 16 - sym3Tr M ^ 2 by ring]
  have hcs : sym3Tr M ^ 2 ≤ 3 * sym3Sq M := by
    dsimp only [sym3Tr, sym3Sq]; linarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 2 2 - M 0 0),
      sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 2), show 3 * (M 0 0 ^ 2 + M 1 1 ^ 2 + M 2 2 ^ 2) -
        (M 0 0 + M 1 1 + M 2 2) ^ 2 = (M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2 by ring]
  linarith [hexp, hT2, hcs]
theorem hard_allOne_attains_four_thirds : ∃ U : Fin 4 → SUN 2, twistedUnitAction (![1, 1, 1, 1, 1, 1]) U = 4 / 3 := by
  let s : ℝ := 1 / Real.sqrt 3
  have hs2 : s ^ 2 = 1 / 3 := by dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let tv : Fin 4 → Fin 3 → ℝ := ![![s, s, s], ![s, -s, -s], ![-s, s, -s], ![-s, -s, s]]
  have htv : ∀ i : Fin 4, (0 : ℝ) ^ 2 + normSq3 (tv i) = 1 := fun i => by fin_cases i <;> (dsimp [tv, normSq3]; ring_nf; linarith [hs2])
  let U : Fin 4 → SUN 2 := fun i => ⟨quatMat 0 (tv i), quatMat_mem 0 (tv i) (htv i)⟩
  have hp : ∀ p : Fin 6, ((Matrix.trace ((commPlaq (U (ends p).1) (U (ends p).2)) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) =
      1 - 2 * crossSq (tv (ends p).1) (tv (ends p).2) := fun p => commPlaq_halfReTr_of_quat rfl rfl (htv _) (htv _)
  refine ⟨U, ?_⟩; unfold twistedUnitAction; rw [Fin.sum_univ_six]; simp only [hp]; dsimp [ends, tv, crossSq]
  rw [show (1 : ZMod 2).val = 1 by decide]; have hs4 : s ^ 4 = 1 / 9 := by linear_combination (s ^ 2 + 1 / 3) * hs2
  ring_nf; linarith [hs4]

private lemma sym3_artin_bound (D : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ)
    (hw : 0 < normSq3 w) (ht : 0 ≤ sym3Tr D) (hq : sym3Quad D w ≤ 0) : sym3Tr D ^ 2 ≤ 2 * sym3Sq D := by
  let N := normSq3 w; let t := sym3Tr D
  let u0 := D 0 0 * w 0 + D 0 1 * w 1 + D 0 2 * w 2; let u1 := D 0 1 * w 0 + D 1 1 * w 1 + D 1 2 * w 2
  let u2 := D 0 2 * w 0 + D 1 2 * w 1 + D 2 2 * w 2; let qv := w 0 * u0 + w 1 * u1 + w 2 * u2
  let l00 := 2 * N * D 0 0 - (N * t - qv) - 4 * w 0 * u0 + t * w 0 ^ 2; let l11 := 2 * N * D 1 1 - (N * t - qv) - 4 * w 1 * u1 + t * w 1 ^ 2
  let l22 := 2 * N * D 2 2 - (N * t - qv) - 4 * w 2 * u2 + t * w 2 ^ 2; let l01 := 2 * N * D 0 1 - 2 * (w 0 * u1 + u0 * w 1) + t * w 0 * w 1
  let l02 := 2 * N * D 0 2 - 2 * (w 0 * u2 + u0 * w 2) + t * w 0 * w 2; let l12 := 2 * N * D 1 2 - 2 * (w 1 * u2 + u1 * w 2) + t * w 1 * w 2
  have hId : 2 * N ^ 2 * (2 * sym3Sq D - t ^ 2) = (l00 ^ 2 + l11 ^ 2 + l22 ^ 2 + 2 * (l01 ^ 2 + l02 ^ 2 + l12 ^ 2)) +
      8 * ((w 1 * u2 - w 2 * u1) ^ 2 + (w 2 * u0 - w 0 * u2) ^ 2 + (w 0 * u1 - w 1 * u0) ^ 2) + 5 * qv ^ 2 - (4 * N * t * qv) := by
    dsimp only [N, normSq3, t, sym3Tr, sym3Sq, u0, u1, u2, qv, l00, l11, l22, l01, l02, l12]; ring
  have hqv : qv ≤ 0 := by linarith [hq, show qv = sym3Quad D w by dsimp only [qv, u0, u1, u2, sym3Quad]; ring]
  have hprod := mul_nonneg (by positivity : (0 : ℝ) ≤ 4) (mul_nonneg (mul_nonneg hw.le ht) (by linarith [hqv] : 0 ≤ -qv))
  rw [show 4 * ((N * t) * (-qv)) = -(4 * N * t * qv) by ring] at hprod
  have hRHS : 0 ≤ 2 * N ^ 2 * (2 * sym3Sq D - t ^ 2) := by
    rw [hId]; linarith [sq_nonneg l00, sq_nonneg l11, sq_nonneg l22, sq_nonneg l01, sq_nonneg l02, sq_nonneg l12,
      sq_nonneg (w 1 * u2 - w 2 * u1), sq_nonneg (w 2 * u0 - w 0 * u2), sq_nonneg (w 0 * u1 - w 1 * u0), sq_nonneg qv, hprod]
  have hDiff := nonneg_of_mul_nonneg_right hRHS (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hw 2))
  dsimp only [t] at hDiff; linarith [hDiff]
private def pairQuad (v0 v1 v2 v3 : Fin 3 → ℝ) : ℝ :=
  crossSq v0 v1 + crossSq v2 v3 - (crossSq v0 v2 + crossSq v0 v3 + crossSq v1 v2 + crossSq v1 v3)
private lemma pairQuad_le_one_aux {v0 v1 v2 v3 : Fin 3 → ℝ}
    (h0 : normSq3 v0 ≤ 1) (h1 : normSq3 v1 ≤ 1) (h2 : normSq3 v2 ≤ 1) (h3 : normSq3 v3 ≤ 1)
    (ht : 0 ≤ (normSq3 v0 + normSq3 v1) - (normSq3 v2 + normSq3 v3)) : pairQuad v0 v1 v2 v3 ≤ 1 := by
  by_cases hc : crossSq v0 v1 = 0
  · unfold pairQuad; have hp := mul_nonneg (normSq3_nonneg v2) (by linarith [h3] : 0 ≤ 1 - normSq3 v3)
    linarith [hc, h2, crossSq_eq v2 v3, sq_nonneg (dot3 v2 v3), hp,
      show normSq3 v2 * (1 - normSq3 v3) = normSq3 v2 - normSq3 v2 * normSq3 v3 by ring,
      crossSq_nonneg v0 v2, crossSq_nonneg v0 v3, crossSq_nonneg v1 v2, crossSq_nonneg v1 v3]
  · let w : Fin 3 → ℝ := ![v0 1 * v1 2 - v0 2 * v1 1, v0 2 * v1 0 - v0 0 * v1 2, v0 0 * v1 1 - v0 1 * v1 0]
    have hw : 0 < normSq3 w := by
      rw [show normSq3 w = crossSq v0 v1 by dsimp [w, normSq3, crossSq]]
      exact lt_of_le_of_ne (crossSq_nonneg v0 v1) (Ne.symm hc)
    let D : Fin 3 → Fin 3 → ℝ := fun α β => (v0 α * v0 β + v1 α * v1 β) - (v2 α * v2 β + v3 α * v3 β)
    have hTr : sym3Tr D = (normSq3 v0 + normSq3 v1) - (normSq3 v2 + normSq3 v3) := by dsimp only [D, sym3Tr, normSq3]; ring
    have hqEq : sym3Quad D w = -(dot3 v2 w ^ 2 + dot3 v3 w ^ 2) := by dsimp [D, w, sym3Quad, dot3]; ring
    have hq : sym3Quad D w ≤ 0 := by linarith [sq_nonneg (dot3 v2 w), sq_nonneg (dot3 v3 w), hqEq]
    have hArtin := sym3_artin_bound D w hw (by linarith [hTr, ht]) hq
    have hPair : 2 * pairQuad v0 v1 v2 v3 = sym3Tr D ^ 2 - sym3Sq D := by dsimp only [pairQuad, D, sym3Tr, sym3Sq, crossSq]; ring
    have hp := mul_nonneg (by linarith [hTr, h0, h1, normSq3_nonneg v2, normSq3_nonneg v3] : 0 ≤ 2 - sym3Tr D)
      (by linarith [hTr, ht] : 0 ≤ 2 + sym3Tr D)
    linarith [hArtin, hPair, hp, show (2 - sym3Tr D) * (2 + sym3Tr D) = 4 - sym3Tr D ^ 2 by ring]
theorem hard_singlePair_floor_two (U : Fin 4 → SUN 2) : (2 : ℝ) ≤ twistedUnitAction (![1, 0, 0, 0, 0, 1]) U := by
  let v : Fin 4 → Fin 3 → ℝ := fun i => quatVec (U i)
  have hs : ∀ i : Fin 4, normSq3 (v i) ≤ 1 := fun i => by linarith [(coe_eq_quatMat (U i)).2, sq_nonneg (quatScalar (U i))]
  have hexp : twistedUnitAction (![1, 0, 0, 0, 0, 1]) U = 4 - 2 * pairQuad (v 0) (v 1) (v 2) (v 3) := by
    rw [twistedUnitAction_eq_crossSq, Fin.sum_univ_six]; dsimp [ends, v, pairQuad]
    rw [ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]; ring
  have hPQ : pairQuad (v 0) (v 1) (v 2) (v 3) ≤ 1 := by
    rcases le_total 0 ((normSq3 (v 0) + normSq3 (v 1)) - (normSq3 (v 2) + normSq3 (v 3))) with h | h
    · exact pairQuad_le_one_aux (hs 0) (hs 1) (hs 2) (hs 3) h
    · rw [show pairQuad (v 0) (v 1) (v 2) (v 3) = pairQuad (v 2) (v 3) (v 0) (v 1) by unfold pairQuad crossSq; ring]
      exact pairQuad_le_one_aux (hs 2) (hs 3) (hs 0) (hs 1) (by linarith [h])
  linarith [hexp, hPQ]

theorem twistedUnitAction_continuous (n : Tw) : Continuous (twistedUnitAction n) := by
  unfold twistedUnitAction; refine continuous_finsetSum Finset.univ fun p _ => ?_
  have h1 : Continuous (fun U : Fin 4 → SUN 2 => U (ends p).1) := continuous_apply (ends p).1
  have h2 : Continuous (fun U : Fin 4 → SUN 2 => U (ends p).2) := continuous_apply (ends p).2
  have hComm : Continuous (fun U : Fin 4 → SUN 2 => commPlaq (U (ends p).1) (U (ends p).2)) :=
    ((h1.mul h2).mul (continuous_inv.comp h1)).mul (continuous_inv.comp h2)
  have hReTr : Continuous (fun U : Fin 4 → SUN 2 =>
      (Matrix.trace ((commPlaq (U (ends p).1) (U (ends p).2)) : Matrix (Fin 2) (Fin 2) ℂ)).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hComm).matrix_trace
  exact continuous_const.sub (continuous_const.mul (hReTr.div_const 2))
theorem hard_twist_exists_pos_floor (n : Tw) (hq : q n = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Fin 4 → SUN 2, δ ≤ twistedUnitAction n U := by
  obtain ⟨U₀, -, hMin⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ => 1, Set.mem_univ _⟩ (twistedUnitAction_continuous n).continuousOn
  have hne : twistedUnitAction n U₀ ≠ 0 := fun h0 =>
    hard_twist_no_su2_eater hq ⟨U₀, (twistedUnitAction_eq_zero_iff_twistEater n U₀).mp h0⟩
  exact ⟨twistedUnitAction n U₀, lt_of_le_of_ne (twistedUnitAction_nonneg n U₀) hne.symm,
    fun U => isMinOn_iff.mp hMin U (Set.mem_univ U)⟩
theorem soft_twist_inf_eq_zero (n : Tw) (hq : q n = 0) : sInf (Set.range (twistedUnitAction n)) = 0 := by
  obtain ⟨Ω, hΩ⟩ := soft_twist_has_su2_eater hq
  exact le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨U, rfl⟩; exact twistedUnitAction_nonneg n U⟩
      ⟨Ω, (twistedUnitAction_eq_zero_iff_twistEater n Ω).mpr hΩ⟩)
    (le_csInf ⟨_, fun _ => 1, rfl⟩ (by rintro _ ⟨U, rfl⟩; exact twistedUnitAction_nonneg n U))

end YMCentre.Twist
