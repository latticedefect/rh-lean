import YMCentre.Twist.Action
import YMCentre.Twist.HardTwistFloor

/-! # Universal `4 / 3` Frustration Floor Across All `28` Hard Twists (`AllHardTwistsFloor.lean`)
**Status:** `[UNREFEREED — solo-driver mode]` (`T9-3`, `< 240` lines, `clay_complete = false`, `0` Clay seams `PROVED`).
Method note: certificate-first workflow (`[SOURCE-READING ONLY — NOT KERNEL-VERIFIED]`, `PREREG-T9-PAW-P4-SOS-V1`).
Closes Wave `T8` Scope Note `(S8)` by proving `(4 / 3 : ℝ) ≤ twistedUnitAction n U` across all `28` hard twists `q n = 1`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Twist
open StatementsV3

/-- `P₄` hard-twist orbit representative (`001101`, orbit size `12`, `q = 1`). -/
def n_P4 : Tw := ![0, 0, 1, 1, 0, 1]

/-- `Paw` hard-twist orbit representative (`001111`, orbit size `12`, `q = 1`). -/
def n_Paw : Tw := ![0, 0, 1, 1, 1, 1]

/-- Orientation flip `(A, B) ↦ (B, A)` inverts `commPlaq` on `SUN 2` and preserves `Re Tr`. -/
theorem commPlaq_inv_re_trace (A B : SUN 2) :
    (Matrix.trace (commPlaq B A : Matrix (Fin 2) (Fin 2) ℂ)).re =
      (Matrix.trace (commPlaq A B : Matrix (Fin 2) (Fin 2) ℂ)).re := by
  have hBA := commPlaq_halfReTr_eq B A
  have hAB := commPlaq_halfReTr_eq A B
  have hcs : crossSq (quatVec B) (quatVec A) = crossSq (quatVec A) (quatVec B) := by
    unfold crossSq; ring
  linarith [hBA, hAB, hcs]

/-- Bijection on the `6` coordinate planes induced by `σ ∈ S₄`. -/
def planeEquiv (σ : Equiv.Perm (Fin 4)) : Fin 6 ≃ Fin 6 where
  toFun p := plane (σ (ends p).1) (σ (ends p).2)
  invFun p := plane (σ.symm (ends p).1) (σ.symm (ends p).2)
  left_inv p := by
    dsimp only
    rcases ends_plane _ _ (σ.injective.ne (ends_ne p)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, σ.symm_apply_apply (ends p).1, σ.symm_apply_apply (ends p).2, plane_ends]
    · rw [h1, h2, σ.symm_apply_apply (ends p).1, σ.symm_apply_apply (ends p).2, plane_comm, plane_ends]
  right_inv p := by
    dsimp only
    rcases ends_plane _ _ (σ.symm.injective.ne (ends_ne p)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, σ.apply_symm_apply (ends p).1, σ.apply_symm_apply (ends p).2, plane_ends]
    · rw [h1, h2, σ.apply_symm_apply (ends p).1, σ.apply_symm_apply (ends p).2, plane_comm, plane_ends]

/-- Right-action `S₄`-equivariance of `twistedUnitAction` in composed form:
`twistedUnitAction (act σ n) (U ∘ σ) = twistedUnitAction n U`. -/
theorem twistedUnitAction_act_comp (σ : Equiv.Perm (Fin 4)) (n : Tw) (U : Fin 4 → SUN 2) :
    twistedUnitAction (act σ n) (U ∘ σ) = twistedUnitAction n U := by
  let g : Fin 6 → ℝ := fun q => 1 - (-1 : ℝ) ^ (n q).val *
    ((Matrix.trace ((commPlaq (U (ends q).1) (U (ends q).2)) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)
  calc twistedUnitAction (act σ n) (U ∘ σ)
      = ∑ p : Fin 6, g (planeEquiv σ p) := by
        unfold twistedUnitAction
        refine Finset.sum_congr rfl fun p _ => ?_
        change 1 - (-1 : ℝ) ^ (n (plane (σ (ends p).1) (σ (ends p).2))).val *
            ((Matrix.trace ((commPlaq (U (σ (ends p).1)) (U (σ (ends p).2))) :
              Matrix (Fin 2) (Fin 2) ℂ)).re / 2) =
          1 - (-1 : ℝ) ^ (n (plane (σ (ends p).1) (σ (ends p).2))).val *
            ((Matrix.trace ((commPlaq (U (ends (plane (σ (ends p).1) (σ (ends p).2))).1)
              (U (ends (plane (σ (ends p).1) (σ (ends p).2))).2)) :
              Matrix (Fin 2) (Fin 2) ℂ)).re / 2)
        rcases ends_plane _ _ (σ.injective.ne (ends_ne p)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, commPlaq_inv_re_trace]
    _ = ∑ q : Fin 6, g q := (planeEquiv σ).sum_comp g
    _ = twistedUnitAction n U := rfl

/-- `S₄`-equivariance of `twistedUnitAction`: since `act` is a right `S₄`-action (`Action.act_mul`),
`twistedUnitAction (act σ n) U = twistedUnitAction n (U ∘ σ.symm)`
(un-inverted `U ∘ σ` fails by `4` on `3`-cycles; see `PREREG-T9-PAW-P4-SOS-V1` `C1`). -/
theorem twistedUnitAction_act (σ : Equiv.Perm (Fin 4)) (n : Tw) (U : Fin 4 → SUN 2) :
    twistedUnitAction (act σ n) U = twistedUnitAction n (U ∘ σ.symm) := by
  have hU : (U ∘ σ.symm) ∘ σ = U := funext fun x => congrArg U (σ.symm_apply_apply x)
  calc twistedUnitAction (act σ n) U
      = twistedUnitAction (act σ n) ((U ∘ σ.symm) ∘ σ) := by rw [hU]
    _ = twistedUnitAction n (U ∘ σ.symm) := twistedUnitAction_act_comp σ n (U ∘ σ.symm)

theorem twistedUnitAction_act_symm (σ : Equiv.Perm (Fin 4)) (n : Tw) (U : Fin 4 → SUN 2) :
    twistedUnitAction (act σ.symm n) U = twistedUnitAction n (U ∘ σ) := by
  rw [twistedUnitAction_act, Equiv.symm_symm]

/-- Degree-`4` polynomial SOS lower bound `(4 / 3 : ℝ) ≤ twistedUnitAction n_P4 U` on `P₄`. -/
theorem hard_p4_floor_four_thirds (U : Fin 4 → SUN 2) :
    (4 / 3 : ℝ) ≤ twistedUnitAction n_P4 U := by
  let v : Fin 4 → Fin 3 → ℝ := fun i => quatVec (U i)
  let r : Fin 4 → ℝ := fun i => normSq3 (v i)
  let s : Fin 4 → ℝ := fun i => 1 - normSq3 (v i)
  let M : Fin 3 → Fin 3 → ℝ := fun α β =>
    v 0 α * v 0 β - v 1 α * v 1 β - v 2 α * v 2 β + v 3 α * v 3 β
  have hexp : 3 * (twistedUnitAction n_P4 U - 4 / 3) =
      (M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2 +
      6 * (M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 2 ^ 2) + 12 * dot3 (v 2) (v 3) ^ 2 +
      2 * (s 0 + r 1) * (r 0 + s 1) +
      2 * s 2 * (2 * s 0 + 2 * r 1 + r 2 + 2 * r 3 + 1) +
      2 * s 3 * (2 * r 0 + 2 * s 1 + 2 * r 2 + r 3 + 1) := by
    rw [twistedUnitAction_eq_crossSq, Fin.sum_univ_six]
    dsimp [n_P4, ends, v, r, s, M, normSq3, dot3, crossSq]
    rw [ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]
    ring
  have hr : ∀ i : Fin 4, 0 ≤ r i := fun i => normSq3_nonneg (v i)
  have hs : ∀ i : Fin 4, 0 ≤ s i := fun i => by
    dsimp only [s, v]; linarith [(coe_eq_quatMat (U i)).2, sq_nonneg (quatScalar (U i))]
  have hq01 : 0 ≤ 2 * (s 0 + r 1) * (r 0 + s 1) :=
    mul_nonneg (by linarith [hs 0, hr 1]) (by linarith [hr 0, hs 1])
  have hq2 : 0 ≤ 2 * s 2 * (2 * s 0 + 2 * r 1 + r 2 + 2 * r 3 + 1) :=
    mul_nonneg (by linarith [hs 2]) (by linarith [hs 0, hr 1, hr 2, hr 3])
  have hq3 : 0 ≤ 2 * s 3 * (2 * r 0 + 2 * s 1 + 2 * r 2 + r 3 + 1) :=
    mul_nonneg (by linarith [hs 3]) (by linarith [hr 0, hs 1, hr 2, hr 3])
  linarith [hexp, sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 2 2 - M 0 0),
    sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 2), sq_nonneg (dot3 (v 2) (v 3)),
    hq01, hq2, hq3]

theorem hard_p4_witness_two : ∃ U : Fin 4 → SUN 2, twistedUnitAction n_P4 U = 2 := by
  let ta : Fin 4 → ℝ := ![1, 0, 0, 0]
  let tv : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0]]
  have htv : ∀ i : Fin 4, ta i ^ 2 + normSq3 (tv i) = 1 := fun i => by
    fin_cases i <;> (dsimp [ta, tv, normSq3]; norm_num)
  let U : Fin 4 → SUN 2 := fun i => ⟨quatMat (ta i) (tv i), quatMat_mem (ta i) (tv i) (htv i)⟩
  have hp : ∀ p : Fin 6,
      ((Matrix.trace ((commPlaq (U (ends p).1) (U (ends p).2)) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) =
        1 - 2 * crossSq (tv (ends p).1) (tv (ends p).2) :=
    fun p => commPlaq_halfReTr_of_quat rfl rfl (htv _) (htv _)
  refine ⟨U, ?_⟩; unfold twistedUnitAction; rw [Fin.sum_univ_six]; simp only [hp]
  dsimp [n_P4, ends, tv, crossSq]
  rw [ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]
  norm_num

/-- Sharp degree-`4` polynomial SOS lower bound `(3 / 2 : ℝ) ≤ twistedUnitAction n_Paw U` on `Paw`. -/
theorem hard_paw_floor_three_halves (U : Fin 4 → SUN 2) :
    (3 / 2 : ℝ) ≤ twistedUnitAction n_Paw U := by
  let v : Fin 4 → Fin 3 → ℝ := fun i => quatVec (U i)
  let r : Fin 4 → ℝ := fun i => normSq3 (v i)
  let s : Fin 4 → ℝ := fun i => 1 - normSq3 (v i)
  let M : Fin 3 → Fin 3 → ℝ := fun α β =>
    -2 * (v 0 α * v 0 β) + 2 * (v 1 α * v 1 β) + 2 * (v 2 α * v 2 β) + v 3 α * v 3 β
  have hexp : 12 * (twistedUnitAction n_Paw U - 3 / 2) =
      (M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2 +
      6 * (M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 2 ^ 2) +
      36 * dot3 (v 0) (v 3) ^ 2 + 12 * dot3 (v 1) (v 3) ^ 2 + 12 * dot3 (v 2) (v 3) ^ 2 +
      4 * s 0 * (2 * r 0 + r 3 + 4 * s 1 + 4 * s 2) +
      4 * s 1 * (2 * r 1 + 4 * r 2 + 3) +
      4 * s 2 * (2 * r 2 + 7) +
      2 * s 3 * (12 * r 0 + 10 * r 1 + 10 * r 2 + 4 * r 3 + 3 * s 3) := by
    rw [twistedUnitAction_eq_crossSq, Fin.sum_univ_six]
    dsimp [n_Paw, ends, v, r, s, M, normSq3, dot3, crossSq]
    rw [ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]
    ring
  have hr : ∀ i : Fin 4, 0 ≤ r i := fun i => normSq3_nonneg (v i)
  have hs : ∀ i : Fin 4, 0 ≤ s i := fun i => by
    dsimp only [s, v]; linarith [(coe_eq_quatMat (U i)).2, sq_nonneg (quatScalar (U i))]
  have hp0 : 0 ≤ 4 * s 0 * (2 * r 0 + r 3 + 4 * s 1 + 4 * s 2) :=
    mul_nonneg (by linarith [hs 0]) (by linarith [hr 0, hr 3, hs 1, hs 2])
  have hp1 : 0 ≤ 4 * s 1 * (2 * r 1 + 4 * r 2 + 3) :=
    mul_nonneg (by linarith [hs 1]) (by linarith [hr 1, hr 2])
  have hp2 : 0 ≤ 4 * s 2 * (2 * r 2 + 7) :=
    mul_nonneg (by linarith [hs 2]) (by linarith [hr 2])
  have hp3 : 0 ≤ 2 * s 3 * (12 * r 0 + 10 * r 1 + 10 * r 2 + 4 * r 3 + 3 * s 3) :=
    mul_nonneg (by linarith [hs 3]) (by linarith [hr 0, hr 1, hr 2, hr 3, hs 3])
  linarith [hexp, sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 2 2 - M 0 0),
    sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 2), sq_nonneg (dot3 (v 0) (v 3)),
    sq_nonneg (dot3 (v 1) (v 3)), sq_nonneg (dot3 (v 2) (v 3)), hp0, hp1, hp2, hp3]

theorem hard_paw_floor_four_thirds (U : Fin 4 → SUN 2) :
    (4 / 3 : ℝ) ≤ twistedUnitAction n_Paw U := by
  linarith [hard_paw_floor_three_halves U]

theorem hard_paw_attains_three_halves :
    ∃ U : Fin 4 → SUN 2, twistedUnitAction n_Paw U = 3 / 2 := by
  let c : ℝ := Real.sqrt 3 / 2
  have hc2 : c ^ 2 = 3 / 4 := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  let tv : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![c, 1 / 2, 0], ![c, -(1 / 2), 0], ![0, 0, 1]]
  have htv : ∀ i : Fin 4, (0 : ℝ) ^ 2 + normSq3 (tv i) = 1 := fun i => by
    fin_cases i
    · dsimp [tv, normSq3]; norm_num
    · dsimp [tv, normSq3]; linear_combination hc2
    · dsimp [tv, normSq3]; linear_combination hc2
    · dsimp [tv, normSq3]; norm_num
  let U : Fin 4 → SUN 2 := fun i => ⟨quatMat 0 (tv i), quatMat_mem 0 (tv i) (htv i)⟩
  have hp : ∀ p : Fin 6,
      ((Matrix.trace ((commPlaq (U (ends p).1) (U (ends p).2)) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) =
        1 - 2 * crossSq (tv (ends p).1) (tv (ends p).2) :=
    fun p => commPlaq_halfReTr_of_quat rfl rfl (htv _) (htv _)
  refine ⟨U, ?_⟩; unfold twistedUnitAction; rw [Fin.sum_univ_six]; simp only [hp]
  dsimp [n_Paw, ends, tv, crossSq]
  rw [ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide]
  linear_combination -6 * hc2

/-- Enumeration of all `24` elements of `S₄` for kernel decision of hard-twist orbits. -/
def s4PermList : List (Equiv.Perm (Fin 4)) :=
  ([0, 1, 2, 3] : List (Fin 4)).flatMap fun a => ([1, 2, 3] : List (Fin 4)).flatMap fun b =>
    ([2, 3] : List (Fin 4)).map fun c => Equiv.swap 0 a * Equiv.swap 1 b * Equiv.swap 2 c

theorem hard_twist_in_s4_orbits_aux :
    ∀ a b c d e g : ZMod 2, q (tw ![a, b, c] ![d, e, g]) = 1 →
      ∃ σ ∈ s4PermList,
        act σ (tw ![a, b, c] ![d, e, g]) = ![1, 1, 1, 1, 1, 1] ∨
        act σ (tw ![a, b, c] ![d, e, g]) = ![1, 0, 0, 0, 0, 1] ∨
        act σ (tw ![a, b, c] ![d, e, g]) = n_P4 ∨
        act σ (tw ![a, b, c] ![d, e, g]) = n_Paw := by
  decide +kernel

/-- Every hard twist (`q n = 1`, `28` classes) lies in one of the `4` `S₄`-orbits
`K₄` (`1`), `2K₂` (`3`), `P₄` (`12`), or `Paw` (`12`). -/
theorem hard_twist_in_s4_orbits :
    ∀ n : Tw, q n = 1 → ∃ σ : Equiv.Perm (Fin 4),
      act σ n = ![1, 1, 1, 1, 1, 1] ∨ act σ n = ![1, 0, 0, 0, 0, 1] ∨
      act σ n = n_P4 ∨ act σ n = n_Paw := by
  intro n hq
  obtain ⟨σ, -, hσ⟩ := forall_tw (P := fun m => q m = 1 → ∃ σ ∈ s4PermList,
    act σ m = ![1, 1, 1, 1, 1, 1] ∨ act σ m = ![1, 0, 0, 0, 0, 1] ∨
    act σ m = n_P4 ∨ act σ m = n_Paw) hard_twist_in_s4_orbits_aux n hq
  exact ⟨σ, hσ⟩

/-- Universal Quantitative Hard-Twist Frustration Theorem: every hard twist `q n = 1` (`28 / 64`)
satisfies `(4 / 3 : ℝ) ≤ twistedUnitAction n U` across all `U : Fin 4 → StatementsV3.SUN 2`. -/
theorem hard_twist_universal_floor_four_thirds (n : Tw) (U : Fin 4 → StatementsV3.SUN 2)
    (hq : q n = 1) : (4 / 3 : ℝ) ≤ twistedUnitAction n U := by
  obtain ⟨σ, hσ⟩ := hard_twist_in_s4_orbits n hq
  rw [← twistedUnitAction_act_comp σ n U]
  rcases hσ with hK4 | h2K2 | hP4 | hPaw
  · rw [hK4]; exact hard_allOne_floor_four_thirds (U ∘ σ)
  · rw [h2K2]; linarith [hard_singlePair_floor_two (U ∘ σ)]
  · rw [hP4]; exact hard_p4_floor_four_thirds (U ∘ σ)
  · rw [hPaw]; exact hard_paw_floor_four_thirds (U ∘ σ)

theorem hard_twist_inf_ge_four_thirds (n : Tw) (hq : q n = 1) :
    (4 / 3 : ℝ) ≤ sInf (Set.range (twistedUnitAction n)) :=
  le_csInf ⟨_, fun _ => 1, rfl⟩
    (by rintro _ ⟨U, rfl⟩; exact hard_twist_universal_floor_four_thirds n U hq)

end YMCentre.Twist
