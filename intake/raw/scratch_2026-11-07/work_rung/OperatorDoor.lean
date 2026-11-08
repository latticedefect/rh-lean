import Mathlib
import Definitions.Def_RH_Thesis_Xi

/-!
Scratch test: the operator door for the rung map. If an isometry `W` of a complex Hilbert space and a vector `v` give
`ξ'/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` with `x` the resolvent solution of `x − z W x = v`, `z` the Cayley image of
`s − D/4` (equivalently `ξ'/ξ(s) = ⟪v, (1 + zW)(1 − zW)⁻¹ v⟫ + c·i`), then there is a map at rung `D`:
`U s = (1 − z) x`.
-/

noncomputable section
open RH.Thesis.Xi Complex

namespace RH.RungRoute

-- the two definitions of intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean, verbatim (for this scratch test only)
def rungKernel (D : ℝ) (s t : ℂ) : ℂ :=
  (logDeriv xi s + starRingEnd ℂ (logDeriv xi t)) / (s + starRingEnd ℂ t - (D : ℂ) / 2)

def RungMap (D : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (U : ℂ → E),
    ∀ s t : ℂ, D / 4 < s.re → D / 4 < t.re → xi s ≠ 0 → xi t ≠ 0 → inner ℂ (U t) (U s) = rungKernel D s t

/-- The Cayley image `z = (s − θ − 1)/(s − θ + 1)` of the half-plane `Re s > θ` in the unit disc. -/
def cayD (θ : ℝ) (s : ℂ) : ℂ := (s - θ - 1) / (s - θ + 1)

theorem cay_add_ne (θ : ℝ) {s : ℂ} (hs : θ < s.re) : s - θ + 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

theorem norm_cay_lt_one (θ : ℝ) {s : ℂ} (hs : θ < s.re) : ‖cayD θ s‖ < 1 := by
  unfold cayD
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (cay_add_ne θ hs))]
  have h1 : ‖s - θ - 1‖ ^ 2 < ‖s - θ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

theorem one_sub_cay (θ : ℝ) {s : ℂ} (hs : θ < s.re) : 1 - cayD θ s = 2 / (s - θ + 1) := by
  unfold cayD; field_simp [cay_add_ne θ hs]; ring

theorem add_conj_eq (θ : ℝ) {s t : ℂ} (hs : θ < s.re) (ht : θ < t.re) :
    s + starRingEnd ℂ t - 2 * θ =
      2 * (1 - cayD θ s * starRingEnd ℂ (cayD θ t)) / ((1 - cayD θ s) * (1 - starRingEnd ℂ (cayD θ t))) := by
  have hs' := cay_add_ne θ hs
  have ht' : starRingEnd ℂ t - θ + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [one_sub_cay θ hs]
  have : 1 - starRingEnd ℂ (cayD θ t) = 2 / (starRingEnd ℂ t - θ + 1) := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, one_sub_cay θ ht]; simp [map_div₀, map_ofNat]
  rw [this]; unfold cayD; simp only [map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal]
  field_simp; ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem key_identity (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y)
    {v x y : E} {z w : ℂ} (hx : x - z • W x = v) (hy : y - w • W y = v) :
    2 * inner ℂ v x + 2 * inner ℂ y v - 2 * inner ℂ v v = 2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x := by
  subst hx
  have hy' : y - w • W y = x - z • W x := hy
  have e1 : inner ℂ (x - z • W x) x = inner ℂ (y - w • W y) x := by rw [hy']
  have e2 : inner ℂ (x - z • W x) (x - z • W x) = inner ℂ (y - w • W y) (x - z • W x) := by rw [hy']
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hW] at e1 e2 ⊢
  linear_combination 2 * e1 - 2 * e2

theorem exists_resolvent (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y)
    {z : ℂ} (hz : ‖z‖ < 1) (v : E) : ∃ x : E, x - z • W x = v := by
  have hWn : ‖W‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have h := hW x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have : ‖W x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    rw [one_mul]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this)
  have hn : ‖z • W‖ < 1 := by
    calc ‖z • W‖ ≤ ‖z‖ * ‖W‖ := norm_smul_le _ _
      _ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by simpa using hz
  let u := Units.oneSub (z • W) hn
  refine ⟨(↑u⁻¹ : E →L[ℂ] E) v, ?_⟩
  have h1 : ((1 : E →L[ℂ] E) - z • W) * ↑u⁻¹ = 1 := by
    have := u.mul_inv; simpa [u, Units.oneSub] using this
  have := congrArg (fun T : E →L[ℂ] E => T v) h1
  simpa [sub_eq_add_neg] using this

/-- **The operator door.** An isometry `W` and a vector `v` whose resolvent gives `ξ'/ξ` on `Re s > D/4` give a map at
rung `D`. -/
theorem rungMap_of_isometry {D : ℝ} (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y) (v : E) (c : ℝ)
    (hF : ∀ s : ℂ, D / 4 < s.re → xi s ≠ 0 → ∀ x : E, x - cayD (D / 4) s • W x = v →
      logDeriv xi s = 2 * inner ℂ v x - inner ℂ v v + c * I) : RungMap D := by
  classical
  refine ⟨E, inferInstance, inferInstance, fun s => if h : D / 4 < s.re then
    (1 - cayD (D / 4) s) • Classical.choose (exists_resolvent W hW (norm_cay_lt_one _ h) v) else 0, ?_⟩
  intro s t hs ht hxs hxt
  simp only [dif_pos hs, dif_pos ht]
  set x := Classical.choose (exists_resolvent W hW (norm_cay_lt_one _ hs) v)
  set y := Classical.choose (exists_resolvent W hW (norm_cay_lt_one _ ht) v)
  have hx : x - cayD (D / 4) s • W x = v := Classical.choose_spec (exists_resolvent W hW (norm_cay_lt_one _ hs) v)
  have hy : y - cayD (D / 4) t • W y = v := Classical.choose_spec (exists_resolvent W hW (norm_cay_lt_one _ ht) v)
  have hden := add_conj_eq (D / 4) hs ht
  set z := cayD (D / 4) s
  set w := cayD (D / 4) t
  have key := key_identity W hW hx hy
  have hz1 : 1 - z ≠ 0 := by rw [one_sub_cay _ hs]; exact div_ne_zero two_ne_zero (cay_add_ne _ hs)
  have hw1 : 1 - starRingEnd ℂ w ≠ 0 := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, map_ne_zero]
    rw [one_sub_cay _ ht]; exact div_ne_zero two_ne_zero (cay_add_ne _ ht)
  have hzw : 1 - z * starRingEnd ℂ w ≠ 0 := by
    intro h
    have h1 : ‖z * starRingEnd ℂ w‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_cay_lt_one _ hs) (norm_cay_lt_one _ ht).le
    have : z * starRingEnd ℂ w = 1 := by linear_combination -h
    rw [this, norm_one] at h1; exact lt_irrefl _ h1
  have hD : s + starRingEnd ℂ t - (D : ℂ) / 2 = s + starRingEnd ℂ t - 2 * ((D / 4 : ℝ) : ℂ) := by push_cast; ring
  unfold rungKernel
  rw [hF s hs hxs x hx, hF t ht hxt y hy, hD, hden, inner_smul_left, inner_smul_right]
  have hc : starRingEnd ℂ (2 * inner ℂ v y - inner ℂ v v + c * I) = 2 * inner ℂ y v - inner ℂ v v - c * I := by
    simp only [map_sub, map_add, map_mul, inner_conj_symm, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hc, map_sub, map_one]
  have hN : 2 * inner ℂ v x - inner ℂ v v + c * I + (2 * inner ℂ y v - inner ℂ v v - c * I) =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x := by linear_combination key
  rw [hN]
  have hzw' : 1 - starRingEnd ℂ w * z ≠ 0 := by rwa [mul_comm] at hzw
  field_simp


/-! ### Contractions: the defect term -/

omit [CompleteSpace E] in
/-- For a contraction `W` with defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`) and resolvent solutions
`x − zWx = v`, `y − wWy = v`: `2⟪v, x⟫ + 2⟪y, v⟫ − 2⟪v, v⟫ = 2(1 − z w̄)⟪y, x⟫ + 2 z w̄ ⟪Dw y, Dw x⟫`. -/
theorem key_identity_contr (W Dw : E →L[ℂ] E) (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y))
    {v x y : E} {z w : ℂ} (hx : x - z • W x = v) (hy : y - w • W y = v) :
    2 * inner ℂ v x + 2 * inner ℂ y v - 2 * inner ℂ v v =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x + 2 * (z * starRingEnd ℂ w) * inner ℂ (Dw y) (Dw x) := by
  subst hx
  have hy' : y - w • W y = x - z • W x := hy
  have e1 : inner ℂ (x - z • W x) x = inner ℂ (y - w • W y) x := by rw [hy']
  have e2 : inner ℂ (x - z • W x) (x - z • W x) = inner ℂ (y - w • W y) (x - z • W x) := by rw [hy']
  have e3 := hD y x
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right] at e1 e2 ⊢
  linear_combination 2 * e1 - 2 * e2 - 2 * (z * starRingEnd ℂ w) * e3

omit [CompleteSpace E] in
theorem norm_le_of_defect (W Dw : E →L[ℂ] E) (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y)) :
    ‖W‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := hD x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Dw x‖ ^ 2 = ‖x‖ ^ 2 - ‖W x‖ ^ 2 := by exact_mod_cast h
  have : ‖W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖Dw x‖]
  rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem exists_resolvent_contr (W : E →L[ℂ] E) (hW : ‖W‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) (v : E) :
    ∃ x : E, x - z • W x = v := by
  have hn : ‖z • W‖ < 1 := by
    calc ‖z • W‖ ≤ ‖z‖ * ‖W‖ := norm_smul_le _ _
      _ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by simpa using hz
  let u := Units.oneSub (z • W) hn
  refine ⟨(↑u⁻¹ : E →L[ℂ] E) v, ?_⟩
  have h1 : ((1 : E →L[ℂ] E) - z • W) * ↑u⁻¹ = 1 := by
    have := u.mul_inv; simpa [u, Units.oneSub] using this
  have := congrArg (fun T : E →L[ℂ] E => T v) h1
  simpa [sub_eq_add_neg] using this

/-- The vector of the contraction door: `(1 − z) x` at index `0` and `(1 − z) zⁿ Dw x` at index `n ≥ 1`. -/
def doorVec (z : ℂ) (x dx : E) (n : ℕ) : E := if n = 0 then (1 - z) • x else ((1 - z) * z ^ n) • dx

omit [CompleteSpace E] in
theorem doorVec_memℓp {z : ℂ} (hz : ‖z‖ < 1) (x dx : E) : Memℓp (fun n => doorVec z x dx n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast]
  set A := ‖(1 - z) • x‖ ^ 2 + ‖1 - z‖ ^ 2 * ‖dx‖ ^ 2
  have hg : Summable (fun n : ℕ => A * (‖z‖ ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg z])).mul_left A
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [doorVec, pow_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · have : doorVec z x dx n = ((1 - z) * z ^ n) • dx := by simp [doorVec, hn.ne']
    rw [this, norm_smul, norm_mul, norm_pow]
    have e : (‖1 - z‖ * ‖z‖ ^ n * ‖dx‖) ^ 2 = ‖1 - z‖ ^ 2 * ‖dx‖ ^ 2 * (‖z‖ ^ 2) ^ n := by ring
    rw [e]
    have h0 : 0 ≤ (‖z‖ ^ 2) ^ n := by positivity
    have hA : ‖1 - z‖ ^ 2 * ‖dx‖ ^ 2 ≤ A := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right hA h0

/-- **The contraction door.** A contraction `W` with defect operator `Dw` and a vector `v` whose resolvent gives `ξ'/ξ` on
`Re s > D/4` give a map at rung `D`. -/
theorem rungMap_of_contraction {D : ℝ} (W Dw : E →L[ℂ] E)
    (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y)) (v : E) (c : ℝ)
    (hF : ∀ s : ℂ, D / 4 < s.re → xi s ≠ 0 → ∀ x : E, x - cayD (D / 4) s • W x = v →
      logDeriv xi s = 2 * inner ℂ v x - inner ℂ v v + c * I) : RungMap D := by
  classical
  have hW := norm_le_of_defect W Dw hD
  refine ⟨lp (fun _ : ℕ => E) 2, inferInstance, inferInstance, fun s => if h : D / 4 < s.re then
    ⟨fun n => doorVec (cayD (D / 4) s) (Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ h) v))
      (Dw (Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ h) v))) n,
      doorVec_memℓp (norm_cay_lt_one _ h) _ _⟩ else 0, ?_⟩
  intro s t hs ht hxs hxt
  simp only [dif_pos hs, dif_pos ht]
  have hden := add_conj_eq (D / 4) hs ht
  have hx := Classical.choose_spec (exists_resolvent_contr W hW (norm_cay_lt_one _ hs) v)
  have hy := Classical.choose_spec (exists_resolvent_contr W hW (norm_cay_lt_one _ ht) v)
  set x := Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ hs) v)
  set y := Classical.choose (exists_resolvent_contr W hW (norm_cay_lt_one _ ht) v)
  set z := cayD (D / 4) s
  set w := cayD (D / 4) t
  have hzn := norm_cay_lt_one (D / 4) hs
  have hwn := norm_cay_lt_one (D / 4) ht
  have key := key_identity_contr W Dw hD hx hy
  rw [lp.inner_eq_tsum]
  have hsum := lp.summable_inner (𝕜 := ℂ)
    (⟨fun n => doorVec w y (Dw y) n, doorVec_memℓp hwn _ _⟩ : lp (fun _ : ℕ => E) 2)
    ⟨fun n => doorVec z x (Dw x) n, doorVec_memℓp hzn _ _⟩
  simp only at hsum ⊢
  rw [hsum.tsum_eq_zero_add]
  have hq : ‖starRingEnd ℂ w * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hwn hzn.le
  have htail : ∀ n : ℕ, inner ℂ (doorVec w y (Dw y) (n + 1)) (doorVec z x (Dw x) (n + 1)) =
      (starRingEnd ℂ (1 - w) * (1 - z) * inner ℂ (Dw y) (Dw x)) * ((starRingEnd ℂ w * z) * (starRingEnd ℂ w * z) ^ n) := by
    intro n
    simp only [doorVec, Nat.succ_ne_zero, if_false, inner_smul_left, inner_smul_right, map_mul, map_pow]
    ring
  simp_rw [htail]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  simp only [doorVec, if_true, inner_smul_left, inner_smul_right]
  have hD4 : s + starRingEnd ℂ t - (D : ℂ) / 2 = s + starRingEnd ℂ t - 2 * ((D / 4 : ℝ) : ℂ) := by push_cast; ring
  unfold rungKernel
  rw [hF s hs hxs x hx, hF t ht hxt y hy, hD4, hden]
  have hc : starRingEnd ℂ (2 * inner ℂ v y - inner ℂ v v + c * I) = 2 * inner ℂ y v - inner ℂ v v - c * I := by
    simp only [map_sub, map_add, map_mul, inner_conj_symm, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hc, map_sub, map_one]
  have hN : 2 * inner ℂ v x - inner ℂ v v + c * I + (2 * inner ℂ y v - inner ℂ v v - c * I) =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x + 2 * (z * starRingEnd ℂ w) * inner ℂ (Dw y) (Dw x) := by
    linear_combination key
  rw [hN]
  have hz1 : 1 - z ≠ 0 := by rw [one_sub_cay _ hs]; exact div_ne_zero two_ne_zero (cay_add_ne _ hs)
  have hw1 : 1 - starRingEnd ℂ w ≠ 0 := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, map_ne_zero]
    rw [one_sub_cay _ ht]; exact div_ne_zero two_ne_zero (cay_add_ne _ ht)
  have hzw : 1 - z * starRingEnd ℂ w ≠ 0 := by
    intro h
    have h1 : ‖z * starRingEnd ℂ w‖ < 1 := by rw [mul_comm]; exact hq
    have : z * starRingEnd ℂ w = 1 := by linear_combination -h
    rw [this, norm_one] at h1; exact lt_irrefl _ h1
  have hzw' : 1 - starRingEnd ℂ w * z ≠ 0 := by rwa [mul_comm] at hzw
  field_simp

end RH.RungRoute

end

#print axioms RH.RungRoute.rungMap_of_isometry
#print axioms RH.RungRoute.rungMap_of_contraction
