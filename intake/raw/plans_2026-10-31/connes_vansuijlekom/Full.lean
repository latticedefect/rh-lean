import Mathlib
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Theorems.Thm_RH_Hurwitz_ne_zero_of_zeroFree_limit

open Finset Matrix

namespace ConnesVS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Commutator identity: `⟨u, Q (x∘w)⟩ - ⟨w, Q (x∘u)⟩ = (η·u)(β·w) - (β·u)(η·w)`. -/
theorem comm_identity (x b : ι → ℝ) (Q : Matrix ι ι ℝ)
    (hsymm : ∀ i j, Q i j = Q j i)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (u w : ι → ℝ) :
    u ⬝ᵥ Q *ᵥ (x * w) - w ⬝ᵥ Q *ᵥ (x * u)
      = (∑ i, u i) * (∑ j, b j * w j) - (∑ i, b i * u i) * (∑ j, w j) := by
  have h1 : w ⬝ᵥ Q *ᵥ (x * u) = ∑ i, ∑ j, u i * Q i j * (x i * w j) := by
    simp only [dotProduct, mulVec, Pi.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]; ring
  have h2 : u ⬝ᵥ Q *ᵥ (x * w) = ∑ i, ∑ j, u i * Q i j * (x j * w j) := by
    simp only [dotProduct, mulVec, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := hcomm j i
  have e : u i * Q i j * (x j * w j) - u i * Q i j * (x i * w j) = u i * w j * ((x j - x i) * Q j i) := by
    rw [hsymm j i]; ring
  rw [e, this]; ring


/-- `Q (x∘ξ) = c·η - m·β` when `Q ξ = 0`, with `m = ∑ ξ`, `c = ∑ b ξ`. -/
theorem mulVec_x_mul_ker (x b : ι → ℝ) (Q : Matrix ι ι ℝ)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0) (i : ι) :
    (Q *ᵥ (x * ξ)) i = (∑ j, b j * ξ j) - (∑ j, ξ j) * b i := by
  have h0 : ∑ j, Q i j * ξ j = 0 := by
    have := congrFun hξ i
    simpa [mulVec, dotProduct] using this
  have : (Q *ᵥ (x * ξ)) i = x i * (∑ j, Q i j * ξ j) - b i * (∑ j, ξ j) + ∑ j, b j * ξ j := by
    simp only [mulVec, dotProduct, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hcomm i j
    linear_combination (-ξ j) * this
  rw [this, h0]; ring

/-- The operator `D' w = x∘w - (∑ w)·(x∘ξ)` of Connes--van Suijlekom (Lemma 5.2). -/
def Dp (x ξ : ι → ℝ) (w : ι → ℝ) : ι → ℝ := x * w - (∑ i, w i) • (x * ξ)

/-- `D'` is selfadjoint for the form `Q` (Lemma 5.2 (ii)). -/
theorem Dp_selfadjoint (x b : ι → ℝ) (Q : Matrix ι ι ℝ) (hsymm : ∀ i j, Q i j = Q j i)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hsum : ∑ i, ξ i = 1) (u w : ι → ℝ) :
    u ⬝ᵥ Q *ᵥ Dp x ξ w = w ⬝ᵥ Q *ᵥ Dp x ξ u := by
  have key : ∀ u : ι → ℝ, u ⬝ᵥ Q *ᵥ (x * ξ) = (∑ j, b j * ξ j) * (∑ i, u i) - ∑ i, b i * u i := by
    intro u
    simp only [dotProduct]
    have : ∀ i, u i * (Q *ᵥ (x * ξ)) i
        = (∑ j, b j * ξ j) * u i - b i * u i := by
      intro i; rw [mulVec_x_mul_ker x b Q hcomm ξ hξ i, hsum]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hD : ∀ u w : ι → ℝ, u ⬝ᵥ Q *ᵥ Dp x ξ w
      = u ⬝ᵥ Q *ᵥ (x * w) - (∑ i, w i) * ((∑ j, b j * ξ j) * (∑ i, u i) - ∑ i, b i * u i) := by
    intro u w
    unfold Dp
    rw [Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_smul, dotProduct_smul, key u]
    simp
  rw [hD, hD]
  have := comm_identity x b Q hsymm hcomm u w
  linear_combination this


/-- `P(s) = ∑_k ξ_k ∏_{j≠k} (x_j - s)` (Theorem 5.6 (i)); with `x_j = j` this is the paper's polynomial. -/
def Ppoly (x ξ : ι → ℝ) (s : ℂ) : ℂ :=
  ∑ k, (ξ k : ℂ) * ∏ j ∈ univ.erase k, ((x j : ℂ) - s)

theorem Ppoly_eq (x ξ : ι → ℝ) (s : ℂ) (hs : ∀ j, (x j : ℂ) - s ≠ 0) :
    Ppoly x ξ s = (∏ j, ((x j : ℂ) - s)) * ∑ k, (ξ k : ℂ) / ((x k : ℂ) - s) := by
  unfold Ppoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun j => ((x j : ℂ) - s)) (Finset.mem_univ k)
  rw [← h]
  field_simp [hs k]

theorem dot_mulVec_comm (Q : Matrix ι ι ℝ) (hsymm : ∀ i j, Q i j = Q j i) (u w : ι → ℝ) :
    u ⬝ᵥ Q *ᵥ w = w ⬝ᵥ Q *ᵥ u := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsymm j i]; ring

/-- **Theorem 5.6 (i), core form.**  `Q` real symmetric positive semidefinite of the special form
`(x_i - x_j) Q_{ij} = b_i - b_j`, with `ker Q = ℝ ξ` and `∑ ξ = 1`.  Then every root of
`P(s) = ∑_k ξ_k ∏_{j≠k} (x_j - s)` is real. -/
theorem real_roots_of_ker (x b : ι → ℝ) (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hsum : ∑ i, ξ i = 1) :
    ∀ s : ℂ, Ppoly x ξ s = 0 → s.im = 0 := by
  intro s hPs
  by_contra ht
  have hsymm : ∀ i j, Q i j = Q j i := fun i j => by
    have := hQ.1.apply i j
    simpa using this.symm
  have hpsd : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ Q *ᵥ u := fun u => by
    simpa using hQ.dotProduct_mulVec_nonneg u
  have hne : ∀ j, (x j : ℂ) - s ≠ 0 := fun j h => by
    have := congrArg Complex.im h
    simp at this
    exact ht this
  have hP0 : ∑ k, (ξ k : ℂ) / ((x k : ℂ) - s) = 0 := by
    rw [Ppoly_eq x ξ s hne] at hPs
    rcases mul_eq_zero.mp hPs with h | h
    · exact absurd h (Finset.prod_ne_zero_iff.mpr fun j _ => hne j)
    · exact h
  set v : ι → ℂ := fun j => (x j : ℂ) * ξ j / ((x j : ℂ) - s) with hv
  have hE : ∀ j, ((x j : ℂ) - s) * v j = x j * ξ j := fun j => by
    simp only [hv]; field_simp [hne j]
  have hS : ∑ j, v j = 1 := by
    have : ∀ j, v j = (ξ j : ℂ) + s * ((ξ j : ℂ) / ((x j : ℂ) - s)) := fun j => by
      simp only [hv]; field_simp [hne j]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hP0]
    have : ((∑ j, ξ j : ℝ) : ℂ) = 1 := by rw [hsum]; simp
    simpa using this
  set a : ι → ℝ := fun j => (v j).re with ha
  set c : ι → ℝ := fun j => (v j).im with hc
  have hSa : ∑ j, a j = 1 := by
    have := congrArg Complex.re hS
    simpa [ha, Complex.re_sum] using this
  have hSc : ∑ j, c j = 0 := by
    have := congrArg Complex.im hS
    simpa [hc, Complex.im_sum] using this
  have hRe : ∀ j, (x j - s.re) * a j + s.im * c j = x j * ξ j := fun j => by
    have := congrArg Complex.re (hE j)
    simp [ha, hc, Complex.mul_re] at this ⊢
    linarith
  have hIm : ∀ j, (x j - s.re) * c j - s.im * a j = 0 := fun j => by
    have := congrArg Complex.im (hE j)
    simp [ha, hc, Complex.mul_im] at this ⊢
    linarith
  have hDa : Dp x ξ a = s.re • a - s.im • c := by
    funext j
    simp only [Dp, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hSa]
    linarith [hRe j]
  have hDc : Dp x ξ c = s.re • c + s.im • a := by
    funext j
    simp only [Dp, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hSc]
    linarith [hIm j]
  have hsa := Dp_selfadjoint x b Q hsymm hcomm ξ hξ hsum c a
  rw [hDa, hDc] at hsa
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hsa
  have hca := dot_mulVec_comm Q hsymm c a
  have h2 : s.im * (a ⬝ᵥ Q *ᵥ a + c ⬝ᵥ Q *ᵥ c) = 0 := by linear_combination (-1 : ℝ) * hsa + s.re * hca
  have h3 : a ⬝ᵥ Q *ᵥ a + c ⬝ᵥ Q *ᵥ c = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h ht
    · exact h
  have h4 : a ⬝ᵥ Q *ᵥ a = 0 := by linarith [hpsd a, hpsd c]
  have h5 : c ⬝ᵥ Q *ᵥ c = 0 := by linarith [hpsd a, hpsd c]
  have h6 : Q *ᵥ a = 0 := (hQ.dotProduct_mulVec_zero_iff a).mp (by simpa using h4)
  have h7 : Q *ᵥ c = 0 := (hQ.dotProduct_mulVec_zero_iff c).mp (by simpa using h5)
  obtain ⟨α, hα⟩ := hker a h6
  obtain ⟨γ, hγ⟩ := hker c h7
  have hα1 : α = 1 := by
    have := hSa; rw [hα] at this
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at this; exact this
  have hγ0 : γ = 0 := by
    have := hSc; rw [hγ] at this
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at this; exact this
  have hcz : ∀ j, c j = 0 := fun j => by rw [hγ, hγ0]; simp
  have haξ : ∀ j, a j = ξ j := fun j => by rw [hα, hα1]; simp
  obtain ⟨j0, hj0⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra hh
    push_neg at hh
    simp [hh] at hsum
  have := hIm j0
  rw [hcz j0, haξ j0] at this
  have : s.im * ξ j0 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact ht h
  · exact hj0 h


/-- **Evenness forces `η·ξ ≠ 0`.**  If `Q ξ = 0`, `ker Q = ℝ ξ`, `ξ ≠ 0`, and there is an involution `σ`
(`i ↦ -i`) with `x (σ i) = - x i`, `b (σ i) = - b i`, `ξ (σ i) = ξ i`, then `∑ ξ ≠ 0`. -/
theorem sum_ne_zero_of_even (x b : ι → ℝ) (hx : Function.Injective x) (Q : Matrix ι ι ℝ)
    (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hξ0 : ξ ≠ 0)
    (σ : ι → ι) (hσ : Function.Involutive σ) (hxσ : ∀ i, x (σ i) = - x i)
    (hbσ : ∀ i, b (σ i) = - b i) (hξσ : ∀ i, ξ (σ i) = ξ i) : ∑ i, ξ i ≠ 0 := by
  intro hm
  have hc : ∑ j, b j * ξ j = 0 := by
    have h := Equiv.sum_comp hσ.toPerm (fun j => b j * ξ j)
    simp only [Function.Involutive.coe_toPerm, hbσ, hξσ] at h
    have h' : ∑ j, -(b j * ξ j) = ∑ j, b j * ξ j := by simpa [neg_mul] using h
    rw [Finset.sum_neg_distrib] at h'
    linarith
  have hQx : Q *ᵥ (x * ξ) = 0 := by
    funext i
    rw [mulVec_x_mul_ker x b Q hcomm ξ hξ i, hc, hm]; simp
  obtain ⟨t, ht⟩ := hker _ hQx
  have ht' : ∀ j, (x j - t) * ξ j = 0 := fun j => by
    have := congrFun ht j
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  obtain ⟨j0, hj0⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra hh; push_neg at hh; exact hξ0 (funext hh)
  have h1 : x j0 = t := by
    have := ht' j0
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hj0
  have h2 : x (σ j0) = t := by
    have := ht' (σ j0)
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (by rw [hξσ]; exact hj0)
  have h3 : t = 0 := by rw [hxσ] at h2; linarith
  have h4 : ∀ j, j ≠ j0 → ξ j = 0 := fun j hj => by
    by_contra hne
    have := ht' j
    rcases mul_eq_zero.mp this with h | h
    · exact hj (hx (by rw [h1]; linarith))
    · exact hne h
  have : ∑ i, ξ i = ξ j0 := Finset.sum_eq_single j0 (fun j _ hj => h4 j hj) (by simp)
  exact hj0 (by rw [← this, hm])

/-- **Theorem 5.6 (i), general finite form.**  Real symmetric `Q ⪰ 0` with `(x_i - x_j) Q_{ij} = b_i - b_j`,
one-dimensional kernel `ℝ ξ`, and the parity symmetry `σ` (`i ↦ -i`) making `x, b` odd and `ξ` even.
Then all roots of `P(s) = ∑_k ξ_k ∏_{j≠k} (x_j - s)` are real. -/
theorem real_roots_even (x b : ι → ℝ) (hx : Function.Injective x) (Q : Matrix ι ι ℝ)
    (hQ : Q.PosSemidef) (hcomm : ∀ i j, (x i - x j) * Q i j = b i - b j) (ξ : ι → ℝ)
    (hξ : Q *ᵥ ξ = 0) (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hξ0 : ξ ≠ 0)
    (σ : ι → ι) (hσ : Function.Involutive σ) (hxσ : ∀ i, x (σ i) = - x i)
    (hbσ : ∀ i, b (σ i) = - b i) (hξσ : ∀ i, ξ (σ i) = ξ i) :
    ∀ s : ℂ, Ppoly x ξ s = 0 → s.im = 0 := by
  have hm := sum_ne_zero_of_even x b hx Q hcomm ξ hξ hker hξ0 σ hσ hxσ hbσ hξσ
  set m := ∑ i, ξ i with hmdef
  have hnorm := real_roots_of_ker x b Q hQ hcomm (m⁻¹ • ξ)
    (by rw [Matrix.mulVec_smul, hξ, smul_zero])
    (fun v hv => by
      obtain ⟨c, hc⟩ := hker v hv
      exact ⟨c * m, by rw [hc, smul_smul]; congr 1; field_simp⟩)
    (by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [← hmdef]; field_simp)
  intro s hs
  apply hnorm s
  have : Ppoly x (m⁻¹ • ξ) s = (m⁻¹ : ℂ) * Ppoly x ξ s := by
    unfold Ppoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [this, hs, mul_zero]


/-! ### The trigonometric polynomial and its Fourier transform -/

open Complex in
/-- `ξ(t) = ∑ ξ_i e^{2π i k_i t}` on `[0,1]` (the paper's `ξ(x) = ∑ ξ_k exp(2πikx)`). -/
noncomputable def trigPoly (k : ι → ℤ) (ξ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i, (ξ i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (t : ℂ))

open Complex in
/-- `ξ̂(z) = ∫₀¹ ξ(t) e^{-izt} dt` (Fourier transform of `ξ` on `[0,1]`, zero elsewhere). -/
noncomputable def trigFT (k : ι → ℤ) (ξ : ι → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, trigPoly k ξ t * Complex.exp (-(Complex.I * z * (t : ℂ)))

open Complex in
theorem trigFT_eq (k : ι → ℤ) (ξ : ι → ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    trigFT k ξ z = ∑ i, (ξ i : ℂ) *
      ((Complex.exp (-(Complex.I * z)) - 1) / (Complex.I * (2 * Real.pi * (k i : ℂ) - z))) := by
  have hne : ∀ i, Complex.I * (2 * Real.pi * (k i : ℂ) - z) ≠ 0 := fun i h => by
    have := congrArg Complex.re h
    simp at this
    exact hz this
  unfold trigFT trigPoly
  have hint : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable
      (fun t : ℝ => ((ξ i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (t : ℂ))) *
        Complex.exp (-(Complex.I * z * (t : ℂ)))) MeasureTheory.volume 0 1 := by
    intro i _
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ t : ℝ, ((ξ i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (t : ℂ))) *
        Complex.exp (-(Complex.I * z * (t : ℂ)))
      = (ξ i : ℂ) * Complex.exp ((Complex.I * (2 * Real.pi * (k i : ℂ) - z)) * (t : ℂ)) := by
    intro t
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (hne i)]
  congr 1
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  congr 2
  have : Complex.exp (Complex.I * (2 * Real.pi * (k i : ℂ) - z)) =
      Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ)) * Complex.exp (-(Complex.I * z)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I (k i)
    rw [← this]; congr 1; ring
  rw [h2, one_mul]


/-- **Theorem 5.6 (ii) from (i).**  If all roots of `P` are real, `ξ̂` has no non-real zero. -/
theorem trigFT_ne_zero (k : ι → ℤ) (ξ : ι → ℝ)
    (hroots : ∀ s : ℂ, Ppoly (fun i => (k i : ℝ)) ξ s = 0 → s.im = 0)
    (z : ℂ) (hz : z.im ≠ 0) : trigFT k ξ z ≠ 0 := by
  rw [trigFT_eq k ξ z hz]
  set s : ℂ := z / (2 * Real.pi) with hs
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simpa using this
  have hsim : s.im ≠ 0 := by
    rw [hs, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    exact div_ne_zero hz (by positivity)
  have hne : ∀ j, (((fun i => (k i : ℝ)) j : ℝ) : ℂ) - s ≠ 0 := fun j h => by
    have := congrArg Complex.im h
    simp at this
    exact hsim this
  have hP := Ppoly_eq (fun i => (k i : ℝ)) ξ s hne
  have hPne : Ppoly (fun i => (k i : ℝ)) ξ s ≠ 0 := fun h => hsim (hroots s h)
  have hsumne : ∑ i, (ξ i : ℂ) / ((k i : ℂ) - s) ≠ 0 := by
    intro h
    apply hPne
    rw [hP]
    simp only [Complex.ofReal_intCast] at h ⊢
    rw [h, mul_zero]
  have hE : Complex.exp (-(Complex.I * z)) - 1 ≠ 0 := by
    intro h
    have h1 : Complex.exp (-(Complex.I * z)) = 1 := by linear_combination h
    have h2 := congrArg (fun w => ‖w‖) h1
    simp only [Complex.norm_exp, norm_one] at h2
    have h3 : (-(Complex.I * z)).re = z.im := by simp
    rw [h3] at h2
    have : z.im = 0 := by simpa using h2
    exact hz this
  have hrw : ∑ i, (ξ i : ℂ) * ((Complex.exp (-(Complex.I * z)) - 1) /
        (Complex.I * (2 * Real.pi * (k i : ℂ) - z)))
      = ((Complex.exp (-(Complex.I * z)) - 1) / (Complex.I * (2 * Real.pi))) *
        ∑ i, (ξ i : ℂ) / ((k i : ℂ) - s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hki : (k i : ℂ) - s ≠ 0 := by simpa using hne i
    have hz' : z = 2 * Real.pi * s := by rw [hs]; field_simp
    have hw : (2 * Real.pi * (k i : ℂ) - z) = 2 * Real.pi * ((k i : ℂ) - s) := by rw [hz']; ring
    rw [hw]
    field_simp
  rw [hrw]
  refine mul_ne_zero ?_ hsumne
  refine div_ne_zero hE ?_
  exact mul_ne_zero Complex.I_ne_zero hpi


/-! ### The index set `{-N, …, N}` and the matrices of Proposition 4.2 -/

/-- The index set `{-N, …, N} ⊂ ℤ` of the trigonometric basis `U_n`. -/
abbrev Idx (N : ℕ) : Type := {i : ℤ // i ∈ Finset.Icc (-(N : ℤ)) N}

/-- `γ : e_j ↦ e_{-j}`. -/
def Idx.neg {N : ℕ} (i : Idx N) : Idx N :=
  ⟨-i.1, by have := i.2; simp only [Finset.mem_Icc] at this ⊢; omega⟩

theorem Idx.neg_neg {N : ℕ} (i : Idx N) : i.neg.neg = i := Subtype.ext (by simp [Idx.neg])

/-- **Proposition 4.2 (the special form).**  A matrix on `{-N,…,N}` of the form
`q_{ii} = a_i`, `q_{ij} = (b_i - b_j)/(i - j)`, with `a_{-i} = a_i`, `b_{-i} = -b_i`. -/
structure IsTrigForm (N : ℕ) (Q : Matrix (Idx N) (Idx N) ℝ) (a b : Idx N → ℝ) : Prop where
  diag : ∀ i, Q i i = a i
  off : ∀ i j, i ≠ j → Q i j = (b i - b j) / ((i.1 : ℝ) - (j.1 : ℝ))
  a_even : ∀ i, a i.neg = a i
  b_odd : ∀ i, b i.neg = - b i

theorem IsTrigForm.comm {N : ℕ} {Q : Matrix (Idx N) (Idx N) ℝ} {a b : Idx N → ℝ}
    (h : IsTrigForm N Q a b) (i j : Idx N) :
    (((i.1 : ℝ)) - (j.1 : ℝ)) * Q i j = b i - b j := by
  by_cases hij : i = j
  · subst hij; simp
  · have : (i.1 : ℝ) - (j.1 : ℝ) ≠ 0 := by
      intro h0
      apply hij
      exact Subtype.ext (by exact_mod_cast sub_eq_zero.mp h0)
    rw [h.off i j hij]; field_simp

/-- **Theorem 5.6 of Connes--van Suijlekom (finite-dimensional case).**
`Q` real symmetric positive semidefinite of the form of Prop. 4.2 on `{-N,…,N}`, with one-dimensional
kernel `ℝ ξ` spanned by an even vector `ξ`.  Then (i) all roots of `P(s) = ∑_k ξ_k ∏_{j≠k}(j - s)` are
real, and (ii) the Fourier transform `ξ̂(z) = ∫₀¹ (∑ ξ_k e^{2πikt}) e^{-izt} dt` has only real zeros. -/
theorem theorem_5_6 (N : ℕ) (Q : Matrix (Idx N) (Idx N) ℝ) (a b : Idx N → ℝ)
    (hform : IsTrigForm N Q a b) (hQ : Q.PosSemidef) (ξ : Idx N → ℝ) (hξ : Q *ᵥ ξ = 0)
    (hker : ∀ v : Idx N → ℝ, Q *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) (hξ0 : ξ ≠ 0)
    (hev : ∀ i, ξ i.neg = ξ i) :
    (∀ s : ℂ, Ppoly (fun i : Idx N => ((i.1 : ℤ) : ℝ)) ξ s = 0 → s.im = 0) ∧
    (∀ z : ℂ, trigFT (fun i : Idx N => i.1) ξ z = 0 → z.im = 0) := by
  have hinj : Function.Injective (fun i : Idx N => ((i.1 : ℤ) : ℝ)) := fun i j h => by
    have h' : ((i.1 : ℤ) : ℝ) = ((j.1 : ℤ) : ℝ) := h
    exact Subtype.ext (by exact_mod_cast h')
  have hroots := real_roots_even (fun i : Idx N => ((i.1 : ℤ) : ℝ)) b hinj Q hQ hform.comm ξ hξ hker hξ0
    Idx.neg (fun i => Idx.neg_neg i) (fun i => by simp [Idx.neg]) hform.b_odd hev
  refine ⟨hroots, fun z hz => ?_⟩
  by_contra him
  exact trigFT_ne_zero (fun i : Idx N => i.1) ξ hroots z him hz


/-- If `lam ≤` every eigenvalue of the Hermitian matrix `Q`, then `Q - lam·1 ⪰ 0` (spectral theorem). -/
theorem psd_sub_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ)
    (hH : Q.IsHermitian) (lam : ℝ) (h : ∀ i, lam ≤ hH.eigenvalues i) :
    (Q - lam • (1 : Matrix n n ℝ)).PosSemidef := by
  have hs := hH.spectral_theorem
  have hU : (hH.eigenvectorUnitary : Matrix n n ℝ) * star (hH.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have hU' : (hH.eigenvectorUnitary : Matrix n n ℝ) * (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hU
  have : Q - lam • (1 : Matrix n n ℝ) =
      (hH.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i => hH.eigenvalues i - lam) *
        (hH.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    have e : Matrix.diagonal (fun i => hH.eigenvalues i - lam) =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - lam • (1 : Matrix n n ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [e, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [hs]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Unitary.conjStarAlgAut_apply, hU']
    simp [Matrix.star_eq_conjTranspose]
  rw [this]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  simpa using h i

/-- **Theorem 5.6, eigenvalue form.**  `Q` is Hermitian of the form of Prop. 4.2 on `{-N,…,N}`;
`lam` is a lower bound for all eigenvalues of `Q` (`hlam`) and is an eigenvalue with eigenvector `ξ ≠ 0`
(so `lam` is the minimum eigenvalue); it is simple (`hsimple`: its eigenspace is `ℝ ξ`), and `ξ` is even.
Then `P` has only real roots and `ξ̂` has only real zeros. -/
theorem theorem_5_6_eig (N : ℕ) (Q : Matrix (Idx N) (Idx N) ℝ) (a b : Idx N → ℝ)
    (hform : IsTrigForm N Q a b) (hH : Q.IsHermitian) (lam : ℝ)
    (hlam : ∀ i, lam ≤ hH.eigenvalues i) (ξ : Idx N → ℝ) (hξ : Q *ᵥ ξ = lam • ξ) (hξ0 : ξ ≠ 0)
    (hsimple : ∀ v : Idx N → ℝ, Q *ᵥ v = lam • v → ∃ c : ℝ, v = c • ξ)
    (hev : ∀ i, ξ i.neg = ξ i) :
    (∀ s : ℂ, Ppoly (fun i : Idx N => ((i.1 : ℤ) : ℝ)) ξ s = 0 → s.im = 0) ∧
    (∀ z : ℂ, trigFT (fun i : Idx N => i.1) ξ z = 0 → z.im = 0) := by
  have hform' : IsTrigForm N (Q - lam • (1 : Matrix (Idx N) (Idx N) ℝ)) (fun i => a i - lam) b :=
    { diag := fun i => by simp [hform.diag i]
      off := fun i j hij => by simp [hform.off i j hij, Matrix.one_apply_ne hij]
      a_even := fun i => by simp [hform.a_even i]
      b_odd := hform.b_odd }
  have hs1 : ∀ v : Idx N → ℝ, (lam • (1 : Matrix (Idx N) (Idx N) ℝ)) *ᵥ v = lam • v := fun v => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  refine theorem_5_6 N _ _ b hform' (psd_sub_of_eigenvalues Q hH lam hlam) ξ ?_ ?_ hξ0 hev
  · rw [Matrix.sub_mulVec, hξ, hs1]; simp
  · intro v hv
    apply hsimple
    rw [Matrix.sub_mulVec, hs1] at hv
    exact sub_eq_zero.mp hv

/-! ## Step (iii): Hurwitz.  Everything below uses the sealed `RH.Hurwitz.hurwitz_ne_zero`. -/

open Filter Topology

theorem trigFT_differentiableOn (k : ι → ℤ) (ξ : ι → ℝ) :
    DifferentiableOn ℂ (trigFT k ξ) {z : ℂ | z.im ≠ 0} := by
  have hne : ∀ z : ℂ, z.im ≠ 0 → ∀ i, Complex.I * (2 * Real.pi * (k i : ℂ) - z) ≠ 0 := by
    intro z hz i h
    have := congrArg Complex.re h
    simp at this
    exact hz this
  have hd : DifferentiableOn ℂ (fun z : ℂ => ∑ i, (ξ i : ℂ) *
      ((Complex.exp (-(Complex.I * z)) - 1) / (Complex.I * (2 * Real.pi * (k i : ℂ) - z))))
      {z : ℂ | z.im ≠ 0} := by
    refine DifferentiableOn.fun_sum fun i _ => ?_
    refine DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.div ?_ ?_ (fun z hz => hne z hz i)
    · exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (-(Complex.I * z)) - 1).differentiableOn
    · exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.I * (2 * Real.pi * (k i : ℂ) - z)).differentiableOn
  exact hd.congr fun z hz => trigFT_eq k ξ z hz

/-- Zero-free on the open upper half-plane survives locally uniform limits (Hurwitz). -/
theorem upper_halfplane_zeroFree_limit (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) {z : ℂ | 0 < z.im})
    (hFne : ∀ n, ∀ z : ℂ, 0 < z.im → F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop {z : ℂ | 0 < z.im})
    {z₁ : ℂ} (hz₁ : 0 < z₁.im) (hf : f z₁ ≠ 0) : ∀ z : ℂ, 0 < z.im → f z ≠ 0 := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconvex : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  exact fun z hz => RH.Hurwitz.hurwitz_ne_zero hopen hconvex.isPreconnected hF hFne hconv hz₁ hf z hz

/-- Same for the open lower half-plane. -/
theorem lower_halfplane_zeroFree_limit (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hF : ∀ n, DifferentiableOn ℂ (F n) {z : ℂ | z.im < 0})
    (hFne : ∀ n, ∀ z : ℂ, z.im < 0 → F n z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop {z : ℂ | z.im < 0})
    {z₁ : ℂ} (hz₁ : z₁.im < 0) (hf : f z₁ ≠ 0) : ∀ z : ℂ, z.im < 0 → f z ≠ 0 := by
  have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hconvex : Convex ℝ {z : ℂ | z.im < 0} := convex_halfSpace_im_lt 0
  exact fun z hz => RH.Hurwitz.hurwitz_ne_zero hopen hconvex.isPreconnected hF hFne hconv hz₁ hf z hz

/-- **Step (iii), abstract form.**  Let `F_n = ξ̂_n` be the Fourier transforms of trigonometric
polynomials `ξ_n` on `{-N_n,…,N_n}` having only real zeros, converging locally uniformly on both open
half-planes to `f`, with `f` not identically zero on either half-plane.  Then `f` has only real zeros. -/
theorem limit_real_zeros (N : ℕ → ℕ) (ξ : ∀ n, Idx (N n) → ℝ)
    (hreal : ∀ n z, trigFT (fun i : Idx (N n) => i.1) (ξ n) z = 0 → z.im = 0)
    (f : ℂ → ℂ)
    (hconvU : TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξ n)) f atTop
      {z : ℂ | 0 < z.im})
    (hconvL : TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξ n)) f atTop
      {z : ℂ | z.im < 0})
    (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ f z₁ ≠ 0) (hL : ∃ z₁ : ℂ, z₁.im < 0 ∧ f z₁ ≠ 0) :
    ∀ z : ℂ, f z = 0 → z.im = 0 := by
  intro z hz
  by_contra him
  rcases lt_or_gt_of_ne him with hlt | hgt
  · obtain ⟨z₁, hz₁, hf⟩ := hL
    refine lower_halfplane_zeroFree_limit _ f ?_ ?_ hconvL hz₁ hf z hlt hz
    · intro n
      exact (trigFT_differentiableOn _ _).mono fun w hw => ne_of_lt hw
    · intro n w hw h
      exact (ne_of_lt hw) (hreal n w h)
  · obtain ⟨z₁, hz₁, hf⟩ := hU
    refine upper_halfplane_zeroFree_limit _ f ?_ ?_ hconvU hz₁ hf z hgt hz
    · intro n
      exact (trigFT_differentiableOn _ _).mono fun w hw => ne_of_gt hw
    · intro n w hw h
      exact (ne_of_gt hw) (hreal n w h)

/-! ### L¹ (hence L²) convergence on `[0,1]` gives locally uniform convergence of the transforms -/

open MeasureTheory in
/-- The Fourier transform on `[0,1]` of an arbitrary integrable `g`. -/
noncomputable def ftOn01 (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, g t * Complex.exp (-(Complex.I * z * (t : ℂ)))

theorem trigFT_eq_ftOn01 (k : ι → ℤ) (ξ : ι → ℝ) (z : ℂ) :
    trigFT k ξ z = ftOn01 (trigPoly k ξ) z := rfl

theorem trigPoly_continuous (k : ι → ℤ) (ξ : ι → ℝ) : Continuous (trigPoly k ξ) := by
  unfold trigPoly
  fun_prop

theorem norm_kernel_le (z : ℂ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖Complex.exp (-(Complex.I * z * (t : ℂ)))‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (-(Complex.I * z * (t : ℂ))).re = z.im * t := by simp
  rw [h1]
  have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h3 : z.im * t ≤ |z.im| := by
    calc z.im * t ≤ |z.im * t| := le_abs_self _
      _ = |z.im| * t := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ |z.im| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      _ = |z.im| := mul_one _
  linarith

open MeasureTheory in
theorem ft_diff_le (p g : ℝ → ℂ) (hp : Continuous p)
    (hg : IntervalIntegrable g volume 0 1) (z : ℂ) :
    ‖ftOn01 p z - ftOn01 g z‖ ≤ Real.exp ‖z‖ * ∫ t in (0:ℝ)..1, ‖p t - g t‖ := by
  have hker : Continuous fun t : ℝ => Complex.exp (-(Complex.I * z * (t : ℂ))) := by fun_prop
  have h1 : IntervalIntegrable (fun t : ℝ => p t * Complex.exp (-(Complex.I * z * (t : ℂ))))
      volume 0 1 := (hp.mul hker).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => g t * Complex.exp (-(Complex.I * z * (t : ℂ))))
      volume 0 1 := hg.mul_continuousOn hker.continuousOn
  have hpg : IntervalIntegrable (fun t : ℝ => p t - g t) volume 0 1 :=
    (hp.intervalIntegrable _ _).sub hg
  unfold ftOn01
  rw [← intervalIntegral.integral_sub h1 h2]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact (h1.sub h2).norm
  · exact hpg.norm.const_mul _
  · intro t ht
    have : p t * Complex.exp (-(Complex.I * z * (t : ℂ))) - g t * Complex.exp (-(Complex.I * z * (t : ℂ)))
        = (p t - g t) * Complex.exp (-(Complex.I * z * (t : ℂ))) := by ring
    rw [this, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_kernel_le z t ht) (norm_nonneg _)

open MeasureTheory in
/-- **L¹ convergence of the functions on `[0,1]` ⟹ locally uniform convergence of the transforms.**
(L² convergence implies L¹ convergence on `[0,1]`.) -/
theorem tendstoLocallyUniformly_of_L1 (p : ℕ → ℝ → ℂ) (hp : ∀ n, Continuous (p n))
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 1)
    (hL1 : Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖p n t - g t‖) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n => ftOn01 (p n)) (ftOn01 g) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_univ, tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : 0 < Real.exp R := Real.exp_pos R
  have := (Metric.tendsto_nhds.mp hL1) (ε / Real.exp R) (div_pos hε hc)
  filter_upwards [this] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  have hle := ft_diff_le (p n) g (hp n) hg z
  have hI0 : 0 ≤ ∫ t in (0:ℝ)..1, ‖p n t - g t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI0] at hn
  calc ‖ftOn01 (p n) z - ftOn01 g z‖
      ≤ Real.exp ‖z‖ * ∫ t in (0:ℝ)..1, ‖p n t - g t‖ := hle
    _ ≤ Real.exp R * ∫ t in (0:ℝ)..1, ‖p n t - g t‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hR z hz)) hI0
    _ < Real.exp R * (ε / Real.exp R) := mul_lt_mul_of_pos_left hn hc
    _ = ε := by field_simp

open MeasureTheory in
/-- **Theorem 6.1 (Connes--van Suijlekom), reduced to its approximation step.**
Suppose `g ∈ L¹[0,1]` (for the paper `g = ξ`, the even ground state) is an `L¹[0,1]`-limit of
trigonometric polynomials `ξ_n` that are, for each `n`, the even kernel generator of a positive
semidefinite matrix `Q_n` of the form of Prop. 4.2 on `{-N_n,…,N_n}` with one-dimensional kernel
(i.e. `ξ_n` is the simple even ground state of the finite truncation after the shift by `λ_n`).
If `ĝ` is not identically zero on either open half-plane, then every zero of `ĝ` is real.
The hypothesis "`∃` such `Q_n, ξ_n` with `ξ_n → g`" is exactly what the paper's min-max argument
(§6 of the paper, Steps 1-7) produces from the simple isolated ground state; the coefficient-picture
version of that step is `approx_step` below (L¹ version kept here for the function picture). -/
theorem theorem_6_1_of_approx (N : ℕ → ℕ) (Q : ∀ n, Matrix (Idx (N n)) (Idx (N n)) ℝ)
    (a b : ∀ n, Idx (N n) → ℝ) (hform : ∀ n, IsTrigForm (N n) (Q n) (a n) (b n))
    (hQ : ∀ n, (Q n).PosSemidef) (ξ : ∀ n, Idx (N n) → ℝ) (hξ : ∀ n, Q n *ᵥ ξ n = 0)
    (hker : ∀ n, ∀ v : Idx (N n) → ℝ, Q n *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ n)
    (hξ0 : ∀ n, ξ n ≠ 0) (hev : ∀ n i, ξ n i.neg = ξ n i)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 1)
    (hL1 : Tendsto (fun n => ∫ t in (0:ℝ)..1,
      ‖trigPoly (fun i : Idx (N n) => i.1) (ξ n) t - g t‖) atTop (𝓝 0))
    (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftOn01 g z₁ ≠ 0) (hL : ∃ z₁ : ℂ, z₁.im < 0 ∧ ftOn01 g z₁ ≠ 0) :
    ∀ z : ℂ, ftOn01 g z = 0 → z.im = 0 := by
  have hconv := tendstoLocallyUniformly_of_L1
    (fun n => trigPoly (fun i : Idx (N n) => i.1) (ξ n))
    (fun n => trigPoly_continuous _ _) g hg hL1
  refine limit_real_zeros N ξ (fun n z hz => (theorem_5_6 (N n) (Q n) (a n) (b n) (hform n) (hQ n)
    (ξ n) (hξ n) (hker n) (hξ0 n) (hev n)).2 z hz) (ftOn01 g) ?_ ?_ hU hL
  · exact hconv.mono (Set.subset_univ _)
  · exact hconv.mono (Set.subset_univ _)

/-! ### Plugging into the repo's critical-line form of Hurwitz (`RH.Hurwitz.ne_zero_of_zeroFree_limit`) -/

/-- The critical-line coordinate `s ↦ z = i (s - 1/2)` sends `Re s > 1/2` to the upper half-plane
and the critical line to `ℝ`. -/
theorem limit_critical_line (N : ℕ → ℕ) (ξ : ∀ n, Idx (N n) → ℝ)
    (hreal : ∀ n z, trigFT (fun i : Idx (N n) => i.1) (ξ n) z = 0 → z.im = 0)
    (f : ℂ → ℂ)
    (hconv : TendstoLocallyUniformlyOn
      (fun n s => trigFT (fun i : Idx (N n) => i.1) (ξ n) (Complex.I * (s - 1 / 2)))
      (fun s => f (Complex.I * (s - 1 / 2))) atTop {s : ℂ | 1 / 2 < s.re})
    (h2 : f (Complex.I * (2 - 1 / 2)) ≠ 0) :
    ∀ s : ℂ, 1 / 2 < s.re → f (Complex.I * (s - 1 / 2)) ≠ 0 := by
  have hmaps : Set.MapsTo (fun s : ℂ => Complex.I * (s - 1 / 2)) {s : ℂ | 1 / 2 < s.re}
      {z : ℂ | z.im ≠ 0} := fun s hs => by
    have : (Complex.I * (s - 1 / 2)).im = s.re - 1 / 2 := by simp
    show (Complex.I * (s - 1 / 2)).im ≠ 0
    rw [this]; exact ne_of_gt (by simpa using hs)
  have hF : ∀ n, DifferentiableOn ℂ
      (fun s => trigFT (fun i : Idx (N n) => i.1) (ξ n) (Complex.I * (s - 1 / 2)))
      {s : ℂ | 1 / 2 < s.re} := fun n =>
    (trigFT_differentiableOn _ _).comp (by fun_prop : Differentiable ℂ fun s : ℂ => Complex.I * (s - 1 / 2)).differentiableOn hmaps
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLd : DifferentiableOn ℂ (fun s => f (Complex.I * (s - 1 / 2))) {s : ℂ | 1 / 2 < s.re} :=
    hconv.differentiableOn (Eventually.of_forall hF) hopen
  intro s hs
  exact RH.Hurwitz.ne_zero_of_zeroFree_limit (fun s => f (Complex.I * (s - 1 / 2)))
    (hLd.analyticOnNhd hopen) (by simpa using h2) _ hF
    (fun n s hs h => by
      have := hreal n _ h
      have h3 : (Complex.I * (s - 1 / 2)).im = s.re - 1 / 2 := by simp
      rw [h3] at this
      have : (1:ℝ) / 2 < s.re := hs
      linarith)
    hconv s hs

/-! ## Finite Rayleigh--Ritz (steps 4-6 of the proof of Theorem 6.1) -/

/-- Spectral coordinates: a real-orthonormal eigenbasis as plain functions. -/
theorem spec_coords (A : Matrix ι ι ℝ) (hH : A.IsHermitian) :
    ∃ (e : ι → ι → ℝ) (μ : ι → ℝ),
      (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      (∀ i, A *ᵥ e i = μ i • e i) ∧
      (∀ v : ι → ℝ, v = ∑ i, (e i ⬝ᵥ v) • e i) := by
  refine ⟨fun i => (hH.eigenvectorBasis i).ofLp, hH.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    have h := (hH.eigenvectorBasis.orthonormal).2
    have := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct_comm] using this
  · intro i
    exact hH.mulVec_eigenvectorBasis i
  · intro v
    have h := hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 v)
    funext j
    have h2 := congrArg (fun w : EuclideanSpace ℝ ι => w.ofLp j) h
    simp only [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h2]
    simp [dotProduct_comm]

section coords
variable (A : Matrix ι ι ℝ) (e : ι → ι → ℝ) (μ : ι → ℝ)
  (horth : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
  (heig : ∀ i, A *ᵥ e i = μ i • e i)
  (hcomp : ∀ v : ι → ℝ, v = ∑ i, (e i ⬝ᵥ v) • e i)
include hcomp

theorem dot_expand (v w : ι → ℝ) : v ⬝ᵥ w = ∑ i, (e i ⬝ᵥ v) * (e i ⬝ᵥ w) := by
  conv_lhs => rw [hcomp v]
  rw [sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]

include horth heig

theorem coord_Av (v : ι → ℝ) (j : ι) : e j ⬝ᵥ A *ᵥ v = μ j * (e j ⬝ᵥ v) := by
  have h1 : A *ᵥ v = ∑ i, ((e i ⬝ᵥ v) * μ i) • e i := by
    conv_lhs => rw [hcomp v]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, heig i, smul_smul]
  rw [h1, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, horth]
  simp [Finset.sum_ite_eq']
  ring

theorem quad_expand (v : ι → ℝ) : v ⬝ᵥ A *ᵥ v = ∑ i, μ i * (e i ⬝ᵥ v) ^ 2 := by
  rw [dot_expand e hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_Av A e μ horth heig hcomp]; ring

end coords

/-- **Finite Rayleigh--Ritz / min-max step** (paper §6, Steps 4-6).  If `A ≥ lam`, `A ≥ lam + δ` on the
hyperplane `w^⊥`, and a unit trial vector `u` has `u·Au < lam + ε ≤ lam + δ`, then the lowest eigenvalue
`lam'` of `A` is simple, lies in `[lam, lam+ε)`, and its unit eigenvector `f` (sign chosen with `u·f ≥ 0`)
satisfies `δ (1 - (u·f)²) < ε`. -/
theorem rayleigh_ritz (A : Matrix ι ι ℝ) (hH : A.IsHermitian) (lam δ ε : ℝ) (hε : 0 < ε)
    (hεδ : ε ≤ δ) (w : ι → ℝ)
    (ha : ∀ v : ι → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (hb : ∀ v : ι → ℝ, v ⬝ᵥ w = 0 → (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (u : ι → ℝ) (hu1 : u ⬝ᵥ u = 1) (huA : u ⬝ᵥ A *ᵥ u < lam + ε) :
    ∃ (lam' : ℝ) (f : ι → ℝ), f ⬝ᵥ f = 1 ∧ A *ᵥ f = lam' • f ∧ lam ≤ lam' ∧ lam' < lam + ε ∧
      (∀ v : ι → ℝ, lam' * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) ∧
      (∀ v : ι → ℝ, A *ᵥ v = lam' • v → ∃ c : ℝ, v = c • f) ∧
      0 ≤ u ⬝ᵥ f ∧ (u ⬝ᵥ f) ^ 2 ≤ 1 ∧ δ * (1 - (u ⬝ᵥ f) ^ 2) < ε := by
  obtain ⟨e, μ, horth, heig, hcomp⟩ := spec_coords A hH
  haveI : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hu1
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset ι) μ Finset.univ_nonempty
  have hee : ∀ i, e i ⬝ᵥ e i = 1 := fun i => by simp [horth]
  have hμ : ∀ v : ι → ℝ, μ i0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := fun v => by
    rw [quad_expand A e μ horth heig hcomp, dot_expand e hcomp, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      have := hi0 j (Finset.mem_univ j)
      nlinarith [sq_nonneg (e j ⬝ᵥ v)]
  have hEe : e i0 ⬝ᵥ A *ᵥ e i0 = μ i0 := by rw [heig, dotProduct_smul, hee]; simp
  have hlam1 : lam ≤ μ i0 := by
    have := ha (e i0)
    rw [hEe, hee] at this; linarith
  have hu2 : μ i0 ≤ u ⬝ᵥ A *ᵥ u := by
    have := hμ u; rwa [hu1, mul_one] at this
  have hlam2 : μ i0 < lam + ε := lt_of_le_of_lt hu2 huA
  have hgap : ∀ i, i ≠ i0 → lam + δ ≤ μ i := by
    intro i hne
    by_contra hlt
    push_neg at hlt
    have hi0lt : μ i0 < lam + δ := by linarith
    by_cases hp : e i0 ⬝ᵥ w = 0
    · have := hb (e i0) hp
      rw [hEe, hee] at this; linarith
    · set p := e i0 ⬝ᵥ w with hpdef
      set q := e i ⬝ᵥ w with hqdef
      set y : ι → ℝ := q • e i0 - p • e i with hy
      have hyw : y ⬝ᵥ w = 0 := by
        simp only [hy, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have hne' : i0 ≠ i := fun h => hne h.symm
      have hyy : y ⬝ᵥ y = q ^ 2 + p ^ 2 := by
        simp only [hy, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, horth, hne, hne',
          if_true, if_false, smul_eq_mul]
        simp [hee]; ring
      have hyA : y ⬝ᵥ A *ᵥ y = q ^ 2 * μ i0 + p ^ 2 * μ i := by
        simp only [hy, Matrix.mulVec_sub, Matrix.mulVec_smul, heig, dotProduct_sub, sub_dotProduct,
          dotProduct_smul, smul_dotProduct, horth, hne, hne', if_true, if_false, smul_eq_mul]
        simp [hee]; ring
      have := hb y hyw
      rw [hyy, hyA] at this
      have hp2 : 0 < p ^ 2 := by positivity
      nlinarith [sq_nonneg q]
  -- simplicity
  have hsimple : ∀ v : ι → ℝ, A *ᵥ v = μ i0 • v → ∃ c : ℝ, v = c • e i0 := by
    intro v hv
    refine ⟨e i0 ⬝ᵥ v, ?_⟩
    have hz : ∀ j, j ≠ i0 → e j ⬝ᵥ v = 0 := by
      intro j hj
      have h1 := coord_Av A e μ horth heig hcomp v j
      rw [hv, dotProduct_smul, smul_eq_mul] at h1
      have h2 := hgap j hj
      have : (μ j - μ i0) * (e j ⬝ᵥ v) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    conv_lhs => rw [hcomp v]
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [hz j hj, zero_smul]) (by simp)]
  -- coordinate estimates
  have hsum : ∑ j, (e j ⬝ᵥ u) ^ 2 = 1 := by
    have := dot_expand e hcomp u u
    rw [hu1] at this
    simpa [sq] using this.symm
  have hc2 : (e i0 ⬝ᵥ u) ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => (e j ⬝ᵥ u) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
  have hbeta : δ * (1 - (e i0 ⬝ᵥ u) ^ 2) < ε := by
    have hq := quad_expand A e μ horth heig hcomp u
    have hle : ∑ j, ((lam + δ) * (e j ⬝ᵥ u) ^ 2 - δ * (if j = i0 then (e j ⬝ᵥ u) ^ 2 else 0))
        ≤ ∑ j, μ j * (e j ⬝ᵥ u) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i0
      · subst hj; simp only [if_true]; nlinarith [sq_nonneg (e j ⬝ᵥ u)]
      · simp only [hj, if_false, mul_zero, sub_zero]
        nlinarith [hgap j hj, sq_nonneg (e j ⬝ᵥ u)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum] at hle
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hle
    rw [← hq] at hle
    nlinarith
  -- sign choice
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 ≤ σ * (u ⬝ᵥ e i0) := by
    by_cases h : 0 ≤ u ⬝ᵥ e i0
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by push_neg at h; nlinarith⟩
  have hcu : u ⬝ᵥ e i0 = e i0 ⬝ᵥ u := dotProduct_comm _ _
  refine ⟨μ i0, σ • e i0, ?_, ?_, hlam1, hlam2, hμ, ?_, ?_, ?_, ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, hee, smul_eq_mul]; nlinarith
  · rw [Matrix.mulVec_smul, heig, smul_comm]
  · intro v hv
    obtain ⟨c, hc⟩ := hsimple v hv
    refine ⟨σ * c, ?_⟩
    rw [hc, smul_smul]
    congr 1
    linear_combination (-c) * hσ
  · simpa [dotProduct_smul] using hσ2
  · have : (u ⬝ᵥ σ • e i0) ^ 2 = (e i0 ⬝ᵥ u) ^ 2 := by
      rw [dotProduct_smul, smul_eq_mul, hcu]; nlinarith [sq_nonneg (e i0 ⬝ᵥ u)]
    rw [this]; exact hc2
  · have : (u ⬝ᵥ σ • e i0) ^ 2 = (e i0 ⬝ᵥ u) ^ 2 := by
      rw [dotProduct_smul, smul_eq_mul, hcu]; nlinarith [sq_nonneg (e i0 ⬝ᵥ u)]
    rw [this]; exact hbeta



/-! ## Series form of the transform; ℓ² convergence -/

/-- The kernel `h_z(k) = (e^{-iz} - 1)/(i(2πk - z))`, i.e. `∫₀¹ e^{2πikt} e^{-izt} dt`. -/
noncomputable def hk (z : ℂ) (k : ℤ) : ℂ :=
  (Complex.exp (-(Complex.I * z)) - 1) / (Complex.I * (2 * Real.pi * (k : ℂ) - z))

/-- The Fourier transform on `[0,1]` of the `L²` function with coefficient sequence `ξ ∈ ℓ²(ℤ)`. -/
noncomputable def ftl2 (ξ : ℤ → ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, (ξ k : ℂ) * hk z k

theorem summable_inv_one_add_sq : Summable (fun k : ℤ => 1 / (1 + (k : ℝ) ^ 2)) := by
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually h ?_
  have : ∀ᶠ k : ℤ in cofinite, k ≠ 0 := by
    simpa using (Set.finite_singleton (0:ℤ)).compl_mem_cofinite
  filter_upwards [this] with k hk
  have hk2 : (0:ℝ) < (k:ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hk2 (by linarith)

theorem hk_sq_bound (y₀ R : ℝ) (hy : 0 < y₀) (z : ℂ) (hz1 : y₀ ≤ |z.im|) (hz2 : ‖z‖ ≤ R) (k : ℤ) :
    ‖hk z k‖ ^ 2 ≤ ((Real.exp R + 1) ^ 2 * (1 / y₀ ^ 2 + 1 / (2 * Real.pi ^ 2) +
        R ^ 2 / (2 * Real.pi ^ 2 * y₀ ^ 2))) * (1 / (1 + (k : ℝ) ^ 2)) := by
  set D : ℝ := ‖Complex.I * (2 * Real.pi * (k : ℂ) - z)‖ ^ 2 with hD
  have hDeq : D = (2 * Real.pi * k - z.re) ^ 2 + z.im ^ 2 := by
    rw [hD, norm_mul, Complex.norm_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hDy : y₀ ^ 2 ≤ D := by
    rw [hDeq]
    have : y₀ ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs z.im]; exact pow_le_pow_left₀ hy.le hz1 2
    nlinarith [sq_nonneg (2 * Real.pi * k - z.re)]
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDy
  have hE : ‖Complex.exp (-(Complex.I * z)) - 1‖ ≤ Real.exp R + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]
    have h1 : (-(Complex.I * z)).re = z.im := by simp
    rw [h1]
    have : z.im ≤ R := (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz2)
    linarith [Real.exp_le_exp.mpr this]
  have hk1 : ‖hk z k‖ ^ 2 = ‖Complex.exp (-(Complex.I * z)) - 1‖ ^ 2 / D := by
    unfold hk; rw [norm_div, div_pow]
  -- 1 + k² ≤ C * D
  have hx2 : z.re ^ 2 ≤ R ^ 2 := by
    have : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz2
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk2 : (k : ℝ) ^ 2 ≤ D / (2 * Real.pi ^ 2) + R ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hDeq]
    have : (2 * Real.pi * k) ^ 2 ≤ 2 * ((2 * Real.pi * k - z.re) ^ 2 + z.im ^ 2) + 2 * R ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.pi * k - 2 * z.re), sq_nonneg z.im]
    have h2 : (2 * Real.pi * k) ^ 2 = 4 * Real.pi ^ 2 * (k:ℝ) ^ 2 := by ring
    rw [h2] at this
    rw [← add_div, le_div_iff₀ (by positivity)]
    nlinarith
  set C : ℝ := 1 / y₀ ^ 2 + 1 / (2 * Real.pi ^ 2) + R ^ 2 / (2 * Real.pi ^ 2 * y₀ ^ 2) with hC
  have hkD : 1 + (k : ℝ) ^ 2 ≤ C * D := by
    have h1 : 1 ≤ D / y₀ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : R ^ 2 / (2 * Real.pi ^ 2) ≤ R ^ 2 / (2 * Real.pi ^ 2 * y₀ ^ 2) * D := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hDy), sq_nonneg Real.pi]
    have h4 : C * D = D / y₀ ^ 2 + D / (2 * Real.pi ^ 2) + R ^ 2 / (2 * Real.pi ^ 2 * y₀ ^ 2) * D := by
      rw [hC]; ring
    rw [h4]; linarith
  rw [hk1]
  have hCpos : 0 < C := by rw [hC]; positivity
  calc ‖Complex.exp (-(Complex.I * z)) - 1‖ ^ 2 / D
      ≤ (Real.exp R + 1) ^ 2 / D := by
        gcongr
    _ ≤ (Real.exp R + 1) ^ 2 * (C * (1 / (1 + (k : ℝ) ^ 2))) := by
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h0 : 0 < 1 + (k : ℝ) ^ 2 := by positivity
        rw [div_le_iff₀ hDpos, show C * (1 / (1 + (k : ℝ) ^ 2)) * D = (C * D) / (1 + (k : ℝ) ^ 2) by ring,
          le_div_iff₀ h0]
        linarith
    _ = _ := by ring

theorem summable_mul_bound (d : ℤ → ℝ) (h : ℤ → ℂ) (B : ℝ)
    (hh : ∀ k, ‖h k‖ ^ 2 ≤ B * (1 / (1 + (k : ℝ) ^ 2))) (hd : Summable fun k => d k ^ 2)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun k => ‖(d k : ℂ) * h k‖) ∧
    ‖∑' k, (d k : ℂ) * h k‖ ≤
      t / 2 * ∑' k, d k ^ 2 + B * (∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2)) / (2 * t) := by
  have hS := summable_inv_one_add_sq
  have hg : Summable fun k : ℤ => t / 2 * d k ^ 2 + (B * (1 / (1 + (k : ℝ) ^ 2))) / (2 * t) :=
    (hd.mul_left _).add ((hS.mul_left B).div_const _)
  have hpt : ∀ k, ‖(d k : ℂ) * h k‖ ≤ t / 2 * d k ^ 2 + (B * (1 / (1 + (k : ℝ) ^ 2))) / (2 * t) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hh k
    have h2 : |d k| * ‖h k‖ ≤ t / 2 * d k ^ 2 + ‖h k‖ ^ 2 / (2 * t) := by
      have e : t / 2 * |d k| ^ 2 + ‖h k‖ ^ 2 / (2 * t) - |d k| * ‖h k‖
          = (t * |d k| - ‖h k‖) ^ 2 / (2 * t) := by field_simp; ring
      have : 0 ≤ (t * |d k| - ‖h k‖) ^ 2 / (2 * t) := by positivity
      rw [sq_abs] at e
      linarith
    calc |d k| * ‖h k‖ ≤ t / 2 * d k ^ 2 + ‖h k‖ ^ 2 / (2 * t) := h2
      _ ≤ _ := by gcongr
  have hsum : Summable (fun k => ‖(d k : ℂ) * h k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hg
  refine ⟨hsum, ?_⟩
  calc ‖∑' k, (d k : ℂ) * h k‖ ≤ ∑' k, ‖(d k : ℂ) * h k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℤ, (t / 2 * d k ^ 2 + (B * (1 / (1 + (k : ℝ) ^ 2))) / (2 * t)) :=
        Summable.tsum_le_tsum hpt hsum hg
    _ = _ := by
        rw [Summable.tsum_add (hd.mul_left _) ((hS.mul_left B).div_const _), tsum_mul_left,
          tsum_div_const, tsum_mul_left]

/-- **ℓ² convergence of coefficients gives locally uniform convergence of the transforms**
on the (open) set `{Im z ≠ 0}`. -/
theorem tendstoLocallyUniformlyOn_ftl2 (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (x : ℕ → ℤ → ℝ) (hx : ∀ n, Summable fun k => x n k ^ 2)
    (hlim : Tendsto (fun n => ∑' k, (x n k - ξ k) ^ 2) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n z => ∑' k, (x n k : ℂ) * hk z k) (ftl2 ξ) atTop
      {z : ℂ | z.im ≠ 0} := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro K hKS hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun n z hz => absurd hz (Set.notMem_empty z)
  obtain ⟨z0, hz0K, hz0min⟩ := hK.exists_isMinOn hne (continuous_abs.comp Complex.continuous_im).continuousOn
  have hy0 : 0 < |z0.im| := abs_pos.mpr (hKS hz0K)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set B : ℝ := (Real.exp R + 1) ^ 2 * (1 / |z0.im| ^ 2 + 1 / (2 * Real.pi ^ 2) +
        R ^ 2 / (2 * Real.pi ^ 2 * |z0.im| ^ 2)) with hB
  set S0 : ℝ := ∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2) with hS0
  have hBpos : 0 < B := by rw [hB]; positivity
  have hS0pos : 0 < S0 := by
    rw [hS0]
    exact summable_inv_one_add_sq.tsum_pos (fun k => by positivity) 0 (by positivity)
  have hbd : ∀ z ∈ K, ∀ k, ‖hk z k‖ ^ 2 ≤ B * (1 / (1 + (k : ℝ) ^ 2)) := fun z hz k =>
    hk_sq_bound |z0.im| R hy0 z (hz0min hz) (hR z hz) k
  -- choose t
  set t : ℝ := B * S0 / ε with ht
  have htpos : 0 < t := by positivity
  have hsmall := (Metric.tendsto_nhds.mp hlim) (ε / t) (by positivity)
  filter_upwards [hsmall] with n hn z hz
  have hd1 : Summable fun k => (x n k - ξ k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (((hx n).mul_left 2).add (hξ.mul_left 2))
    nlinarith [sq_nonneg (x n k + ξ k)]
  have h1 := summable_mul_bound (fun k => x n k - ξ k) (hk z) B (hbd z hz) hd1 t htpos
  have h2 := summable_mul_bound (x n) (hk z) B (hbd z hz) (hx n) t htpos
  have h3 := summable_mul_bound ξ (hk z) B (hbd z hz) hξ t htpos
  have hdiff : (∑' k, (x n k : ℂ) * hk z k) - ftl2 ξ z = ∑' k, ((x n k - ξ k : ℝ) : ℂ) * hk z k := by
    unfold ftl2
    rw [← Summable.tsum_sub h2.1.of_norm h3.1.of_norm]
    exact tsum_congr fun k => by push_cast; ring
  rw [dist_comm, dist_eq_norm, hdiff]
  refine lt_of_le_of_lt h1.2 ?_
  have hDn : ∑' k, (x n k - ξ k) ^ 2 < ε / t := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at hn
  have : t / 2 * ∑' k, (x n k - ξ k) ^ 2 < ε / 2 := by
    calc t / 2 * ∑' k, (x n k - ξ k) ^ 2 < t / 2 * (ε / t) := by gcongr
      _ = ε / 2 := by field_simp
  have h4 : B * S0 / (2 * t) = ε / 2 := by rw [ht]; field_simp
  rw [← hS0, h4]; linarith


/-! ## Parity of the transform of an even coefficient sequence -/

theorem hk_neg (z : ℂ) (hz : z.im ≠ 0) (k : ℤ) :
    hk (-z) k = Complex.exp (Complex.I * z) * hk z (-k) := by
  have ha : (2 * Real.pi * (k : ℂ) + z) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact hz this
  have hIa : Complex.I * (2 * Real.pi * (k : ℂ) + z) ≠ 0 := mul_ne_zero Complex.I_ne_zero ha
  have d1 : Complex.I * (2 * Real.pi * (k : ℂ) - -z) = Complex.I * (2 * Real.pi * (k : ℂ) + z) := by ring
  have d2 : Complex.I * (2 * Real.pi * ((-k : ℤ) : ℂ) - z) = -(Complex.I * (2 * Real.pi * (k : ℂ) + z)) := by
    push_cast; ring
  have e : Complex.exp (Complex.I * z) * Complex.exp (-(Complex.I * z)) = 1 := by
    rw [← Complex.exp_add]; simp
  have e2 : Complex.exp (-(Complex.I * -z)) = Complex.exp (Complex.I * z) := by
    congr 1; ring
  unfold hk
  rw [e2, d1, d2]
  field_simp
  linear_combination (1 : ℂ) * e

theorem ftl2_neg (ξ : ℤ → ℝ) (hev : ∀ k, ξ (-k) = ξ k) (z : ℂ) (hz : z.im ≠ 0) :
    ftl2 ξ (-z) = Complex.exp (Complex.I * z) * ftl2 ξ z := by
  unfold ftl2
  rw [← tsum_mul_left]
  have h1 : ∀ k : ℤ, (ξ k : ℂ) * hk (-z) k = Complex.exp (Complex.I * z) * ((ξ (-k) : ℂ) * hk z (-k)) := by
    intro k
    rw [hk_neg z hz k, hev k]; ring
  simp only [h1]
  rw [tsum_mul_left, tsum_mul_left]
  congr 1
  exact (Equiv.neg ℤ).tsum_eq (fun j => (ξ j : ℂ) * hk z j)


/-! ## Abstract finite-dimensional lemmas -/

theorem psd_sub_of_lower (A : Matrix ι ι ℝ) (hH : A.IsHermitian) (lam : ℝ)
    (h : ∀ v : ι → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) :
    (A - lam • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
    simp
  · intro v
    have := h v
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial]
    linarith

theorem mulVec_comp_involutive (A : Matrix ι ι ℝ) (σ : ι → ι) (hσ : Function.Involutive σ)
    (hA : ∀ i j, A (σ i) (σ j) = A i j) (v : ι → ℝ) :
    A *ᵥ (v ∘ σ) = (A *ᵥ v) ∘ σ := by
  funext i
  simp only [Function.comp, mulVec, dotProduct]
  have h := Equiv.sum_comp hσ.toPerm (fun j => A (σ i) j * v j)
  simp only [Function.Involutive.coe_toPerm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hA i j]

theorem sum_comp_invol (σ : ι → ι) (hσ : Function.Involutive σ) (g : ι → ℝ) :
    ∑ i, g (σ i) = ∑ i, g i := by
  have h := Equiv.sum_comp hσ.toPerm g
  simpa using h

theorem even_of_simple (A : Matrix ι ι ℝ) (σ : ι → ι) (hσ : Function.Involutive σ)
    (hA : ∀ i j, A (σ i) (σ j) = A i j) (lam' : ℝ) (f : ι → ℝ) (hf1 : f ⬝ᵥ f = 1)
    (hfe : A *ᵥ f = lam' • f) (hsimple : ∀ v : ι → ℝ, A *ᵥ v = lam' • v → ∃ c : ℝ, v = c • f)
    (u : ι → ℝ) (hu : ∀ i, u (σ i) = u i) (δ ε c0 : ℝ) (hδ : 0 < δ) (hεδ : ε ≤ δ)
    (hlt : δ * (1 - c0 ^ 2) < ε) (hc0 : u ⬝ᵥ f = c0) : ∀ i, f (σ i) = f i := by
  have hfe' : A *ᵥ (f ∘ σ) = lam' • (f ∘ σ) := by
    rw [mulVec_comp_involutive A σ hσ hA, hfe]; rfl
  obtain ⟨c, hc⟩ := hsimple _ hfe'
  have hc' : ∀ i, f (σ i) = c * f i := fun i => by
    have := congrFun hc i
    simpa using this
  have hff : (f ∘ σ) ⬝ᵥ (f ∘ σ) = 1 := by
    simp only [dotProduct, Function.comp]
    rw [sum_comp_invol σ hσ (fun i => f i * f i)]
    exact hf1
  have hc2 : c ^ 2 = 1 := by
    rw [hc, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf1] at hff
    nlinarith
  have huf : u ⬝ᵥ (f ∘ σ) = u ⬝ᵥ f := by
    simp only [dotProduct, Function.comp]
    rw [← sum_comp_invol σ hσ (fun i => u i * f (σ i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, hσ i]
  have hcc : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hcc with h | h
  · intro i; rw [hc' i, h, one_mul]
  · exfalso
    rw [hc, h, dotProduct_smul, smul_eq_mul] at huf
    have : c0 = 0 := by rw [← hc0]; linarith
    rw [this] at hlt
    linarith


/-! ## Truncations of the bi-infinite form and the approximation step -/

/-- The matrix of a bi-infinite form `q` has the special form of Prop. 4.1/4.2. -/
structure SpecialQ (q : ℤ → ℤ → ℝ) (a b : ℤ → ℝ) : Prop where
  diag : ∀ n, q n n = a n
  off : ∀ m n, m ≠ n → q m n = (b m - b n) / ((m : ℝ) - (n : ℝ))
  a_even : ∀ n, a (-n) = a n
  b_odd : ∀ n, b (-n) = - b n

theorem SpecialQ.symm {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (m n : ℤ) :
    q m n = q n m := by
  by_cases h : m = n
  · subst h; rfl
  · rw [hq.off m n h, hq.off n m (Ne.symm h)]
    have h1 : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have h2 : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    field_simp
    ring

theorem SpecialQ.neg {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (m n : ℤ) :
    q (-m) (-n) = q m n := by
  by_cases h : m = n
  · subst h; rw [hq.diag, hq.diag, hq.a_even]
  · have h' : -m ≠ -n := fun h2 => h (neg_injective h2)
    rw [hq.off _ _ h', hq.off m n h, hq.b_odd, hq.b_odd]
    have h1 : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    push_cast
    have h3 : -(m : ℝ) - -(n : ℝ) = -((m : ℝ) - n) := by ring
    rw [h3]
    field_simp
    ring

/-- The truncation `Q_N` of `q` to `{-N,…,N}` (the matrix of the restriction of the form to `E_N`). -/
def trunc (q : ℤ → ℤ → ℝ) (N : ℕ) : Matrix (Idx N) (Idx N) ℝ := fun i j => q i.1 j.1

theorem trunc_herm {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (N : ℕ) :
    (trunc q N).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [Matrix.conjTranspose_apply, trunc, hq.symm]

theorem trunc_neg {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (N : ℕ) (i j : Idx N) :
    trunc q N i.neg j.neg = trunc q N i j := by
  simp only [trunc, Idx.neg]
  exact hq.neg i.1 j.1

theorem trunc_sub_isTrigForm {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (N : ℕ) (lam : ℝ) :
    IsTrigForm N (trunc q N - lam • (1 : Matrix (Idx N) (Idx N) ℝ))
      (fun i => a i.1 - lam) (fun i => b i.1) :=
  { diag := fun i => by simp [trunc, hq.diag]
    off := fun i j hij => by
      have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [trunc, hq.off _ _ this, Matrix.one_apply_ne hij]
    a_even := fun i => by simp [Idx.neg, hq.a_even]
    b_odd := fun i => by simp [Idx.neg, hq.b_odd] }

/-- Extension by zero of a vector on `{-N,…,N}` to a sequence on `ℤ`. -/
noncomputable def extZ {N : ℕ} (v : Idx N → ℝ) : ℤ → ℝ :=
  fun k => if h : k ∈ Finset.Icc (-(N : ℤ)) N then v ⟨k, h⟩ else 0

theorem extZ_apply {N : ℕ} (v : Idx N → ℝ) (i : Idx N) : extZ v i.1 = v i := by
  unfold extZ; rw [dif_pos i.2]

theorem extZ_zero {N : ℕ} (v : Idx N → ℝ) (k : ℤ) (hk : k ∉ Finset.Icc (-(N : ℤ)) N) :
    extZ v k = 0 := by
  unfold extZ; rw [dif_neg hk]

theorem tsum_extZ {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M] (N : ℕ)
    (φ : ℤ → M) (hφ : ∀ k ∉ Finset.Icc (-(N : ℤ)) N, φ k = 0) :
    ∑' k, φ k = ∑ i : Idx N, φ i.1 := by
  rw [tsum_eq_sum hφ]
  exact (Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N) φ).symm

theorem summable_extZ_sq {N : ℕ} (v : Idx N → ℝ) : Summable fun k => (extZ v k) ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
    (fun k hk => by rw [extZ_zero v k hk]; simp)

theorem summable_extZ_sub_sq {N : ℕ} (v w : Idx N → ℝ) :
    Summable fun k => (extZ v k - extZ w k) ^ 2 :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
    (fun k hk => by rw [extZ_zero v k hk, extZ_zero w k hk]; simp)

theorem tsum_extZ_sub_sq {N : ℕ} (f g : Idx N → ℝ) :
    ∑' k, (extZ f k - extZ g k) ^ 2 = (f - g) ⬝ᵥ (f - g) := by
  rw [tsum_extZ N _ (fun k hk => by simp [extZ_zero _ k hk])]
  simp [extZ_apply, dotProduct, sq]

theorem trigFT_extZ {N : ℕ} (f : Idx N → ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    trigFT (fun i : Idx N => i.1) f z = ∑' k, (extZ f k : ℂ) * hk z k := by
  rw [trigFT_eq _ f z hz, tsum_extZ N _ (fun k hk' => by simp [extZ_zero f k hk'])]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extZ_apply, hk]

/-- One step of the min-max argument: a trial vector produces the simple even ground state of `Q_N`. -/
theorem ground_state_step {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ)
    (hδ : 0 < δ) (ξ : ℤ → ℝ)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) (hεδ : ε ≤ δ) (u : Idx N → ℝ) (hue : ∀ i, u i.neg = u i)
    (hu1 : u ⬝ᵥ u = 1) (huA : u ⬝ᵥ trunc q N *ᵥ u < lam + ε) :
    ∃ (lam' : ℝ) (f : Idx N → ℝ),
      (trunc q N - lam' • (1 : Matrix (Idx N) (Idx N) ℝ)).PosSemidef ∧
      (trunc q N - lam' • (1 : Matrix (Idx N) (Idx N) ℝ)) *ᵥ f = 0 ∧
      (∀ v : Idx N → ℝ, (trunc q N - lam' • (1 : Matrix (Idx N) (Idx N) ℝ)) *ᵥ v = 0 →
        ∃ c : ℝ, v = c • f) ∧
      f ≠ 0 ∧ (∀ i, f i.neg = f i) ∧ (f - u) ⬝ᵥ (f - u) < 2 * ε / δ := by
  obtain ⟨lam', f, hf1, hfe, -, -, hmin, hsimple, hc0, hc1, hbeta⟩ :=
    rayleigh_ritz (trunc q N) (trunc_herm hq N) lam δ ε hε hεδ (fun i => ξ i.1) (H1 N)
      (fun v hv => H2 N v hv) u hu1 huA
  have hs1 : ∀ v : Idx N → ℝ, (lam' • (1 : Matrix (Idx N) (Idx N) ℝ)) *ᵥ v = lam' • v := fun v => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨lam', f, psd_sub_of_lower _ (trunc_herm hq N) lam' hmin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.sub_mulVec, hs1, hfe]; simp
  · intro v hv
    apply hsimple
    rw [Matrix.sub_mulVec, hs1] at hv
    exact sub_eq_zero.mp hv
  · intro h; rw [h] at hf1; simp at hf1
  · exact even_of_simple (trunc q N) Idx.neg (fun i => Idx.neg_neg i) (trunc_neg hq N) lam' f hf1 hfe
      hsimple u hue δ ε (u ⬝ᵥ f) hδ hεδ hbeta rfl
  · have hexp : (f - u) ⬝ᵥ (f - u) = 2 - 2 * (u ⬝ᵥ f) := by
      simp only [dotProduct_sub, sub_dotProduct, hf1, hu1, dotProduct_comm f u]; ring
    have hle : u ⬝ᵥ f ≤ 1 := by nlinarith
    have hlt : 1 - (u ⬝ᵥ f) ^ 2 < ε / δ := by rw [lt_div_iff₀ hδ]; linarith
    rw [hexp, mul_div_assoc]
    nlinarith

/-- **The approximation step of Theorem 6.1** (paper §6, Steps 1-8), in coefficient language.
The three hypotheses are (H1) `𝔮 ≥ lam` on every `E_N`, (H2) the gap `𝔮 ≥ lam + δ` on `E_N ∩ ξ^⊥`,
(H3) even unit trial vectors `u` in `E_N` with `‖u - ξ‖₂ < ε` and `𝔮(u) < lam + ε`.
Conclusion: finite even simple ground states of `Q_N - lam_N` whose transforms converge to `ftl2 ξ`. -/
theorem approx_step {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε) :
    ∃ (N : ℕ → ℕ) (lamN : ℕ → ℝ) (ξN : ∀ n, Idx (N n) → ℝ),
      (∀ n, (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)).PosSemidef) ∧
      (∀ n, (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)) *ᵥ ξN n = 0) ∧
      (∀ n, ∀ v : Idx (N n) → ℝ,
        (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)) *ᵥ v = 0 →
          ∃ c : ℝ, v = c • ξN n) ∧
      (∀ n, ξN n ≠ 0) ∧ (∀ n i, ξN n i.neg = ξN n i) ∧
      TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξN n)) (ftl2 ξ)
        atTop {z : ℂ | z.im ≠ 0} := by
  set ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hεdef]; positivity
  have hεδ : ∀ n, ε n ≤ δ := fun n => by
    simp only [hεdef]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hH3 := fun n => H3 (ε n) (hεpos n)
  choose N0 u0 hue hu1 hdist huA using hH3
  have hex := fun n => ground_state_step hq lam δ hδ ξ H1 H2 (N0 n) (ε n) (hεpos n) (hεδ n) (u0 n)
    (hue n) (hu1 n) (huA n)
  choose lamN fN hP hK0 hK hne hev hd using hex
  refine ⟨N0, lamN, fN, hP, hK0, hK, hne, hev, ?_⟩
  have hx : ∀ n, Summable fun k => (extZ (fN n) k) ^ 2 := fun n => summable_extZ_sq _
  -- ℓ² estimate
  have hbound : ∀ n, ∑' k, (extZ (fN n) k - ξ k) ^ 2 ≤ (4 + 2 * δ ^ 2) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hs1 := summable_extZ_sub_sq (fN n) (u0 n)
    have hs2 : Summable fun k => (extZ (u0 n) k - ξ k) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
        (((summable_extZ_sq (u0 n)).mul_left 2).add (hξ.mul_left 2))
      nlinarith [sq_nonneg (extZ (u0 n) k + ξ k)]
    have hs0 : Summable fun k => (extZ (fN n) k - ξ k) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
        (((summable_extZ_sq (fN n)).mul_left 2).add (hξ.mul_left 2))
      nlinarith [sq_nonneg (extZ (fN n) k + ξ k)]
    have hpt : ∀ k, (extZ (fN n) k - ξ k) ^ 2 ≤
        2 * (extZ (fN n) k - extZ (u0 n) k) ^ 2 + 2 * (extZ (u0 n) k - ξ k) ^ 2 := fun k => by
      nlinarith [sq_nonneg (extZ (fN n) k - extZ (u0 n) k - (extZ (u0 n) k - ξ k))]
    have h1 : ∑' k, (extZ (fN n) k - ξ k) ^ 2 ≤
        2 * ∑' k, (extZ (fN n) k - extZ (u0 n) k) ^ 2 + 2 * ∑' k, (extZ (u0 n) k - ξ k) ^ 2 := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs1.mul_left 2) (hs2.mul_left 2)]
      exact Summable.tsum_le_tsum hpt hs0 ((hs1.mul_left 2).add (hs2.mul_left 2))
    rw [tsum_extZ_sub_sq] at h1
    have h2 := hd n
    have h3 := hdist n
    have hε' : ε n = δ / ((n : ℝ) + 1) := rfl
    have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : 2 * ε n / δ = 2 / ((n : ℝ) + 1) := by rw [hε']; field_simp
    have h5 : ε n ^ 2 ≤ δ ^ 2 * (1 / ((n : ℝ) + 1)) := by
      rw [hε', div_pow, ← div_eq_mul_one_div]
      have : (1:ℝ) ≤ ((n : ℝ) + 1) := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact div_le_div_of_nonneg_left (sq_nonneg δ) hn1 (by nlinarith)
    rw [h4] at h2
    calc _ ≤ _ := h1
      _ ≤ 2 * (2 / ((n : ℝ) + 1)) + 2 * ε n ^ 2 := by linarith
      _ ≤ (4 + 2 * δ ^ 2) * (1 / ((n : ℝ) + 1)) := by
        have : 2 * ε n ^ 2 ≤ 2 * δ ^ 2 * (1 / ((n : ℝ) + 1)) := by nlinarith
        have e : 2 * (2 / ((n : ℝ) + 1)) = 4 * (1 / ((n : ℝ) + 1)) := by ring
        nlinarith
  have hlim : Tendsto (fun n => ∑' k, (extZ (fN n) k - ξ k) ^ 2) atTop (𝓝 0) := by
    have hlimc : Tendsto (fun n : ℕ => (4 + 2 * δ ^ 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 + 2 * δ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimc
      (fun n => tsum_nonneg fun _ => sq_nonneg _) hbound
  have := tendstoLocallyUniformlyOn_ftl2 ξ hξ (fun n => extZ (fN n)) hx hlim
  refine this.congr (fun n z hz => ?_)
  exact (trigFT_extZ (fN n) z hz).symm

/-- **Theorem 6.1 of Connes--van Suijlekom** (Hilbert-space-free form): in the coefficient picture, with
`ξ ∈ ℓ²(ℤ)` the Fourier coefficients of the even ground state, every zero of its Fourier transform
`ftl2 ξ(z) = ∫₀¹ ξ(t) e^{-izt} dt` is real, provided it is not identically zero on the upper half-plane (`hU`; automatic for `ξ ≠ 0`, not formalized). -/
theorem theorem_6_1 {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 ξ z₁ ≠ 0) :
    ∀ z : ℂ, ftl2 ξ z = 0 → z.im = 0 := by
  have hL : ∃ z₁ : ℂ, z₁.im < 0 ∧ ftl2 ξ z₁ ≠ 0 := by
    obtain ⟨z₁, h1, h2⟩ := hU
    refine ⟨-z₁, by simpa using h1, ?_⟩
    rw [ftl2_neg ξ hev z₁ h1.ne']
    exact mul_ne_zero (Complex.exp_ne_zero _) h2
  obtain ⟨N, lamN, ξN, hpsd, hker0, hker, hne, hev, hconv⟩ :=
    approx_step hq lam δ hδ ξ hξ H1 H2 H3
  refine limit_real_zeros N ξN (fun n z hz => ?_) (ftl2 ξ)
    (hconv.mono fun z hz => ne_of_gt hz) (hconv.mono fun z hz => ne_of_lt hz) hU hL
  exact (theorem_5_6 (N n) _ _ _ (trunc_sub_isTrigForm hq (N n) (lamN n))
    (hpsd n) (ξN n) (hker0 n) (hker n) (hne n) (hev n)).2 z hz

end ConnesVS
