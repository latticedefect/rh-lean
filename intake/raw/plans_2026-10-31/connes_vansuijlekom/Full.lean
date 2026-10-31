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
(§6 of the paper, Steps 1-7) produces from the simple isolated ground state; see `approx_step`. -/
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

/-! ## Theorem 6.1, reduced to one named lemma (`approx_step`) -/

/-- The quadratic form of a bi-infinite matrix `q` on finitely supported sequences. -/
def qform (q : ℤ → ℤ → ℝ) (u : ℤ →₀ ℝ) : ℝ := u.sum fun m a => u.sum fun n b => a * q m n * b

/-- `‖u‖²` on finitely supported sequences. -/
def nsq (u : ℤ →₀ ℝ) : ℝ := u.sum fun _ a => a ^ 2

/-- The truncation `Q_N` of `q` to `{-N,…,N}` (the matrix of the restriction of the form to `E_N`). -/
def trunc (q : ℤ → ℤ → ℝ) (N : ℕ) : Matrix (Idx N) (Idx N) ℝ := fun i j => q i.1 j.1

theorem trunc_sub_isTrigForm (q : ℤ → ℤ → ℝ) (a b : ℤ → ℝ) (hdiag : ∀ n, q n n = a n)
    (hoff : ∀ m n, m ≠ n → q m n = (b m - b n) / ((m : ℝ) - (n : ℝ)))
    (ha : ∀ n, a (-n) = a n) (hb : ∀ n, b (-n) = - b n) (N : ℕ) (lam : ℝ) :
    IsTrigForm N (trunc q N - lam • (1 : Matrix (Idx N) (Idx N) ℝ))
      (fun i => a i.1 - lam) (fun i => b i.1) :=
  { diag := fun i => by simp [trunc, hdiag]
    off := fun i j hij => by
      have : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [trunc, hoff _ _ this, Matrix.one_apply_ne hij]
    a_even := fun i => by simp [Idx.neg, ha]
    b_odd := fun i => by simp [Idx.neg, hb] }

open MeasureTheory in
/-- **The approximation step of the proof of Theorem 6.1 (paper §6, Steps 1-7).**  SORRY.

Data: a bi-infinite real matrix `q` of the form of Prop. 4.1/4.2 (`a` even, `b` odd), a unit vector
`g ∈ L²[0,1]` with real even Fourier coefficients `ξ`, a number `lam` and a gap `δ > 0` such that
* (H1) `𝔮 ≥ lam` on finitely supported sequences (lower bounded);
* (H2) `𝔮 ≥ lam + δ` on the finitely supported sequences orthogonal to `ξ` (isolated + simple);
* (H3) there are even finitely supported unit `u` with `‖u - ξ‖ < ε`, `𝔮(u) < lam + ε`
  (trigonometric polynomials form a core, `ξ` is in the form domain).
Conclusion: there are truncation sizes `N_n`, shifts `lam_n` and even vectors `ξ_n` such that
`Q_{N_n} - lam_n` is positive semidefinite with one-dimensional kernel `ℝ ξ_n`, and the Fourier
transforms of the trigonometric polynomials `ξ_n` converge locally uniformly to `ĝ`.

Planned proof (not done): Courant--Fischer for the second eigenvalue of `Q_N` on `E_N` (using H2 on the
codimension-one subspace `E_N ∩ ξ^⊥`), the convex-combination estimate `‖β‖² ≤ ε/δ`, uniqueness of the
even ground state, then `ℓ²` convergence `⟹` `L¹` convergence of the polynomials (Parseval +
Cauchy--Schwarz) `⟹` `tendstoLocallyUniformly_of_L1`. -/
theorem approx_step (q : ℤ → ℤ → ℝ) (a b : ℤ → ℝ) (hdiag : ∀ n, q n n = a n)
    (hoff : ∀ m n, m ≠ n → q m n = (b m - b n) / ((m : ℝ) - (n : ℝ)))
    (ha : ∀ n, a (-n) = a n) (hb : ∀ n, b (-n) = - b n)
    (lam δ : ℝ) (hδ : 0 < δ)
    (g : ℝ → ℂ) (hg2 : MemLp g 2 (volume.restrict (Set.Icc (0:ℝ) 1)))
    (hg1 : ∫ t in (0:ℝ)..1, ‖g t‖ ^ 2 = 1)
    (ξ : ℤ → ℝ) (hξ : ∀ k : ℤ, ∫ t in (0:ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
        = (ξ k : ℂ))
    (hev : ∀ k, ξ (-k) = ξ k)
    (H1 : ∀ u : ℤ →₀ ℝ, lam * nsq u ≤ qform q u)
    (H2 : ∀ u : ℤ →₀ ℝ, (u.sum fun k c => c * ξ k) = 0 → (lam + δ) * nsq u ≤ qform q u)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ u : ℤ →₀ ℝ, (∀ k, u (-k) = u k) ∧ nsq u = 1 ∧
      (u.sum fun k c => (c - ξ k) ^ 2) + (∑' k : ℤ, if k ∈ u.support then 0 else ξ k ^ 2) < ε ^ 2 ∧
      qform q u < lam + ε) :
    ∃ (N : ℕ → ℕ) (lamN : ℕ → ℝ) (ξN : ∀ n, Idx (N n) → ℝ),
      (∀ n, (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)).PosSemidef) ∧
      (∀ n, (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)) *ᵥ ξN n = 0) ∧
      (∀ n, ∀ v : Idx (N n) → ℝ,
        (trunc q (N n) - lamN n • (1 : Matrix (Idx (N n)) (Idx (N n)) ℝ)) *ᵥ v = 0 →
          ∃ c : ℝ, v = c • ξN n) ∧
      (∀ n, ξN n ≠ 0) ∧ (∀ n i, ξN n i.neg = ξN n i) ∧
      TendstoLocallyUniformlyOn (fun n => trigFT (fun i : Idx (N n) => i.1) (ξN n)) (ftOn01 g)
        atTop Set.univ := by
  sorry

open MeasureTheory in
/-- **Theorem 6.1 of Connes--van Suijlekom, reduced to `approx_step`** (the only `sorry`).
Conclusion: every zero of `ĝ(z) = ∫₀¹ g(t) e^{-izt} dt` is real (provided `ĝ ≢ 0` on each half-plane,
which for `g ≠ 0` holds by analyticity and Fourier uniqueness; kept as hypotheses `hU`, `hL`). -/
theorem theorem_6_1 (q : ℤ → ℤ → ℝ) (a b : ℤ → ℝ) (hdiag : ∀ n, q n n = a n)
    (hoff : ∀ m n, m ≠ n → q m n = (b m - b n) / ((m : ℝ) - (n : ℝ)))
    (ha : ∀ n, a (-n) = a n) (hb : ∀ n, b (-n) = - b n)
    (lam δ : ℝ) (hδ : 0 < δ)
    (g : ℝ → ℂ) (hg2 : MemLp g 2 (volume.restrict (Set.Icc (0:ℝ) 1)))
    (hg1 : ∫ t in (0:ℝ)..1, ‖g t‖ ^ 2 = 1)
    (ξ : ℤ → ℝ) (hξ : ∀ k : ℤ, ∫ t in (0:ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
        = (ξ k : ℂ))
    (hev : ∀ k, ξ (-k) = ξ k)
    (H1 : ∀ u : ℤ →₀ ℝ, lam * nsq u ≤ qform q u)
    (H2 : ∀ u : ℤ →₀ ℝ, (u.sum fun k c => c * ξ k) = 0 → (lam + δ) * nsq u ≤ qform q u)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ u : ℤ →₀ ℝ, (∀ k, u (-k) = u k) ∧ nsq u = 1 ∧
      (u.sum fun k c => (c - ξ k) ^ 2) + (∑' k : ℤ, if k ∈ u.support then 0 else ξ k ^ 2) < ε ^ 2 ∧
      qform q u < lam + ε)
    (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftOn01 g z₁ ≠ 0) (hL : ∃ z₁ : ℂ, z₁.im < 0 ∧ ftOn01 g z₁ ≠ 0) :
    ∀ z : ℂ, ftOn01 g z = 0 → z.im = 0 := by
  obtain ⟨N, lamN, ξN, hpsd, hker0, hker, hne, hev', hconv⟩ :=
    approx_step q a b hdiag hoff ha hb lam δ hδ g hg2 hg1 ξ hξ hev H1 H2 H3
  refine limit_real_zeros N ξN (fun n z hz => ?_) (ftOn01 g) (hconv.mono (Set.subset_univ _))
    (hconv.mono (Set.subset_univ _)) hU hL
  exact (theorem_5_6 (N n) _ _ _ (trunc_sub_isTrigForm q a b hdiag hoff ha hb (N n) (lamN n))
    (hpsd n) (ξN n) (hker0 n) (hker n) (hne n) (hev' n)).2 z hz

end ConnesVS
