import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_integrable_mul_cont
import Theorems.Thm_RH_Thesis_Fib_moment_eq_cosh
import Theorems.Thm_RH_Thesis_Fib_poleMoment_eq_moment_one
import Vendor.Nov01.PhotonSplit
import Vendor.Nov01.EvenGround
import Vendor.Nov01.WidenCore
import Theorems.Thm_RH_Thesis_CC_fourier_sq_window
import Theorems.Thm_RH_Thesis_CC_fourier_window
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_Thesis_CC_termK_nonneg

/-!
# Connecting the Weil form to the finite-matrix theorems (connect_weil, 2026-11-01)
Tom: "why not deploy a bunch of sonnets to explore the connection points across 3-4 areas from what we have".

Bridge between `RH.Thesis.weilForm` (the hole `widen_core` is about) and the sealed finite-matrix theorems `photon_split`,
`nonneg_iff_photonFree_and_resolvent`, `simple_even_ground`. Mathlib + sealed modules only; pure trio; nothing is assumed.

* (1) `weilBilin`, `weilForm_eq_weilBilin`; linearity of pole / cosine transform / cross-autocorrelation on level-`y` windows
  from the sealed `integrable_mul_cont`; `gram_transpose` (the Gram matrix is symmetric on even windows).
* (2) `weilForm_combo_all`: `W_x(Σ vᵢφᵢ) = vᵀ A₀ v + 2 (c·v)²`. The arch integrability this needs is *proved*
  (`archWin_all`: `ĝ` is Schwartz so `ĝ² ≲ (1+τ²)⁻¹`, and `|k(τ)| ≤ |k(0)| + C|τ|` from the series `Σ termK`).
* (3) `posSpan_iff_pfMat_and_resolvent`, `posSpan_iff_pfMat_of_R_eq_all` (K4: `R = −1/2`), `pfSpan_iff_pfMat`,
  `pfSpan_iff_index_le_one` (the matrix form of "`A₀` has one negative eigenvalue").
* (4) `widenCore_iff_allSpans_all`, `riemannHypothesis_of_matrices`, `widenCore_of_galerkin_all`, `gram_succ`.
* Parity: `cosTransform_odd`, `poleMoment_window_eq_cosh`. `gram_simple_even_ground`: `simple_even_ground` on a Gram matrix.
See `CONNECTIONS.md` for status and the exact remaining gap. Intake (not built).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators

namespace RH.ConnectWeil
open RH.Thesis

/-- Cross-autocorrelation `A_{g,h}(t) = ∫ g(w) h(w+t) dw`; `crossAutocorr g g = autocorr g`. -/
noncomputable def crossAutocorr (g h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, g w * h (w + t)

/-- The bilinear prime comb `Σ_{n≤x} Λ(n) n^{-1/2} A_{g,h}(log n)`. -/
noncomputable def primeBilin (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * crossAutocorr g h (Real.log (n : ℝ))

/-- The bilinear archimedean integral `∫₀^∞ ĝ(τ) ĥ(τ) k(τ) dτ`. -/
noncomputable def archBilin (g h : ℝ → ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ

/-- The bilinear Weil form: pole term `2 M₀(g) M₀(h)`, arch term `(1/π) ∫ ĝ ĥ k`, prime term with the cross-autocorrelation. -/
noncomputable def weilBilin (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h + (1 / Real.pi) * archBilin g h - 2 * primeBilin x g h

theorem crossAutocorr_self (g : ℝ → ℝ) : crossAutocorr g g = autocorr g := rfl

theorem primeBilin_self (x : ℝ) (g : ℝ → ℝ) : primeBilin x g g = primeComb x g := rfl

theorem archBilin_self (g : ℝ → ℝ) :
    archBilin g g = ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  unfold archBilin
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [sq]

/-- **`weilForm` is the diagonal of `weilBilin`.** Unconditional. -/
theorem weilForm_eq_weilBilin (x : ℝ) (g : ℝ → ℝ) : weilForm x g = weilBilin x g g := by
  unfold weilForm weilBilin
  rw [archBilin_self, primeBilin_self]
  ring

/-! ### Families of windows -/

section Family
variable {ι : Type*} [Fintype ι]

/-- The linear combination `Σ vᵢ φᵢ`. -/
def combo (φ : ι → ℝ → ℝ) (v : ι → ℝ) : ℝ → ℝ := fun w => ∑ i, v i * φ i w

theorem isWindow_combo {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow y (φ i)) (v : ι → ℝ) :
    IsWindow y (combo φ v) where
  smooth := by
    unfold combo
    exact ContDiff.sum fun i _ => contDiff_const.mul (hφ i).smooth
  even := fun w => by simp [combo, (hφ _).even]
  support := fun w hw => by simp [combo, (hφ _).support w hw]

section Integrability
variable {y : ℝ} {g h : ℝ → ℝ}

theorem int_pole (hg : IsWindow y g) : Integrable (fun w => g w * Real.exp (-w / 2)) :=
  RH.Thesis.CC.integrable_mul_cont hg (by fun_prop)

theorem int_cos (hg : IsWindow y g) (τ : ℝ) : Integrable (fun w => g w * Real.cos (τ * w)) :=
  RH.Thesis.CC.integrable_mul_cont hg (by fun_prop)

theorem int_cross (hg : IsWindow y g) (hh : IsWindow y h) (t : ℝ) :
    Integrable (fun w => g w * h (w + t)) :=
  RH.Thesis.CC.integrable_mul_cont hg (hh.smooth.continuous.comp (continuous_id.add continuous_const))

end Integrability

variable {y : ℝ} {φ : ι → ℝ → ℝ}

theorem poleMoment_combo (hφ : ∀ i, IsWindow y (φ i)) (v : ι → ℝ) :
    poleMoment (combo φ v) = ∑ i, v i * poleMoment (φ i) := by
  unfold poleMoment combo
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    simp_rw [mul_assoc]
  · intro i _
    have := (int_pole (hφ i)).const_mul (v i)
    simpa [mul_assoc] using this

theorem cosTransform_combo (hφ : ∀ i, IsWindow y (φ i)) (v : ι → ℝ) (τ : ℝ) :
    cosTransform (combo φ v) τ = ∑ i, v i * cosTransform (φ i) τ := by
  unfold cosTransform combo
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    simp_rw [mul_assoc]
  · intro i _
    have := (int_cos (hφ i) τ).const_mul (v i)
    simpa [mul_assoc] using this

theorem autocorr_combo (hφ : ∀ i, IsWindow y (φ i)) (v : ι → ℝ) (t : ℝ) :
    autocorr (combo φ v) t = ∑ i, ∑ j, v i * v j * crossAutocorr (φ i) (φ j) t := by
  unfold autocorr crossAutocorr combo
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only; ring
    · intro j _
      have := (int_cross (hφ i) (hφ j) t).const_mul (v i * v j)
      refine this.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only; ring
  · intro i _
    refine integrable_finsetSum _ fun j _ => ?_
    have := (int_cross (hφ i) (hφ j) t).const_mul (v i * v j)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only; ring

theorem primeComb_combo (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ) (v : ι → ℝ) :
    primeComb x (combo φ v) = ∑ i, ∑ j, v i * v j * primeBilin x (φ i) (φ j) := by
  unfold primeComb primeBilin
  simp_rw [autocorr_combo hφ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- The arch integrand `ĝᵢ ĝⱼ k` is integrable on `(0,∞)` for all pairs of the family. -/
def ArchInt (φ : ι → ℝ → ℝ) : Prop :=
  ∀ i j, IntegrableOn (fun τ => cosTransform (φ i) τ * cosTransform (φ j) τ * archKernel τ) (Set.Ioi 0)

theorem archEnergy_combo (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (v : ι → ℝ) :
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform (combo φ v) τ ^ 2 * archKernel τ
      = ∑ i, ∑ j, v i * v j * archBilin (φ i) (φ j) := by
  unfold archBilin
  have e : ∀ τ, cosTransform (combo φ v) τ ^ 2 * archKernel τ =
      ∑ i, ∑ j, v i * v j * (cosTransform (φ i) τ * cosTransform (φ j) τ * archKernel τ) := by
    intro τ
    rw [cosTransform_combo hφ, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
    · intro j _; exact (hA i j).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (hA i j).const_mul _

/-- The Gram matrix of the arch-plus-prime part `A₀`: `A₀ᵢⱼ = (1/π) ∫ ĝᵢĝⱼk − 2 Σ_{n≤x} Λ(n)n^{-1/2} A_{φᵢ,φⱼ}(log n)`. -/
noncomputable def gram (x : ℝ) (φ : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  fun i j => (1 / Real.pi) * archBilin (φ i) (φ j) - 2 * primeBilin x (φ i) (φ j)

/-- The pole vector `cᵢ = M₀(φᵢ)`. -/
noncomputable def poleVec (φ : ι → ℝ → ℝ) : ι → ℝ := fun i => poleMoment (φ i)

theorem poleMoment_combo' (hφ : ∀ i, IsWindow y (φ i)) (v : ι → ℝ) :
    poleMoment (combo φ v) = poleVec φ ⬝ᵥ v := by
  rw [poleMoment_combo hφ, dotProduct_comm]; rfl

/-- **(2) The quadratic-form identity.** `W_x(Σ vᵢφᵢ) = vᵀ A₀ v + 2 (c·v)²`. -/
theorem weilForm_combo (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ) (v : ι → ℝ) :
    weilForm x (combo φ v) = v ⬝ᵥ (gram x φ *ᵥ v) + 2 * (poleVec φ ⬝ᵥ v) ^ 2 := by
  unfold weilForm
  rw [poleMoment_combo' hφ, archEnergy_combo hφ hA, primeComb_combo hφ]
  have : v ⬝ᵥ (gram x φ *ᵥ v) = ∑ i, ∑ j, v i * v j * ((1 / Real.pi) * archBilin (φ i) (φ j) - 2 * primeBilin x (φ i) (φ j)) := by
    simp only [dotProduct, mulVec, gram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  have h2 : ∑ i, ∑ j, v i * v j * ((1 / Real.pi) * archBilin (φ i) (φ j) - 2 * primeBilin x (φ i) (φ j))
      = (1 / Real.pi) * ∑ i, ∑ j, v i * v j * archBilin (φ i) (φ j)
        - 2 * ∑ i, ∑ j, v i * v j * primeBilin x (φ i) (φ j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]; ring

end Family

/-! ### Symmetry of the Gram matrix (even windows) -/

theorem crossAutocorr_comm {g h : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) (hh : ∀ w, h (-w) = h w) (t : ℝ) :
    crossAutocorr g h t = crossAutocorr h g t := by
  unfold crossAutocorr
  have h1 : ∫ w, h w * g (w + t) = ∫ u, h (u - t) * g u := by
    have := integral_add_right_eq_self (μ := volume) (fun u => h (u - t) * g u) t
    simpa using this
  have h2 : ∫ u, g u * h (u + t) = ∫ u, g u * h (u - t) := by
    rw [← integral_neg_eq_self (fun u => g u * h (u - t)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    have : -u - t = -(u + t) := by ring
    rw [this, hh, hg]
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only; ring

section Family2
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}

theorem gram_transpose (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ) : (gram x φ)ᵀ = gram x φ := by
  ext i j
  simp only [transpose_apply, gram]
  have ha : archBilin (φ j) (φ i) = archBilin (φ i) (φ j) := by
    unfold archBilin
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only; ring
  have hp : primeBilin x (φ j) (φ i) = primeBilin x (φ i) (φ j) := by
    unfold primeBilin
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [crossAutocorr_comm (hφ j).even (hφ i).even]
  rw [ha, hp]

/-! ### Positivity on the span: photon-free, resolvent, index -/

/-- Photon-free positivity of `weilForm x` on the span of `φ` (the finite-span form of `PFLevel`). -/
def PFSpan (x : ℝ) (φ : ι → ℝ → ℝ) : Prop :=
  ∀ v : ι → ℝ, poleMoment (combo φ v) = 0 → 0 ≤ weilForm x (combo φ v)

/-- Full positivity of `weilForm x` on the span of `φ`. -/
def PosSpan (x : ℝ) (φ : ι → ℝ → ℝ) : Prop := ∀ v : ι → ℝ, 0 ≤ weilForm x (combo φ v)

/-- The matrix condition: `A₀` is non-negative on `c^⊥`. -/
def PFMat (x : ℝ) (φ : ι → ℝ → ℝ) : Prop :=
  ∀ w : ι → ℝ, poleVec φ ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (gram x φ *ᵥ w)

theorem pfSpan_iff_pfMat (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ) :
    PFSpan x φ ↔ PFMat x φ := by
  constructor
  · intro h w hw
    have := h w (by rw [poleMoment_combo' hφ]; exact hw)
    rw [weilForm_combo hφ hA, hw] at this
    simpa using this
  · intro h v hv
    rw [poleMoment_combo' hφ] at hv
    rw [weilForm_combo hφ hA, hv]
    simpa using h v hv

/-- **(3) Photon split on a span.** If `x₀` solves `A₀ x₀ = c` with `R = c·x₀ ≠ 0`, then full positivity of the Weil form
on `span φ` is photon-free positivity plus the single resolvent sign `0 ≤ R(1 + 2R)`. -/
theorem posSpan_iff_pfMat_and_resolvent (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ)
    (x₀ : ι → ℝ) (hx : gram x φ *ᵥ x₀ = poleVec φ) (hR : poleVec φ ⬝ᵥ x₀ ≠ 0) :
    PosSpan x φ ↔ PFMat x φ ∧ 0 ≤ (poleVec φ ⬝ᵥ x₀) * (1 + 2 * (poleVec φ ⬝ᵥ x₀)) := by
  have key := RH.Thesis.PhotonSplit.nonneg_iff_photonFree_and_resolvent_vendored (gram x φ)
    (gram_transpose hφ x) (poleVec φ) x₀ hx hR 2
  unfold PosSpan PFMat
  simp_rw [weilForm_combo hφ hA]
  exact key

/-- **K4 (the receipt's form).** If `R = c·x₀ = −1/2`, the resolvent half is an equality and so free:
positivity of the Weil form on the span is exactly photon-free positivity of `A₀`. -/
theorem posSpan_iff_pfMat_of_R_eq (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ)
    (x₀ : ι → ℝ) (hx : gram x φ *ᵥ x₀ = poleVec φ) (hR : poleVec φ ⬝ᵥ x₀ = -1 / 2) :
    PosSpan x φ ↔ PFMat x φ := by
  rw [posSpan_iff_pfMat_and_resolvent hφ hA x x₀ hx (by rw [hR]; norm_num), hR]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by norm_num⟩

/-- Pure matrix lemma: given `A x₀ = c` with `R = c·x₀ < 0`, photon-free positivity is exactly
"`A` has no two-dimensional negative subspace" (index at most one). -/
theorem pf_iff_index_le_one {κ : Type*} [Fintype κ] (A : Matrix κ κ ℝ) (hsym : Aᵀ = A) (c x₀ : κ → ℝ)
    (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0) :
    (∀ w, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A *ᵥ w)) ↔
      ∀ u w : κ → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (a • u + b • w) ⬝ᵥ (A *ᵥ (a • u + b • w)) := by
  constructor
  · intro h u w
    by_cases hz : c ⬝ᵥ w = 0 ∧ c ⬝ᵥ u = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by
        simpa using h u hz.2⟩
    · refine ⟨c ⬝ᵥ w, -(c ⬝ᵥ u), ?_, h _ ?_⟩
      · by_contra hc; push Not at hc; exact hz ⟨hc.1, by linarith [hc.2]⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  · intro h w hw
    by_contra hneg
    push Not at hneg
    obtain ⟨a, b, hab, hq⟩ := h x₀ w
    have hbw : c ⬝ᵥ (b • w) = 0 := by simp [dotProduct_smul, hw]
    have e := RH.Thesis.PhotonSplit.photon_split_vendored A hsym c x₀ hx 0 a (b • w) hbw
    simp only [zero_mul, add_zero, mul_one, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e
    have hqq : (a • x₀ + b • w) ⬝ᵥ (A *ᵥ (a • x₀ + b • w)) = a ^ 2 * (c ⬝ᵥ x₀) + b ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
      rw [e]; ring
    rw [hqq] at hq
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]

end Family2

/-! ### Level independence on level-`n+1` windows, and the global statements -/

/-- A cross-autocorrelation of two level-`y` windows vanishes at the endpoint `log y`. -/
theorem crossAutocorr_endpoint_zero {y : ℝ} (hy : 1 < y) {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) :
    crossAutocorr g h (Real.log y) = 0 := by
  unfold crossAutocorr
  apply integral_eq_zero_of_ae
  have hne : ∀ᵐ w : ℝ ∂volume, w ≠ -(Real.log y / 2) := by
    have : (volume : Measure ℝ) {w : ℝ | w = -(Real.log y / 2)} = 0 := by simp
    simp [ae_iff]
  filter_upwards [hne] with w hw
  have hlog : 0 < Real.log y := Real.log_pos hy
  by_cases h1 : Real.log y / 2 < |w|
  · simp [hg.support w h1]
  · have h2 : |w| ≤ Real.log y / 2 := not_lt.mp h1
    have h3 : Real.log y / 2 < |w + Real.log y| := by
      rcases abs_le.mp h2 with ⟨a, b⟩
      have : -(Real.log y / 2) < w := lt_of_le_of_ne a (Ne.symm hw)
      rw [abs_of_pos (by linarith)]
      linarith
    simp [hh.support _ h3]

theorem primeBilin_succ {n : ℕ} (hn : 1 ≤ n) {g h : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hh : IsWindow ((n : ℝ) + 1) h) : primeBilin ((n : ℝ) + 1) g h = primeBilin (n : ℝ) g h := by
  have hy : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hz := crossAutocorr_endpoint_zero hy hg hh
  unfold primeBilin
  have e1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
    have := Nat.floor_natCast (R := ℝ) (n + 1)
    simpa using this
  have e2 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [e1, e2, Finset.sum_Icc_succ_top (by omega)]
  have : crossAutocorr g h (Real.log ((n + 1 : ℕ) : ℝ)) = 0 := by simpa using hz
  rw [this]; simp

section Family3
variable {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ}

/-- The Gram matrix of a family of level-`n+1` windows does not change from level `n` to level `n+1`. -/
theorem gram_succ {n : ℕ} (hn : 1 ≤ n) (hφ : ∀ i, IsWindow ((n : ℝ) + 1) (φ i)) :
    gram ((n : ℝ) + 1) φ = gram (n : ℝ) φ := by
  ext i j
  simp only [gram, primeBilin_succ hn (hφ i) (hφ j)]

theorem pfMat_succ_iff {n : ℕ} (hn : 1 ≤ n) (hφ : ∀ i, IsWindow ((n : ℝ) + 1) (φ i)) :
    PFMat ((n : ℝ) + 1) φ ↔ PFMat (n : ℝ) φ := by
  unfold PFMat; rw [gram_succ hn hφ]

end Family3

/-- The arch integrand `ĝ² k` is integrable on `(0,∞)` for every level-`y` window (discharged in `ArchInt.lean`). -/
def ArchWin (y : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow y g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0)

theorem isWindow_add {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) :
    IsWindow y (fun w => g w + h w) where
  smooth := hg.smooth.add hh.smooth
  even := fun w => by simp [hg.even, hh.even]
  support := fun w hw => by simp [hg.support w hw, hh.support w hw]

theorem cosTransform_add {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (τ : ℝ) :
    cosTransform (fun w => g w + h w) τ = cosTransform g τ + cosTransform h τ := by
  unfold cosTransform
  simp_rw [add_mul]
  exact integral_add (int_cos hg τ) (int_cos hh τ)

/-- Polarisation: the single-window integrability `ArchWin` gives `ArchInt` for every finite family. -/
theorem archInt_of_archWin {ι : Type*} {y : ℝ} (hW : ArchWin y) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) : ArchInt φ := by
  intro i j
  have h1 := hW _ (isWindow_add (hφ i) (hφ j))
  have h2 := hW _ (hφ i)
  have h3 := hW _ (hφ j)
  have := ((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)
  refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only [Pi.sub_apply, cosTransform_add (hφ i) (hφ j)]
  ring

/-- Photon-free positivity of the Weil form at level `n`, on windows of level `n+1` (the sealed `widen_core` at `n`). -/
def WidenCore (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g

/-- **(4) `widen_core` at `n` is exactly the family of finite matrix conditions.** -/
theorem widenCore_iff_allSpans {n : ℕ} (hW : ArchWin ((n : ℝ) + 1)) :
    WidenCore n ↔ ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, IsWindow ((n : ℝ) + 1) (φ i)) → PFMat (n : ℝ) φ := by
  constructor
  · intro H N φ hφ
    rw [← pfSpan_iff_pfMat hφ (archInt_of_archWin hW hφ)]
    intro v hv
    exact H _ (isWindow_combo hφ v) hv
  · intro H g hg hM
    have hφ : ∀ _ : Fin 1, IsWindow ((n : ℝ) + 1) g := fun _ => hg
    have h1 := H 1 (fun _ => g) hφ
    rw [← pfSpan_iff_pfMat hφ (archInt_of_archWin hW hφ)] at h1
    have hc : combo (fun _ : Fin 1 => g) (fun _ => 1) = g := by
      funext w; simp [combo]
    have := h1 (fun _ => 1) (by rw [hc]; exact hM)
    rwa [hc] at this

/-- RH from the family of matrix conditions (plus `ArchWin`), through the sealed `riemannHypothesis_of_widen_core_vendored`. -/
theorem riemannHypothesis_of_allSpans
    (hW : ∀ n : ℕ, 2 ≤ n → ArchWin ((n : ℝ) + 1))
    (hmat : ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, IsWindow ((n : ℝ) + 1) (φ i)) →
      PFMat (n : ℝ) φ) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core_vendored fun n hn _ =>
    (widenCore_iff_allSpans (hW n hn)).2 (hmat n hn)

/-- **The Galerkin closure.** A fixed sequence of level-`n+1` windows whose truncated matrices are all photon-free
non-negative, and whose pole-free combinations approximate every pole-free window in `weilForm`-value, give `widen_core`
at `n`. The two hypotheses `hmat` and `hdense` are exactly what is not proved here. -/
theorem widenCore_of_galerkin {n : ℕ} (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, IsWindow ((n : ℝ) + 1) (φ k))
    (hW : ArchWin ((n : ℝ) + 1))
    (hmat : ∀ N : ℕ, PFMat (n : ℝ) (fun i : Fin N => φ i))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => φ i) (v k)) = 0) ∧
        Filter.Tendsto (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => φ i) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    WidenCore n := by
  intro g hg hM
  obtain ⟨N, v, hv0, hlim⟩ := hdense g hg hM
  refine ge_of_tendsto' hlim fun k => ?_
  have hφk : ∀ i : Fin (N k), IsWindow ((n : ℝ) + 1) (φ i) := fun i => hφ i
  exact (pfSpan_iff_pfMat hφk (archInt_of_archWin hW hφk) (n : ℝ)).2 (hmat (N k)) (v k) (hv0 k)

/-! ### Parity -/

/-- The cosine transform of an odd function vanishes: the arch term sees only the flip-even sector. -/
theorem cosTransform_odd {g : ℝ → ℝ} (hg : ∀ w, g (-w) = -g w) (τ : ℝ) : cosTransform g τ = 0 := by
  unfold cosTransform
  have h := integral_neg_eq_self (fun w => g w * Real.cos (τ * w)) volume
  have h2 : ∫ w, g (-w) * Real.cos (τ * -w) = -∫ w, g w * Real.cos (τ * w) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hg, mul_neg, Real.cos_neg, neg_mul]
  linarith

/-- For a window the pole moment is a `cosh`-average: the flip-odd part `sinh` of the pole vector `e^{-w/2}` drops out. -/
theorem poleMoment_window_eq_cosh {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    poleMoment g = ∫ w, g w * Real.cosh (w / 2) := by
  have := RH.Thesis.Fib.moment_eq_cosh hg 1
  have h2 := RH.Thesis.Fib.poleMoment_eq_moment_one g
  simpa [h2] using this

/-! ### The Z-matrix instance of the sealed even ground state -/

/-- `simple_even_ground` applied to the Gram matrix of a family, *if* that Gram matrix is an irreducible Z-matrix
with the flip symmetry (a hypothesis a smooth-window basis does not satisfy; a pointwise basis does). -/
theorem gram_simple_even_ground {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ)
    (hoff : ∀ i j, i ≠ j → gram x φ i j ≤ 0)
    (hirr : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, gram x φ i j < 0)
    (σ : Equiv.Perm ι) (hσ : ∀ i, σ (σ i) = i) (hA : ∀ i j, gram x φ (σ i) (σ j) = gram x φ i j)
    (lam : ℝ) (hmin : ∀ w : ι → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (gram x φ *ᵥ w))
    {v : ι → ℝ} (hv0 : v ≠ 0) (hv : v ⬝ᵥ (gram x φ *ᵥ v) = lam * (v ⬝ᵥ v)) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ i, u (σ i) = u i) ∧ u ⬝ᵥ (gram x φ *ᵥ u) = lam * (u ⬝ᵥ u) ∧
      ∀ v' : ι → ℝ, v' ⬝ᵥ (gram x φ *ᵥ v') = lam * (v' ⬝ᵥ v') → ∃ c : ℝ, v' = c • u :=
  RH.Thesis.EvenGround.simple_even_ground_vendored (gram x φ) (gram_transpose hφ x) hoff hirr σ hσ hA lam hmin hv0 hv

/-! ### Discharging the arch integrability -/

theorem cosTransform_decay {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ, |cosTransform g τ| * (1 + τ ^ 2 / (4 * Real.pi ^ 2)) ≤ C := by
  obtain ⟨S, hS⟩ := (RH.Thesis.CC.fourier_sq_window hg).1
  obtain ⟨C0, hC0, h0⟩ := (𝓕 S).decay 0 0
  obtain ⟨C2, hC2, h2⟩ := (𝓕 S).decay 2 0
  refine ⟨C0 + C2, by positivity, fun τ => ?_⟩
  have hπ : 0 < Real.pi := Real.pi_pos
  set ξ := τ / (2 * Real.pi) with hξ
  have hτ : 2 * Real.pi * ξ = τ := by rw [hξ]; field_simp
  have hF : ((𝓕 S : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ = ((cosTransform g τ : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe, hS]
    rw [RH.Thesis.CC.fourier_window hg ξ, hτ]
  have a0 := h0 ξ
  have a2 := h2 ξ
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, hF, Complex.norm_real, Real.norm_eq_abs] at a0 a2
  have : τ ^ 2 / (4 * Real.pi ^ 2) = ξ ^ 2 := by rw [hξ]; field_simp; ring
  rw [this]
  have e : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
  rw [e] at a2
  nlinarith [abs_nonneg (cosTransform g τ)]


theorem termK_le (n : ℕ) (τ : ℝ) : RH.Thesis.CC.termK n τ ≤ |τ| * (4 / ((n : ℝ) + 1) ^ 2) := by
  unfold RH.Thesis.CC.termK
  have ha : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  set a : ℝ := (n : ℝ) + 1 / 4 with hadef
  have e : 1 / a - a / (a ^ 2 + (τ / 2) ^ 2) = (τ / 2) ^ 2 / (a * (a ^ 2 + (τ / 2) ^ 2)) := by
    field_simp; ring
  rw [e]
  have hb : (n : ℝ) + 1 ≤ 4 * a := by rw [hadef]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hd : 0 < a * (a ^ 2 + (τ / 2) ^ 2) := by positivity
  rw [div_le_iff₀ hd]
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h4 : 1 / (4 * a ^ 2) ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hb, h1]
  have hu : (τ / 2) ^ 2 = (|τ| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  have h5 : (τ / 2) ^ 2 ≤ |τ| * (1 / (4 * a ^ 2)) * (a * (a ^ 2 + (τ / 2) ^ 2)) := by
    rw [hu]
    have : |τ| * (1 / (4 * a ^ 2)) * (a * (a ^ 2 + (|τ| / 2) ^ 2)) - (|τ| / 2) ^ 2
        = |τ| * (a - |τ| / 2) ^ 2 / (4 * a) := by field_simp; ring
    have h6 : 0 ≤ |τ| * (a - |τ| / 2) ^ 2 / (4 * a) := by positivity
    linarith
  calc (τ / 2) ^ 2 ≤ |τ| * (1 / (4 * a ^ 2)) * (a * (a ^ 2 + (τ / 2) ^ 2)) := h5
    _ ≤ |τ| * (4 / ((n : ℝ) + 1) ^ 2) * (a * (a ^ 2 + (τ / 2) ^ 2)) := by
        gcongr


theorem archKernel_sub_le (τ : ℝ) :
    0 ≤ archKernel τ - archKernel 0 ∧ archKernel τ - archKernel 0 ≤ |τ| * ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2 := by
  have hs : Summable (fun n : ℕ => 4 / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (one_lt_two))
      simpa using this
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h1.mul_left 4
  have hk := RH.Thesis.CC.hasSum_termK τ
  refine ⟨hk.nonneg fun n => RH.Thesis.CC.termK_nonneg n τ, ?_⟩
  exact hasSum_le (fun n => termK_le n τ) hk (hs.hasSum.mul_left |τ|)

theorem archKernel_abs_le (τ : ℝ) :
    |archKernel τ| ≤ |archKernel 0| + (∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2) * |τ| := by
  obtain ⟨h1, h2⟩ := archKernel_sub_le τ
  have : archKernel τ ≤ archKernel 0 + |τ| * ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2 := by linarith
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg (archKernel 0), le_abs_self (archKernel 0), neg_abs_le (archKernel 0),
    mul_comm |τ| (∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2)]

theorem archKernel_measurable : Measurable archKernel := by
  have hm : Measurable (fun τ => archKernel τ - archKernel 0) := by
    refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) (τ : ℝ) => ∑ n ∈ Finset.range N, RH.Thesis.CC.termK n τ)
      (fun N => ?_) (tendsto_pi_nhds.2 fun τ => (RH.Thesis.CC.hasSum_termK τ).tendsto_sum_nat)
    refine Finset.measurable_sum _ fun n _ => ?_
    unfold RH.Thesis.CC.termK
    fun_prop
  simpa using hm.add_const (archKernel 0)

theorem cosTransform_continuous {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : Continuous (cosTransform g) := by
  obtain ⟨S, hS⟩ := (RH.Thesis.CC.fourier_sq_window hg).1
  have hπ : 0 < Real.pi := Real.pi_pos
  have : cosTransform g = fun τ => (((𝓕 S : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (τ / (2 * Real.pi))).re := by
    funext τ
    have hτ : 2 * Real.pi * (τ / (2 * Real.pi)) = τ := by field_simp
    have hF : ((𝓕 S : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (τ / (2 * Real.pi)) = ((cosTransform g τ : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, hS]
      rw [RH.Thesis.CC.fourier_window hg (τ / (2 * Real.pi)), hτ]
    rw [hF]; simp
  rw [this]
  exact Complex.continuous_re.comp ((𝓕 S : 𝓢(ℝ, ℂ)).continuous.comp (continuous_id.div_const _))

theorem key_ineq {a C u K1 kk τ : ℝ} (hτ : 0 < τ) (ha : 1 ≤ a) (hu0 : 0 ≤ u)
    (hu : u * (1 + τ ^ 2 / a) ≤ C) (hK1 : 0 ≤ K1) (hkk : kk ≤ K1 * (1 + τ)) :
    u ^ 2 * kk ≤ (C ^ 2 * K1 * (1 + a / 4) * a) * (1 + τ ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  set s : ℝ := 1 + τ ^ 2 / a with hs
  have h2 : 0 ≤ τ ^ 2 / a := by positivity
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hM : 1 + τ ≤ (1 + a / 4) * s := by
    have h1 : τ ≤ τ ^ 2 / a + a / 4 := by
      have e : τ ^ 2 / a + a / 4 - τ = (τ - a / 2) ^ 2 / a := by field_simp; ring
      have : 0 ≤ (τ - a / 2) ^ 2 / a := by positivity
      linarith
    rw [hs]; nlinarith [h2, ha]
  have hs2 : 1 + τ ^ 2 ≤ a * s := by
    have : a * s = a + τ ^ 2 := by rw [hs]; field_simp
    rw [this]; linarith
  have hus : (u * s) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have h3 : kk * (1 + τ ^ 2) ≤ (K1 * ((1 + a / 4) * s)) * (a * s) := by
    apply mul_le_mul _ hs2 (by positivity) (by positivity)
    exact hkk.trans (mul_le_mul_of_nonneg_left hM hK1)
  have h4 : u ^ 2 * kk * (1 + τ ^ 2) ≤ C ^ 2 * K1 * (1 + a / 4) * a := by
    calc u ^ 2 * kk * (1 + τ ^ 2) = u ^ 2 * (kk * (1 + τ ^ 2)) := by ring
      _ ≤ u ^ 2 * ((K1 * ((1 + a / 4) * s)) * (a * s)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (K1 * (1 + a / 4) * a) * (u * s) ^ 2 := by ring
      _ ≤ (K1 * (1 + a / 4) * a) * C ^ 2 := mul_le_mul_of_nonneg_left hus (by positivity)
      _ = C ^ 2 * K1 * (1 + a / 4) * a := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h4

/-- **The arch integrand is integrable for every window.** `ĝ` decays like `(1+τ²)⁻¹` (it is the Fourier transform of a
Schwartz function), `k` grows at most linearly (from the series `Σ termK`), and `(1+τ²)⁻¹` is integrable. -/
theorem archWin_all (y : ℝ) : ArchWin y := by
  intro g hg
  obtain ⟨C, hCpos, hC⟩ := cosTransform_decay hg
  have hπ : 0 < Real.pi := Real.pi_pos
  set Ck : ℝ := ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2 with hCk
  have hCk0 : 0 ≤ Ck := tsum_nonneg fun n => by positivity
  set K1 : ℝ := |archKernel 0| + Ck with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set K : ℝ := C ^ 2 * K1 * (1 + (4 * Real.pi ^ 2) / 4) * (4 * Real.pi ^ 2) with hK
  have hmeas : AEStronglyMeasurable (fun τ => cosTransform g τ ^ 2 * archKernel τ) volume := by
    have := ((cosTransform_continuous hg).pow 2).measurable.mul archKernel_measurable
    exact this.aestronglyMeasurable
  have hint : IntegrableOn (fun τ : ℝ => K * (1 + τ ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul K).integrableOn
  refine Integrable.mono' hint hmeas.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
  have hτ' : 0 < τ := hτ
  have habs : |archKernel τ| ≤ K1 * (1 + τ) := by
    have := archKernel_abs_le τ
    rw [abs_of_pos hτ'] at this
    rw [hK1]; nlinarith [abs_nonneg (archKernel 0)]
  have h4π : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have key := key_ineq (a := 4 * Real.pi ^ 2) hτ' h4π (abs_nonneg (cosTransform g τ)) (hC τ) hK10
    habs
  rw [sq_abs] at key
  rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs, hK]
  exact key



/-! ### Unconditional versions: the arch integrability is a theorem -/

theorem archInt_all {ι : Type*} {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow y (φ i)) : ArchInt φ :=
  archInt_of_archWin (archWin_all y) hφ

/-- **(2) unconditional.** `W_x(Σ vᵢφᵢ) = vᵀ A₀ v + 2 (c·v)²` for every finite family of level-`y` windows. -/
theorem weilForm_combo_all {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow y (φ i))
    (x : ℝ) (v : ι → ℝ) :
    weilForm x (combo φ v) = v ⬝ᵥ (gram x φ *ᵥ v) + 2 * (poleVec φ ⬝ᵥ v) ^ 2 :=
  weilForm_combo hφ (archInt_all hφ) x v

/-- **(4) unconditional.** `widen_core` at `n` is exactly: for every finite family of level-`n+1` windows,
`A₀` is non-negative on `c^⊥`. -/
theorem widenCore_iff_allSpans_all (n : ℕ) :
    WidenCore n ↔ ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, IsWindow ((n : ℝ) + 1) (φ i)) → PFMat (n : ℝ) φ :=
  widenCore_iff_allSpans (archWin_all _)

/-- **RH from the matrix conditions**, with no analytic hypothesis left: if for every `n ≥ 2` and every finite family of
level-`n+1` windows the Gram matrix `A₀` is non-negative on `c^⊥`, then `RiemannHypothesis`. -/
theorem riemannHypothesis_of_matrices
    (hmat : ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, IsWindow ((n : ℝ) + 1) (φ i)) →
      PFMat (n : ℝ) φ) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_allSpans (fun _ _ => archWin_all _) hmat

/-- The Galerkin closure with no analytic hypothesis on integrability. -/
theorem widenCore_of_galerkin_all {n : ℕ} (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, IsWindow ((n : ℝ) + 1) (φ k))
    (hmat : ∀ N : ℕ, PFMat (n : ℝ) (fun i : Fin N => φ i))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => φ i) (v k)) = 0) ∧
        Filter.Tendsto (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => φ i) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    WidenCore n :=
  widenCore_of_galerkin φ hφ (archWin_all _) hmat hdense

/-- K4, unconditional: with `R = c·x₀ = −1/2` positivity on the span is exactly photon-free positivity. -/
theorem posSpan_iff_pfMat_of_R_eq_all {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ) (x₀ : ι → ℝ) (hx : gram x φ *ᵥ x₀ = poleVec φ)
    (hR : poleVec φ ⬝ᵥ x₀ = -1 / 2) : PosSpan x φ ↔ PFMat x φ :=
  posSpan_iff_pfMat_of_R_eq hφ (archInt_all hφ) x x₀ hx hR

/-- With `R < 0` (as in the receipt, `R = −1/2`), photon-free positivity of the Weil form on the span is exactly
"`A₀` has no two-dimensional negative subspace" (the matrix form of `μ₁(A₀) ≥ 0`). -/
theorem pfSpan_iff_index_le_one {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ) (x₀ : ι → ℝ) (hx : gram x φ *ᵥ x₀ = poleVec φ)
    (hR : poleVec φ ⬝ᵥ x₀ < 0) :
    PFSpan x φ ↔ ∀ u w : ι → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (gram x φ *ᵥ (a • u + b • w)) := by
  rw [pfSpan_iff_pfMat hφ (archInt_all hφ)]
  exact pf_iff_index_le_one (gram x φ) (gram_transpose hφ x) (poleVec φ) x₀ hx hR

end RH.ConnectWeil
