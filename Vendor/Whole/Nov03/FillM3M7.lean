-- VENDORED from intake/raw/plans_2026-11-03/fill/FillM3M7.lean@69f6bb62 (whole file, sealed as it is; source sha256 60672141f420eb4f6b688152f1d6a838598009e0efa1b57c73f21f2b0213c6e4): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Hub
import Definitions.Def_RH_NaturalHodge
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_NaturalHodge_isWindow_heckeW
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all
import Theorems.Thm_RH_ConnectWeil_weilForm_eq_weilBilin
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_P2M_ConnesRZFrontier_weilPositive_iff_mathlib_RH
import Theorems.Thm_RH_BerryKeating_Heisenberg_archKernel_mono
import Theorems.Thm_RH_FreeItems_archIntegrable_of_isTest
import Theorems.Thm_RH_FreeItems_isTest_conv
import Theorems.Thm_RH_FreeItems_cosTransform_decay
import Theorems.Thm_RH_FreeItems_integrable_of_bounds
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Theorems.Thm_RH_WeilParity_conv_continuous
import Theorems.Thm_RH_WeilParity_conv_hasCompactSupport
import Vendor.Nov01.ConnectWeil
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs

/-!
# Fill M3 and M7 (2026-11-03)
Intake (not built). See `NOTES.md` next to this file.
-/

open MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace RH.Plans.FillM3M7

open RH.Thesis RH.NaturalHodge RH.ConnectWeil

/-! ## Part 1. Elementary facts on windows -/

theorem win_cont {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Continuous g := hg.smooth.continuous

theorem win_cs {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g :=
  RH.Thesis.CC.window_hasCompactSupport hg

theorem integrable_cs {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (hs : HasCompactSupport f) :
    Integrable (fun w => f w * h w) :=
  (hf.mul hh).integrable_of_hasCompactSupport hs.mul_right


/-! ## Part 2. M7: Hecke self-adjointness of the Weil form -/

section M7

/-- `∫ F (w + a) = ∫ F w`. -/
theorem shift_int (F : ℝ → ℝ) (a : ℝ) : ∫ w, F (w + a) = ∫ w, F w :=
  integral_add_right_eq_self F a

/-- The cross-autocorrelation of the Hecke translate in the first slot:
`A_{T_p f, h}(t) = √p (A_{f,h}(t − log p) + A_{f,h}(t + log p))`. -/
theorem crossAutocorr_heckeW_left {f h : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hh : Continuous h) (p : ℕ) (t : ℝ) :
    crossAutocorr (heckeW p f) h t
      = Real.sqrt p * (crossAutocorr f h (t - Real.log p) + crossAutocorr f h (t + Real.log p)) := by
  have hint : ∀ a : ℝ, Integrable (fun w => f w * h (w + a)) := fun a =>
    integrable_cs hf (hh.comp (continuous_id.add continuous_const)) hfs
  have hint' : ∀ a : ℝ, Integrable (fun w => f (w + a) * h (w + t)) := fun a => by
    have := (hint (t - a)).comp_add_right a
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    ring_nf
  have e1 : ∀ a : ℝ, ∫ w, f (w + a) * h (w + t) = crossAutocorr f h (t - a) := by
    intro a
    unfold crossAutocorr
    rw [← shift_int (fun w => f w * h (w + (t - a))) a]
    congr 1; funext w; congr 2; ring
  unfold crossAutocorr at *
  simp only [heckeW]
  have : ∀ w, Real.sqrt p * (f (w + Real.log p) + f (w - Real.log p)) * h (w + t)
      = Real.sqrt p * (f (w + Real.log p) * h (w + t) + f (w + -Real.log p) * h (w + t)) := fun w => by
    rw [← sub_eq_add_neg]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_add (hint' _) (hint' _), e1, e1]
  simp only [sub_neg_eq_add]



/-- The cross-autocorrelation of the Hecke translate in the second slot:
`A_{f, T_p h}(t) = √p (A_{f,h}(t + log p) + A_{f,h}(t − log p))`. -/
theorem crossAutocorr_heckeW_right {f h : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hh : Continuous h) (p : ℕ) (t : ℝ) :
    crossAutocorr f (heckeW p h) t
      = Real.sqrt p * (crossAutocorr f h (t + Real.log p) + crossAutocorr f h (t - Real.log p)) := by
  have hint : ∀ a : ℝ, Integrable (fun w => f w * h (w + a)) := fun a =>
    integrable_cs hf (hh.comp (continuous_id.add continuous_const)) hfs
  unfold crossAutocorr at *
  simp only [heckeW]
  have : ∀ w, f w * (Real.sqrt p * (h (w + t + Real.log p) + h (w + t - Real.log p)))
      = Real.sqrt p * (f w * h (w + (t + Real.log p)) + f w * h (w + (t - Real.log p))) := fun w => by
    rw [show w + t + Real.log p = w + (t + Real.log p) by ring,
      show w + t - Real.log p = w + (t - Real.log p) by ring]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_add (hint _) (hint _)]

/-- **Prime comb is Hecke-symmetric** (the translation invariance of the autocorrelation):
`A_{T_p f, h} = A_{f, T_p h}` pointwise. -/
theorem crossAutocorr_heckeW_symm {f h : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hh : Continuous h) (p : ℕ) (t : ℝ) :
    crossAutocorr (heckeW p f) h t = crossAutocorr f (heckeW p h) t := by
  rw [crossAutocorr_heckeW_left hf hfs hh, crossAutocorr_heckeW_right hf hfs hh, add_comm]

theorem primeBilin_heckeW_symm {f h : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hh : Continuous h) (p : ℕ) (x : ℝ) :
    primeBilin x (heckeW p f) h = primeBilin x f (heckeW p h) := by
  unfold primeBilin
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [crossAutocorr_heckeW_symm hf hfs hh]

/-- The cosine transform of the Hecke translate is a Fourier multiplier: `T̂_p f(τ) = 2 √p cos(τ log p) f̂(τ)`. -/
theorem cosTransform_heckeW {f : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) (p : ℕ) (τ : ℝ) :
    cosTransform (heckeW p f) τ = 2 * Real.sqrt p * Real.cos (τ * Real.log p) * cosTransform f τ := by
  have hint : ∀ a : ℝ, Integrable (fun w => f w * Real.cos (τ * (w + a))) := fun a =>
    integrable_cs hf (by fun_prop) hfs
  have hint' : ∀ a : ℝ, Integrable (fun w => f (w + a) * Real.cos (τ * w)) := fun a => by
    have := (hint (-a)).comp_add_right a
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    ring_nf
  have e1 : ∀ a : ℝ, ∫ w, f (w + a) * Real.cos (τ * w) = ∫ w, f w * Real.cos (τ * (w - a)) := by
    intro a
    rw [← shift_int (fun w => f w * Real.cos (τ * (w - a))) a]
    congr 1; funext w; congr 2; ring_nf
  unfold cosTransform
  simp only [heckeW]
  have : ∀ w, Real.sqrt p * (f (w + Real.log p) + f (w - Real.log p)) * Real.cos (τ * w)
      = Real.sqrt p * (f (w + Real.log p) * Real.cos (τ * w) + f (w + -Real.log p) * Real.cos (τ * w)) := fun w => by
    rw [← sub_eq_add_neg]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_add (hint' _) (hint' _), e1, e1]
  have hi1 : Integrable (fun w => f w * Real.cos (τ * (w - Real.log p))) := by
    simpa [sub_eq_add_neg] using hint (-Real.log p)
  have hi2 : Integrable (fun w => f w * Real.cos (τ * (w - -Real.log p))) := by
    simpa [sub_neg_eq_add] using hint (Real.log p)
  rw [← integral_add hi1 hi2]
  have : ∀ w, f w * Real.cos (τ * (w - Real.log p)) + f w * Real.cos (τ * (w - -Real.log p))
      = (2 * Real.cos (τ * Real.log p)) * (f w * Real.cos (τ * w)) := fun w => by
    have h1 : Real.cos (τ * (w - Real.log p)) = Real.cos (τ * w) * Real.cos (τ * Real.log p) + Real.sin (τ * w) * Real.sin (τ * Real.log p) := by
      rw [mul_sub, Real.cos_sub]
    have h2 : Real.cos (τ * (w - -Real.log p)) = Real.cos (τ * w) * Real.cos (τ * Real.log p) - Real.sin (τ * w) * Real.sin (τ * Real.log p) := by
      rw [sub_neg_eq_add, mul_add, Real.cos_add]
    rw [h1, h2]; ring
  simp_rw [this]
  rw [integral_const_mul]
  ring



/-- The archimedean bilinear term is Hecke-symmetric: the Hecke operator is the Fourier multiplier
`2 √p cos(τ log p)` on both sides. -/
theorem archBilin_heckeW_symm {f h : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hh : Continuous h) (hhs : HasCompactSupport h) (p : ℕ) :
    archBilin (heckeW p f) h = archBilin f (heckeW p h) := by
  unfold archBilin
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [cosTransform_heckeW hf hfs, cosTransform_heckeW hh hhs]
  ring

/-- **M7, the bilinear form.** `B(T_p f, h) = B(f, T_p h)` for `B = weilBilin x` on windows (any levels): the window
analogue of `T_selfAdj`. Term by term: pole (`p + 1` on both sides), arch (Fourier multiplier), prime (shift). -/
theorem weilBilin_heckeW_symm {y y' : ℝ} {f h : ℝ → ℝ} (hf : IsWindow y f) (hh : IsWindow y' h) {p : ℕ}
    (hp : 0 < p) (x : ℝ) : weilBilin x (heckeW p f) h = weilBilin x f (heckeW p h) := by
  unfold weilBilin
  rw [poleMoment_heckeW p hp hf, poleMoment_heckeW p hp hh,
    archBilin_heckeW_symm (win_cont hf) (win_cs hf) (win_cont hh) (win_cs hh),
    primeBilin_heckeW_symm (win_cont hf) (win_cs hf) (win_cont hh)]
  ring

theorem weilBilin_comm {y y' : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y' h) (x : ℝ) :
    weilBilin x g h = weilBilin x h g := by
  unfold weilBilin archBilin primeBilin
  have h1 : ∀ n : ℕ, crossAutocorr g h (Real.log n) = crossAutocorr h g (Real.log n) := fun n =>
    crossAutocorr_comm hg.even hh.even _
  simp_rw [h1]
  have h2 : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ * cosTransform g τ * archKernel τ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only; ring
  rw [h2]; ring

/-- **The polar form of `W` on windows of one level**:
`W(v₀ a + v₁ b) = v₀² B(a,a) + v₀v₁ (B(a,b) + B(b,a)) + v₁² B(b,b)`, from the sealed `weilForm_combo_all`. -/
theorem weilForm_lin2 {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) (x v0 v1 : ℝ) :
    weilForm x (fun w => v0 * a w + v1 * b w)
      = v0 ^ 2 * weilBilin x a a + v0 * v1 * (weilBilin x a b + weilBilin x b a) + v1 ^ 2 * weilBilin x b b := by
  set φ : Fin 2 → ℝ → ℝ := ![a, b] with hφdef
  have hφ : ∀ i, IsWindow y (φ i) := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  have h := weilForm_combo_all hφ x ![v0, v1]
  have e : combo φ ![v0, v1] = fun w => v0 * a w + v1 * b w := by
    funext w; simp [combo, Fin.sum_univ_two, hφdef]
  rw [e] at h
  rw [h]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, gram, poleVec, weilBilin, hφdef]
  ring

end M7


/-! ## Part 3. Copies from `Companion.lean` (intake files are not modules) -/

section CompanionCopies

theorem isWindow_smul (c : ℝ) {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : IsWindow y (c • g) where
  smooth := hg.smooth.const_smul c
  even := fun w => by simp [hg.even w]
  support := fun w hw => by simp [hg.support w hw]

theorem isWindow_sub {y : ℝ} {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b) : IsWindow y (a - b) where
  smooth := ha.smooth.sub hb.smooth
  even := fun w => by simp [ha.even w, hb.even w]
  support := fun w hw => by simp [ha.support w hw, hb.support w hw]

theorem poleMoment_smul (c : ℝ) (g : ℝ → ℝ) : poleMoment (c • g) = c * poleMoment g := by
  unfold poleMoment
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem cosTransform_smul (c : ℝ) (g : ℝ → ℝ) (τ : ℝ) : cosTransform (c • g) τ = c * cosTransform g τ := by
  unfold cosTransform
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem autocorr_smul (c : ℝ) (g : ℝ → ℝ) (t : ℝ) : autocorr (c • g) t = c ^ 2 * autocorr g t := by
  unfold autocorr
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

theorem primeComb_smul (x c : ℝ) (g : ℝ → ℝ) : primeComb x (c • g) = c ^ 2 * primeComb x g := by
  unfold primeComb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [autocorr_smul]
  ring

theorem weilForm_smul (x c : ℝ) (g : ℝ → ℝ) : weilForm x (c • g) = c ^ 2 * weilForm x g := by
  unfold weilForm
  rw [poleMoment_smul, primeComb_smul]
  have : ∀ τ, cosTransform (c • g) τ ^ 2 * archKernel τ = c ^ 2 * (cosTransform g τ ^ 2 * archKernel τ) := fun τ => by
    rw [cosTransform_smul]; ring
  simp_rw [this]
  rw [integral_const_mul]
  ring

/-- The `F_p`-invariant quadratic form on doubled windows (copy of `Companion.CompanionQ`). -/
noncomputable def CompanionQ (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : ℝ :=
  (weilForm y u + weilForm y (u - heckeW p v) - weilForm y (heckeW p v)) / 2 + (p : ℝ) * weilForm y v

/-- Condition (3) of FRAMING C (copy of `Companion.CompanionUnitary`). -/
def CompanionUnitary : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ u v : ℝ → ℝ, IsWindow y u → IsWindow y v →
    IsWindow y (heckeW p v) → poleMoment u = 0 → poleMoment v = 0 → 0 ≤ CompanionQ y p u v

/-- The Ramanujan bound for the Weil metric (copy of `Companion.RamanujanBound`). -/
def RamanujanBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (heckeW p v) →
    poleMoment v = 0 → weilForm y (heckeW p v) ≤ 4 * p * weilForm y v

/-- Minkowski for `√W` on photon-free windows (copy of `Companion.WeilTriangle`). -/
def WeilTriangle : Prop :=
  ∀ y : ℝ, 1 < y → ∀ a b : ℝ → ℝ, IsWindow y a → IsWindow y b → poleMoment a = 0 → poleMoment b = 0 →
    Real.sqrt (weilForm y (a - b)) ≤ Real.sqrt (weilForm y a) + Real.sqrt (weilForm y b)

/-- `T_p` is `W`-self-adjoint on the pair `(u, v)` (copy of `Companion.HeckeSelfAdjointW`). -/
def HeckeSelfAdjointW (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : Prop :=
  weilForm y (heckeW p u - (p : ℝ) • v) - weilForm y (heckeW p u) + p * weilForm y u
    = p * weilForm y (u - heckeW p v) - p * weilForm y (heckeW p v) + (p : ℝ) ^ 2 * weilForm y v

/-- Invariance of `Q` under the companion, given `HeckeSelfAdjointW` (copy of `Companion.companionQ_invariant`). -/
theorem companionQ_invariant {y : ℝ} {p : ℕ} {u v : ℝ → ℝ} (h : HeckeSelfAdjointW y p u v) :
    CompanionQ y p (heckeW p u - (p : ℝ) • v) u = p * CompanionQ y p u v := by
  have e : heckeW p u - (p : ℝ) • v - heckeW p u = (-(p : ℝ)) • v := by
    funext w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold CompanionQ
  rw [e, weilForm_smul]
  unfold HeckeSelfAdjointW at h
  linarith

end CompanionCopies

/-! ## Part 4. M7 proved -/

section M7b

/-- **M7: `HeckeSelfAdjointW`, proved on windows whose Hecke images stay windows of the level.**
`B(T_p u, v) = B(u, T_p v)` (`weilBilin_heckeW_symm`) and the polar form (`weilForm_lin2`) give the single-form identity. -/
theorem heckeSelfAdjointW_of_windows {y : ℝ} {p : ℕ} (hp : 0 < p) {u v : ℝ → ℝ} (hu : IsWindow y u)
    (hv : IsWindow y v) (hTu : IsWindow y (heckeW p u)) (hTv : IsWindow y (heckeW p v)) :
    HeckeSelfAdjointW y p u v := by
  have key := weilBilin_heckeW_symm hu hv hp y
  have c1 := weilBilin_comm hv hTu y
  have c2 := weilBilin_comm hTv hu y
  have l1 := weilForm_lin2 hTu hv y 1 (-(p : ℝ))
  have l2 := weilForm_lin2 hu hTv y 1 (-1)
  have e1 : (fun w => 1 * heckeW p u w + -(p : ℝ) * v w) = heckeW p u - (p : ℝ) • v := by
    funext w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : (fun w => 1 * u w + -1 * heckeW p v w) = u - heckeW p v := by
    funext w; simp only [Pi.sub_apply]; ring
  rw [e1] at l1
  rw [e2] at l2
  simp only [← weilForm_eq_weilBilin] at l1 l2
  unfold HeckeSelfAdjointW
  rw [l1, l2]
  rw [c1, c2, key]
  ring

/-- Discharge of the invariance hypothesis of `companionQ_invariant`: on windows with windowed Hecke images,
`Q(F_p (u, v)) = p Q(u, v)`. -/
theorem companionQ_invariant_of_windows {y : ℝ} {p : ℕ} (hp : 0 < p) {u v : ℝ → ℝ} (hu : IsWindow y u)
    (hv : IsWindow y v) (hTu : IsWindow y (heckeW p u)) (hTv : IsWindow y (heckeW p v)) :
    CompanionQ y p (heckeW p u - (p : ℝ) • v) u = p * CompanionQ y p u v :=
  companionQ_invariant (heckeSelfAdjointW_of_windows hp hu hv hTu hTv)

end M7b


/-! ## Part 5. M3: the ConnesRZ glue -/

section ConnesGlue

open scoped Convolution

/-- **Convolution theorem for the twisted transform**: `(f ⋆ k)^(z) = f^(z) k^(z)` for continuous compactly supported
`f, k : ℝ → ℂ` (ConnesRZ's `mellinHat` is the two-sided Laplace transform shifted by `1/2`). -/
theorem mellinHat_conv {f k : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hk : Continuous k) (hks : HasCompactSupport k) (z : ℂ) :
    ConnesRZ.mellinHat (ConnesRZ.conv f k) z = ConnesRZ.mellinHat f z * ConnesRZ.mellinHat k z := by
  set c : ℂ := z - 1 / 2 with hc
  have hF : Integrable (fun s : ℝ => f s * Complex.exp (c * s)) :=
    (hf.mul (by fun_prop)).integrable_of_hasCompactSupport hfs.mul_right
  have hK : Integrable (fun s : ℝ => k s * Complex.exp (c * s)) :=
    (hk.mul (by fun_prop)).integrable_of_hasCompactSupport hks.mul_right
  have key := integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (ν := volume) hF hK
  have e : ∀ t : ℝ, ((fun s : ℝ => f s * Complex.exp (c * s)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun s : ℝ => k s * Complex.exp (c * s))) t = ConnesRZ.conv f k t * Complex.exp (c * t) := by
    intro t
    unfold MeasureTheory.convolution ConnesRZ.conv
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    have : Complex.exp (c * ((t - s : ℝ) : ℂ)) * Complex.exp (c * (s : ℂ)) = Complex.exp (c * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc f s * Complex.exp (c * s) * (k (t - s) * Complex.exp (c * ((t - s : ℝ) : ℂ)))
        = f s * k (t - s) * (Complex.exp (c * ((t - s : ℝ) : ℂ)) * Complex.exp (c * (s : ℂ))) := by ring
      _ = f s * k (t - s) * Complex.exp (c * (t : ℂ)) := by rw [this]
  simp only [e] at key
  simpa [ConnesRZ.mellinHat, hc] using key


/-- A real function viewed as a complex one (ConnesRZ's `gC`). -/
def ofR (g : ℝ → ℝ) : ℝ → ℂ := fun t => (g t : ℂ)

theorem ofR_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (ofR g) := Complex.continuous_ofReal.comp hg

theorem ofR_cs {g : ℝ → ℝ} (hg : HasCompactSupport g) : HasCompactSupport (ofR g) :=
  hg.comp_left Complex.ofReal_zero

theorem integral_odd_zero (f : ℝ → ℝ) (hf : ∀ w, f (-w) = -f w) : ∫ w, f w = 0 := by
  have h := integral_neg_eq_self f volume
  have h2 : ∫ w, f (-w) = -∫ w, f w := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => hf w)
  linarith

theorem mellinHat_ofR_zero (h : ℝ → ℝ) :
    ConnesRZ.mellinHat (ofR h) 0 = ((∫ t, h t * Real.exp (-t / 2) : ℝ) : ℂ) := by
  unfold ConnesRZ.mellinHat ofR
  rw [← integral_complex_ofReal]
  congr 1; funext t
  push_cast
  congr 2; ring

theorem mellinHat_ofR_one (h : ℝ → ℝ) :
    ConnesRZ.mellinHat (ofR h) 1 = ((∫ t, h t * Real.exp (t / 2) : ℝ) : ℂ) := by
  unfold ConnesRZ.mellinHat ofR
  rw [← integral_complex_ofReal]
  congr 1; funext t
  push_cast
  congr 2; ring

/-- For an even continuous compactly supported `h`: `ĥ(1/2 + i r) = cosTransform h r`. -/
theorem mellinHat_ofR_half {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (he : ∀ w, h (-w) = h w) (r : ℝ) :
    ConnesRZ.mellinHat (ofR h) (1 / 2 + Complex.I * r) = ((cosTransform h r : ℝ) : ℂ) := by
  have i1 : Integrable (fun t => h t * Real.cos (r * t)) := integrable_cs hc (by fun_prop) hs
  have i2 : Integrable (fun t => h t * Real.sin (r * t)) := integrable_cs hc (by fun_prop) hs
  have hsin : ∫ t, h t * Real.sin (r * t) = 0 := by
    apply integral_odd_zero
    intro w
    simp [he w, Real.sin_neg]
  have e : ∀ t : ℝ, ofR h t * Complex.exp ((1 / 2 + Complex.I * r - 1 / 2) * t)
      = ((h t * Real.cos (r * t) : ℝ) : ℂ) + ((h t * Real.sin (r * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    have : (1 / 2 + Complex.I * r - 1 / 2) * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    unfold ofR
    push_cast
    ring
  unfold ConnesRZ.mellinHat
  simp_rw [e]
  rw [integral_add (i1.ofReal) (i2.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hsin]
  unfold cosTransform
  simp


/-- The real shape of ConnesRZ's Weil distribution on an even real test function `h`:
`∫ h e^{-t/2} + ∫ h e^{t/2} − Σ Λ(n) n^{-1/2} (h(log n) + h(−log n)) + (1/2π) ∫_ℝ ĥ k`. -/
noncomputable def Phi (h : ℝ → ℝ) : ℝ :=
  (∫ t, h t * Real.exp (-t / 2)) + (∫ t, h t * Real.exp (t / 2))
    - (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (h (Real.log n) + h (-Real.log n)))
    + (1 / (2 * Real.pi)) * ∫ r, cosTransform h r * archKernel r

theorem primeSum_ofR (h : ℝ → ℝ) :
    ConnesRZ.primeSum (ofR h)
      = ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (h (Real.log n) + h (-Real.log n)) : ℝ) : ℂ) := by
  unfold ConnesRZ.primeSum ofR
  rw [Complex.ofReal_tsum]
  congr 1; funext n
  push_cast
  ring

theorem archKernel_eq_logDeriv (r : ℝ) :
    (logDeriv Complex.Gamma (1 / 4 + Complex.I * r / 2)).re - Real.log Real.pi = archKernel r := by
  unfold archKernel
  rw [Complex.digamma_def]
  congr 3
  ring

theorem archTerm_ofR {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) (he : ∀ w, h (-w) = h w) :
    ConnesRZ.archTerm (ofR h) = (((1 / (2 * Real.pi)) * ∫ r, cosTransform h r * archKernel r : ℝ) : ℂ) := by
  unfold ConnesRZ.archTerm
  have : ∀ r : ℝ, ConnesRZ.mellinHat (ofR h) (1 / 2 + Complex.I * r) *
      ((((logDeriv Complex.Gamma (1 / 4 + Complex.I * r / 2)).re - Real.log Real.pi : ℝ)) : ℂ)
      = ((cosTransform h r * archKernel r : ℝ) : ℂ) := by
    intro r
    rw [mellinHat_ofR_half hc hs he r, archKernel_eq_logDeriv]
    push_cast; ring
  simp_rw [this]
  rw [integral_complex_ofReal]
  push_cast
  ring

/-- **ConnesRZ's Weil distribution of an even real test function is real**, and equals `Phi h`. -/
theorem weilDistribution_ofR {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) (he : ∀ w, h (-w) = h w) :
    ConnesRZ.weilDistribution (ofR h) = (Phi h : ℂ) := by
  unfold ConnesRZ.weilDistribution Phi
  rw [mellinHat_ofR_zero, mellinHat_ofR_one, primeSum_ofR, archTerm_ofR hc hs he]
  push_cast
  ring


/-! ### The convolution square of a real test function -/

theorem integral_mul_shift_neg {g : ℝ → ℝ} (t : ℝ) : ∫ w, g w * g (w - t) = autocorr g t := by
  unfold autocorr
  have := integral_sub_right_eq_self (μ := volume) (fun w => g (w + t) * g w) t
  simp only [sub_add_cancel] at this
  rw [this]
  congr 1
  funext w
  ring

theorem conv_eq_autocorr (g : ℝ → ℝ) (u : ℝ) : RH.WeilParity.conv g g u = autocorr g u :=
  integral_mul_shift_neg u

theorem conv_even (g : ℝ → ℝ) (u : ℝ) : RH.WeilParity.conv g g (-u) = RH.WeilParity.conv g g u := by
  unfold RH.WeilParity.conv
  have := shift_int (fun y => g y * g (y - u)) u
  simp only [add_sub_cancel_right] at this
  rw [← this]
  congr 1; funext y
  rw [sub_neg_eq_add, mul_comm]

/-- ConnesRZ's `g ⋆ g*` of a real function is the real convolution square. -/
theorem conv_starInv_ofR (g : ℝ → ℝ) :
    ConnesRZ.conv (ofR g) (ConnesRZ.starInv (ofR g)) = ofR (RH.WeilParity.conv g g) := by
  funext t
  unfold ConnesRZ.conv ConnesRZ.starInv ofR RH.WeilParity.conv
  rw [← integral_complex_ofReal]
  congr 1; funext s
  simp only [Complex.conj_ofReal, neg_sub]
  push_cast
  rfl

/-- For an even `g`, `g* = g`. -/
theorem starInv_ofR_even {g : ℝ → ℝ} (he : ∀ w, g (-w) = g w) :
    ConnesRZ.starInv (ofR g) = ofR g := by
  funext t
  unfold ConnesRZ.starInv ofR
  rw [he, Complex.conj_ofReal]

theorem conv_ofR_self {g : ℝ → ℝ} (he : ∀ w, g (-w) = g w) :
    ConnesRZ.conv (ofR g) (ofR g) = ofR (RH.WeilParity.conv g g) := by
  have h := conv_starInv_ofR g
  rwa [starInv_ofR_even he] at h


section ConvSquare

variable {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) (he : ∀ w, g (-w) = g w)
include hc hs he

theorem convSq_continuous : Continuous (RH.WeilParity.conv g g) := RH.WeilParity.conv_continuous hc hs hc

theorem convSq_cs : HasCompactSupport (RH.WeilParity.conv g g) := RH.WeilParity.conv_hasCompactSupport hs hs

theorem convSq_pole0 : ∫ t, RH.WeilParity.conv g g t * Real.exp (-t / 2) = poleMoment g ^ 2 := by
  have h := mellinHat_conv (ofR_cont hc) (ofR_cs hs) (ofR_cont hc) (ofR_cs hs) 0
  rw [conv_ofR_self he, mellinHat_ofR_zero, mellinHat_ofR_zero] at h
  have h2 : ((∫ t, RH.WeilParity.conv g g t * Real.exp (-t / 2) : ℝ) : ℂ) = ((poleMoment g ^ 2 : ℝ) : ℂ) := by
    push_cast; unfold poleMoment; rw [sq]; exact h
  exact_mod_cast h2

theorem pole_one_eq : ∫ t, g t * Real.exp (t / 2) = poleMoment g := by
  unfold poleMoment
  have := integral_neg_eq_self (fun t => g t * Real.exp (-t / 2)) volume
  rw [← this]
  congr 1; funext t
  simp only [he t, neg_neg]

theorem convSq_pole1 : ∫ t, RH.WeilParity.conv g g t * Real.exp (t / 2) = poleMoment g ^ 2 := by
  have h := mellinHat_conv (ofR_cont hc) (ofR_cs hs) (ofR_cont hc) (ofR_cs hs) 1
  rw [conv_ofR_self he, mellinHat_ofR_one, mellinHat_ofR_one] at h
  have h2 : ((∫ t, RH.WeilParity.conv g g t * Real.exp (t / 2) : ℝ) : ℂ) = ((poleMoment g ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [← pole_one_eq hc hs he, sq]; exact h
  exact_mod_cast h2

theorem convSq_cos (r : ℝ) : cosTransform (RH.WeilParity.conv g g) r = cosTransform g r ^ 2 := by
  have h := mellinHat_conv (ofR_cont hc) (ofR_cs hs) (ofR_cont hc) (ofR_cs hs) (1 / 2 + Complex.I * r)
  rw [conv_ofR_self he, mellinHat_ofR_half (convSq_continuous hc hs he) (convSq_cs hc hs he) (conv_even g) r,
    mellinHat_ofR_half hc hs he r] at h
  have h2 : ((cosTransform (RH.WeilParity.conv g g) r : ℝ) : ℂ) = ((cosTransform g r ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h.trans (by ring)
  exact_mod_cast h2

end ConvSquare


/-! ### D1: the glue `weilDistribution (g ⋆ g*) = weilForm x g` on windows -/

theorem autocorr_eq_zero_of_gt {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {t : ℝ} (ht : Real.log x < t) :
    autocorr g t = 0 := by
  unfold autocorr
  have : (fun w => g w * g (w + t)) = fun _ => 0 := by
    funext w
    by_cases h1 : Real.log x / 2 < |w|
    · simp [hg.support w h1]
    · have h2 : -(Real.log x / 2) ≤ w := by
        have := not_lt.mp h1
        exact (abs_le.mp this).1
      have h3 : Real.log x / 2 < |w + t| := lt_of_lt_of_le (by linarith) (le_abs_self (w + t))
      simp [hg.support _ h3]
  rw [this]; simp

/-- The prime term of ConnesRZ's `W(g ⋆ g*)` is `2 · primeComb x g` (the support of `A_g` is `[−log x, log x]`, so the
truncation at `n ≤ x` is exact). -/
theorem primeTsum_conv {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (RH.WeilParity.conv g g (Real.log n) + RH.WeilParity.conv g g (-Real.log n)))
      = 2 * primeComb x g := by
  have hterm : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (RH.WeilParity.conv g g (Real.log n) + RH.WeilParity.conv g g (-Real.log n))
      = 2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n * autocorr g (Real.log n)) := fun n => by
    rw [conv_even, conv_eq_autocorr]; ring
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · unfold primeComb
    rw [Finset.mul_sum]
  · intro n hn
    by_cases h0 : n = 0
    · subst h0; simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hn2 : ⌊x⌋₊ < n := by
        by_contra hcon
        exact hn (Finset.mem_Icc.mpr ⟨hn1, not_lt.mp hcon⟩)
      have hxn : x < (n : ℝ) := (Nat.floor_lt hx.le).mp hn2
      have hlog : Real.log x < Real.log n := Real.log_lt_log hx hxn
      rw [autocorr_eq_zero_of_gt hg hlog]; simp

theorem cosTransform_neg_arg (g : ℝ → ℝ) (r : ℝ) : cosTransform g (-r) = cosTransform g r := by
  unfold cosTransform
  simp [neg_mul]

theorem archKernel_even (t : ℝ) : archKernel (-t) = archKernel t :=
  le_antisymm (RH.BerryKeating.Heisenberg.archKernel_mono (by simp))
    (RH.BerryKeating.Heisenberg.archKernel_mono (by simp))

/-- The archimedean term: `(1/2π) ∫_ℝ ĝ² k = (1/π) ∫_{(0,∞)} ĝ² k` (the integrand is even). -/
theorem arch_halfline (g : ℝ → ℝ) :
    (1 / (2 * Real.pi)) * ∫ r, cosTransform g r ^ 2 * archKernel r
      = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  have h1 : ∫ r, cosTransform g r ^ 2 * archKernel r = ∫ r, (fun τ => cosTransform g τ ^ 2 * archKernel τ) |r| := by
    congr 1; funext r
    rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩
    · simp only [h]
    · simp only [h, cosTransform_neg_arg, archKernel_even]
  rw [h1, integral_comp_abs (f := fun τ => cosTransform g τ ^ 2 * archKernel τ)]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **M3 / D1.** For a window `g` at level `x > 0` (real, even, smooth, support in `[−½ log x, ½ log x]`) and its complex
avatar `gC = ofR g`, ConnesRZ's Weil distribution of `gC ⋆ gC*` is exactly our truncated Weil form:
`weilDistribution (conv gC (starInv gC)) = (weilForm x g : ℂ)`.
Term by term: pole `ĥ(0) + ĥ(1) = 2 M₀²` (`convSq_pole0/1`), prime `Σ_n Λ(n)n^{-1/2}(h(log n)+h(−log n)) = 2 primeComb`
(`primeTsum_conv`), archimedean `(1/2π)∫_ℝ ĝ² k = (1/π)∫_{(0,∞)} ĝ² k` (`arch_halfline`). The normalisation is the one in
`MANIFEST.md` §4. -/
theorem weilDistribution_conv_window {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ConnesRZ.weilDistribution (ConnesRZ.conv (ofR g) (ConnesRZ.starInv (ofR g))) = (weilForm x g : ℂ) := by
  have hc := win_cont hg
  have hs := win_cs hg
  have he := hg.even
  rw [conv_starInv_ofR, weilDistribution_ofR (convSq_continuous hc hs he) (convSq_cs hc hs he) (conv_even g)]
  congr 1
  unfold Phi weilForm
  rw [convSq_pole0 hc hs he, convSq_pole1 hc hs he, primeTsum_conv hx hg]
  simp_rw [convSq_cos hc hs he]
  rw [arch_halfline]
  ring


/-! ### Linearity of `Phi` on test functions -/

theorem cs_bound {h : ℝ → ℝ} (hs : HasCompactSupport h) : ∃ R : ℝ, ∀ w, R < |w| → h w = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨R, fun w hw => ?_⟩
  by_contra hne
  have h1 : w ∈ tsupport h := subset_tsupport _ hne
  have h2 := hR h1
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h2
  linarith

theorem summable_prime {h : ℝ → ℝ} (hs : HasCompactSupport h) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (h (Real.log n) + h (-Real.log n))) := by
  obtain ⟨R, hR⟩ := cs_bound hs
  refine summable_of_ne_finset_zero (s := Finset.range (⌈Real.exp R⌉₊ + 1)) ?_
  intro n hn
  have hn' : ⌈Real.exp R⌉₊ + 1 ≤ n := by simpa using hn
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h1 : Real.exp R < n := by
    have := Nat.le_ceil (Real.exp R)
    have h2 : ((⌈Real.exp R⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2
    linarith
  have h3 : R < Real.log n := (Real.lt_log_iff_exp_lt hnpos).mpr h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have e1 : h (Real.log n) = 0 := hR _ (by rw [abs_of_nonneg h4]; exact h3)
  have e2 : h (-Real.log n) = 0 := hR _ (by rw [abs_neg, abs_of_nonneg h4]; exact h3)
  simp [e1, e2]

theorem archOK {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Integrable (fun r => cosTransform h r * archKernel r) := by
  obtain ⟨hcont, C, _, hC⟩ := RH.FreeItems.cosTransform_decay hs hc
  refine RH.FreeItems.integrable_of_bounds (a := cosTransform h) (b := archKernel) hcont
    RH.ArchEnclosure.continuous_archKernel C (|archKernel 0| + ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2) hC ?_
  intro r
  have := archKernel_abs_le r
  have hCk : 0 ≤ ∑' n : ℕ, 4 / ((n : ℝ) + 1) ^ 2 := tsum_nonneg fun n => by positivity
  nlinarith [abs_nonneg (archKernel 0), abs_nonneg r]

theorem Phi_add {h1 h2 : ℝ → ℝ} (t1 : ContDiff ℝ ∞ h1) (c1 : HasCompactSupport h1)
    (t2 : ContDiff ℝ ∞ h2) (c2 : HasCompactSupport h2) : Phi (h1 + h2) = Phi h1 + Phi h2 := by
  have k1 := t1.continuous
  have k2 := t2.continuous
  have p1 : ∀ a : ℝ → ℝ, Continuous a → (hh : ℝ → ℝ) → Continuous hh → HasCompactSupport hh →
      Integrable (fun t => hh t * a t) := fun a ha hh hhc hhs => integrable_cs hhc ha hhs
  have e1 : ∫ t, (h1 + h2) t * Real.exp (-t / 2) = (∫ t, h1 t * Real.exp (-t / 2)) + ∫ t, h2 t * Real.exp (-t / 2) := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (p1 _ (by fun_prop) _ k1 c1) (p1 _ (by fun_prop) _ k2 c2)
  have e2 : ∫ t, (h1 + h2) t * Real.exp (t / 2) = (∫ t, h1 t * Real.exp (t / 2)) + ∫ t, h2 t * Real.exp (t / 2) := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (p1 _ (by fun_prop) _ k1 c1) (p1 _ (by fun_prop) _ k2 c2)
  have e3 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        ((h1 + h2) (Real.log n) + (h1 + h2) (-Real.log n)))
      = (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (h1 (Real.log n) + h1 (-Real.log n)))
        + ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (h2 (Real.log n) + h2 (-Real.log n)) := by
    rw [← (summable_prime c1).tsum_add (summable_prime c2)]
    congr 1; funext n
    simp only [Pi.add_apply]; ring
  have e4 : ∀ r, cosTransform (h1 + h2) r = cosTransform h1 r + cosTransform h2 r := by
    intro r
    unfold cosTransform
    simp only [Pi.add_apply, add_mul]
    exact integral_add (integrable_cs k1 (by fun_prop) c1) (integrable_cs k2 (by fun_prop) c2)
  have e5 : ∫ r, cosTransform (h1 + h2) r * archKernel r
      = (∫ r, cosTransform h1 r * archKernel r) + ∫ r, cosTransform h2 r * archKernel r := by
    simp_rw [e4, add_mul]
    exact integral_add (archOK t1 c1) (archOK t2 c2)
  unfold Phi
  rw [e1, e2, e3, e5]
  ring

theorem Phi_smul (c : ℝ) (h : ℝ → ℝ) : Phi (c • h) = c * Phi h := by
  unfold Phi
  have e1 : ∫ t, (c • h) t * Real.exp (-t / 2) = c * ∫ t, h t * Real.exp (-t / 2) := by
    rw [← integral_const_mul]; congr 1; funext t; simp [mul_assoc]
  have e2 : ∫ t, (c • h) t * Real.exp (t / 2) = c * ∫ t, h t * Real.exp (t / 2) := by
    rw [← integral_const_mul]; congr 1; funext t; simp [mul_assoc]
  have e3 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        ((c • h) (Real.log n) + (c • h) (-Real.log n)))
      = c * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (h (Real.log n) + h (-Real.log n)) := by
    rw [← tsum_mul_left]
    congr 1; funext n
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e5 : ∫ r, cosTransform (c • h) r * archKernel r = c * ∫ r, cosTransform h r * archKernel r := by
    rw [← integral_const_mul]
    congr 1; funext r
    rw [cosTransform_smul]; ring
  rw [e1, e2, e3, e5]
  ring


/-! ### RH ⇒ the Ramanujan bound: positivity, translation invariance, parallelogram -/

/-- **ConnesRZ positivity on real test functions, in real form** (from the sealed `weilPositive_iff_mathlib_RH`, i.e.
`weil_positivity_of_RH`): under Mathlib's RH, `Phi (f ⋆ f) ≥ 0` for every smooth compactly supported real `f`. -/
theorem Phi_conv_nonneg_of_RH (hRH : _root_.RiemannHypothesis) {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : 0 ≤ Phi (RH.WeilParity.conv f f) := by
  have h := RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH.mpr hRH (ofR f)
    ⟨Complex.ofRealCLM.contDiff.comp hs, ofR_cs hc⟩
  have hT := RH.FreeItems.isTest_conv (g := f) ⟨hs, hc⟩
  rw [conv_starInv_ofR, weilDistribution_ofR hT.1.continuous hT.2 (conv_even f)] at h
  simpa using h

/-- D1 in real form: `Phi (g ⋆ g) = weilForm x g` on windows. -/
theorem Phi_conv_window {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    Phi (RH.WeilParity.conv g g) = weilForm x g := by
  have h := weilDistribution_conv_window hx hg
  have hc := win_cont hg
  have hs := win_cs hg
  rw [conv_starInv_ofR, weilDistribution_ofR (convSq_continuous hc hs hg.even) (convSq_cs hc hs hg.even)
    (conv_even g)] at h
  exact_mod_cast h

/-- Translation invariance of `g ⋆ g*`. -/
theorem conv_shift (f : ℝ → ℝ) (t : ℝ) :
    RH.WeilParity.conv (fun w => f (w + t)) (fun w => f (w + t)) = RH.WeilParity.conv f f := by
  funext u
  unfold RH.WeilParity.conv
  have := shift_int (fun y => f y * f (y - u)) t
  rw [← this]
  congr 1; funext y
  congr 2; ring_nf

theorem conv_smul (c : ℝ) (f : ℝ → ℝ) :
    RH.WeilParity.conv (c • f) (c • f) = (c ^ 2) • RH.WeilParity.conv f f := by
  funext u
  unfold RH.WeilParity.conv
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext y; ring

/-- The parallelogram law for convolution squares: `(a+b)⋆(a+b) + (a−b)⋆(a−b) = 2 a⋆a + 2 b⋆b`. -/
theorem conv_parallelogram {a b : ℝ → ℝ} (ha : Continuous a) (has : HasCompactSupport a)
    (hb : Continuous b) (hbs : HasCompactSupport b) :
    RH.WeilParity.conv (a + b) (a + b) + RH.WeilParity.conv (a - b) (a - b)
      = (2 : ℝ) • RH.WeilParity.conv a a + (2 : ℝ) • RH.WeilParity.conv b b := by
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold RH.WeilParity.conv
  have shift_c : ∀ k : ℝ → ℝ, Continuous k → Continuous (fun y => k (y - u)) := fun k hk =>
    hk.comp (continuous_id.sub continuous_const)
  have iaa : Integrable (fun y => a y * a (y - u)) := integrable_cs ha (shift_c a ha) has
  have iab : Integrable (fun y => a y * b (y - u)) := integrable_cs ha (shift_c b hb) has
  have iba : Integrable (fun y => b y * a (y - u)) := integrable_cs hb (shift_c a ha) hbs
  have ibb : Integrable (fun y => b y * b (y - u)) := integrable_cs hb (shift_c b hb) hbs
  have i1 : Integrable (fun y => (a + b) y * (a + b) (y - u)) := by
    have := ((iaa.add iab).add iba).add ibb
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring
  have i2 : Integrable (fun y => (a - b) y * (a - b) (y - u)) := by
    have := ((iaa.sub iab).sub iba).add ibb
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [← integral_add i1 i2]
  have : ∀ y, (a + b) y * (a + b) (y - u) + (a - b) y * (a - b) (y - u)
      = 2 * (a y * a (y - u)) + 2 * (b y * b (y - u)) := fun y => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp_rw [this]
  rw [integral_add (iaa.const_mul 2) (ibb.const_mul 2), integral_const_mul, integral_const_mul]

theorem cs_smul {f : ℝ → ℝ} (c : ℝ) (hf : HasCompactSupport f) : HasCompactSupport (c • f) :=
  hf.comp_left (g := fun x : ℝ => c • x) (smul_zero c)

theorem hecke_eq_smul (p : ℕ) (v : ℝ → ℝ) :
    heckeW p v = Real.sqrt p • ((fun w => v (w + Real.log p)) + (fun w => v (w + -Real.log p))) := by
  funext w
  simp only [heckeW, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_eq_add_neg]

/-- **RH ⇒ the Ramanujan bound `W(T_p v) ≤ 4p W(v)`** for every window `v` of level `y` whose Hecke image is a window of
level `y` (the photon-free hypothesis is not needed). Proof: with `a = τ_L v`, `b = τ_{−L} v` (`L = log p`),
`T_p v = √p (a + b)`; translation invariance gives `a⋆a = b⋆b = v⋆v`; the parallelogram law gives
`Phi((a+b)⋆(a+b)) = 4 Phi(v⋆v) − Phi((a−b)⋆(a−b))`; RH (ConnesRZ positivity at the odd test function `a − b`) makes the last
term `≥ 0`; D1 identifies `Phi(f⋆f) = W(f)` on the two windows `v`, `T_p v`. -/
theorem weilForm_heckeW_le_of_RH (hRH : _root_.RiemannHypothesis) {y : ℝ} (hy : 0 < y) {p : ℕ} {v : ℝ → ℝ}
    (hv : IsWindow y v) (hTv : IsWindow y (heckeW p v)) :
    weilForm y (heckeW p v) ≤ 4 * p * weilForm y v := by
  set L := Real.log p with hL
  have hvs : ContDiff ℝ ∞ v := hv.smooth
  have hvc := win_cs hv
  have has : ContDiff ℝ ∞ (fun w => v (w + L)) := hvs.comp (contDiff_id.add contDiff_const)
  have hbs : ContDiff ℝ ∞ (fun w => v (w + -L)) := hvs.comp (contDiff_id.add contDiff_const)
  have hac : HasCompactSupport (fun w => v (w + L)) := hvc.comp_homeomorph (Homeomorph.addRight L)
  have hbc : HasCompactSupport (fun w => v (w + -L)) := hvc.comp_homeomorph (Homeomorph.addRight (-L))
  set a : ℝ → ℝ := fun w => v (w + L) with ha
  set b : ℝ → ℝ := fun w => v (w + -L) with hb
  have hsm : ContDiff ℝ ∞ (a + b) := has.add hbs
  have hsc : HasCompactSupport (a + b) := hac.add hbc
  have hdm : ContDiff ℝ ∞ (a - b) := has.sub hbs
  have hdc : HasCompactSupport (a - b) := hac.sub hbc
  -- the parallelogram law, through `Phi`
  have hconvtest : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ (RH.WeilParity.conv f f) ∧ HasCompactSupport (RH.WeilParity.conv f f) :=
    fun hs hc => RH.FreeItems.isTest_conv ⟨hs, hc⟩
  obtain ⟨t1, c1⟩ := hconvtest hsm hsc
  obtain ⟨t2, c2⟩ := hconvtest hdm hdc
  obtain ⟨t3, c3⟩ := hconvtest has hac
  obtain ⟨t4, c4⟩ := hconvtest hbs hbc
  have par := conv_parallelogram has.continuous hac hbs.continuous hbc
  have hP : Phi (RH.WeilParity.conv (a + b) (a + b)) + Phi (RH.WeilParity.conv (a - b) (a - b))
      = 2 * Phi (RH.WeilParity.conv a a) + 2 * Phi (RH.WeilParity.conv b b) := by
    have hadd := Phi_add (h1 := (2 : ℝ) • RH.WeilParity.conv a a) (h2 := (2 : ℝ) • RH.WeilParity.conv b b)
      (t3.const_smul (2 : ℝ)) (cs_smul 2 c3) (t4.const_smul (2 : ℝ)) (cs_smul 2 c4)
    rw [← Phi_add t1 c1 t2 c2, par, hadd, Phi_smul, Phi_smul]
  have hconva : RH.WeilParity.conv a a = RH.WeilParity.conv v v := conv_shift v L
  have hconvb : RH.WeilParity.conv b b = RH.WeilParity.conv v v := conv_shift v (-L)
  rw [hconva, hconvb, Phi_conv_window hy hv] at hP
  have hpos := Phi_conv_nonneg_of_RH hRH hdm hdc
  have hTv' : Phi (RH.WeilParity.conv (heckeW p v) (heckeW p v)) = weilForm y (heckeW p v) :=
    Phi_conv_window hy hTv
  have hsq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hTeq : Phi (RH.WeilParity.conv (heckeW p v) (heckeW p v))
      = (p : ℝ) * Phi (RH.WeilParity.conv (a + b) (a + b)) := by
    rw [hecke_eq_smul, conv_smul, Phi_smul, hsq]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [← hTv', hTeq]
  nlinarith [mul_nonneg hp0 hpos]


end ConnesGlue

/-! ## Part 6. Plugging M3 and M7 into the Companion route -/

section CompanionRoute

/-- Cauchy–Schwarz from a non-negative real quadratic `X + t s + t² Y`. -/
theorem cs_of_quad {X Y s : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : ∀ t : ℝ, 0 ≤ X + t * s + t ^ 2 * Y) :
    -s ≤ 2 * Real.sqrt X * Real.sqrt Y := by
  by_contra hneg
  have hneg := not_le.mp hneg
  have hs : s < 0 := by
    have : 0 ≤ 2 * Real.sqrt X * Real.sqrt Y := by positivity
    linarith
  have hs0 : s ≠ 0 := hs.ne
  rcases hY.eq_or_lt with hY0 | hYpos
  · have h1 := h ((X + 1) / (-s))
    rw [← hY0] at h1
    have e : (X + 1) / (-s) * s = -(X + 1) := by field_simp
    nlinarith [h1, e]
  · rcases hX.eq_or_lt with hX0 | hXpos
    · have h1 := h (-s / (2 * Y))
      rw [← hX0] at h1
      have e : 0 < s ^ 2 / (4 * Y) := by positivity
      have e2 : (-s / (2 * Y)) * s + (-s / (2 * Y)) ^ 2 * Y = -(s ^ 2 / (4 * Y)) := by
        field_simp; ring
      nlinarith [h1, e, e2]
    · have ha2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
      have hb2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
      have hapos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
      have hbpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
      have h1 := h (Real.sqrt X / Real.sqrt Y)
      have e1 : (Real.sqrt X / Real.sqrt Y) ^ 2 * Y = X := by
        rw [div_pow, ha2, hb2]; field_simp
      rw [e1] at h1
      have h2 : 0 ≤ (X + Real.sqrt X / Real.sqrt Y * s + X) * Real.sqrt Y := mul_nonneg h1 hbpos.le
      have h3 : (X + Real.sqrt X / Real.sqrt Y * s + X) * Real.sqrt Y = 2 * X * Real.sqrt Y + Real.sqrt X * s := by
        field_simp
        ring
      rw [h3] at h2
      have key : Real.sqrt X * (2 * Real.sqrt X * Real.sqrt Y + s) < 0 :=
        mul_neg_of_pos_of_neg hapos (by linarith)
      nlinarith [ha2, key, h2]

/-- **`WeilTriangle` from photon-free positivity.** The polar form of `W` on windows (sealed `weilForm_combo_all`:
`W(Σ vᵢφᵢ) = vᵀA₀v + 2(c·v)²`, unconditional) turns photon-free positivity into a positive semidefinite quadratic form on
the photon-free windows of a level, and Cauchy–Schwarz gives Minkowski. This removes the `ArchIntegrable` blocker recorded
in `companion/NOTES.md` §3 item 1. -/
theorem weilTriangle_of_pf (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) : WeilTriangle := by
  intro y hy a b ha hb haM hbM
  set φ : Fin 2 → ℝ → ℝ := ![a, b] with hφdef
  have hφ : ∀ i, IsWindow y (φ i) := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  set G := RH.ConnectWeil.gram y φ with hG
  -- W of a combination, in terms of G
  have hquad : ∀ v0 v1 : ℝ, weilForm y (fun w => v0 * a w + v1 * b w) =
      v0 ^ 2 * G 0 0 + v0 * v1 * (G 0 1 + G 1 0) + v1 ^ 2 * G 1 1 := by
    intro v0 v1
    have h := RH.ConnectWeil.weilForm_combo_all hφ y ![v0, v1]
    have e : RH.ConnectWeil.combo φ ![v0, v1] = fun w => v0 * a w + v1 * b w := by
      funext w; simp [RH.ConnectWeil.combo, Fin.sum_univ_two, hφdef]
    have hp : RH.ConnectWeil.poleVec φ = 0 := by
      funext i; fin_cases i
      · simpa [RH.ConnectWeil.poleVec, hφdef] using haM
      · simpa [RH.ConnectWeil.poleVec, hφdef] using hbM
    rw [e] at h
    rw [h, hp]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hpos : ∀ v0 v1 : ℝ, 0 ≤ weilForm y (fun w => v0 * a w + v1 * b w) := by
    intro v0 v1
    have hw : IsWindow y (RH.ConnectWeil.combo φ ![v0, v1]) := RH.ConnectWeil.isWindow_combo hφ _
    have hm : poleMoment (RH.ConnectWeil.combo φ ![v0, v1]) = 0 := by
      rw [RH.ConnectWeil.poleMoment_combo' hφ]
      have hp : RH.ConnectWeil.poleVec φ = 0 := by
        funext i; fin_cases i
        · simpa [RH.ConnectWeil.poleVec, hφdef] using haM
        · simpa [RH.ConnectWeil.poleVec, hφdef] using hbM
      rw [hp]; simp
    have e : RH.ConnectWeil.combo φ ![v0, v1] = fun w => v0 * a w + v1 * b w := by
      funext w; simp [RH.ConnectWeil.combo, Fin.sum_univ_two, hφdef]
    rw [e] at hw hm
    exact hPF y hy _ hw hm
  have hWa : weilForm y a = G 0 0 := by
    have := hquad 1 0
    have e : (fun w => 1 * a w + 0 * b w) = a := by funext w; simp
    rw [e] at this; simpa using this
  have hWb : weilForm y b = G 1 1 := by
    have := hquad 0 1
    have e : (fun w => 0 * a w + 1 * b w) = b := by funext w; simp
    rw [e] at this; simpa using this
  have hWab : weilForm y (a - b) = G 0 0 - (G 0 1 + G 1 0) + G 1 1 := by
    have := hquad 1 (-1)
    have e : (fun w => 1 * a w + (-1) * b w) = a - b := by funext w; simp [sub_eq_add_neg]
    rw [e] at this; rw [this]; ring
  have hX : 0 ≤ G 0 0 := hWa ▸ hPF y hy a ha haM
  have hY : 0 ≤ G 1 1 := hWb ▸ hPF y hy b hb hbM
  have hq : ∀ t : ℝ, 0 ≤ G 0 0 + t * (G 0 1 + G 1 0) + t ^ 2 * G 1 1 := by
    intro t
    have := hpos 1 t
    rw [hquad 1 t] at this
    nlinarith [this]
  have hcs := cs_of_quad hX hY hq
  rw [hWab, hWa, hWb]
  have hsx := Real.sq_sqrt hX
  have hsy := Real.sq_sqrt hY
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [hsx, hsy, hcs]

/-- **`PFP ∧ RamanujanBound ⇒ CompanionUnitary`**, with the `WeilTriangle` hypothesis of `Companion.companionUnitary_of`
discharged by `weilTriangle_of_pf`. Together with `Companion.companionUnitary_imp_photonFree` and
`Companion.companionUnitary_imp_ramanujan` this is `CompanionUnitary ↔ PFP ∧ RamanujanBound`, unconditionally. -/
theorem companionUnitary_of_pf_ramanujan (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity)
    (hR : RamanujanBound) : CompanionUnitary := by
  intro p hp y hy u v hu hv hTv huM hvM
  have hT := weilTriangle_of_pf hPF
  have hTM : poleMoment (heckeW p v) = 0 := by
    rw [poleMoment_heckeW p hp.pos hv, hvM, mul_zero]
  set φ : Fin 2 → ℝ → ℝ := ![u, heckeW p v] with hφdef
  have hφ : ∀ i, IsWindow y (φ i) := by
    intro i; fin_cases i
    · exact hu
    · exact hTv
  have e : RH.ConnectWeil.combo φ ![1, -1] = u - heckeW p v := by
    funext w; simp [RH.ConnectWeil.combo, Fin.sum_univ_two, hφdef, sub_eq_add_neg]
  have hb : IsWindow y (u - heckeW p v) := e ▸ RH.ConnectWeil.isWindow_combo hφ _
  have hbM : poleMoment (u - heckeW p v) = 0 := by
    rw [← e, RH.ConnectWeil.poleMoment_combo' hφ]
    simp [dotProduct, Fin.sum_univ_two, RH.ConnectWeil.poleVec, hφdef, huM, hTM]
  have ha0 := hPF y hy u hu huM
  have hb0 := hPF y hy _ hb hbM
  have hc0 := hPF y hy _ hTv hTM
  have hRv := hR p hp y hy v hv hTv hvM
  have htri := hT y hy u _ hu hb huM hbM
  rw [sub_sub_cancel] at htri
  unfold CompanionQ
  set a := weilForm y u
  set b := weilForm y (u - heckeW p v)
  set c := weilForm y (heckeW p v)
  have sa := Real.sq_sqrt ha0
  have sb := Real.sq_sqrt hb0
  have sc := Real.sq_sqrt hc0
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have h1 : Real.sqrt c ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := pow_le_pow_left₀ hsc htri 2
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]


/-- `(3) ⇒ photon-free positivity` (copy of `Companion.companionUnitary_imp_photonFree`): take `v = 0`. -/
theorem weilForm_zero (x : ℝ) : weilForm x (0 : ℝ → ℝ) = 0 := by
  have := weilForm_smul x 0 (0 : ℝ → ℝ)
  simpa using this

theorem isWindow_zero (y : ℝ) : IsWindow y (0 : ℝ → ℝ) where
  smooth := contDiff_const
  even := fun _ => rfl
  support := fun _ _ => rfl

theorem companionUnitary_imp_photonFree (h : CompanionUnitary) : RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  have h0 : heckeW 2 (0 : ℝ → ℝ) = 0 := by funext w; simp [heckeW]
  have := h 2 Nat.prime_two x hx g 0 hg (isWindow_zero x) (by rw [h0]; exact isWindow_zero x) hM (by simp [poleMoment])
  simpa [CompanionQ, weilForm_zero, h0] using this

/-- **M3, corollary: Mathlib's RH gives the Ramanujan bound** (`W(T_p v) ≤ 4 p W(v)` on photon-free windows, in fact on
all windows with windowed Hecke images). -/
theorem ramanujanBound_of_rh (hRH : _root_.RiemannHypothesis) : RamanujanBound := by
  intro p _ y hy v hv hTv _
  exact weilForm_heckeW_le_of_RH hRH (by linarith) hv hTv

/-- Photon-free positivity gives the Ramanujan bound (PFP ⇒ RH through the sealed hub, then M3). -/
theorem ramanujanBound_of_pf (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) : RamanujanBound :=
  ramanujanBound_of_rh (RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr hPF))

/-- **`PFP ⇒ CompanionUnitary`, unconditionally**: `WeilTriangle` from the polar form (Stitches), `RamanujanBound` from M3. -/
theorem companionUnitary_of_pf (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) : CompanionUnitary :=
  companionUnitary_of_pf_ramanujan hPF (ramanujanBound_of_pf hPF)

/-- **`CompanionUnitary ↔ PFP`**: the companion route has no content beyond photon-free positivity itself. -/
theorem companionUnitary_iff_pf :
    CompanionUnitary ↔ RH.Thesis.PhotonFree.PhotonFreePositivity :=
  ⟨companionUnitary_imp_photonFree, companionUnitary_of_pf⟩

/-- `CompanionUnitary ↔` Mathlib's `RiemannHypothesis` (through the sealed hub). -/
theorem companionUnitary_iff_mathlibRH : CompanionUnitary ↔ _root_.RiemannHypothesis :=
  companionUnitary_iff_pf.trans (RH.Hub.leaf_iff_photonFree.symm.trans RH.Hub.leaf_iff_mathlibRH)

/-- The Companion's remaining hypothesis packages, discharged: `WeilTriangle` (from PFP), `RamanujanBound` (from RH),
`HeckeSelfAdjointW` (on windows with windowed Hecke images, M7). -/
theorem companion_hypotheses_discharged :
    (RH.Thesis.PhotonFree.PhotonFreePositivity → WeilTriangle) ∧
    (_root_.RiemannHypothesis → RamanujanBound) ∧
    (∀ (y : ℝ) (p : ℕ), 0 < p → ∀ u v : ℝ → ℝ, IsWindow y u → IsWindow y v → IsWindow y (heckeW p u) →
      IsWindow y (heckeW p v) → HeckeSelfAdjointW y p u v) :=
  ⟨weilTriangle_of_pf, ramanujanBound_of_rh, fun _ _ hp _ _ hu hv hTu hTv =>
    heckeSelfAdjointW_of_windows hp hu hv hTu hTv⟩

end CompanionRoute

end RH.Plans.FillM3M7
