-- VENDORED from intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean@fd8c500b (whole file; commit fd8c500b, the Fourier transform splits Sonin space into its +1 and -1 parts): the module laid out at Gate A as Plans.Nov07.SoninFourier, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit47. Do not edit; regenerate.
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Definitions.Def_RH_Thesis_CC_Skel

/-!
# SoninFourier: the Fourier transform splits Sonin's space into its ±1 parts

Tom: "The± plane split", "we have spliiting asa well", "File the Lean" (hints register H98).

On even Schwartz functions the Fourier transform is an involution, and it maps Sonin's space `IsSonin l` (even, vanishing
on `[-l, l]`, with Fourier transform vanishing on `[-l, l]`) into itself. So every Sonin function is the sum of a Sonin
function fixed by the Fourier transform and a Sonin function it negates.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean`.
Checked with the lean-lsp `lean_run_code` at the pin: every theorem below depends on `[propext, Classical.choice, Quot.sound]`.
-/

namespace RH.Thesis.CC.Skel.Fourier

open RH.Thesis.CC.Skel
open scoped FourierTransform

/-- The Fourier transform of an even Schwartz function is even: `𝓕 f (-w) = 𝓕 f w`. -/
theorem fourier_neg_of_even_vendored (f : SchwartzMap ℝ ℂ) (hf : ∀ x, f (-x) = f x) (w : ℝ) :
    𝓕 (f : ℝ → ℂ) (-w) = 𝓕 (f : ℝ → ℂ) w := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  have hfe : (fun x => (f : ℝ → ℂ) (-x)) = (f : ℝ → ℂ) := funext hf
  rw [hfe]

/-- On an even Schwartz function the Fourier transform is an involution: `𝓕 (𝓕 f) = f`. -/
theorem fourier_fourier_of_even_vendored (f : SchwartzMap ℝ ℂ) (hf : ∀ x, f (-x) = f x) :
    𝓕 (𝓕 (f : ℝ → ℂ)) = (f : ℝ → ℂ) := by
  have hF : 𝓕 (f : ℝ → ℂ) = (𝓕 f : SchwartzMap ℝ ℂ) := (SchwartzMap.fourier_coe f).symm
  have h2 : 𝓕⁻ (𝓕 (f : ℝ → ℂ)) = (f : ℝ → ℂ) :=
    f.continuous.fourierInv_fourier_eq f.integrable (by rw [hF]; exact (𝓕 f).integrable)
  have hneg : (fun x => 𝓕 (f : ℝ → ℂ) (-x)) = 𝓕 (f : ℝ → ℂ) := funext (fourier_neg_of_even_vendored f hf)
  rw [← hneg, ← Real.fourierInv_eq_fourier_comp_neg]
  exact h2

/-- The Fourier transform maps Sonin's space at cutoff `l` into itself. -/
theorem isSonin_fourier_vendored {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (h : IsSonin l ξ) : IsSonin l (𝓕 ξ) := by
  obtain ⟨he, ht, hb⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [SchwartzMap.fourier_coe]; exact fourier_neg_of_even_vendored ξ he x
  · intro x hx; rw [SchwartzMap.fourier_coe]; exact hb x hx
  · intro y hy; rw [SchwartzMap.fourier_coe, fourier_fourier_of_even_vendored ξ he]; exact ht y hy

/-- On Sonin's space the Fourier transform is an involution: `𝓕 (𝓕 ξ) = ξ`. -/
theorem fourier_fourier_of_isSonin_vendored {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (h : IsSonin l ξ) :
    𝓕 (𝓕 ξ) = ξ := by
  ext x
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_fourier_of_even_vendored ξ h.1]

/-- Sonin's space at cutoff `l` is closed under addition. -/
theorem isSonin_add_vendored {l : ℝ} {ξ η : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) (hη : IsSonin l η) :
    IsSonin l (ξ + η) := by
  obtain ⟨a1, a2, a3⟩ := hξ; obtain ⟨b1, b2, b3⟩ := hη
  refine ⟨fun x => by simp [a1 x, b1 x], fun x hx => by simp [a2 x hx, b2 x hx], fun y hy => ?_⟩
  have ha := a3 y hy; have hb := b3 y hy
  rw [← SchwartzMap.fourier_coe] at ha hb ⊢
  rw [FourierAdd.fourier_add]; simp [ha, hb]

/-- Sonin's space at cutoff `l` is closed under complex scalar multiplication. -/
theorem isSonin_smul_vendored {l : ℝ} (c : ℂ) {ξ : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) :
    IsSonin l (c • ξ) := by
  obtain ⟨a1, a2, a3⟩ := hξ
  refine ⟨fun x => by simp [a1 x], fun x hx => by simp [a2 x hx], fun y hy => ?_⟩
  have ha := a3 y hy
  rw [← SchwartzMap.fourier_coe] at ha ⊢
  rw [FourierSMul.fourier_smul]; simp [ha]

/-- Every Sonin function is the sum of a Sonin function fixed by the Fourier transform and a Sonin function the Fourier
transform negates: `ξ = ξ₊ + ξ₋` with `𝓕 ξ₊ = ξ₊`, `𝓕 ξ₋ = -ξ₋`, both in Sonin's space at cutoff `l`. -/
theorem isSonin_pm_split_vendored {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (h : IsSonin l ξ) :
    ∃ ξp ξm : SchwartzMap ℝ ℂ, IsSonin l ξp ∧ IsSonin l ξm ∧ 𝓕 ξp = ξp ∧ 𝓕 ξm = -ξm ∧
      ξ = ξp + ξm := by
  have hF := fourier_fourier_of_isSonin_vendored h
  refine ⟨(1 / 2 : ℂ) • (ξ + 𝓕 ξ), (1 / 2 : ℂ) • (ξ + (-1 : ℂ) • 𝓕 ξ), ?_, ?_, ?_, ?_, ?_⟩
  · exact isSonin_smul_vendored _ (isSonin_add_vendored h (isSonin_fourier_vendored h))
  · exact isSonin_smul_vendored _ (isSonin_add_vendored h (isSonin_smul_vendored _ (isSonin_fourier_vendored h)))
  · rw [FourierSMul.fourier_smul, FourierAdd.fourier_add, hF, add_comm]
  · rw [FourierSMul.fourier_smul, FourierAdd.fourier_add, FourierSMul.fourier_smul, hF]
    ext x; simp
  · ext x; simp; ring

end RH.Thesis.CC.Skel.Fourier
