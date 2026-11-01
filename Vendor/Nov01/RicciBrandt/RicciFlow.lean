-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/RicciFlow.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.RicciFlow, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Vendor.Nov01.RicciBrandt.GoldenIrrationality

/-!
# Ricci flow on the Brandt graph — ported from Ch15 lean_ym

The discrete Ollivier-Ricci flow step w ↦ (1 − dt·κ)·w contracts
edges with positive curvature. The spectral gap (√q−1)² > 0 feeds
the Li-Yau → Münch W-entropy monotonicity chain.

Ported from lean_ym/YMClay/RicciFlow.lean. All proofs preserved.
-/

namespace RH.Thesis.RicciFlow

open Real

noncomputable section

def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_pos : 0 < φ := by
  unfold φ; have : Real.sqrt 5 > 0 := Real.sqrt_pos.mpr (by norm_num); linarith

theorem phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  nlinarith

theorem phi_minus_inv : φ - 1 / φ = 1 := by
  have hφ : φ ≠ 0 := ne_of_gt phi_pos
  field_simp; nlinarith [phi_sq]

def flowStep (dt κ w : ℝ) : ℝ := (1 - dt * κ) * w

theorem flowStep_contracts {dt κ : ℝ} (h : |1 - dt * κ| < 1)
    (w₁ w₂ : ℝ) (hw : w₁ ≠ w₂) :
    |flowStep dt κ w₁ - flowStep dt κ w₂| < |w₁ - w₂| := by
  show |(1 - dt * κ) * w₁ - (1 - dt * κ) * w₂| < |w₁ - w₂|
  rw [← mul_sub, abs_mul]
  exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hw)) h

theorem spectral_gap_pos (q : ℝ) (hq : 1 < q) :
    0 < (q + 1) - 2 * Real.sqrt q := by
  have hq_nn : (0 : ℝ) ≤ q := by linarith
  nlinarith [Real.sqrt_nonneg q, Real.sq_sqrt hq_nn, sq_nonneg (Real.sqrt q - 1)]

theorem orbitA_laplacian_sum : (3 - 1 / φ) + (3 + φ) = 7 := by
  have hφ : φ ≠ 0 := ne_of_gt phi_pos
  field_simp; nlinarith [phi_minus_inv, phi_sq]

theorem orbitA_laplacian_prod : (3 - 1 / φ) * (3 + φ) = 11 := by
  have hφ : φ ≠ 0 := ne_of_gt phi_pos
  field_simp; nlinarith [phi_sq]

end

end RH.Thesis.RicciFlow
