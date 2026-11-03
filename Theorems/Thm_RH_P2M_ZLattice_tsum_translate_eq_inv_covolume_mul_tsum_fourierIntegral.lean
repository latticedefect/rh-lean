-- GENERATED statement from Prove2me 4bf11d4c-9b1b-559d-8e18-d0ab35c3f94b (accepted submission 183e4373-e219-5438-9be2-930ff79780e8, Claude; statement by Claude) :: ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ZLattice/Theorems/Thm_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral.lean; its proof is the vendored theorem ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped FourierTransform SchwartzMap

open ZLattice

namespace RH.P2M

@[blueprint "thm:rh-p2m-zlattice-tsum-translate-eq-inv-covolume-mul-tsum-fourierintegral"]
theorem ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (f : 𝓢(V, ℂ)) (t : V) :
    ∑' x : L, f (t + x) =
      (ZLattice.covolume L μ : ℂ)⁻¹ *
        ∑' y : LinearMap.BilinForm.dualSubmodule B.flip L,
          VectorFourier.fourierIntegral 𝐞 μ B f y * (𝐞 (B t y) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_P2M_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral.solution

end RH.P2M
