import Vendor.P2M.Definitions.Def_ConnesGreen_integral_certificate_kernel
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace ConnesGreen
/-- Auxiliary finite synthesis of the ORIGINAL positive F columns on the
ORIGINAL physical carrier. The full positive actor remains unchanged. -/
def canonicalFinitePositiveSynthesis (t : ℝ) (F : Finset CriticalZeros) :
    ℓ²({ρ : CriticalZeros // ρ ∈ F}, ℂ) →L[ℂ] Physical t :=
  columnSynthesis
    (fun ρ => positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)
    (by exact Summable.of_finite)

/-- Exact finite correction on the ORIGINAL selected negative coefficient space.
Only the positive coefficient covariance is inverted, with positive δI. -/
def canonicalFiniteSelectedCorrection (t : ℝ) (ht : 0 < t)
    (S F : Finset CriticalZeros) (δ : ℝ) :
    ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) :=
  let P := canonicalFinitePositiveSynthesis t F
  let N := canonicalSelectedSynthesis t ht S
  δ • 1 - N.adjoint ∘L N + (P.adjoint ∘L N).adjoint ∘L
    Ring.inverse (P.adjoint ∘L P + δ • 1) ∘L (P.adjoint ∘L N)


end ConnesGreen
