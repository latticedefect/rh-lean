import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace ConnesGreen
/-- Finite auxiliary certificate operator on the ORIGINAL physical carrier.
This does not replace either original full actor or the selected packet. -/
def canonicalFiniteCertificateOperator (t : ℝ) (S F : Finset CriticalZeros) (δ : ℝ) :
    Physical t →L[ℂ] Physical t :=
  δ • 1 + (∑ ρ ∈ F, InnerProductSpace.rankOne ℂ
    (positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ)
    (positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ)) -
  (∑ ρ ∈ S, InnerProductSpace.rankOne ℂ
    (negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ)
    (negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ))

/-- Tagged ORIGINAL positive and selected negative columns; repetitions and
linear dependencies are permitted, with no change of basis assumed. -/
def canonicalFiniteActorFamily (t : ℝ) (S F : Finset CriticalZeros) :
    ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) → Physical t :=
  Sum.elim (fun ρ => positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)
    (fun ρ => negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)

/-- Exact finite Gram compression of the error-paid certificate operator. -/
def canonicalFiniteCertificateGram (t : ℝ) (S F : Finset CriticalZeros) (δ : ℝ) :
    Matrix ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S})
      ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) ℂ :=
  fun i j => ⟪canonicalFiniteActorFamily t S F i,
    canonicalFiniteCertificateOperator t S F δ (canonicalFiniteActorFamily t S F j)⟫_ℂ


end ConnesGreen
