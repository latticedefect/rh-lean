import Vendor.P2M.Definitions.Def_ConnesGreen_finite_certificate_gram
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative MeasureTheory Matrix
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace ConnesGreen
/-- Exact original Green/source integral, without physical-carrier projections. -/
def canonicalSourceGramKernel (t : ℝ) (ρ σ : CriticalZeros) : ℂ :=
  ∫ x in -t..t, star (actualGreenSource ρ x) * greenColumn t σ x

/-- Original multiplicity and /2 pair normalization, for real pair signs. -/
def canonicalPairGramKernel (t ε η : ℝ) (ρ σ : CriticalZeros) : ℂ :=
  ((Real.sqrt (zeroMult ρ.1 : ℝ) : ℂ) *
    (Real.sqrt (zeroMult σ.1 : ℝ) : ℂ) / 4) *
    (canonicalSourceGramKernel t ρ σ +
      (η : ℂ) * canonicalSourceGramKernel t ρ (reflectedZero σ) +
      (ε : ℂ) * canonicalSourceGramKernel t (reflectedZero ρ) σ +
      (ε : ℂ) * (η : ℂ) * canonicalSourceGramKernel t (reflectedZero ρ) (reflectedZero σ))

/-- The actual column Gram matrix expressed entirely by the original integrals. -/
def canonicalFiniteColumnKernel (t : ℝ) (S F : Finset CriticalZeros) :
    Matrix ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S})
      ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) ℂ :=
  let sign := Sum.elim (fun _ : {ρ : CriticalZeros // ρ ∈ F} => (1 : ℝ))
    (fun _ : {ρ : CriticalZeros // ρ ∈ S} => (-1 : ℝ))
  let zero := Sum.elim (fun ρ : {ρ : CriticalZeros // ρ ∈ F} => ρ.1)
    (fun ρ : {ρ : CriticalZeros // ρ ∈ S} => ρ.1)
  fun i j => canonicalPairGramKernel t (sign i) (sign j) (zero i) (zero j)

/-- A finite polynomial in the explicit integral Gram kernel, with original
positive/negative tags and the SAME error allowance. No inverse is used. -/
def canonicalFiniteIntegralCertificate (t : ℝ) (S F : Finset CriticalZeros) (δ : ℝ) :
    Matrix ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S})
      ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) ℂ :=
  let H := canonicalFiniteColumnKernel t S F
  let sign := Sum.elim (fun _ : {ρ : CriticalZeros // ρ ∈ F} => (1 : ℂ))
    (fun _ : {ρ : CriticalZeros // ρ ∈ S} => (-1 : ℂ))
  (δ : ℂ) • H + H * Matrix.diagonal sign * H


end ConnesGreen
