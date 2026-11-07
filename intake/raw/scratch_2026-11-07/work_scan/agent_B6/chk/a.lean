import Mathlib
import Theorems
import Vendor
import Definitions
set_option autoImplicit false
-- IN_DAG confirmations (dupscan matches), stated with the intake statements
example (s : ℂ) : (Complex.cpow : ℂ → ℂ → ℂ) = Complex.cpow := rfl
example : ∀ (s : ℂ) {y : ℝ}, 0 < y → HasDerivAt (fun (t : ℝ) => (↑t : ℂ) ^ s) (s * (↑y : ℂ) ^ (s - 1)) y :=
  fun s y hy => P2MW.S_RH_Bessel_ArchBessel_mul_besselKernel_eq_mul_sub.RH.Bessel.ArchBessel.IndexRecAux.hasDerivAt_ofReal_cpow s hy
example : ∀ (s : ℂ), (RH.Thesis.GraphCasimir.casimir s).im = s.im * (1 - 2 * s.re) := fun s => RH.Thesis.GraphCasimir.casimir_im_eq s
example : ∀ {p : ℕ} (B : RH.BrandtTower p) (v : Fin B.H → ℂ), 0 ≤ (B.ip v v).re := fun B v => P2MW.S_RH_BrandtTower_ip_self_re_nonneg.solution B v
example : RH.FLT167.frobMat * RH.Thesis.GoldenFive.brandt167 = RH.Thesis.GoldenFive.brandt167 * RH.FLT167.frobMat := by
  have := @RH.Thesis.FLT167.frobMat_comm
  sorry
-- new-door reductions
example {p : ℕ} (B : RH.BrandtTower p)
    (harch : ∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g))
    (ve : (ℝ → ℝ) → Fin B.H → ℂ)
    (hGe : ∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → (∀ (u : ℝ), g (-u) = g u) → RH.WeilParity.weil (RH.WeilParity.conv g g) = (B.ip (ve g) (ve g)).re) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.riemannHypothesis_of_evenSector' (RH.PencilGaps.evenSectorPositive_of_eichlerGram B ve hGe)
#print axioms RH.PencilGaps.evenSectorPositive_of_eichlerGram
