import RHClose.BandHypotheses299
import RHClose.LegendreBlock

/-!
# BandLegendre299 -- stability on `(1, 2.99]` from the even-Legendre block pencil

`BandHypotheses299.stability_band_299_of_hM` reduces the base band to the
monomial block pencil `hM`; `LegendreBlock.hM_of_legendre` derives `hM` from the
same pencil written in the even-Legendre basis, whose Gram is diagonal
(`2a/(4i+1)`, condition number `177`).  Composed: stability on `(1, 2.99]` rests
on the Legendre pencil alone, the form whose certified margin needs ≈ 11 digits
(receipt `sage/_out/299_legendre_block_margin.json`) instead of ≈ 105.  With the
width-induction step this gives RH (`BandKernel.rh_of_band_299_and_step`).
-/

namespace RHClose.BandLegendre299

open RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open RiemannHypothesis.MatrixBlock RiemannHypothesis.BandKernel
open RHClose.LegendreBlock

noncomputable section

theorem halfWidth_x₀_pos : 0 < halfWidth x₀ := by
  unfold halfWidth x₀
  have : 0 < Real.log (299 / 100 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- **Stability on `(1, 2.99]` from the even-Legendre pencil.** -/
theorem stability_band_299_of_legendrePencil
    (hML : ∀ d : Fin J₀ → ℝ,
      lam * (∑ i : Fin J₀, d i ^ 2 * (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)))
        ≤ ∑ i : Fin J₀, ∑ l : Fin J₀,
            d i * d l * crossForm x₀ T₀ (halfWidth x₀)
              (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ))) :
    ∀ y : ℝ, 1 < y → y ≤ x₀ → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  RHClose.BandHypotheses299.stability_band_299_of_hM
    (hM_of_legendre halfWidth_x₀_pos hML)

/-- **RH from the even-Legendre pencil at `(2.99, 45, 45)` and the width step.** -/
theorem rh_of_legendrePencil_and_step {c : ℝ} (hc : 1 < c)
    (hML : ∀ d : Fin J₀ → ℝ,
      lam * (∑ i : Fin J₀, d i ^ 2 * (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)))
        ≤ ∑ i : Fin J₀, ∑ l : Fin J₀,
            d i * d l * crossForm x₀ T₀ (halfWidth x₀)
              (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ)))
    (hstep : ∀ n, WidthInduction.StepCondition
      (WidthInduction.rung x₀ c n) (WidthInduction.rung x₀ c (n + 1))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  WidthInduction.rh_of_base_and_step hx₀ hc
    (fun y hy hyle ↦ stability_band_299_of_legendrePencil hML y hy hyle) hstep

#print axioms halfWidth_x₀_pos
#print axioms stability_band_299_of_legendrePencil
#print axioms rh_of_legendrePencil_and_step

end

end RHClose.BandLegendre299
