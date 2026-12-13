import TopDoor
import Vendor.Whole.Nov20.KerrOfRH.KerrOfRH
import Vendor.Whole.Nov16.TouchStep
import Vendor.Whole.Nov16.Bootstrap

/-!
# AlpoTopKerr — what the compiled outside construction gives the Kerr picture and the ergosphere touch

On the door `RH.AlpoTopShape.everyCharacter_of_vWin_hyps` (their `TopShape`, `TopPlug` and Green's classification compiled
here): from `VWin` and an inhabited `HypsAlt`,
* `kerrPicture_of_vWin_hyps`: the record's whole Kerr picture (`RH.KerrOfRH.KerrPicture`);
* `touch_step_of_vWin_hyps`: the step across the ergospheres' touch at every rung, `RH.TouchStep.rh_iff_touch_step`;
* `stretch_residual_of_vWin_hyps`: the residual at every touch ratio is nonnegative, `RH.TouchStep.rh_iff_stretch_residual`;
* `widen_core_ge_three_of_vWin_hyps`: the live path's open statement at every `n ≥ 3`;
and, with no hypothesis, `green_kerr_degree`: their Green classification with each factor of the cuspidal degree written
as the gap between the powers of the two horizons of the prime's Kerr hole (`RH.Bootstrap.Kerr.rung_horizons`).
-/

set_option autoImplicit false

namespace RH.AlpoTopKerr

open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- **The Kerr picture from their construction's two inputs.** On the proof path it carries every Kerr equivalence of
the record (horizons coinciding at every zero, Hecke pairs within the Ramanujan circle, heat paid by the turn, zeros in the
gap between the slits) to this route. -/
theorem kerrPicture_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) : RH.KerrOfRH.KerrPicture :=
  RH.KerrOfRH.kerrPicture_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV h)

/-- **The step across the ergospheres' touch, at every rung.** For every `n ≥ 2`, positivity on the pole-free windows of
level `n` gives `0 ≤ weilForm n g` for every smooth even pole-free `g` vanishing beyond the touch angle of rung `n + 2`.
On the proof path it is the widening step read as the touch of the two ergosurfaces. -/
theorem touch_step_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → (∀ w, g (-w) = g w) →
        (∀ w, RH.TouchStep.touch ((n : ℝ) + 2) < |w| → g w = 0) → RH.Thesis.poleMoment g = 0 →
          0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.TouchStep.rh_iff_touch_step.mp (RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps hV h)

/-- **The residual at every touch ratio is nonnegative.** On the proof path it is the dilation form of the step: the
stretch by `touch (n + 2) / touch (n + 1)` leaves a nonnegative residual. -/
theorem stretch_residual_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
        0 ≤ RH.TouchStep.stepResidual (RH.TouchStep.touch ((n : ℝ) + 2) / RH.TouchStep.touch ((n : ℝ) + 1)) n g :=
  RH.TouchStep.rh_iff_stretch_residual.mp (RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps hV h)

/-- **The live path's open statement from their construction's two inputs**, through the sealed `AlpoClose`. -/
theorem widen_core_ge_three_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) (n : ℕ) (hn : 3 ≤ n)
    (hpf : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.AlpoClose.widen_core_ge_three_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV h) n hn hpf

/-- **Green's cuspidal degrees in the Kerr hole of the prime.** For a prime `g`, every label datum and `d > 0`, the
cuspidal characters of `GL_d(𝔽_g)` are parametrised as in Green's classification, with degree
`Π_{1 ≤ i < d} ((2 r₊)^i − (2 r₋)^i)`, where `r₊ = g/2` and `r₋ = ½` are the horizons of the Kerr hole of `g`
(`M = (g + 1)/4`, `a = √g/2`). On the proof path it is `TopShape`'s hypothesis written on the record's Kerr hole. -/
theorem green_kerr_degree (g : ℕ) [hg : Fact g.Prime] (L : GlobalTheory.GLq.LabelDatum g) (d : ℕ) (hd : 0 < d) :
    ∃ τ : Polynomial (ZMod g) → GlobalTheory.GLq.Gn g d → ℂ,
      (∀ P, GlobalTheory.GLq.IsPrimeLab d P → GlobalTheory.GLq.IsCuspOf L P (τ P) ∧
        τ P 1 = ∏ i ∈ Finset.Ico 1 d,
          (((2 * RH.KerrComplexTime.rp (((g : ℝ) + 1) / 4) (Real.sqrt g / 2)) ^ i
            - (2 * RH.KerrComplexTime.rm (((g : ℝ) + 1) / 4) (Real.sqrt g / 2)) ^ i : ℝ) : ℂ)) ∧
      (∀ P P', GlobalTheory.GLq.IsPrimeLab d P → GlobalTheory.GLq.IsPrimeLab d P' → τ P = τ P' → P = P') ∧
      ∀ χ : GlobalTheory.GLq.Gn g d → ℂ, GlobalTheory.GLq.IsCusp χ → ∃ P, GlobalTheory.GLq.IsPrimeLab d P ∧ χ = τ P := by
  obtain ⟨τ, h1, h2, h3⟩ := RH.AlpoTopShape.green g L d hd
  refine ⟨τ, fun P hP => ⟨(h1 P hP).1, ?_⟩, h2, h3⟩
  rw [(h1 P hP).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hg1 : (1 : ℝ) < g := by exact_mod_cast hg.out.one_lt
  obtain ⟨hr, hm⟩ := RH.Bootstrap.Kerr.rung_horizons hg1
  rw [hr, hm]
  push_cast
  ring

/-- `2 √x^n sinh(n · ½ log x) = x^n − 1` for `x > 0`. -/
theorem two_sqrt_pow_sinh {x : ℝ} (hx : 0 < x) (n : ℕ) :
    2 * Real.sqrt x ^ n * Real.sinh (n * (Real.log x / 2)) = x ^ n - 1 := by
  have hs : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_nat_mul, hs]
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hn : (0 : ℝ) < Real.sqrt x ^ n := pow_pos hs0 n
  have hxn : x ^ n = (Real.sqrt x ^ 2) ^ n := by rw [hsq]
  rw [hxn]
  field_simp
  ring

/-- **Green's cuspidal degrees as the photon's boosts at the touch.** For a prime `g`, the cuspidal characters of
`GL_d(𝔽_g)` (Green's classification, proved in the compiled tree) have degree
`Π_{1 ≤ i < d} 2 g^{i/2} sinh(i · touch (g + 1))`, `touch (g + 1) = ½ log g` the touch angle of the rung of `g`. On the
proof path it is `TopShape`'s hypothesis read at the ergospheres' touch: each factor is the photon's boost at `i` times the
touch angle. -/
theorem green_degree_touch (g : ℕ) [hg : Fact g.Prime] (L : GlobalTheory.GLq.LabelDatum g) (d : ℕ) (hd : 0 < d) :
    ∃ τ : Polynomial (ZMod g) → GlobalTheory.GLq.Gn g d → ℂ,
      (∀ P, GlobalTheory.GLq.IsPrimeLab d P → GlobalTheory.GLq.IsCuspOf L P (τ P) ∧
        τ P 1 = ∏ i ∈ Finset.Ico 1 d,
          ((2 * Real.sqrt g ^ i * Real.sinh (i * RH.TouchStep.touch ((g : ℝ) + 1)) : ℝ) : ℂ)) ∧
      (∀ P P', GlobalTheory.GLq.IsPrimeLab d P → GlobalTheory.GLq.IsPrimeLab d P' → τ P = τ P' → P = P') ∧
      ∀ χ : GlobalTheory.GLq.Gn g d → ℂ, GlobalTheory.GLq.IsCusp χ → ∃ P, GlobalTheory.GLq.IsPrimeLab d P ∧ χ = τ P := by
  obtain ⟨τ, h1, h2, h3⟩ := RH.AlpoTopShape.green g L d hd
  refine ⟨τ, fun P hP => ⟨(h1 P hP).1, ?_⟩, h2, h3⟩
  rw [(h1 P hP).2]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hg1 : (1 : ℝ) < g := by exact_mod_cast hg.out.one_lt
  rw [RH.TouchStep.touch_eq (by linarith), add_sub_cancel_right, two_sqrt_pow_sinh (by linarith) i]
  norm_cast

end RH.AlpoTopKerr

#print axioms RH.AlpoTopKerr.kerrPicture_of_vWin_hyps
#print axioms RH.AlpoTopKerr.touch_step_of_vWin_hyps
#print axioms RH.AlpoTopKerr.stretch_residual_of_vWin_hyps
#print axioms RH.AlpoTopKerr.widen_core_ge_three_of_vWin_hyps
#print axioms RH.AlpoTopKerr.green_kerr_degree
#print axioms RH.AlpoTopKerr.two_sqrt_pow_sinh
#print axioms RH.AlpoTopKerr.green_degree_touch
