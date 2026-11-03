import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Vendor.P2M.Definitions.Def_Zeta23_Defs

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — Taper/Basic.lean.  Definitions of the test family
[subsec:family] for generic parameters (ϱ : ℝ → ℝ) (L w : ℝ), and the basic facts of the sentence
after [eq:phidef].  Bodies are literally those of Zeta23/Defs.lean so that
P.phi T = Taper.phi P.ϱ (P.L T) P.w etc. are rfl (bridges in Zeta23/Taper.lean).

Sub-file map (umbrella = Zeta23/Taper.lean):
  Basic   — defs, support/plateau/evenness/C³
  Norms   — [eq:phinorms], [eq:abdef], c_ϱ, C₁, smoothstep
  Strip   — [eq:hfbound] specialized to φ
  Decay   — [eq:gbounds], [eq:psidef], [eq:psiints]
  Fourier — φ̂, Φ real/even/continuous, [eq:PhigA] facts, Plancherel, [eq:Phi2FT]
  Zeta23/Taper.lean — umbrella + the consumer-facing `Params` layer
-/

open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23




namespace Taper

/-! ### Constants depending only on ϱ  [eq:phinorms] -/

/-- `‖ϱ'‖_∞`. -/
noncomputable def supDeriv (ϱ : ℝ → ℝ) : ℝ := ⨆ x : ℝ, |deriv ϱ x|

/-- `‖ϱ''‖₁`. -/
noncomputable def l1Deriv2 (ϱ : ℝ → ℝ) : ℝ := ∫ x : ℝ, |deriv (deriv ϱ) x|

/-- [eq:phinorms]: "`c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁ (≥ 4)`".  Body literally equal to `Params.crho`. -/
noncomputable def cRho (ϱ : ℝ → ℝ) : ℝ :=
  4 * (⨆ x : ℝ, |deriv ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv ϱ) x|



/-! ### The taper φ [eq:phidef], a, b [eq:abdef], Φ, g, A_φ [eq:PhigA], ψ [eq:psidef] -/

variable (ϱ : ℝ → ℝ) (L w : ℝ)

/-- [eq:phidef]: "`φ(u) := ϱ((L/2 − |u|)/w)`, `u ∈ ℝ`". -/
noncomputable def phi (u : ℝ) : ℝ := ϱ ((L / 2 - |u|) / w)

/-- [eq:abdef]: "`a := L⁻¹ ∫ φ²`". -/
noncomputable def aConst : ℝ := L⁻¹ * ∫ u : ℝ, (phi ϱ L w u) ^ 2

/-- [eq:abdef]: "`b := L⁻¹ ∫ φ⁴`". -/
noncomputable def bConst : ℝ := L⁻¹ * ∫ u : ℝ, (phi ϱ L w u) ^ 4

/-- `φ̂(z) = h_φ(z) = ∫ φ(u) e^{izu} du` (paper convention, complex argument). -/
noncomputable def phiHat (z : ℂ) : ℂ := paperFT (fun u => (phi ϱ L w u : ℂ)) z

/-- `φ̂` on the real line as a real number. -/
noncomputable def phiHatR (r : ℝ) : ℝ := (phiHat ϱ L w (r : ℂ)).re

/-- [eq:PhigA]: "`Φ := (φ²)^`" (complex argument). -/
noncomputable def Phi (z : ℂ) : ℂ := paperFT (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) z

/-- `Φ` on the real line as a real number. -/
noncomputable def PhiR (r : ℝ) : ℝ := (Phi ϱ L w (r : ℂ)).re

/-- [eq:PhigA]: "`g := φ² ⋆ φ²`", `(v ⋆ v)(y) := ∫ v(u) v(u+y) du`. -/
noncomputable def g (y : ℝ) : ℝ := Params.autocorr (fun u => (phi ϱ L w u) ^ 2) y

/-- [eq:PhigA]: "`A_φ := φ ⋆ φ`". -/
noncomputable def Aphi (y : ℝ) : ℝ := Params.autocorr (phi ϱ L w) y

/-- [eq:psidef]: "`ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))` (`r ∈ ℝ`)".  At `r = 0` the paper's
value is `L` (the other two entries are `+∞`); this is made explicit because Lean's
`2 / 0 = 0`. -/
noncomputable def psi (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (cRho ϱ / (w * r ^ 2)))

/-! ### Basic properties of φ (the sentence after [eq:phidef]):
"`φ ∈ C_c³(ℝ)` is even, `0 ≤ φ ≤ 1`, `supp φ = [−L/2, L/2]`, `φ = 1` on `[−L/2+w, L/2−w]`" -/

section Basic
variable {ϱ L w}












end Basic


/-- `C₁ := ‖φ''‖₁` [prop:tail]. -/
noncomputable def C1 (ϱ : ℝ → ℝ) (L w : ℝ) : ℝ := ∫ u, |deriv (deriv (phi ϱ L w)) u|

end Taper

end Zeta23
