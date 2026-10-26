-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015 :: BrandtBridge.Bridge.FreeItems.logDeriv_F_conductor
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_FreeItems_logDeriv_F_conductor.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_D_zero', 'RH_CMStrip_F_eq_conductor_form'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Theorems.Thm_RH_CMStrip_D_zero
import Theorems.Thm_RH_CMStrip_F_eq_conductor_form
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

-- ---- from FreeItems.lean
/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace RH.DigammaSeries

open Filter Topology Finset Nat Complex

/-! ## Elementary helper lemmas -/

/-! ## The complex logarithmic Gamma sequence -/

/-! ## The series on the right half-plane -/

end RH.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace RH

noncomputable section

namespace FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

section Conductor
open Filter Topology Complex
open scoped Real
open CMStrip CMWindow Theta

variable {T : StripTarget}

/-- **The conductor term of the η level's explicit formula.** On `Re s < −1/2`, with `N₀` the first nonzero dual
index (`q/N₀ ≈ |D|`), the logarithmic derivative of the level's evolution `F` is
`−log((q/N₀)/4π²) − ψ(2−s) − ψ(s) − (log-derivative of 1 + R(·))(2−s)`, `ψ = Γ'/Γ = logDeriv Γ`.
The hypothesis `hRd` (differentiability of the tail factor `1 + R` at `2−s`) holds for `Re s < −1/2` because
`R(w) = Σ_{n>N₀} (D n/D N₀)(n/N₀)^{−w}` is an absolutely convergent Dirichlet series for `Re w > 5/2`
(`summable_dual_LSeries`); it is stated here as a hypothesis rather than proved. -/
theorem _root_.P2MW.S_RH_FreeItems_logDeriv_F_conductor.solution (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hD : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.F s =
      -Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) - logDeriv Complex.Gamma (2 - s)
        - logDeriv Complex.Gamma s - logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNr : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hc := L.c_ne
  set a : ℝ := (L.q / N₀) / (4 * π ^ 2) with ha_def
  have ha : 0 < a := by
    have := L.q_pos
    positivity
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set K : ℂ := -(L.D N₀ / (L.c * N₀)) with hK_def
  have hK : K ≠ 0 := by
    rw [hK_def]
    exact neg_ne_zero.mpr (div_ne_zero hN₀ (mul_ne_zero hc hNc))
  -- gamma facts
  have hΓd : ∀ t : ℂ, Complex.Gamma t ≠ 0 → DifferentiableAt ℂ Complex.Gamma t := by
    intro t ht
    apply Complex.differentiableAt_Gamma
    intro m hm
    exact ht (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
  have hΓs := hΓd s hΓ
  have hΓ2s := hΓd (2 - s) hΓ2
  -- local form
  have hev : L.F =ᶠ[𝓝 s] fun t => K * (((a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) *
      (Complex.Gamma t)⁻¹ * (1 + R L N₀ (2 - t))) := by
    have hopen : {t : ℂ | t.re < -1 / 2} ∈ 𝓝 s :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    filter_upwards [hopen, hG] with t ht hGt
    rw [F_eq_conductor_form L N₀ hN₀ hD ht hGt]
    have hcast : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = (a : ℂ) := by
      rw [ha_def]; push_cast; rfl
    rw [hcast, hK_def]
    ring
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s K hK]
  -- the four factors
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hdA : HasDerivAt (fun t : ℂ => (a : ℂ) ^ (1 - t)) ((a : ℂ) ^ (1 - s) * Complex.log a * (-1)) s := by
    have h1 : HasDerivAt (fun t : ℂ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    exact h1.const_cpow (Or.inl hac)
  have hA0 : (a : ℂ) ^ (1 - s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ (1 - t)) s = -Complex.log a := by
    rw [logDeriv_apply, hdA.deriv]
    field_simp
  have hdB : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (2 - t)) s :=
    DifferentiableAt.comp s (g := Complex.Gamma) hΓ2s h2s
  have hlB : logDeriv (fun t : ℂ => Complex.Gamma (2 - t)) s = -logDeriv Complex.Gamma (2 - s) := by
    show logDeriv (Complex.Gamma ∘ HSub.hSub 2) s = _
    rw [logDeriv_comp hΓ2s h2s]
    have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
    rw [this]; ring
  have hlC : logDeriv (fun t : ℂ => (Complex.Gamma t)⁻¹) s = -logDeriv Complex.Gamma s := by
    rw [logDeriv_apply, logDeriv_apply, (hΓs.hasDerivAt.fun_inv hΓ).deriv]
    field_simp
  have hdC : DifferentiableAt ℂ (fun t : ℂ => (Complex.Gamma t)⁻¹) s := hΓs.inv hΓ
  have hdD : DifferentiableAt ℂ (fun t : ℂ => 1 + R L N₀ (2 - t)) s :=
    DifferentiableAt.comp s (g := fun w => 1 + R L N₀ w) hRd h2s
  have hlD : logDeriv (fun t : ℂ => 1 + R L N₀ (2 - t)) s =
      -logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
    show logDeriv ((fun w => 1 + R L N₀ w) ∘ HSub.hSub 2) s = _
    rw [logDeriv_comp (f := fun w => 1 + R L N₀ w) hRd h2s]
    have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
    rw [this]; ring
  have hdA' : DifferentiableAt ℂ (fun t : ℂ => (a : ℂ) ^ (1 - t)) s := hdA.differentiableAt
  have hAB : logDeriv (fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) s =
      -Complex.log a - logDeriv Complex.Gamma (2 - s) := by
    rw [logDeriv_mul s hA0 hΓ2 hdA' hdB, hlA, hlB]; ring
  have hABC : logDeriv (fun t : ℂ => ((a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) *
      (Complex.Gamma t)⁻¹) s =
      -Complex.log a - logDeriv Complex.Gamma (2 - s) - logDeriv Complex.Gamma s := by
    rw [logDeriv_mul (f := fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t))
      (g := fun t : ℂ => (Complex.Gamma t)⁻¹) s (mul_ne_zero hA0 hΓ2) (inv_ne_zero hΓ)
      (hdA'.mul hdB) hdC, hAB, hlC]; ring
  rw [logDeriv_mul (f := fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t) * (Complex.Gamma t)⁻¹)
    (g := fun t : ℂ => 1 + R L N₀ (2 - t)) s (mul_ne_zero (mul_ne_zero hA0 hΓ2) (inv_ne_zero hΓ)) hR
    ((hdA'.mul hdB).mul hdC) hdD, hABC, hlD]
  ring

end Conductor

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

end FreeItems

end

end RH
