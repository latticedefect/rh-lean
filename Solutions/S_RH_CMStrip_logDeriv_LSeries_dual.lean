-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.logDeriv_LSeries_dual
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['abscissa_dual_lt'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_logDeriv_LSeries_dual.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_D_zero', 'RH_CMStrip_LSeries_dual_factor'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Theorems.Thm_RH_CMStrip_D_zero
import Theorems.Thm_RH_CMStrip_LSeries_dual_factor
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelLogDeriv.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open WeilWindow CMWindow Theta

variable {T : StripTarget}

/-! ### The dual side

The dual coefficients `D` vanish below the window, but they are **not** supported on multiples of `N₀` (the first
nonzero index), so `D̃(m) := D(N₀ m)/D(N₀)` does not recover `LSeries D`: `LSeries D w = D N₀ · N₀^{−w} · (1 + R w)`
with `R w = Σ_{n>N₀} (D n/D N₀) (n/N₀)^{−w}` (`LSeries_dual_factor`) is a series in the *frequencies* `log (n/N₀)`,
`n/N₀ ∈ ℚ`, not a Dirichlet series in an integer variable. The Dirichlet inverse (`Λ = (a·log) ⋆ a'`) therefore has no
meaning for `1 + R`: the quotient `(n/N₀)` lives in a multiplicative semigroup of positive rationals, and the prime
comb of the dual side would need a Dirichlet convolution on that semigroup, which `ArithmeticFunction ℂ` does not
model. So no `vonMangoldtOf D D'` identity is stated. What is true and proved below is the structural part: the
logarithmic derivative of the dual series is `−log N₀ + (1+R)'/(1+R)`, with `1 + R` differentiable. -/

private lemma abscissa_dual_lt (L : StripLevel T) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeries.abscissaOfAbsConv L.D < w.re := by
  have hy : (5 / 2 : ℝ) < ((((5 / 2 : ℝ) + w.re) / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum : LSeriesSummable L.D ((((5 / 2 : ℝ) + w.re) / 2 : ℝ) : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) hy ⟨6, fun n _ => ?_⟩
    have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [this]; exact L.dual_bound n
  refine lt_of_le_of_lt hsum.abscissaOfAbsConv_le ?_
  rw [Complex.ofReal_re]
  exact_mod_cast (by linarith : ((5 / 2 : ℝ) + w.re) / 2 < w.re)

/-- **Item 3 (what is provable).** On `Re w > 5/2`, where `LSeries D w ≠ 0`, `1 + R` is differentiable at `w` and
`(LSeries D)'/(LSeries D) = −log N₀ + (1 + R)'/(1 + R)`. -/
theorem _root_.P2MW.S_RH_CMStrip_logDeriv_LSeries_dual.solution (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) (hne : LSeries L.D w ≠ 0) :
    DifferentiableAt ℂ (fun z => 1 + R L N₀ z) w ∧
      logDeriv (LSeries L.D) w = -(Real.log N₀ : ℂ) + logDeriv (fun z => 1 + R L N₀ z) w := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hopen : IsOpen {z : ℂ | 5 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : LSeries L.D =ᶠ[𝓝 w] fun z => (L.D N₀ * (N₀ : ℂ) ^ (-z)) * (1 + R L N₀ z) := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact LSeries_dual_factor L N₀ hN₀ hbelow hz
  have hK : HasDerivAt (fun z : ℂ => L.D N₀ * (N₀ : ℂ) ^ (-z))
      (L.D N₀ * ((N₀ : ℂ) ^ (-w) * (Complex.log N₀ * (-1)))) w :=
    (((hasDerivAt_id w).neg.const_cpow (Or.inl hNc)).const_mul (L.D N₀)).congr_deriv
      (by show _ = _; simp only [Pi.neg_apply, id]; ring)
  have hKne : L.D N₀ * (N₀ : ℂ) ^ (-w) ≠ 0 :=
    mul_ne_zero hN₀ (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (neg_ne_zero.mpr (fun h => by simp [h] at hw; linarith)) |>.mpr hNc)
  have hgd : DifferentiableAt ℂ (LSeries L.D) w :=
    (LSeries_hasDerivAt (abscissa_dual_lt L hw)).differentiableAt
  have hKne' : ∀ z : ℂ, 5 / 2 < z.re → L.D N₀ * (N₀ : ℂ) ^ (-z) ≠ 0 := fun z hz =>
    mul_ne_zero hN₀ (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (neg_ne_zero.mpr (fun h => by simp [h] at hz; linarith)) |>.mpr hNc)
  have hR : (fun z => 1 + R L N₀ z) =ᶠ[𝓝 w] fun z => LSeries L.D z / (L.D N₀ * (N₀ : ℂ) ^ (-z)) := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    rw [LSeries_dual_factor L N₀ hN₀ hbelow hz]
    have hcz : (N₀ : ℂ) ^ (-z) ≠ 0 := right_ne_zero_of_mul (hKne' z hz)
    field_simp
  have hRd : DifferentiableAt ℂ (fun z => 1 + R L N₀ z) w :=
    (hgd.div hK.differentiableAt hKne).congr_of_eventuallyEq hR
  refine ⟨hRd, ?_⟩
  have hRne : 1 + R L N₀ w ≠ 0 := by
    intro h
    apply hne
    rw [LSeries_dual_factor L N₀ hN₀ hbelow hw, h, mul_zero]
  have hlogK : logDeriv (fun z : ℂ => L.D N₀ * (N₀ : ℂ) ^ (-z)) w = -(Real.log N₀ : ℂ) := by
    have hcw : (N₀ : ℂ) ^ (-w) ≠ 0 := right_ne_zero_of_mul hKne
    rw [logDeriv_apply, hK.deriv, Complex.natCast_log]
    field_simp
  have hKd := hK.differentiableAt
  have h1 : logDeriv (LSeries L.D) w =
      logDeriv (fun z => (L.D N₀ * (N₀ : ℂ) ^ (-z)) * (1 + R L N₀ z)) w := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have h2 := logDeriv_mul (f := fun z : ℂ => L.D N₀ * (N₀ : ℂ) ^ (-z)) (g := fun z => 1 + R L N₀ z) w
    hKne hRne hKd hRd
  rw [h1]
  exact h2.trans (by rw [hlogK])

end CMStrip
end
end RH
