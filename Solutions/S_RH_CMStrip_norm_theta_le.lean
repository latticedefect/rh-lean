-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.norm_theta_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['exp_theta_eq', 'inv_one_sub_exp_le', 'sq_mul_exp_le'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_norm_theta_le.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from StripTendsto.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

private lemma exp_theta_eq {q : ℝ} (hq : 0 < q) (n : ℕ) (t : ℝ) :
    Real.exp (-2 * π * n * t / Real.sqrt q) = Real.exp (-((n : ℝ) * t / scale q)) := by
  congr 1
  unfold scale
  have : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp

private lemma sq_mul_exp_le {X t : ℝ} (hX : 0 < X) (ht : 1 ≤ t) (n : ℕ) :
    (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / X)) ≤
      32 * X ^ 2 * Real.exp (-(3 / 4 * ((n : ℝ) * t / X))) := by
  have ht0 : 0 < t := by linarith
  set u : ℝ := (n : ℝ) * t / (4 * X) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hu0
  have hu2 : u ^ 2 ≤ 2 * Real.exp u := by nlinarith
  have hn : (n : ℝ) = 4 * X * u / t := by rw [hu]; field_simp
  have hnt : (n : ℝ) * t / X = 4 * u := by rw [hu]; field_simp
  have e1 : Real.exp (-((n : ℝ) * t / X)) = Real.exp (-(4 * u)) := by rw [hnt]
  have e2 : Real.exp (-(3 / 4 * ((n : ℝ) * t / X))) = Real.exp (-(3 * u)) := by
    rw [hnt]; congr 1; ring
  rw [e1, e2]
  have h3 : Real.exp (-(4 * u)) = Real.exp (-(3 * u)) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hnsq : (n : ℝ) ^ 2 = 16 * X ^ 2 * u ^ 2 / t ^ 2 := by rw [hn]; field_simp; ring
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  rw [h3, hnsq]
  have hexp : 0 < Real.exp (-(3 * u)) := Real.exp_pos _
  have hexpu : 0 < Real.exp (-u) := Real.exp_pos _
  calc 16 * X ^ 2 * u ^ 2 / t ^ 2 * (Real.exp (-(3 * u)) * Real.exp (-u))
      ≤ 16 * X ^ 2 * u ^ 2 * (Real.exp (-(3 * u)) * Real.exp (-u)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_self (by positivity) ht2
    _ ≤ 16 * X ^ 2 * (2 * Real.exp u) * (Real.exp (-(3 * u)) * Real.exp (-u)) := by
        gcongr
    _ = 32 * X ^ 2 * Real.exp (-(3 * u)) * (Real.exp u * Real.exp (-u)) := by ring
    _ = 32 * X ^ 2 * Real.exp (-(3 * u)) := by rw [h4]; ring

private lemma inv_one_sub_exp_le {X : ℝ} (hX : 1 ≤ X) :
    (1 - Real.exp (-(1 / (4 * X))))⁻¹ ≤ 5 * X := by
  have hX0 : 0 < X := by linarith
  set x : ℝ := 1 / (4 * X) with hx
  have hx0 : 0 < x := by positivity
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := this
  have hpos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    linarith
  have key : x ≤ (1 - Real.exp (-x)) * (1 + x) := by nlinarith
  have hxX : x * (4 * X) = 1 := by rw [hx]; field_simp
  rw [inv_le_comm₀ hpos (by positivity)]
  have : (5 * X)⁻¹ * (1 + x) ≤ x := by
    have : (1 + x) ≤ 5 * X * x := by nlinarith
    calc (5 * X)⁻¹ * (1 + x) ≤ (5 * X)⁻¹ * (5 * X * x) := by gcongr
      _ = x := by field_simp
  nlinarith [Real.exp_pos (-x)]

/-- **Pointwise tail bound.** For `t ≥ 1`: a theta function with coefficients vanishing below `N` and
bounded by `B n²` is at most `160·B·X³·e^{−Nt/(2X)}`. -/
lemma _root_.P2MW.S_RH_CMStrip_norm_theta_le.solution {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q t : ℝ} (hq : 0 < q) (hX : 1 ≤ scale q)
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) :
    ‖theta b q t‖ ≤ 160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) * t / (2 * scale q))) := by
  set X := scale q with hXdef
  have hX0 : 0 < X := by linarith
  set r : ℝ := Real.exp (-(1 / (4 * X))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    have : 0 < 1 / (4 * X) := by positivity
    linarith
  set E : ℝ := 32 * B * X ^ 2 * Real.exp (-((N : ℝ) * t / (2 * X))) with hE
  have hE0 : 0 ≤ E := by positivity
  have hgeo : HasSum (fun n : ℕ => E * r ^ n) (E * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left E
  unfold theta
  refine (tsum_of_norm_bounded hgeo ?_).trans ?_
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      exp_theta_eq hq]
    by_cases hn : n < N
    · rw [hbN n hn, norm_zero, zero_mul]; positivity
    · push Not at hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      calc ‖b n‖ * Real.exp (-((n : ℝ) * t / X))
          ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / X)) :=
            mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
        _ = B * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / X))) := by ring
        _ ≤ B * (32 * X ^ 2 * Real.exp (-(3 / 4 * ((n : ℝ) * t / X)))) :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_le hX0 ht n) hB
        _ ≤ B * (32 * X ^ 2 * (Real.exp (-((N : ℝ) * t / (2 * X))) * r ^ n)) := by
            apply mul_le_mul_of_nonneg_left _ hB
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
            apply Real.exp_le_exp.2
            have h1 : (N : ℝ) * t ≤ n * t := mul_le_mul_of_nonneg_right hn' (by linarith)
            have h2 : (n : ℝ) ≤ n * t := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have e1 : -((N : ℝ) * t / (2 * X)) + (n : ℝ) * -(1 / (4 * X)) =
                -((N : ℝ) * t * 2 + n * 1) / (4 * X) := by field_simp; ring
            have e2 : -(3 / 4 * ((n : ℝ) * t / X)) = -((n : ℝ) * t * 3) / (4 * X) := by
              field_simp
            rw [e1, e2]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
        _ = E * r ^ n := by rw [hE]; ring
  · have := inv_one_sub_exp_le hX
    calc E * (1 - r)⁻¹ ≤ E * (5 * X) := mul_le_mul_of_nonneg_left this hE0
      _ = _ := by rw [hE]; ring

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-! ### The sequence of levels -/

end CMStrip

end

end RH
