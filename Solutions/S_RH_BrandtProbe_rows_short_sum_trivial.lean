-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015 :: BrandtBridge.Bridge.BrandtProbe.rows_short_sum_trivial
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_photon_cusp'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_rows_short_sum_trivial.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_cusp_bound_all', 'RH_BrandtTower_ip_photon_photon', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_BrandtTower_mass_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Theorems.Thm_RH_BrandtTower_cusp_bound_all
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_mass_pos
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtTower.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

private lemma ip_photon_cusp (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (photon B.H) (B.cusp v) = 0 := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  simp only [cusp, ip_sub_right, ip_smul_right, ip_photon_photon, photonCoeff]
  rw [div_mul_cancel₀ _ hm, sub_self]

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH


-- ---- from BrandtProbe.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-- **The trivial bound** on the short sums (Deligne pointwise, no cancellation): what a sieve has to beat. -/
theorem _root_.P2MW.S_RH_BrandtProbe_rows_short_sum_trivial.solution (hH : 0 < B.H) (K : ℕ) (hp : ∀ n, 0 < n → n < K → Nat.Coprime n p) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * ∑ r, F.cuspMass r := by
  have hrow : ∀ r, ‖F.shortSum r a K‖ ≤
      (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * F.cuspMass r := by
    intro r
    unfold RowFamily.shortSum
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_mul]
    have hn' := Finset.mem_Ico.1 hn
    have hc := B.cusp_bound_all n hn'.1 (hp n hn'.1 hn'.2) (F.cuspRow r) (B.ip_photon_cusp hH _)
    calc ‖a n‖ * ‖B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r)‖
        ≤ ‖a n‖ * ((n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r) :=
          mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r := by ring
  calc ∑ r, ‖F.shortSum r a K‖
      ≤ ∑ r, (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * F.cuspMass r :=
        Finset.sum_le_sum fun r _ => hrow r
    _ = _ := by rw [← Finset.mul_sum]

/-! ### Named inputs -/

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
