-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd :: OAI.Bridge.LeeYangPrimes.euler_sites_nonzero
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_LeeYangPrimes_euler_sites_nonzero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_LeeYangPrimes_norm_fugacity_lt_one', 'RH_LeeYangPrimes_prod_sites', 'RH_LeeYangPrimes_site_eq_heckePoly'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_LeeYangPrimes_Sites
import Theorems.Thm_RH_LeeYangPrimes_norm_fugacity_lt_one
import Theorems.Thm_RH_LeeYangPrimes_prod_sites
import Theorems.Thm_RH_LeeYangPrimes_site_eq_heckePoly
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes
open PhotonRenorm

/-- **Every finite product of squeezed prime factors is nonzero on `Re s > ½`**, through the Lee–Yang induction. -/
theorem _root_.P2MW.S_RH_LeeYangPrimes_euler_sites_nonzero.solution (F : Finset ℕ) (a : ℕ → ℝ) (hF : ∀ p ∈ F, 1 < p)
    (ha : ∀ p ∈ F, a p ^ 2 ≤ 4 * p) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∏ p ∈ F, heckePoly (a p) p s ≠ 0 := by
  classical
  have hc : ∀ p ∈ F, (a p / Real.sqrt p) ^ 2 ≤ 4 := fun p hp => by
    have hpr : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans (hF p hp))
    rw [div_pow, Real.sq_sqrt hpr.le, div_le_iff₀ hpr]
    exact ha p hp
  have hLY := prod_sites F (fun p => a p / Real.sqrt p) hc
  -- fugacities off `F` are set to `0`
  set z : ℕ → ℂ := fun p => if p ∈ F then fugacity p s else 0
  have hz : ∀ p, ‖z p‖ < 1 := fun p => by
    by_cases hp : p ∈ F
    · simp only [z, if_pos hp]; exact norm_fugacity_lt_one (hF p hp) hs
    · simp [z, hp]
  have h := hLY z hz
  have e : ∏ p ∈ F, (1 - (((a p / Real.sqrt p : ℝ)) : ℂ) * z p + z p ^ 2) =
      ∏ p ∈ F, heckePoly (a p) p s :=
    Finset.prod_congr rfl fun p hp => by
      simp only [z, if_pos hp]
      exact site_eq_heckePoly (a p) (zero_lt_one.trans (hF p hp)) s
  rw [← e]
  exact h

end LeeYangPrimes

end

end RH
