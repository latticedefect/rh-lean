-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripRow.lean @ 677706748 :: BrandtBridge.Bridge.BrandtProbe.exists_stripLevel_principal
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_exists_stripLevel_principal.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_exists_level_full', 'RH_CMStrip_StripTarget_a_zero'].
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
import Theorems.Thm_RH_BrandtTower_exists_level_full
import Theorems.Thm_RH_CMStrip_StripTarget_a_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from StripRow.lean
namespace RH

noncomputable section
open Filter Topology Complex Real Matrix

namespace BrandtProbe
open BrandtTower CMStrip

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

/-- **O2.3** The principal row of a row family for a strip target is a `StripLevel T`, with the row's coefficients
at every index and the row's dual. Extra hypothesis versus OpenAI: `hP`, the principal row is photon-free. -/
theorem _root_.P2MW.S_RH_BrandtProbe_exists_stripLevel_principal.solution (F : RowFamily B T.toTarget) (Dl : DualRow F) (hH : 0 < B.H)
    (hP : B.ip (photon B.H) (F.rowVec F.principal) = 0)
    (hmass : F.cuspMass F.principal = 6) (hc : F.c = 6) (hN : 0 < F.N) :
    ∃ L : StripLevel T, L.c = 6 ∧ L.N = F.N ∧ L.q = Dl.q ∧ L.D = Dl.D F.principal ∧
      ∀ n, L.coeff n = F.coeff F.principal n := by
  classical
  have hcusp : B.cusp (F.rowVec F.principal) = F.rowVec F.principal := by
    simp [BrandtTower.cusp, BrandtTower.photonCoeff, hP]
  have hmass' : (B.ip (F.rowVec F.principal) (F.rowVec F.principal)).re = 6 := by
    have h := hmass
    unfold RowFamily.cuspMass RowFamily.cuspRow at h
    rwa [hcusp] at h
  obtain ⟨L₀, h0, hL⟩ := B.exists_level_full hH (F.rowVec F.principal) hP hmass'
  have hcoef : ∀ n, L₀.coeff n = F.coeff F.principal n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h0]
      have h := F.window F.principal 0 hN
      rw [F.principal_target] at h
      simp only [RowFamily.coeff]
      rw [h]
      have : T.toTarget.a 0 = 0 := T.a_zero
      rw [this, mul_zero]
    · rw [hL n hn]
      rfl
  have hwin : ∀ n, n < F.N → L₀.coeff n = (6 : ℂ) * T.a n := by
    intro n hn
    rw [hcoef n]
    have h := F.window F.principal n hn
    rw [F.principal_target, hc] at h
    exact h
  have e : L₀.coeff = fun n => B.ip (F.rowVec F.principal) (B.T n *ᵥ F.rowVec F.principal) := funext hcoef
  refine ⟨{ toLevelOf := { toLevel := L₀, c := 6, c_ne := by norm_num, N := F.N, cm_window := hwin },
            D := Dl.D F.principal, q := Dl.q, q_pos := Dl.q_pos,
            dual_window := Dl.dual_window _, dual_bound := Dl.dual_bound _, fricke := ?_ },
          rfl, rfl, rfl, rfl, hcoef⟩
  intro y hy
  have h := Dl.fricke F.principal y hy
  show Theta.theta L₀.coeff Dl.q (1 / y) = -((y : ℂ) ^ 2) * Theta.theta (Dl.D F.principal) Dl.q y
  rw [e]
  exact h

end BrandtProbe

end

end RH
