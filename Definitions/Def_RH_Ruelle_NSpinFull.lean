-- GENERATED definitions from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.isingZ, ClassicalRH.LeeYang.NSpinFull.isingWeight, ClassicalRH.LeeYang.NSpinFull.updateEdge
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- The Ising partition function for n spins with real symmetric coupling
    (ferromagnetic sign convention — see the module docstring's sign-correction
    note; this is the corrected `-2β` exponent, not the ported `+β` one).
    Z(z) = Σ_{S ⊆ Fin n} (∏_{i ∈ S} zᵢ) · weight(S)
    where weight(S) encodes the coupling between spins in S and spins not in S. -/
def isingZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : Fin n → ℂ) : ℂ :=
  (Finset.univ : Finset (Finset (Fin n))).sum fun S =>
    (S.prod fun i => z i) *
    ↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)))

end

end RH.Ruelle.NSpinFull

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- The complex-valued Ising weight, as a standalone function of `S` alone
    (so `isingZ` is exactly `Σ_S isingWeight n J β S * ∏_{k∈S} z k`, matching
    `AsanoLemma.biaffine_split`'s pattern `Σ_S w(S)·∏_{k∈S}z(k)`). -/
noncomputable def isingWeight (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (S : Finset (Fin n)) : ℂ :=
  (Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) : ℂ)

end

end RH.Ruelle.NSpinFull

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- One edge added to `J`: strength `t` added symmetrically at `(i,j)` and
    `(j,i)`, every other entry (including the diagonal) unchanged. -/
def updateEdge (n : ℕ) (J : Fin n → Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    Fin n → Fin n → ℝ :=
  fun p q => if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then J p q + t else J p q

end

end RH.Ruelle.NSpinFull
