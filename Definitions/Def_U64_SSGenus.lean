-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SSGenus) :: RH.GluedGenus.ssGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SSGenus.lean; laid out at the pin as module Plans.Dec12.SSGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Logic.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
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
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_KroneckerTransport
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
import Vendor.FLT.Definitions.Def_ModularCurve_X0
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.GluedGenus

section
open ModularCurve CerednikDrinfeld

/-- **The supersingular genus.** Over an algebraically closed field `K` of characteristic `p`, at level `N`: the classes
are the supersingular places of the modular function field, the weight of a place is its width `placeWidthChar`, the
gluing count `nbr ℓ i j` at a prime `ℓ` is the `(j, i)` entry of the FLT tree's correspondence `ssHeckeFamilyC` at `ℓ`
(the supersingular `ℓ`-correspondence for `ℓ ≠ p`, Frobenius on the places for `ℓ = p`) and `0` at non-primes, and
`theta i n` is `1` at `n = 0` and `2 · width · nbr n i i` otherwise. The rank is 2. It takes the integrality of the two
degeneracy maps (`hlegs`) and positive widths (`hw`) as inputs. On the proof path it is the general genus on which the
record's shtuka is the gluing at `p`, with no Brandt dictionary. -/
noncomputable def ssGenus (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
    [Fintype ↥(ssPlaces p N K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1) : GluedGenus where
  ι := ↥(ssPlaces p N K)
  instDecEq := Classical.decEq _
  rank := 2
  aut x := placeWidthChar p N x.1
  aut_pos := hw
  nbr ℓ i j := if hℓ : ℓ.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨ℓ, hℓ⟩ j i).toNat else 0
  theta i n := if n = 0 then 1 else
    2 * placeWidthChar p N i.1 *
      (if hn : n.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨n, hn⟩ i i).toNat else 0)

end

end RH.GluedGenus
