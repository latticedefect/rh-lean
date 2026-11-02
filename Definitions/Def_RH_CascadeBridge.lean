-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/CascadeBridge.lean@ba066e64 (whole file except the chunks of the pasted duplicates (config spans); commit ba066e64, the cascade bridge and the D = 16 rung) :: RH.Plans.CascadeBridge.awayId, RH.Plans.CascadeBridge.sigmaAway, RH.Plans.CascadeBridge.CascadeLevel, RH.Plans.CascadeBridge.CascadeLevel.mk, RH.Plans.CascadeBridge.CascadeLevel.V, RH.Plans.CascadeBridge.CascadeLevel.acg, RH.Plans.CascadeBridge.CascadeLevel.mod, RH.Plans.CascadeBridge.CascadeLevel.B, RH.Plans.CascadeBridge.CascadeLevel.H, RH.Plans.CascadeBridge.CascadeLevel.F, RH.Plans.CascadeBridge.CascadeLevel.T, RH.Plans.CascadeBridge.CascadeLevel.level, RH.Plans.CascadeBridge.CascadeLevel.level_prime, RH.Plans.CascadeBridge.CascadeLevel.primes, RH.Plans.CascadeBridge.CascadeLevel.primes_prime, RH.Plans.CascadeBridge.CascadeLevel.symm, RH.Plans.CascadeBridge.CascadeLevel.pos, RH.Plans.CascadeBridge.CascadeLevel.hodge, RH.Plans.CascadeBridge.CascadeLevel.F_invol, RH.Plans.CascadeBridge.CascadeLevel.F_isom, RH.Plans.CascadeBridge.CascadeLevel.F_H, RH.Plans.CascadeBridge.CascadeLevel.T_selfAdj, RH.Plans.CascadeBridge.CascadeLevel.T_F, RH.Plans.CascadeBridge.CascadeLevel.T_H, RH.Plans.CascadeBridge.level167, RH.Plans.CascadeBridge.CascadeBridge, RH.Plans.CascadeBridge.CascadeBridge.ι, RH.Plans.CascadeBridge.CascadeBridge.pre, RH.Plans.CascadeBridge.CascadeBridge.dir, RH.Plans.CascadeBridge.CascadeBridge.L, RH.Plans.CascadeBridge.CascadeBridge.e, RH.Plans.CascadeBridge.CascadeBridge.e_id, RH.Plans.CascadeBridge.CascadeBridge.e_comp, RH.Plans.CascadeBridge.CascadeBridge.e_B, RH.Plans.CascadeBridge.CascadeBridge.e_H, RH.Plans.CascadeBridge.CascadeBridge.e_F, RH.Plans.CascadeBridge.CascadeBridge.e_T, RH.Plans.CascadeBridge.CascadeBridge.first, RH.Plans.CascadeBridge.CascadeBridge.first_le, RH.Plans.CascadeBridge.CascadeBridge.first_eq, RH.Plans.CascadeBridge.CascadeBridge.vis, RH.Plans.CascadeBridge.CascadeBridge.vis_window, RH.Plans.CascadeBridge.CascadeBridge.vis_mono, RH.Plans.CascadeBridge.CascadeBridge.vis_exhaust, RH.Plans.CascadeBridge.CascadeBridge.U, RH.Plans.CascadeBridge.CascadeBridge.U_orth, RH.Plans.CascadeBridge.CascadeBridge.U_weil, RH.Plans.CascadeBridge.CascadeBridge.U_F, RH.Plans.CascadeBridge.CascadeBridge.U_T, RH.Plans.CascadeBridge.CascadeBridge.U_compat, RH.Plans.CascadeBridge.D16Rung.thetaP, RH.Plans.CascadeBridge.D16Rung.theta_E8_eq_jacobi, RH.Plans.CascadeBridge.D16Rung.theta_E8_inversion, RH.Plans.CascadeBridge.D16Rung.summable_Qi, RH.Plans.CascadeBridge.D16Rung.differentiableOn_ThetaE8c, RH.Plans.CascadeBridge.D16Rung.thetaR_eq, RH.Plans.CascadeBridge.D16Rung.thetaR_inv, RH.Plans.CascadeBridge.D16Rung.ThetaE8c_S_imag, RH.Plans.CascadeBridge.D16Rung.ThetaE8c_S, RH.Plans.CascadeBridge.D16Rung.ThetaH_S, RH.Plans.CascadeBridge.D16Rung.norm_ThetaE8c_le, RH.Plans.CascadeBridge.D16Rung.ThetaH_bdd, RH.Plans.CascadeBridge.D16Rung.thetaE8MF, RH.Plans.CascadeBridge.D16Rung.E8mf, RH.Plans.CascadeBridge.D16Rung.Pair, RH.Plans.CascadeBridge.D16Rung.Qhp, RH.Plans.CascadeBridge.D16Rung.rPair, RH.Plans.CascadeBridge.D16Rung.thetaPairMF, RH.Plans.CascadeBridge.D16Rung.periodized, RH.Plans.CascadeBridge.D16Rung.periodizedReg, RH.Plans.CascadeBridge.D16Rung.PairNz, RH.Plans.CascadeBridge.D16Rung.Qpr, RH.Plans.CascadeBridge.D16Rung.ZPair, RH.Plans.CascadeBridge.D16Rung.P16reg
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/CascadeBridge.lean; laid out at the pin as module Plans.Nov02.CascadeBridge = config preamble + lines 1-400, 404-408, 412-412, 415-415, 418-418, 435-435, 443-443, 446-446, 453-453, 464-464, 472-472, 477-477, 482-482, 488-488, 492-492, 495-495, 498-498, 503-503, 508-508, 513-513, 520-520, 531-531, 535-535, 538-538, 544-544, 547-547, 550-550, 552-552, 554-554, 557-557, 562-562, 568-568, 572-572, 602-602, 611-611, 614-614, 619-619, 622-622, 626-626, 629-629, 632-816, 820-929, 953-959, 962-962, 970-970, 975-975, 988-988, 1015-1015, 1021-1021, 1029-1029, 1033-1033, 1047-1053, 1058-1060, 1063-1063, 1066-1066, 1069-1069, 1076-1076, 1085-1085, 1091-1091, 1100-1100, 1109-1109, 1112-1112, 1116-1116, 1120-1120, 1125-1125, 1129-1129, 1134-1134, 1137-1137, 1141-1141, 1145-1145, 1162-1162, 1185-1185, 1209-1209, 1219-1225, 1233-1233, 1240-1240, 1245-1245, 1249-1249, 1256-1256, 1261-1272, 1275-1275, 1298-1298, 1304-1304, 1308-1308, 1323-1330, 1333-1333, 1336-1336, 1338-1338, 1340-1340, 1350-1350, 1355-1356, 1363-1363, 1370-1394, 1397-1397, 1402-1402, 1409-1409, 1411-1424, 1428-1428, 1434-1455, 1458-1470, 1481-1485, 1491-1552, 1562-1562, 1565-1565, 1573-1625, 1628-1628, 1631-1631, 1637-1637, 1643-1643, 1651-1651, 1663-1855, 1886-1886, 1892-1892, 1910-1910, 1927-1927, 1956-2044, 2051-2098, 2102-2128, 2133-2133, 2138-2138, 2148-2524 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_DLadder
import Definitions.Def_RH_E8Absorption
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_WeilCS
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Order
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Notation
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.SetTheory.Cardinal.Finite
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
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

namespace RH.CascadeBridge

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction

/-- `d ↦ d` if `q ∤ d`, else `0` (an arithmetic function: `0 ↦ 0` because `q ∣ 0`). -/
def awayId (q : ℕ) : ArithmeticFunction ℕ := ⟨fun d => if q ∣ d then 0 else d, by simp⟩

end

end RH.CascadeBridge

namespace RH.CascadeBridge

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction

/-- **`σ₁^{(q)} = ζ ∗ (d ↦ d·[q ∤ d])`**, i.e. `σ₁^{(q)}(n) = ∑_{d ∣ n, q ∤ d} d`. -/
def sigmaAway (q : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta * awayId q

end

end RH.CascadeBridge

namespace RH.CascadeBridge

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open RH.Thesis

/-- **A level of the cascade**: a finite natural Hodge model with the Hecke data that is actually available. The photon
`H` has positive square and the Hodge hypothesis holds (`hodge`); `F` is the Fricke / Atkin-Lehner involution (a
`B`-isometry fixing `H`: at the level `q = level` the Hecke operator `T_q` is `F` and the photon eigenvalue is
`1 = σ₁^{(q)}(q)`); `T p` for `p ∈ primes` (primes other than the level) is `B`-self-adjoint, commutes with `F`, and has
photon eigenvalue `p + 1 = σ₁^{(q)}(p)`. `primes` is the set of primes for which a Hecke operator is supplied (at level 167,
`primes = {2}`: the DAG has only `T₂`). -/
structure CascadeLevel where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℝ V]
  B : LinearMap.BilinForm ℝ V
  H : V
  F : V →ₗ[ℝ] V
  T : ℕ → V →ₗ[ℝ] V
  level : ℕ
  level_prime : level.Prime
  primes : Set ℕ
  primes_prime : ∀ p ∈ primes, p.Prime ∧ p ≠ level
  symm : ∀ a b, B a b = B b a
  pos : 0 < B H H
  hodge : HodgeHyp B H
  F_invol : ∀ v, F (F v) = v
  F_isom : ∀ a b, B (F a) (F b) = B a b
  F_H : F H = H
  T_selfAdj : ∀ p ∈ primes, ∀ a b, B (T p a) b = B a (T p b)
  T_F : ∀ p ∈ primes, ∀ a, T p (F a) = F (T p a)
  T_H : ∀ p ∈ primes, T p H = ((p : ℝ) + 1) • H

attribute [instance] CascadeLevel.acg CascadeLevel.mod

end

end RH.CascadeBridge

namespace RH.CascadeBridge

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open RH.Thesis

/-- **The level-167 finite place as a cascade level**: `V = ℝ¹⁵` (the 15 supersingular classes), `B = J − (3D − BD)`,
photon `H` = the Eichler mass vector (sum 83), `F` = `frob167`, `T 2 = B₂ᵀ` (the only Hecke operator in the DAG),
`primes = {2}`. The Hodge hypothesis is the sealed `M167R_quad_lower` (via `L167.BH_hodge`). -/
noncomputable def level167 : CascadeLevel where
  V := Fin 15 → ℝ
  B := L167.BH
  H := L167.massR
  F := L167.F167
  T := fun _ => L167.T167
  level := 167
  level_prime := by norm_num
  primes := {2}
  primes_prime := fun p hp => by
    rw [Set.mem_singleton_iff.mp hp]; exact ⟨Nat.prime_two, by norm_num⟩
  symm := L167.BH_symm
  pos := L167.BH_pos
  hodge := fun D hD => L167.BH_hodge D hD
  F_invol := L167.F167_invol
  F_isom := L167.F167_isom
  F_H := L167.F167_H
  T_selfAdj := fun _ _ => L167.T167_selfAdj
  T_F := fun _ _ => L167.T167_F
  T_H := fun p hp => by
    rw [Set.mem_singleton_iff.mp hp, L167.T167_H]; norm_num

end

end RH.CascadeBridge

namespace RH.CascadeBridge

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open RH.Thesis

/-- **The cascade bridge.** A directed tower of cascade levels (finite natural Hodge models: photon, Hodge hypothesis,
Fricke, Hecke) with isometric transition maps compatible with `H`, `F`, `T`; whose first level is the level-167 Brandt
model; and, for each support `x > 1`, an exhausting family of spaces `vis i x` of photon-free windows ("what level `i`
can see at support `x`") with LINEAR maps `U i x : vis i x → V_i` such that
`weilForm x g = −B_i(U g, U g)` and `B_i(U g, H_i) = 0` (the bridge: the Weil form IS minus the Hodge form),
`U g` is Fricke-fixed and intertwines `heckeW` with `T p`, and the `U`'s are compatible with the transition maps.
Why `vis` and not "all windows at level `i` large": by `window_rank_bound` a finite level of dimension `n` carries at
most `n − 1` Weil-positive directions, so a finite level cannot see all windows at support `x`; the exhaustion
`vis_exhaust` is the directed limit. -/
structure CascadeBridge where
  ι : Type
  [pre : Preorder ι]
  [dir : IsDirected ι (· ≤ ·)]
  L : ι → CascadeLevel
  e : ∀ {i j : ι}, i ≤ j → (L i).V →ₗ[ℝ] (L j).V
  e_id : ∀ {i : ι} (h : i ≤ i) (v : (L i).V), e h v = v
  e_comp : ∀ {i j k : ι} (h₁ : i ≤ j) (h₂ : j ≤ k) (v : (L i).V), e h₂ (e h₁ v) = e (h₁.trans h₂) v
  e_B : ∀ {i j : ι} (h : i ≤ j) (a b : (L i).V), (L j).B (e h a) (e h b) = (L i).B a b
  e_H : ∀ {i j : ι} (h : i ≤ j), e h (L i).H = (L j).H
  e_F : ∀ {i j : ι} (h : i ≤ j) (v : (L i).V), e h ((L i).F v) = (L j).F (e h v)
  e_T : ∀ {i j : ι} (h : i ≤ j) (p : ℕ), p ∈ (L i).primes → p ∈ (L j).primes →
    ∀ v : (L i).V, e h ((L i).T p v) = (L j).T p (e h v)
  first : ι
  first_le : ∀ i, first ≤ i
  first_eq : ∃ φ : (L first).V ≃ₗ[ℝ] (Fin 15 → ℝ),
    (∀ a b, (L first).B a b = L167.BH (φ a) (φ b)) ∧ φ (L first).H = L167.massR
  vis : ι → ℝ → Submodule ℝ (ℝ → ℝ)
  vis_window : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g ∈ vis i x, IsWindow x g ∧ poleMoment g = 0
  vis_mono : ∀ {i j : ι}, i ≤ j → ∀ x, vis i x ≤ vis j x
  vis_exhaust : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ∃ i, g ∈ vis i x
  U : ∀ (i : ι) (x : ℝ), vis i x →ₗ[ℝ] (L i).V
  U_orth : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g : vis i x, (L i).B (U i x g) (L i).H = 0
  U_weil : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g : vis i x, weilForm x g = -((L i).B (U i x g) (U i x g))
  U_F : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g : vis i x, (L i).F (U i x g) = U i x g
  U_T : ∀ (i : ι) (x : ℝ), 1 < x → ∀ p ∈ (L i).primes, ∀ g h : vis i x,
    (h : ℝ → ℝ) = heckeW p g → U i x h = (L i).T p (U i x g)
  U_compat : ∀ {i j : ι} (h : i ≤ j) (x : ℝ) (g : vis i x),
    e h (U i x g) = U j x (Submodule.inclusion (vis_mono h x) g)

attribute [instance] CascadeBridge.pre CascadeBridge.dir

end

end RH.CascadeBridge

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics

/-- The nonzero part of the theta series of a family of norms `q`: `∑ₓ e^{-π q(x) t}` (as in `DLadder.thetaP`). -/
noncomputable def thetaP {ι : Type*} (q : ι → ℝ) (t : ℝ) : ℝ := ∑' x, rexp (-π * q x * t)

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The theta function of E8 is the Jacobi expression**: `1 + ∑_{v ≠ 0} e^{-π t Q(v)} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem theta_E8_eq_jacobi {t : ℝ} (ht : 0 < t) : 1 + thetaP Qz t = thetaE8 t := by
  have h := (hasSum_E8Nz ht).tsum_eq
  have := eZ.tsum_eq (fun y : E8Nz => rexp (-π * Qe y.1 * t))
  have e : (fun v : ZNz => rexp (-π * Qe (eZ v).1 * t)) = fun v => rexp (-π * Qz v * t) := by
    funext v; rw [Qe_eZ]
  simp only [e] at this
  unfold thetaP
  rw [this, h]; ring

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **Step 2: the weight-4 theta functional equation of E8**, `Θ(1/t) = t⁴ Θ(t)`, with `Θ = 1 + ∑_{v≠0}`. -/
theorem theta_E8_inversion {t : ℝ} (ht : 0 < t) :
    1 + thetaP Qz (1 / t) = t ^ 4 * (1 + thetaP Qz t) := by
  rw [theta_E8_eq_jacobi ht, theta_E8_eq_jacobi (one_div_pos.mpr ht), thetaE8_inversion ht]

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- Summability of the real theta series over all of `ℤ⁸` (the zero vector added back). -/
lemma summable_Qi {t : ℝ} (ht : 0 < t) :
    Summable fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t) := by
  have h : Summable fun v : ZNz => rexp (-π * Qz v * t) := by
    have h1 := (eZ.summable_iff (f := fun y : E8Nz => rexp (-π * Qe y.1 * t))).mpr (hasSum_E8Nz ht).summable
    exact h1.congr (fun v => by simp only [Function.comp_apply, Qe_eZ])
  simp only [Qz_eq_Qi] at h
  refine summable_subtype_and_compl (s := {v : Fin 8 → ℤ | v ≠ 0}) |>.mp ⟨h, ?_⟩
  have hfin : ({v : Fin 8 → ℤ | v ≠ 0}ᶜ : Set (Fin 8 → ℤ)).Finite :=
    (Set.finite_singleton (0 : Fin 8 → ℤ)).subset (fun x hx => by simpa using hx)
  have := hfin.to_subtype
  exact Summable.of_finite

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- `Θ` is holomorphic on the upper half plane. -/
theorem differentiableOn_ThetaE8c : DifferentiableOn ℂ ThetaE8c {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < τ.im / 2 := by linarith
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := differentiableOn_tsum_of_summable_norm
    (u := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * (τ.im / 2)))
    (F := fun v w => cexp (π * I * (Qi v : ℂ) * w)) (U := {w : ℂ | τ.im / 2 < w.im})
    (summable_Qi hε) (fun v => by fun_prop) hU (fun v w hw => by
      rw [norm_theta_term]
      apply Real.exp_le_exp.mpr
      have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
      have : (τ.im / 2 : ℝ) < w.im := hw
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0])
  exact (h.differentiableAt (hU.mem_nhds (by show τ.im / 2 < τ.im; linarith))).differentiableWithinAt

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma thetaR_eq {t : ℝ} (ht : 0 < t) : thetaR t = 1 + thetaP Qz t := by
  have h := (summable_Qi ht).tsum_eq_add_tsum_ite (0 : Fin 8 → ℤ)
  have h0 : rexp (-π * (Qi 0 : ℝ) * t) = 1 := by simp [Qi]
  unfold thetaR
  rw [h, h0]
  congr 1
  have e : (fun v : Fin 8 → ℤ => if v = 0 then 0 else rexp (-π * (Qi v : ℝ) * t)) =
      {v : Fin 8 → ℤ | v ≠ 0}.indicator (fun v => rexp (-π * (Qi v : ℝ) * t)) := by
    funext v; by_cases hv : v = 0 <;> simp [Set.indicator, hv]
  rw [e, ← tsum_subtype]
  rfl

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma thetaR_inv {t : ℝ} (ht : 0 < t) : thetaR (1 / t) = t ^ 4 * thetaR t := by
  rw [thetaR_eq ht, thetaR_eq (one_div_pos.mpr ht)]
  exact theta_E8_inversion ht

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma ThetaE8c_S_imag {t : ℝ} (ht : 0 < t) :
    ThetaE8c (-1 / (I * t)) = (I * t) ^ 4 * ThetaE8c (I * t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : -1 / (I * (t : ℂ)) = I * ((1 / t : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [e, ThetaE8c_imag (one_div_pos.mpr ht), ThetaE8c_imag ht, thetaR_inv ht]
  have : (I * (t : ℂ)) ^ 4 = (t : ℂ) ^ 4 := by
    rw [mul_pow]
    have : I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [this, one_mul]
  rw [this]
  push_cast
  ring

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- **The S-law**: `Θ(−1/τ) = τ⁴ Θ(τ)` for all `τ` in the upper half plane, from the inversion on the
imaginary axis by the identity theorem. -/
theorem ThetaE8c_S {τ : ℂ} (hτ : 0 < τ.im) : ThetaE8c (-1 / τ) = τ ^ 4 * ThetaE8c τ := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    have : 0 < z.im := hz
    simp [h] at this
  have h1 : DifferentiableOn ℂ (fun z : ℂ => -1 / z) U :=
    (differentiableOn_const _).div differentiableOn_id hne
  have h2 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z)) U :=
    differentiableOn_ThetaE8c.comp h1 (fun z hz => neg_inv_im_pos hz)
  have h3 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) U :=
    h2.sub ((differentiableOn_id.pow 4).mul differentiableOn_ThetaE8c)
  have hA := h3.analyticOnNhd hUo
  have hI : (I : ℂ) ∈ U := by show 0 < (I : ℂ).im; simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (I : ℂ), (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) z = 0 := by
    have hT : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (I : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
        have := hc.tendsto 1
        simp only [Complex.ofReal_one, mul_one] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        intro h
        simp only [Set.mem_singleton_iff] at h ⊢
        have : (t : ℂ) = 1 := by
          have := mul_left_cancel₀ Complex.I_ne_zero (h.trans (mul_one I).symm)
          exact this
        exact ht (by exact_mod_cast this)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ),
        (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) (I * (t : ℂ)) = 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with t ht
      simp only [ThetaE8c_S_imag ht, sub_self]
    exact hT.frequently hev.frequently
  have hP : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP hI hfreq
  have h := this (show τ ∈ U from hτ)
  simp only [Pi.zero_apply] at h
  exact sub_eq_zero.mp h

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_S : ThetaH ∣[(4 : ℤ)] ModularGroup.S = ThetaH := by
  ext z
  rw [SL_slash_apply, modular_S_smul]
  simp [ThetaH, denom, ModularGroup.S]
  have h := ThetaE8c_S z.im_pos
  rw [neg_div, one_div] at h
  rw [h]
  have : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma norm_ThetaE8c_le {τ : ℂ} (h1 : 1 ≤ τ.im) : ‖ThetaE8c τ‖ ≤ thetaR 1 := by
  have hpos : 0 < τ.im := lt_of_lt_of_le one_pos h1
  have hs : Summable fun v : Fin 8 → ℤ => ‖cexp (π * I * (Qi v : ℂ) * τ)‖ := by
    simpa only [norm_theta_term] using summable_Qi hpos
  unfold ThetaE8c thetaR
  refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun v => ?_) hs (by
    simpa using summable_Qi (one_pos : (0 : ℝ) < 1)))
  rw [norm_theta_term]
  apply Real.exp_le_exp.mpr
  have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

lemma ThetaH_bdd : UpperHalfPlane.IsBoundedAtImInfty ThetaH := by
  rw [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine Asymptotics.IsBigO.of_bound (thetaR 1) ?_
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨1, fun z hz => ?_⟩
  simpa [ThetaH] using norm_ThetaE8c_le (τ := z) hz

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

open ModularForm UpperHalfPlane in
/-- **`Θ_{E8}` is a modular form of weight 4 for `SL₂(ℤ)`**, with `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ vᵀE₈v)`:
holomorphic on `ℍ` (locally uniform convergence), bounded at `i∞`, invariant under `T` (the form is even) and under
`S` with factor `τ⁴` (the inversion `Θ(1/t) = t⁴Θ(t)` of `theta_E8_inversion`, extended off the imaginary axis
by the identity theorem). -/
noncomputable def thetaE8MF : ModularForm 𝒮ℒ 4 where
  toFun := ThetaH
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine differentiableOn_ThetaE8c.congr (fun z hz => ?_)
    simp [ThetaH, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T]
    exact ThetaH_bdd

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open ModularForm ModularFormClass EisensteinSeries UpperHalfPlane Complex
open scoped ModularForm MatrixGroups

/-- The normalised Eisenstein series of weight 8: `E₈ = 1 + 480 q + ⋯`. -/
noncomputable def E8mf : ModularForm 𝒮ℒ 8 := E (by norm_num : 3 ≤ 8)

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open ModularForm ModularFormClass EisensteinSeries UpperHalfPlane Complex
open scoped ModularForm MatrixGroups

/-- Pairs of vectors of `ℤ⁸`: the lattice `E₈ ⊕ E₈` in Cartan coordinates. -/
abbrev Pair : Type := (Fin 8 → ℤ) × (Fin 8 → ℤ)

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open ModularForm ModularFormClass EisensteinSeries UpperHalfPlane Complex
open scoped ModularForm MatrixGroups

/-- The half-norm of a pair, `(Q(v) + Q(w))/2`. -/
def Qhp (p : Pair) : ℕ := Qh p.1 + Qh p.2

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open ModularForm ModularFormClass EisensteinSeries UpperHalfPlane Complex
open scoped ModularForm MatrixGroups

/-- `r_{E8⊕E8}(m) = #{(v, w) ∈ ℤ⁸ × ℤ⁸ : Q(v) + Q(w) = 2m}`. -/
noncomputable def rPair (m : ℕ) : ℕ := Nat.card (Qhp ⁻¹' {m})

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open ModularForm ModularFormClass EisensteinSeries UpperHalfPlane Complex
open scoped ModularForm MatrixGroups

/-- **`Θ_{E8}²` as a weight-8 level-one modular form** (the theta function of `E₈ ⊕ E₈`, equally of `D₁₆⁺`). -/
noncomputable def thetaPairMF : ModularForm 𝒮ℒ 8 :=
  ModularForm.mcast (by norm_num) (thetaE8MF.mul thetaE8MF)

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The periodized ground state `P(u) = ∑ₓ e^{-π u² q(x)}` (the sum over the nonzero vectors). -/
noncomputable def periodized (q : ι → ℝ) (u : ℝ) : ℝ := thetaP q (u ^ 2)

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
variable {ι : Type*} [Countable ι]
variable {q : ι → ℝ}

/-- The regularised periodized ground state: subtract the pole `u^{-16}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 16)⁻¹

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The nonzero vectors of `E₈ ⊕ E₈` in Cartan coordinates. -/
abbrev PairNz : Type := {p : Pair // p ≠ 0}

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The norm `Q(v) + Q(w)` of a nonzero pair (even, `≥ 2`). -/
noncomputable def Qpr (p : PairNz) : ℝ := (Qi p.1.1 : ℝ) + (Qi p.1.2 : ℝ)

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- **The `E₈ ⊕ E₈` Epstein zeta function** `Z(w) = ∑_{p ≠ 0} (Q(v) + Q(w'))^{-w}` (convergent for `Re w > 8`). -/
noncomputable def ZPair (w : ℂ) : ℂ := epstein Qpr w

end

end RH.CascadeBridge.D16Rung

namespace RH.CascadeBridge.D16Rung

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.E8Absorption RH.DLadder
open ArithmeticFunction
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix

/-- The regularised absorption state `P₁₆(u) − u^{-16}`. -/
noncomputable def P16reg (u : ℝ) : ℝ := periodizedReg Qpr u

end

end RH.CascadeBridge.D16Rung
