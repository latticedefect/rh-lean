-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.exists_rect_boundary_zero_free
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['isCompact_box', 'zeros_finite_in_rect'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_exists_rect_boundary_zero_free.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_Lam_analyticOnNhd', 'RH_CMStrip_StripLevel_Lam_not_identically_zero'].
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
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_analyticOnNhd
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_not_identically_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelExplicitEdges.lean
namespace RH

noncomputable section
open Filter Topology Complex
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### The right edge -/

/-! ### The left edge -/

/-! ### The zeros in a box, and the horizontal edges -/

/-- The closed box `{a ≤ Re s ≤ b, |Im s| ≤ T}` is compact. -/
private lemma isCompact_box (a b T : ℝ) :
    IsCompact {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} := by
  have hcl : IsClosed {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} := by
    refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
    refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
    exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (|a| + |b| + |T|)) hcl ?_
  intro s ⟨h1, h2, h3⟩
  have h3 : |s.im| ≤ |T| := h3.trans (le_abs_self T)
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    _ ≤ (|a| + |b|) + |T| := by
        have : |s.re| ≤ |a| + |b| := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
            abs_nonneg a, abs_nonneg b]
        linarith
    _ = |a| + |b| + |T| := rfl

/-- **Finitely many zeros in every box.** `Λ` is entire and not identically zero, so its zeros are isolated, hence
finite on the compact box `{a ≤ Re s ≤ b, |Im s| ≤ T}`. -/
private theorem zeros_finite_in_rect (a b T : ℝ) :
    {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T}.Finite := by
  by_contra hinf
  have hinf' : {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T}.Infinite := hinf
  have hK := isCompact_box a b T
  have hsub : {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} ⊆
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ T} := fun s hs => hs.2
  obtain ⟨x, -, hx⟩ := hinf'.exists_accPt_of_subset_isCompact hK hsub
  rw [accPt_iff_frequently_nhdsNE] at hx
  have hfreq : ∃ᶠ z in 𝓝[≠] x, L.Lam z = 0 := hx.mono fun z hz => hz.1
  have := (Lam_analyticOnNhd L).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ x) hfreq
  obtain ⟨s, hs⟩ := Lam_not_identically_zero L
  exact hs (this (Set.mem_univ s))

/-- **A zero-free height.** For every `T₀`, some `T ∈ [T₀, T₀+1]` has no zero of `Λ` on the two horizontal segments
`Im s = ±T`, `a ≤ Re s ≤ b`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_exists_rect_boundary_zero_free.solution (a b T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0 := by
  have hfin := L.zeros_finite_in_rect a b (|T₀| + 1 + 1)
  have hbad : (Set.image (fun s : ℂ => |s.im|)
      {s : ℂ | L.Lam s = 0 ∧ a ≤ s.re ∧ s.re ≤ b ∧ |s.im| ≤ |T₀| + 1 + 1}).Finite := hfin.image _
  have hinf : (Set.Icc T₀ (T₀ + 1)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨T, hT, hTn⟩ := (hinf.sdiff hbad).nonempty
  refine ⟨T, hT.1, hT.2, fun s hs1 hs2 hsT h0 => hTn ⟨s, ⟨h0, hs1, hs2, ?_⟩, hsT⟩⟩
  rw [hsT]
  have := hT.2
  linarith [le_abs_self T₀]

end StripLevel

end CMStrip
end
end RH
