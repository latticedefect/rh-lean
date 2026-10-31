-- GENERATED from intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean@fbd7fb5 (namespace RH.Thesis.Kerr) :: RH.Thesis.Kerr.rsTheta_hasDerivAt
-- (intake copy intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.KerrThroat = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Kerr_rsTheta_hasDerivAt.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['quarter_ne', 'gammaFactor_hasDerivAt'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Kerr'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Kerr
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

Tom (2026-07-01, thesis `sage/57_myers_perry_oblate_prolate_wick.sage`): the Kerr cell's angular operator is
oblate spheroidal; Connes's prolate operator (CCM 2024, on `L²(|Γ(¼ + is/2)|² ds)`, the throat measure) is its Wick
rotation `c² → −c²`. Here the archimedean factor under all of it, `Γ(¼ + iτ/2)`, is tied to the repository's own
`RH.Thesis.archKernel` (the frozen `Def_RH_Thesis_WeilForm`):
* `gammaFactor_polar`: `Γ(¼ + iτ/2) = √(throat τ) · e^{i(θ(τ) + (τ/2) log π)}` (modulus = throat, phase = θ);
* `rsTheta_hasDerivAt`: `θ'(τ) = archKernel τ / 2` (off the branch cut of `arg`), so the archimedean term of
  `weilForm` is `(2/π)∫₀^∞ ĝ² θ'`, the throat factor's phase velocity.
Ported from `intake/raw/openai_bridge/lean/OAI/Bridge/ArchimedeanJoin.lean` onto the frozen definitions; checked
through the Lean LSP (`lean_run_code`) at the pin: both `[propext, Classical.choice, Quot.sound]`. Not built (intake).
-/

open Complex

namespace RH.Thesis.Kerr

private lemma quarter_ne (t : ℝ) : ∀ m : ℕ, (1 / 4 + (t : ℂ) / 2 * I : ℂ) ≠ -(m : ℂ) := by
  intro m h
  have h' := congrArg Complex.re h
  simp at h'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma gammaFactor_hasDerivAt (t : ℝ) :
    HasDerivAt gammaFactor (deriv Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * (I / 2)) t := by
  have ha : HasDerivAt (fun z : ℂ => (1 : ℂ) / 4 + z / 2 * I) (1 / 2 * I) (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).div_const 2).mul_const I).const_add ((1 : ℂ) / 4)
  have hg := (Complex.differentiableAt_Gamma _ (quarter_ne t)).hasDerivAt
  exact ((hg.comp (t : ℂ) ha).comp_ofReal).congr_deriv (by ring)

/-- **The Weil archimedean kernel is twice the Riemann–Siegel phase velocity**: `θ' = archKernel / 2`. -/
theorem _root_.P2MW.S_RH_Thesis_Kerr_rsTheta_hasDerivAt.solution {t : ℝ} (hs : gammaFactor t ∈ slitPlane) :
    HasDerivAt rsTheta (archKernel t / 2) t := by
  have hlog := (gammaFactor_hasDerivAt t).clog_real hs
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hlin : HasDerivAt (fun t : ℝ => t / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t :=
    (((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)).congr_deriv (by ring)
  have h := him.sub hlin
  have hfun : rsTheta =
      (Complex.imCLM ∘ fun t => Complex.log (gammaFactor t)) - fun t => t / 2 * Real.log Real.pi := by
    funext t
    simp [rsTheta, Complex.log_im]
  have hval : (Complex.imCLM (deriv Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * (I / 2) / gammaFactor t)
      - Real.log Real.pi / 2) = archKernel t / 2 := by
    have key : ∀ D G : ℂ, (D * (I / 2) / G).im = (D / G).re / 2 := by
      intro D G
      rw [show D * (I / 2) / G = (D / G) * I * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
        Complex.I_im]
      ring
    rw [Complex.imCLM_apply, key]
    unfold archKernel gammaFactor
    rw [Complex.digamma_def]
    simp only [logDeriv_apply]
    ring
  rw [hfun, ← hval]
  exact h

end RH.Thesis.Kerr

end
