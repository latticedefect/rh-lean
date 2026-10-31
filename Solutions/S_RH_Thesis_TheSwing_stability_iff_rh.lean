-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/TheSwing.lean@677706748 :: RiemannHypothesis.TheSwing.stability_iff_rh
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/TheSwing.lean, byte-identical to the origin at that commit; compiled at the pin as module RiemannHypothesis.TheSwing =
-- the config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_TheSwing_stability_iff_rh.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_TheSwing_stability_of_rh', 'RH_Thesis_weil_criterion_windows_proved']; bundles: ['Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Thesis_TheSwing_stability_of_rh
import Theorems.Thm_RH_Thesis_weil_criterion_windows_proved
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter

section

/-

Dispatch (2026-08-31): attempt the COMPLETE assembly on either door —
`StabilityHypothesis` (`WeilForm.lean:111`) or
`TowerLimitClosed.AtomicZeroSide` (`TowerLimitClosed.lean:344`) — per the
house threshold rule, and decompose only after a genuine failed attempt
names its obstruction with the goal state in hand.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first, per
the rule's "don't rebuild what exists" clause: `RiemannHypothesis/ArchKernel.lean`
(`archKernel_strictMonoOn`, `archKernel_continuous`, `archKernel_neg_at_zero`,
`archKernel_tendsto_atTop`, `existsUnique_archKernel_root`,
`digamma_eq_neg_gamma_add_tail_series`), `RiemannHypothesis/ArchIntegrability.lean`
(`arch_integrable`, `cosTransform_continuous`, `cosTransform_sq_decay`, `τ₀`),
`RiemannHypothesis/CombFloor.lean` (`primeComb_eq_zero_of_lt_two`),
`RiemannHypothesis/Assembly.lean` (`explicit_formula_windows_weighted`),
`RiemannHypothesis/CriterionClosed.lean` (`weil_criterion_windows_proved`) —
every one of these is REUSED below, not reproved. Then the corpus: searched
`lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/Mathlib/` for `Plancherel` (two hits, both Mathlib:
`Analysis/Fourier/FourierTransform.lean:241` prose and
`Analysis/Fourier/LpSpace.lean:86` `MeasureTheory.Lp.norm_fourier_eq`, the L²
isometry — named here as the reduction the Plancherel input below would stand
on), `digamma` (Mathlib `Analysis/SpecialFunctions/Gamma/Digamma.lean` carries
six declarations only: `digamma_def/_zero/_one/_one_half/_apply_add_one`,
`meromorphic_digamma` — NO series expansion, NO monotonicity, NO value at
`1/4`; the series is the project's own `ArchKernel.digamma_eq_neg_gamma_add_tail_series`),
`weil_criterion`/`WeilCriterion`/`explicit formula` (corpus hits are the
Dim8/Dim24 magic-function special-value files; the Cohn–Elkies LP bound is the
structurally parallel, non-substitutable analogue, as `WeilForm.lean`'s own
audit line records). The corpus reduction this file stands on for its measure
splitting is Mathlib's `MeasureTheory.setIntegral_union` /
`setIntegral_mono_on` / `Real.volume_Ioc`; no sphere-packing file supplies a
Weil-positivity reduction, confirmed absence, terms shown.

gives exactly `propext, Classical.choice, Quot.sound`; there are no sorries and
no hypotheses left outstanding)

**Part 1 — THE PRICE, as a theorem in both directions.** The artifact's one
open statement is *exactly* the Riemann Hypothesis: `stability_iff_rh`,
`towerLimit_iff_rh`, `fourLegs_iff_rh` are honest `↔`, each composing two
theorems that were already closed in this tree —
`weil_criterion_windows_proved` (Stability ⟹ RH, pure trio, from the
annihilator knife) and `stability_of_formula_of_rh` applied to
`Assembly.explicit_formula_windows_weighted` (RH ⟹ Stability, pure trio,
from the proved explicit formula). Before this file the forward half was a
theorem and the backward half was prose in three docstrings; now the
equivalence is in the kernel and cannot be mis-stated in either direction.
This also fixes, once, the standard by which the rest of this file is judged:
the target is RH, no more and no less, so nothing below is progress on it
unless it is unconditional.

**Part 2 — THE ARITHMETIC-FREE WINDOW.** On the level range `1 < x < 2` the
Weil form has NO prime content at all: the comb is empty
(`CombFloor.primeComb_eq_zero_of_lt_two`), so
`weilForm x g = 2·M₀(g)² + (1/π)∫_{(0,∞)} ĝ(τ)²·k(τ) dτ`
(`weilForm_eq_arch_of_lt_two`) — a statement about the digamma kernel and
nothing else. Stability on `(1,2)` therefore reduces to a pure archimedean
inequality (`weilForm_nonneg_of_arch_nonneg`), with `ζ` nowhere in it. The
level range where the knife cannot bite is the range where the target stops
being number theory.

**Part 3 — THE QUANTITATIVE FLOOR.** `arch_nonneg_of_floor`: a two-band split
of the archimedean integral. Bound `k` below by `−C` on `(0, τ₁]` and by
`c > 0` past `τ₁`; a compactly supported window's transform is bounded by `M`,
so the near band can hold at most `M·τ₁` of the transform's total mass `P` and
the rest is paid at rate `c`. The budget closes when `M·τ₁·(C+c) ≤ c·P`.
`ArchKernel.archKernel_strictMonoOn` (in-tree) then collapses both band floors
to two **point values** of the kernel, `k(0)` and `k(τ₁)`
(`weilForm_nonneg_of_kernel_points`).

**Part 4 — THE PARTIAL CLOSE, UNCONDITIONAL.**
`exists_stability_region_unconditional`:

    ∃ X₀ > 1, ∀ x ∈ (1, X₀), ∀ g, IsWindow x g → 0 ≤ weilForm x g

with no hypotheses. `X₀ = min 2 (exp (cπ / (τ₁(C+c))))`, where `τ₁` is any
point at which the kernel has climbed past `1`
(`ArchKernel.archKernel_tendsto_atTop`), `C = −k(0) > 0`
(`ArchKernel.archKernel_neg_at_zero`) and `c = k(τ₁) ≥ 1`. Three analytic
inputs were needed and all three are proved here, not assumed:

* `cosTransform_sq_integrableOn` / `cosTransform_sq_integrable` — `ĝ²` is
  integrable, from the tree's own continuity and quadratic-decay sockets;
* `cosTransform_sq_le` — the compact-support sup bound
  `ĝ(τ)² ≤ (log x)·‖g‖₂²`, i.e. Cauchy–Schwarz on the window's own support,
  proved through the AM–GM family `2|g·cos| ≤ t·g² + 1/t` optimized at
  `t = (log x)/|ĝ|` (no square roots, no `MemLp` side conditions);
* `window_plancherel` — **Plancherel for `cosTransform`**,
  `∫_{(0,∞)} ĝ² = π·‖g‖₂²`. This was the ledger's own named missing brick
  (2026-08-31, "the directed-filler diagnostics"). Route: Fourier inversion at
  the single point `0` (`MeasureTheory.Integrable.fourierInv_fourier_eq`)
  applied to the window's **autocorrelation**, whose Fourier transform is `ĝ²`
  (`cosTransform_autocorr`, from `ExplicitFormulaWindows.zeroTransform_sq` +
  `mellinWindow_critical` + `Assembly.autocorr_isWindow`) and whose value at
  `0` is `‖g‖₂²` (`autocorr_zero`); then the scaling `τ = 2πw`
  (`MeasureTheory.Measure.integral_comp_mul_left`) and the evenness fold
  (`integral_comp_abs`).

Part 1 makes it a *theorem* that the target is RH. **Nothing in Parts 2–4
closes it, and no part of this file claims to.** Part 4 proves Stability on a
bounded band of levels only; `StabilityHypothesis` quantifies over all `x > 1`,
and by `stability_iff_rh` that full statement is RH itself. The band result is
not shown here to be weaker than RH either — no implication is claimed in
either direction beyond what the types say. What can be said precisely is that
the tree's own route from Stability to RH does not go through this band: the
knife `AnnihilatorAssembly.domination_annihilator` returns a negative window at
a level it does not control, so a bound valid only on `(1, X₀)` is not in a
position to feed it.

Provenance: `RiemannHypothesis/WeilForm.lean`, `RiemannHypothesis/CombFloor.lean`,
`RiemannHypothesis/ArchKernel.lean`, `RiemannHypothesis/ArchIntegrability.lean`,
`RiemannHypothesis/Assembly.lean`, `RiemannHypothesis/CriterionClosed.lean`,
`RiemannHypothesis/TowerLimitClosed.lean`. Additive only; no existing file is
edited, no landed statement is touched.
-/

namespace RH.Thesis.TheSwing

open MeasureTheory Filter Topology FourierTransform

/-- **THE PRICE.** `StabilityHypothesis` is *exactly* the Riemann Hypothesis —
both directions are theorems of this tree, neither is a citation. Forward:
`weil_criterion_windows_proved` (the annihilator knife). Backward:
`stability_of_rh` (the proved explicit formula). -/
theorem _root_.P2MW.S_RH_Thesis_TheSwing_stability_iff_rh.solution : StabilityHypothesis ↔ RiemannHypothesis :=
  ⟨RH.Thesis.weil_criterion_windows_proved, RH.Thesis.TheSwing.stability_of_rh⟩

end RH.Thesis.TheSwing

end
