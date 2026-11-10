> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 27 — the digamma work: the ghost door, the Lévy tower, the sharp log, Gauss ψ(¼), the γ-margin (2026-11-02; Tom: "seems like we forgot alot of stuff", "yeah you got to add it all if it can help", "you would deploy a sonnet to do it")

**One pass, statements and solutions together, by the vendored path of units 18–26.** No blind read-back, no Gate A stop for proved
work. Branch `node/unit27-digamma` from main b9736bdf. Five modules, each vendored whole; 38 nodes; 3 new bundles.

## 0. What it says

All five files work on the archimedean kernel `k(τ) = Re ψ(¼ + iτ/2) − log π` (frozen `RH.Thesis.archKernel`) and the Weil form built on it.
* **The ghost door** (`GhostDigamma`). Door 1 of the ghost chase needs, for every level `n+1`, a window `g` with `Aq n g < 0`
  (`negExists_level`). The proof takes the smooth even bump `u(w) = S(4(½−w))·S(4(½+w))` (`S = Real.smoothTransition`, support `[−½, ½]`) and shows
  `Aq x u ≤ −0.0575` at every cut `x`: the prime term is `≥ 0` because `u ≥ 0`, and the arch term is bounded by
  `k(τ) ≤ −0.62 + 0.0182τ²` (a Jensen bound: the Lorentzian terms lie below their tangents at `s₀ = 7`) together with `k(0) ≤ −5.3175`,
  `∫u² ≥ 9/16`, `∫u'² ≤ 16` and the second Plancherel moment `∫₀^∞ τ²ĝ² = π∫g'²`.
* **The Lévy tower** (`LevyEnergy`). Wiener–Khinchin at a real shift gives `‖g‖² − A_g(u) ≥ 0`; `termK n τ = ∫₀^∞ 2e^{−(2n+½)u}(1 − cos τu) du`;
  hence `(1/π)∫₀^∞ ĝ²k = k(0)‖g‖² + E(g)` with the jump energy `E(g) = Σ_n levyTerm g n ≥ 0`, and
  `W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`.
* **The sharp log** (`ArchLogSharp`). `tailB y ≤ 4/(y − ¾)` gives `|k(τ) − log(τ/2π)| ≤ 17/τ` for `τ ≥ 3` (coefficient 1 in front of the logarithm,
  replacing the factor-2 loss of `archKernel_ge_log`), and the sharp UV dominance `τ ≥ 2π e^{1+2S} ⇒ 2P ≤ k(τ)` (old cut `2e^{10.78+4S}`).
* **Gauss ψ(¼)** (`DigammaQuarter`). `ψ(¼) = −γ − π/2 − 3 log 2` (logDeriv of duplication and reflection at ¼), hence `k(0)` in closed form, the
  γ-free form `k(0) + log π + γ = −π/2 − 3 log 2`, and `Σ t0 n = −π/2 − 3 log 2`; numerics `−5.381 < k(0) < −5.356`.
* **The γ-margin** (`BalanceResidue`). `γ > H₃₁ − 5 log 2 > 0.5615`, `log π < 1.1448`, hence `2 + γ − log 4π > 0.03` (true value `0.0462`): RH is
  "barely true", and the margin is a harmonic-number fact.

## 1. Sources

All five are committed intake files on main, sorry-free, trio axioms on their headline theorems; each is vendored **whole** (no source patches, no spans,
no preamble).

| module | intake file | plan_commit |
|---|---|---|
| `Plans.Nov02.GhostDigamma` | `intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean` | 7bd1141c |
| `Plans.Nov02.LevyEnergy` | `intake/raw/plans_2026-11-02/digamma_fix/LevyEnergy.lean` | 6b0a461e |
| `Plans.Nov02.ArchLogSharp` | `intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean` | 6b0a461e |
| `Plans.Nov02.DigammaQuarter` | `intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean` | 6b0a461e |
| `Plans.Nov02.BalanceResidue` | `intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean` | 6b0a461e |

**Config `scripts/pipeline/units/unit27.json`.** `scoped_context: true`, no `namespace_renames`, no `open_statements`, no `reuse` entries.
* **Namespaces kept as the files have them.** `RH.GhostDigamma`, `RH.Thesis.LevyEnergy`, and `RH.Plans.DigammaFix.{ArchLogSharp, DigammaQuarter, BalanceResidue}`.
  A grep over `Definitions/`, `Theorems/`, `Vendor/` and `Solutions/` found none of them (and no `RH.Ghost`, `NegExists`, `Bq`, `Aq`) on main. The infix
  `Plans` in the three `digamma_fix` names comes from the files themselves; a rename would be a whole-token text rename and is left to Tom.
* **Imports as the files have them.** `GhostDigamma` imports the sealed `Vendor.Nov01.ConnectWeil` and four sealed `Theorems/` statements. The four
  `digamma_fix` files that import `Mathlib` do so as unit 23 wave 2's did (`import Mathlib` is precedent in `Vendor/`, it is only forbidden in a Solution).
  The `Theorems.` and `Definitions.` imports of every file are sealed or frozen on main (checked one by one).

## 2. Frozen objects reused, not refrozen

Nothing in the five files redefines a frozen constant, so no config `reuse` is needed. They are used through the imports:
* `RH.Thesis`: `IsWindow`, `cosTransform`, `autocorr`, `poleMoment`, `archKernel`, `primeComb`, `weilForm` (`Def_RH_Thesis_WeilForm`).
* `RH.Thesis.CC`: `termK`, `t0` (`Def_RH_Thesis_CC`), with the sealed `hasSum_termK`, `hasSum_t0`, `hasSum_arch`, `termK_nonneg`, `plancherel_window`,
  `fourier_window`, `integrable_cosTransform_sq`, `window_hasCompactSupport`, `deriv_contDiff`.
* `RH.ConnectWeil`: `crossAutocorr`, `primeBilin`, `archBilin` (`Def_RH_ConnectWeil`) and the sealed `archWin_all`; `GhostDigamma` also uses
  `archWin_all_vendored` from the sealed `Vendor.Nov01.ConnectWeil`.
* `FreeItems.cosTransform_decay`, `DigammaSeries.hasSum_digamma_of_re_pos`: sealed statements, imported.

## 3. Nodes (38) and bundles (3 new)

| namespace | nodes |
|---|---|
| `RH.GhostDigamma` (9) | `negExists_level`, `Aq_bump_le`, `archKernel_le_quad`, `archKernel_zero_le`, `moment2_window`, `nine_sixteenths_le_integral_bump_sq`, `integral_bump_deriv_sq_le`, `deriv_smoothTransition_le_two`, `archBilin_bump_le` |
| `RH.Thesis.LevyEnergy` (7) | `autocorr_eq_spectral_real`, `sq_sub_autocorr_nonneg`, `termK_eq_integral`, `pairing_term`, `arch_eq_levy`, `arch_ge_k0`, `weilForm_eq_ground_state` |
| `RH.Plans.DigammaFix.ArchLogSharp` (6) | `tailB_le`, `abs_archKernel_sub_log_le`, `archKernel_ge_log_sharp`, `archKernel_le_log_sharp`, `uv_dominance_sharp`, `archKernel_nonneg_of_ge` |
| `RH.Plans.DigammaFix.DigammaQuarter` (10) | `digamma_one_quarter`, `digamma_one_quarter_re`, `digamma_one_quarter_sub_three_quarters`, `digamma_one_quarter_add_three_quarters`, `archKernel_zero_closed`, `archKernel_zero_add_gamma`, `hasSum_t0_closed`, `tsum_t0`, `archKernel_zero_gt_sharp`, `archKernel_zero_lt_sharp` |
| `RH.Plans.DigammaFix.BalanceResidue` (6) | `euler_gt_harmonic_31`, `euler_gt`, `log_pi_lt`, `balance_constant`, `balance_residue_gt`, `balance_residue_pos` |

The nodes are the theorems each module docstring names under "What is proved" (and the task's list); every other theorem and lemma (the
smooth-transition and bump facts, `termK_le_tangent` and its telescoping, the Stirling comparison, `step1`/`step2`, `Gl`, …) stays a helper in the vendored module.
Several node statements are `lemma`s in the source (`moment2_window`, `archKernel_zero_le`, `archKernel_le_quad`, the bump bounds); the stub keeps the keyword.

**Bundles** (the closure of the nodes' statement dependencies: Stage 1 type dependencies, closed over the non-theorem declarations):
* `Def_RH_GhostDigamma`: `bump`, `Bq`, `Aq`, `NegExists`. Imports the frozen `Def_RH_ConnectWeil` and `Def_RH_Thesis_WeilForm`.
* `Def_RH_Thesis_LevyEnergy`: `levyTerm`, `levyEnergy`, `combEnergy`, `combMass`.
* `Def_RH_Plans_DigammaFix_ArchLogSharp`: `tailB`.
* `DigammaQuarter` and `BalanceResidue` define nothing a statement needs: no bundle.

**Name clash inside the unit.** The whole-token `_vendored` rename applies one unit-wide list of node names to every module. `euler_gt` and `log_pi_lt` are nodes of
`BalanceResidue` and also private helpers of the same names in `DigammaQuarter`. Each module's text is renamed consistently, so it compiles;
the cost is cosmetic (`euler_gt_vendored` in a module that is not the node's).

## 4. Pipeline

There are no script changes. The stage was run in the untracked `work_unit27/` (unit 26's stage scripts with the paths edited).
* Laid out and compiled at the pin with `-DautoImplicit=false`: 0 errors; 3 linter warnings (`simpa` → `simp`) in `DigammaQuarter`. Stage 1, the used-modules
  pass and Stage 2 exited 0 for all five (rows 51 / 22 / 23 / 54 / 6; facts 1002 / 955 / 547 / 798 / 97).
* `stubs_plan.py <stage>/run . --units unit27` wrote 38 stubs and 3 bundles.
* `vendor.py unit27 <stage>` wrote `Vendor/Nov02/{GhostDigamma, LevyEnergy, ArchLogSharp, DigammaQuarter, BalanceResidue}.lean` (4, 4, 1, 0, 0 frozen
  declarations removed), the 38 solutions and the closing lines.
* `lock-update.sh` (907 statements) and `mk_roots.sh` ran.
* Ledger: 38 node rows and 9 bundle-declaration rows, stage verified. nodes.yaml: 38 entries.
* A blueprint chapter, "Unit 27: the digamma work — the ghost door, the Lévy tower, the sharp log, Gauss ψ(¼), the γ-margin (2026-11-02)", `c28_unit27_digamma.tex`,
  with 38 `\inputleannode`, added to `content.tex` after the existing chapters.

## 5. Checks

* Axioms of all 38 sealed statements (`#print axioms` through `Theorems.Thm_*`): `[propext, Classical.choice, Quot.sound]`.
* `lake build`: "Build completed successfully (11475 jobs)"; `lake build Theorems` (the 38 closing lines): "Build completed successfully (11952 jobs)".
* forbidden-scan clean; lock-check ok; receipts-index 51 runs; roots regenerated; blueprint built and declarations checked (see the commit for the last line).
* `lake build FinalCheck` fails as expected:
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.

## 6. What this does not give

* None of the 38 closes the root.
* **`negExists_level` is only the non-circular half of `ghost_approx`** (`ghost_iff : GhostApprox ↔ ¬NoNegPlane ∨ (NegExists ∧ PFq)`): it gives `NegExists`.
  The circular half `PFq = WidenCore` is untouched. Nor is `Aq`/`NegExists` here the same object as any sealed hub statement: they are Door 1's definitions
  copied from `doors/ghost/Ghost.lean` (unsealed), frozen here as `Def_RH_GhostDigamma`.
* `Aq_bump_le` has little slack (`−0.0575` against the true `≈ −0.15`): the Jensen bound controls the mean `τ²` of `û²` (`≤ 28.4`), where `k` is still negative.
* `archKernel_ge_log_sharp` is for `τ ≥ 3` only; for `0 < τ < 3` the old floor `−5.39 < k` (sealed `archKernel_zero_gt2`) is still the tool.
  `uv_dominance_sharp` is the one inequality `Bet.lean`'s `S1_uv_dominance` needs with the cut `2π e^{1+2S}`; re-proving `Bet.lean` against it is not done.
* The numeric interval `−5.381 < k(0) < −5.356` is limited by Mathlib's constants for γ, not by the digamma; the closed form is exact.
* `LevyEnergy` proves the identity and the sign of every Lévy term; it does not bound `E(g)` below by anything that gives stability of `W_x`.
* `BalanceResidue`: the margin `2 + γ − log 4π > 0.03` is a numeric fact; no link from it to the Weil form is claimed.
* Other files of `plans_2026-11-02/` (`digamma_harmonics`, `berrykeating`, `arch_enclosure`, `band_hM`, `weil_cs`, `e8_hodge`, …) are not part of this unit.
