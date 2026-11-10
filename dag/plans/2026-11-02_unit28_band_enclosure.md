> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 28 — the band base `hM` reduction and the certified archimedean-kernel enclosure (2026-11-02; Tom: "I think we should move to importing and sealing")

**One pass, statements and solutions together, by the vendored path of units 18–27.** No blind read-back, no Gate A stop for proved
work. Branch `node/unit28-band-enclosure` from main 33a9031b. Two modules, each vendored whole (one with its pasted duplicate left out,
§1); 18 nodes; 3 new bundles; 2 receipts.

## 0. What it says

The band base needs `hM`, the 45×45 matrix inequality `lam·G ≤ M` at `x₀ = 2.99`, `T₀ = 45`, `lam = 2437/10¹¹` (`RH.BandHM.HM`), where the
pencil `M` carries the multiplier `m − μ = (k(τ) − k(45)) + 2S(1 − cos(τ log 2))`, `S = log 2/√2`, `k = archKernel`. Two intake files
prove what can be proved of it without the 45×45 numerics.
* **The reduction** (`BandHM`, namespace `RH.BandHM`).
  * The pencil is the quadratic form of the even polynomial `p = Σ cⱼ w^{2j}` (`sum_blockF_eq`: `2(∫p cosh(·/2))² + μ∫p² + (1/π)∫_{(0,T]} p̂² f`), monotone in the multiplier `f` (`sum_blockF_mono`).
  * Hence **any continuous pointwise minorant `ℓ ≤ m − μ` on `(0,T₀]` suffices** (`hM_of_minorant`): if the pencil built with `ℓ` satisfies the matrix inequality, so does `HM`.
    The digamma enters through one-sided pointwise bounds, never through an integral of `k`.
  * At `x₀ = 2.99` the comb is the single prime 2: `combMass x₀ = log 2/√2`, `dirichletKernel x₀ τ = (log 2/√2) cos(τ log 2)` (`combMass_x0`, `dirichletKernel_x0`).
  * `ldl_psd`: `Σᵢⱼ cᵢcⱼ(Σₖ Dₖ Lᵢₖ Lⱼₖ) ≥ 0` for `Dₖ ≥ 0`, the rational-witness step.
* **The enclosure** (`ArchEnclosure`, namespace `RH.ArchEnclosure`, sub-namespaces `Band`, `Exact`).
  * With `A_n = n + ¼`, `v = (τ/2)²`, `u = (45/2)²` the sealed series `hasSum_termK` gives `k(45) − k(τ) = Σ_{n≥0} eₙ`, `eₙ = Aₙ/(Aₙ²+v) − Aₙ/(Aₙ²+u) ≥ 0`.
    The head `Σ_{n<N} eₙ` is exact; the tail is enclosed (`tail_enclosure`) by two explicit degree-4 polynomials in `v` with rational coefficients, from the
    Gosper-telescoped comparison family `ρₘ(A) = 1/((A−m)⋯(A+m))` and the geometric truncations `1−x+x²−x³ ≤ 1/(1+x) ≤ 1−x+x²−x³+x⁴`.
  * `archKernel_enclosure_aux` (every `N ≥ 5`) and `archKernel_enclosure` (`N = 1000`): `lowerK τ ≤ k(τ) − k(45) ≤ upperK τ` on `[0,45]`, `upperK − lowerK ≤ 2.5·10⁻¹³` (worst case `2.23·10⁻¹³` at `τ = 0`), both continuous (`continuous_lowerK`, `continuous_upperK`).
  * `Band.ell_enclosure`, `Band.hle_band`, `Band.continuous_ell`: with `ℓ = lowerK + 2S(1 − cos(τ log 2))`, `ℓ ≤ m − μ ≤ ℓ + 2.5·10⁻¹³` on `[0,45]`.
    These are the hypotheses `hℓ`, `hle` of `hM_of_minorant`; the third, `hk : Continuous archKernel`, is `continuous_archKernel` (copied from the intake `Counting.lean`; not otherwise on main).
  * `archKernel_mono` (`k` increasing on `[0,∞)`), and the same enclosure in exact rational arithmetic (`Exact.lowerQ`, `Exact.upperQ`): `Exact.table_check` checks a 12-decimal table at `τ = 0,1,…,45`
    (46 sums of 1000 rational terms, `decide +kernel`), and `step_enclosure` is the unit-mesh step enclosure `loTab i ≤ k(τ) − k(45) ≤ hiTab (i+1)` on `[i, i+1]`.

## 1. Sources

Both are committed intake files on main, sorry-free, trio axioms on their headline theorems.

| module | intake file | plan_commit |
|---|---|---|
| `Plans.Nov02.BandHM` | `intake/raw/plans_2026-11-02/band_hM/BandHM.lean` | 7231fb1f |
| `Plans.Nov02.ArchEnclosure` | `intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean` | 63c5216e |

**Config `scripts/pipeline/units/unit28.json`.** `scoped_context: true`, no `namespace_renames`, no `open_statements`, no `reuse` entries.
* **Namespaces kept as the files have them** (`RH.BandHM`, `RH.ArchEnclosure`, `RH.ArchEnclosure.Band`, `RH.ArchEnclosure.Exact`). A grep over `Definitions/`, `Theorems/`, `Vendor/`, `Solutions/` and `dag/nodes.yaml` found none of them, and none of
  `dirichletKernel`, `collapsedMultiplier`, `farFloor`, `monoCos`, `blockMat`, `halfWidth` or `continuous_archKernel` on main.
* **One frozen copy of the band definitions.** `ArchEnclosure` Part 7 pasted nine declarations of `BandHM` into its namespace `Band` (`x₀`, `T₀`, `dirichletKernel`, `collapsedMultiplier`, `combMass`, `farFloor`, `floor_x0`, `combMass_x0`, `dirichletKernel_x0`;
  lines 642–685 of the copy), byte-identical to `BandHM`'s up to docstrings (checked declaration by declaration). Following unit 17 (a pasted duplicate left out) the laid-out `ArchEnclosure` is
  * the copy's lines 1–641 and 686–854 (config `spans`),
  * with the preamble `import Plans.Nov02.BandHM`,
  * and one source patch, `namespace Band` / `open ArithmeticFunction` → `open ArithmeticFunction RH.BandHM`, so `x₀`, `T₀`, `collapsedMultiplier`, `farFloor` and the vendored `combMass_x0`, `dirichletKernel_x0` resolve to `BandHM`'s.

  The two modules then share ONE frozen copy (`Def_RH_BandHM`); `Band.ell_enclosure` and `Band.hle_band` are stated over it. Nothing else of either file is touched: no proof changed, no statement changed. The only residue is the stale
  sentence "the definitions below are copied verbatim from BandHM" in the Part 7 docstring of the vendored `ArchEnclosure`.
* **`combMass` is not `RH.Thesis.LevyEnergy.combMass`.** Unit 27's frozen `combMass x = Σ_{n ∈ Icc 1 ⌊x⌋₊} Λ n / √n` (`Def_RH_Thesis_LevyEnergy`) and `RH.BandHM.combMass x = Σ_{n ∈ range(⌊x⌋₊+1)} (if 2 ≤ n then Λ n · n^{-1/2} else 0)`
  (the thesis `StabilityBand.combMass`, verbatim) are two different definitions of the same number (the terms at `n = 0, 1` vanish, `n^{-1/2} = 1/√n`), in different namespaces, never opened together: no collision, nothing identified, and
  no equality is proved here. They are left as two objects. The other `BandHM` definitions repeat nothing frozen on main (`RH.ConnectWeil.gram` is a different object: a Gram matrix over a family of windows).
* **Imports as the files have them.** `BandHM` imports `Def_RH_Thesis_WeilForm`; `ArchEnclosure` imports `Def_RH_Thesis_WeilForm`, `Def_RH_Thesis_CC` and the sealed `Thm_RH_Thesis_CC_hasSum_termK`. All are on main and sealed or frozen.

## 2. Frozen objects reused, not refrozen

* `RH.Thesis.archKernel` (`Def_RH_Thesis_WeilForm`), `RH.Thesis.CC.termK` (`Def_RH_Thesis_CC`), with the sealed `RH.Thesis.CC.hasSum_termK`.
* Not redefined: `archKernel`, `termK`, `t0`, `weilForm` and the rest of unit 27's objects; nothing in the two files restates them.

## 3. Nodes (18) and bundles (3 new)

| namespace | nodes |
|---|---|
| `RH.BandHM` (6) | `hM_of_minorant`, `sum_blockF_eq`, `sum_blockF_mono`, `ldl_psd`, `combMass_x0`, `dirichletKernel_x0` |
| `RH.ArchEnclosure` (12) | `continuous_archKernel`, `tail_enclosure`, `archKernel_enclosure_aux`, `archKernel_enclosure`, `continuous_lowerK`, `continuous_upperK`, `archKernel_mono`, `Band.ell_enclosure`, `Band.hle_band`, `Band.continuous_ell`, `Exact.table_check`, `step_enclosure` |

The nodes are the theorems each module docstring names under "What is proved". Every other theorem (the `ρₘ` comparisons `r3a … r9b`, `tele1 … tele4`, the `hasSum` and `Z` bounds, `tail_width_le`, `width_const`, `mMinusMu_eq`, the `_cast` lemmas, `termK_mono`, `floor_x0`, …) stays a helper in the vendored module.
`continuous_lowerK`, `continuous_upperK` are `lemma`s in the source; the stubs keep the keyword.

**Bundles** (the closure of the nodes' statement dependencies, `closure.py`):
* `Def_RH_BandHM` (15): `x₀`, `a₀`, `T₀`, `lam`, `dirichletKernel`, `collapsedMultiplier`, `combMass`, `farFloor`, `gramE`, `monoCosh`, `monoCos`, `blockF`, `blockE`, `HM`, `pol`. Imports the frozen `Def_RH_Thesis_WeilForm`. **Used by both modules.**
* `Def_RH_ArchEnclosure` (15): `Q1 … Q4`, `eTerm`, `tailLo`, `tailHi`, `uTop`, `vOf`, `headE`, `N0`, `lowerK`, `upperK`, `Band.ell`, `Band.ellUp`.
* `Def_RH_ArchEnclosure_Exact` (13): `Exact.{uQ, eTermQ, headQ, Q1q … Q4q, tailLoQ, tailHiQ, lowerQ, upperQ, loTab, hiTab}`. The tables `loTab`, `hiTab` are data (12-decimal floors and ceilings, `gen_table.py`); they are verified in the kernel by `Exact.table_check`, which is why they sit in a definitions bundle.

**`hM_of_minorant` assumes `Continuous archKernel`.** It is the hypothesis `hk` of the statement as in the source; the node does not supply it. `continuous_archKernel` (a separate node of `ArchEnclosure`) proves it, and `Band.continuous_ell`,
`Band.hle_band` prove `hℓ`, `hle`. Putting the four together into `HM` is not a node of this unit: it would still need the pencil inequality `hpsd` for `ℓ`, which is open (§6).

## 4. Receipts

The numbers quoted in the two files' docstrings come from stdlib-only python scripts in the intake folders; they are filed now:
* `compute/receipts/2026-11-02_band_hM/` — `hM_margin.py`, `monomial_gram.py`: `λ_min = 2.486863·10⁻⁸` against `lam = 2.437·10⁻⁸`, slack `4.99·10⁻¹⁰` (2.0 %), entry tolerance `1.1·10⁻¹¹`, an exact rational `LDLᵀ` witness exists from rounding `10⁻⁹` (fails at `10⁻⁸`, pivot 10), monomial Gram pivots span `10^98.8`.
* `compute/receipts/2026-11-02_arch_enclosure/` — `tail_check.py`, `rho_poly.py`, `node_table.py`, `gen_table.py`, `piece_budget.py`: tail width `2.228·10⁻¹³` at `N = 1000`, eight `ρ` comparisons with no negative shifted coefficient, 46 exact nodes, the 12-decimal table, the piece budget.

Both were run during intake on 2026-11-02 **before** the receipt folders existed and with **no proposal block written first**: each folder's `proposal.md` says so and records the questions as reconstructed from the docstrings. The scripts were re-run here
with `/usr/bin/python3 -I` and reproduce the intake outputs (identical, modulo elapsed-time fields). Verdict `POSITIVE` for both, `hM_margin` being a double-precision measurement and no certificate. `compute/INDEX.md` regenerated (53 runs).
The nodes `hM_of_minorant` (the constant `lam`), `archKernel_enclosure`, `Band.ell_enclosure`, `Exact.table_check`, `step_enclosure` cite their receipt in `dag/nodes.yaml`.

## 5. Pipeline

There are no script changes. The stage was run in the untracked `work_unit28/` (unit 27's stage scripts with the paths edited).
* Laid out and compiled at the pin with `-DautoImplicit=false`: 0 errors, 0 warnings (both modules). Stage 1, the used-modules pass and Stage 2 exited 0 for both (rows 28 / 147; facts 527 / 1419).
* `stubs_plan.py <stage>/run . --units unit28` wrote 18 stubs and 3 bundles.
* `vendor.py unit28 <stage>` wrote `Vendor/Nov02/{BandHM, ArchEnclosure}.lean` (15 and 28 frozen declarations removed), the 18 solutions and the closing lines.
* `lock-update.sh` (925 statements) and `mk_roots.sh` ran.
* Ledger: 18 node rows, 43 bundle-declaration rows and one row for the left-out duplicate, stage verified. `nodes.yaml`: 18 entries.
* A blueprint chapter, "Unit 28: the band base hM reduction and the certified archimedean-kernel enclosure (2026-11-02)", `c29_unit28_band_enclosure.tex`, with 18 `\inputleannode`, added to `content.tex` after `c28_unit27_digamma`.

## 6. What this does not give

* **`hM` itself is not closed.** `HM` is the statement; `hM_of_minorant` reduces it to a continuous pointwise minorant `ℓ ≤ m − μ` with the pencil inequality `lam·G ≤ M_ℓ`. Still open, in order of cost (the closing section of `BandHM.lean`, with the receipt's numbers):
  1. a **piecewise-polynomial minorant** `ℓ` of `m − μ` on `(0,45]` to `3·10⁻¹¹` (the `ℓ` of `ArchEnclosure` is a smooth explicit function containing a 1000-term sum of Lorentzians, not a polynomial; `piece_budget.py` estimates about 14 pieces of degree 29, not run);
  2. about **1035 exact pencil entries** `45·46/2` (`∫_{piece} τʳ ĉⱼĉₖ`, entire integrands, rational Taylor series with factorial tails, an enclosure of `a = log 2.99/2`);
  3. the **exact Legendre transport** from the monomial basis (the Gram pivots alone span `10^98.8`) and the **45×45 rational `LDLᵀ`** identity (12-digit entries, kernel `decide`), then `ldl_psd` plus the remainder, then `hM_of_minorant`.
* The margin is thin (2.0 % of `λ_min`; `δa/a = 10⁻³` already costs 88 % of it), computed in double precision (receipt `band_hM`), and the claim that a rational witness exists is for the double-precision entries rounded, not for the true matrix.
* `hM_of_minorant` does not supply `Continuous archKernel`; it assumes it. `continuous_archKernel` supplies it but nothing in this unit combines the two.
* `ArchEnclosure`'s `ℓ` is `lowerK` plus the cosine term: the pencil entries `(1/π)∫₀^45 ĉⱼĉₖ ℓ` are not computed. `Exact.table_check` and `step_enclosure` give a unit-mesh step function (jumps up to `k(i+1) − k(i)`, about 3.3 near 0), the evaluation certificate, far too coarse to be the minorant.
* The two `combMass` definitions (unit 27's and `BandHM`'s) are not proved equal.
* None of the 18 closes the root; the band base's other hypotheses `hδ`, `hS` and `stability_band_299` itself are not in this unit.
* Other files of `plans_2026-11-02/` (`digamma_harmonics`, `berrykeating`, `weil_cs`, `e8_hodge`, …) are not part of this unit.

## 7. Checks

* Axioms of all 18 sealed statements (`#print axioms` through `Theorems.Thm_*`): `[propext, Classical.choice, Quot.sound]`.
* `lake build`: "Build completed successfully (11498 jobs)"; `lake build Theorems` (the 18 closing lines): "Build completed successfully (11993 jobs)".
* forbidden-scan clean; lock-check ok (925 statements); receipts-index 53 runs; roots regenerated; blueprint built and declarations checked: "blueprint: web built at blueprint/web, declarations checked".
* `lake build FinalCheck` fails as expected:
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.
