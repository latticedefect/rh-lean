> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 5 — the Weil-sectors chain and the doors: planning document

**Gate A draft; nothing frozen until Tom confirms and the blind read-back is done.**

Date 2026-10-25 · Sources: (i) `intake/raw/brandt_bridge/BrandtBridge/{WeilParity,ScatteringChannel,FreeItems,WeilWindow,PencilGaps,KreinLanger,LocalWeil}.lean`,
byte-identical to `new-physics/brandt_bridge` @ 406163015 (Lean v4.34.1, Mathlib d13f23b7, Mathlib-only; built tree used for every
axiom print below); (ii) the thesis doors `intake/raw/thesis_rh/lean_rh_final/{RHClose/{MoebiusDoor,LaguerrePolya,SpectralDoor,LeeYangDoor,TypedDoorUnsatisfiable},RiemannHypothesis/{Zeros,Xi,LeeYangBridge,HurwitzZeros},ClassicalRH/{LeeYang/*,Confluence/EichlerMetric}}.lean`,
byte-identical (checked file by file) to `new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final` (Lean v4.28.0, Mathlib 8f9d9cff,
built there except `LeeYangDoor` and `TypedDoorUnsatisfiable`, which were compiled in a scratch file against that tree's oleans);
(iii) OpenAI-tree-only `intake/raw/openai_bridge/lean/OAI/Bridge/{Discharged,ArchimedeanJoin,Throat,LeeYangPrimes}.lean` (read; axioms
printed in `new-physics/openai-math/lean`, Lean v4.34.1). Precedent: branch `infra/p2m-moebius-door` @ 0df3012 (3 bundles, 6 stubs, 6
solutions, one drift patch, built green at 0df444a; unmerged). Stage 1 graph: `scratchpad/unit3/decl_graph.jsonl` (913 brandt_bridge
declarations; no Stage 1 graph exists for the thesis tree, so thesis edges below are read from the source and marked as such). Target
pin Lean v4.33.1 / Mathlib 0df444a. Planner: Claude Opus, read-only (nothing written, built, committed or switched in rh-lean; every
check ran on scratch files outside the repository). Every Lean statement is quoted from the source, binders and conclusion unchanged;
only names are proposals (prefixes `BrandtBridge.Bridge.`/`BrandtBridge.` → `RH.`; thesis `RHClose.`/`RiemannHypothesis.`/`ClassicalRH.`
→ `RH.`; id = name with dots → underscores). Prose readings are the planner's, not machine-checked. Axioms are as printed by Lean.

## 0. The decision

### 0.1 Every theorem in scope that concludes Mathlib's `RiemannHypothesis` or ζ ≠ 0 on a half-plane

| theorem (source) | concludes | inputs, tier | restatement verdict (κ-assessment standard) | axioms printed |
|---|---|---|---|---|
| `WeilParity.riemannHypothesis_of_sectors` (brandt_bridge) | Mathlib `RiemannHypothesis` (checked: `WeilCriterion` unfolds to `WeilPositive → RiemannHypothesis`, the root constant) | `hW : WeilCriterion` — **Imported** (Weil 1952; Bombieri 2000; normalisation of `weil` checked by reading against the Iwaniec–Kowalski explicit formula). `harch : ∀ g, IsTest g → ArchIntegrable (conv g g)` — **Theorem** (`FreeItems.archIntegrable_conv`, U52). `heven : EvenSectorPositive`, `hodd : OddSectorPositive` — **Conjecture** | **RH restated.** `Even ∧ Odd ⟺ WeilPositive` is proved in Lean (`weilPositive_of_sectors` with `harch` discharged, and `sectors_of_weilPositive`); `WeilPositive ⟺ RH` is Weil's criterion, both directions classical. The positivity is quantified over real test functions only; this is equivalent to the complex form because the imaginary part of `g ⋆ g̃*` is odd and `W` kills odd functions (`weil_odd`) — planner's argument, a reviewer should confirm. Whether each sector *alone* is RH-equivalent: plausible by Weil's own argument (an off-line quartet contributes ±4·Re ĝ(γ)², sign choosable with an even or with an odd test function); not checked against the literature. | `[propext, Classical.choice, Quot.sound]` |
| `Discharged.riemannHypothesis_of_sectors'` (**OpenAI tree only**) | Mathlib `RiemannHypothesis` | `WeilCriterion` (Imported), `EvenSectorPositive`, `OddSectorPositive` (Conjecture) | the row above with `harch` discharged; same verdict | `[propext, Classical.choice, Quot.sound]` (printed in openai-math) |
| `PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (brandt_bridge) | Mathlib `RiemannHypothesis` | `WeilCriterion` (Imported), `harch` (Theorem), two *diagonal* Eichler Gram identities `hGe`, `hGo` (Conjecture) | **RH restated, twice over:** the diagonal Gram hypotheses are *equivalent* to the sector positivities (`even/oddSectorPositive_iff_exists_eichlerGram`, proved, for `0 < H`) | standard |
| `Discharged.riemannHypothesis_of_eichlerGram_sectors'` (OpenAI tree only) | same | `harch` discharged | same | standard |
| `MoebiusDoor.zeta_mul_moebiusIntegral_eq_one` (thesis) | `riemannZeta s * moebiusIntegral s = 1` on `1/2 < re s`, `s ≠ 1`, i.e. ζ ≠ 0 there | `h : MertensSqrt` — **Conjecture** | **RH restated (classical):** `M(x) = O(x^{1/2+ε}) ⟺ RH` (Littlewood 1912; Titchmarsh §14.25, both directions) | standard |
| `MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re` (thesis) | `riemannZeta s ≠ 0` on `1/2 < re s < 1` | `MertensSqrt` | same | standard |
| `MoebiusDoor.rh_of_mertensSqrt` (thesis) | the **thesis's own** `RiemannHypothesis.RiemannHypothesis` (`∀ s, ζ s = 0 ∧ 0 < re s < 1 → re s = 1/2`), **not** Mathlib's | `MertensSqrt` | same | standard |
| `LaguerrePolya.rh_of_realRootedApprox` (thesis) | thesis RH | `RealRootedApprox Xi_line` — **Conjecture** | **RH restated (classical):** RH ⟹ Ξ is the locally uniform limit of its Hadamard partial products `Ξ(0)∏(1 − t²/γ²)`, real-rooted polynomials (Pólya) | standard |
| `SpectralDoor.rh_of_spectralApprox`, `rh_of_hermitianApprox`, `rh_of_eichlerApprox` (thesis) | thesis RH | `SpectralApprox`/`HermitianApprox`/`EichlerApprox Xi_line` — **Conjecture** | **RH restated, trivially:** under RH take `A_k = diag(±γ_1,…,±γ_k)` and `c_k = Ξ(0)∏(−γ_n^{−2})`; "Hilbert–Pólya in door form" with no constraint on the matrices is the zeros written as a diagonal | standard |
| `LeeYangBridge.rh_of_leeYangRepresentation` (thesis; §0.2's "Lee–Yang door") | thesis RH | `LeeYangRepresentation` | **Its input is false.** `TypedDoorUnsatisfiable.typed_door_unsatisfiable : ¬ LeeYangRepresentation` (thesis; compiled by the planner against the thesis oleans: `[propext, Classical.choice, Quot.sound]`). The theorem is vacuous. `LeeYangRepresentation` must not become a Conjecture leaf (§0.2 lists it as one). | standard |
| `LeeYangDoor.rh_of_leeYangRepresentationCentered`, `…Weighted` (thesis, the corrected doors) | thesis RH | `LeeYangRepresentationCentered` / `…Weighted` — **Conjecture** | **at least RH-strength** (each implies RH, in Lean). Whether RH implies them (Newman's Lee–Yang characterisation of Pólya's Φ is the relevant literature) is **not established in the sources and not checked**. §8 2026-10-24 (`forward_zeros`): Brandt rows fail Lee–Yang numerically, so the tree's own objects do not supply this input. | standard (scratch compile) |
| `WeilWindow.L_ne_zero_of_windows`, `PencilGaps.L_ne_zero_of_windows_of_eichlerGram` (brandt_bridge) | `T.L s ≠ 0` on `1/2 < re s` for a `StripTarget` (entire, never ζ) | `WeilCriterionOf T a' k` (a hypothesis, per target), `∀ N, WindowPositive …` (Conjecture) or diagonal window Grams | **GRH for T restated** (WeilWindow's own docstring: "a decomposition of the open input, not a mechanism"); L(η) component, not ζ | standard |
| out of scope, listed for completeness: `Hurwitz.riemannHypothesis_of_zeroFree_limit` (unit 2 left it), `PhotonRenorm.riemannHypothesis_of_renormalized`, `SymmetricLevels.riemannHypothesis_of_symmetricLevels` (unit 4) | Mathlib RH | tower fields | — | standard; but `SymmetricLevels.riemannHypothesis_of_symmetric` and `PhotonSector.riemannHypothesis_of_photon` print **`sorryAx`** (unit 4 sources, not taken here) |

### 0.2 How each attaches to the DAG

- **Not an alternative solution of the root.** The root has its one solution (`S_RH_riemann_hypothesis`, the composition through the leaf).
  The Weil-sector theorems conclude exactly the root's proposition; they can only stand beside it.
- **Reduction of the open leaf `RH.zeta_ne_zero_of_half_lt_re` (`(s : ℂ) (hs : 1/2 < s.re) : riemannZeta s ≠ 0`).** Only the Möbius door
  reaches the leaf's form directly: `riemannZeta_ne_zero_of_half_lt_re (h : MertensSqrt)` covers `1/2 < re s < 1`, and Mathlib's
  `riemannZeta_ne_zero_of_one_le_re` (present at 0df444a, `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:411`) covers `re s ≥ 1`. The
  leaf's solution would be a three-line DAG composition not generated from a source (precedent: the root's own solution, ledger
  `(none — DAG composition)`), and the leaf's open input would become a new Conjecture leaf `MertensSqrt`. Every other door concludes
  either Mathlib's RH (needs the converse RH ⟹ leaf, which exists in no source and would route the leaf through RH itself) or the
  thesis's strip RH (needs the same kind of glue). The sealed `RH.riemann_hypothesis_of_zeta_ne_zero` goes leaf ⟹ RH, so composing with
  it produces the root's statement, never the leaf's.
- **Separate component** for everything else: 68 nodes in two waves (§3), all tier Theorem, no leaf.

### 0.3 Recommendation, bluntly

Every open input in this unit is RH (or GRH for L(η)) in another language, by a Lean proof plus a classical theorem: Weil positivity
(sectors, Gram identities), Mertens square-root cancellation, Laguerre–Pólya membership, spectral approximation; one (`LeeYangRepresentation`)
is refuted; one pair (the corrected Lee–Yang doors) is at least RH-strength with the converse unknown. None is weaker than the leaf.
Reducing the leaf through any of them changes the leaf's wording and adds a door-specific Conjecture, nothing else; §0.3 of the live map
forbids a new "RH from X" spine, and the κ assessment's bottom line ("the open leaf stays") applies with the same force here.
**Recommended: the leaf stays; unit 5 is a separate component whose inputs remain hypotheses (no leaf), as in units 2 and 3.**
If Tom wants one door wired to the leaf anyway, the only clean candidate is the Möbius door (J1).

**What the unit does deliver** (all `[propext, Classical.choice, Quot.sound]`): the Weil distribution's parity structure (`weil_comp_neg`,
`weil_odd`, `weil_parity_split`: cross-parity coupling is exactly zero, the thesis's `weil_is_lee_yang_partition` as a theorem with h ≡ 0);
Weil positivity ⟺ the two sectors; the archimedean integrability of every convolution square (from a digamma bound, with the digamma
series on `Re z > 0`, which Mathlib at the pin lacks — ForMathlib candidates U36, U42); W1's scattering-channel bound (U38); the formal
records that the diagonal Gram hypotheses are vacuous (U30, U34, U35); the Möbius door's analytic continuation `ζ·F = 1` (U62); Hurwitz's
"real zeros survive locally uniform limits" (U56, ForMathlib candidate); the Laguerre–Pólya and spectral doors (U63–U68). Optional
wave 3 adds the multivariate Lee–Yang circle theorem for ferromagnetic Ising models (`ruelle_core`, Mathlib lacks it; ForMathlib candidate).

### 0.4 Corrections to `LIVE_PROOF.md` §0.2 row 5 (not edited by this plan)
1. `riemannHypothesis_of_sectors'` and `Discharged` exist only in the OpenAI tree; brandt_bridge has the unprimed theorem plus
   `archIntegrable_conv` (the prime is a one-line composition of the two). 2. `ArchimedeanJoin` is OpenAI-tree-only (port pending).
3. `LeeYangRepresentation` is refuted in the thesis (`typed_door_unsatisfiable`); it cannot be a Conjecture leaf. 4. None of the listed
open inputs becomes a leaf under the source statements: each is a hypothesis of its endpoint, and no source theorem consumes them as
standalone statements. 5. The task brief's premise that `ClassicalRH/LeeYang.lean` carries an inconsistent axiom does not hold for
`lean_rh_final`: that axiom (`lee_yang_circle_theorem`) was deleted there on 2026-06-21, and Lean prints standard axioms for
`ruelle_core` and `zeros_on_unit_circle`; the inconsistent axiom lives in `RHProof/LeeYang.lean:97` (both copies), see §7.

## 1. The unit in one picture

```
(a) Weil sectors (brandt_bridge, wave 1)                                   Mathlib RH, inputs as hypotheses
U48 riemannHypothesis_of_sectors (WeilCriterion, harch, Even, Odd) ── U44 weilPositive_of_sectors
     U44 ── U37 weil_parity_split ── U9 weil_add_odd, U24/U25 conv_continuous/hasCompactSupport ── U5, U6
         ── U12 weil_add, U13 primeSummable, U14 isTest_parts;     U15 sectors_of_weilPositive (converse)
U50 parity_nonvanishing ── U47 parity_oddPart_zero ── U43 weil_lee_yang_partition ── U37;  U10 ratio engine; U11 Blaschke
U27 weil_odd ── U8 weil_comp_neg (W is even)
U52 archIntegrable_conv ── U49 archIntegrable_of_isTest ── U46 archWeight_abs_le ── U42 sharp_digamma_strip
     ── U36 hasSum_digamma_of_re_pos ── U23 cauchySeq_logGammaSeq, U22, U1–U4          (U52 = the harch of U48)
(b) L(η) window form (brandt_bridge, wave 1): U16 L_ne_zero_of_windows; U28 brandt_primeTerm_window ── U17 ── unit-3 N14
(c) Gram block (wave 1): U51 rh_of_eichlerGram_sectors ── U48, U20, U21; U30/U34/U35 the diagonal hypotheses are vacuous ── U18;
    U29/U32/U33 polarised forms; U31 L(η) from window Grams ── U16, U19; U41 Eichler realisation ⟹ WindowPositive ── U29
(d) W1 (wave 1, standalone): U38 |δ_p^± + log p/π| ≤ 3 log p/(π√p), U45 limit, U39 sum channel, U40 difference channel ── U7, U26
(e) the doors (thesis, wave 2)                                                     thesis strip RH / ζ ≠ 0
U66 rh_of_mertensSqrt ── U64 ζ ≠ 0 on 1/2<re<1 ── U62 ζ·F = 1 ── U58 F = L(μ) ── U53, U54;  U66 ── U59 xi_zero_iff ── U55
U63 rh_of_realRootedApprox (LP) ── U59, U55, U56 im_eq_zero_of_limit (Hurwitz, real zeros)
U65 rh_of_spectralApprox ── U63;  U67 hermitian ── U65, U61 ── U57;  U68 eichler ── U65, U60 ── U57
(f) optional wave 3: corrected Lee–Yang doors ── ruelle_core (multivariate Lee–Yang) ── edge_step ── asano_general  (~18 nodes)
```
No edge from any unit-5 node reaches the root, the leaf, or unit 4. Edges into earlier units: unit 2b `RH.BrandtTower.ip_def`,
`RH.BrandtTower.ip_self_re_eq` (statements on main); unit 3 wave 1 `RH.WeilWindow.vonMangoldtOf_window` (N14, on `replan/unit3-wave1`,
uncommitted at the time of writing).

## 2. Definitions: 22 new bundles (one per concept) + 4 optional; 9 reused

**Reused, never restated:** `Def_RH_Target`, `Def_RH_CMStrip_StripTarget`, `Def_RH_BrandtTower_Tower`, `Def_RH_BrandtTower_Metric`,
`Def_RH_BrandtTower_Euclid` (unit 2); `Def_RH_BrandtProbe_RowFamily` (unit 2); `Def_RH_WeilWindow_VonMangoldt` (`logC`, `vonMangoldtOf`),
`Def_RH_WeilWindow_EtaCoeff`, `Def_RH_KreinLanger_Realisation` (unit 3 wave 1).

| new bundle | contents (source lines) | namespace | notes |
|---|---|---|---|
| `Def_RH_WeilParity_Weil` | `poleTerm`, `primeTerm`, `digammaC`, `cosTransform`, `archWeight`, `archTerm`, `weil` (WeilParity:55-76) | `RH.WeilParity` | the Weil distribution, prime side |
| `Def_RH_WeilParity_Conv` | `conv` (194) | `RH.WeilParity` | |
| `Def_RH_WeilParity_ParityZ` | `parityZ` (293-294) | `RH.WeilParity` | imports Weil, Conv |
| `Def_RH_WeilParity_IsTest` | `IsTest` (377) | `RH.WeilParity` | `C_c^∞(ℝ)` |
| `Def_RH_WeilParity_Positivity` | `WeilPositive`, `EvenSectorPositive`, `OddSectorPositive` (380, 386-391) | `RH.WeilParity` | the three open positivity Props |
| `Def_RH_WeilParity_WeilCriterion` | `WeilCriterion` (383) | `RH.WeilParity` | the named classical input; its body is `WeilPositive → RiemannHypothesis` (Mathlib's) |
| `Def_RH_WeilParity_ArchIntegrable` | `ArchIntegrable` (395) | `RH.WeilParity` | |
| `Def_RH_DigammaSeries_LogGammaSeq` | `logGammaSeq` (FreeItems:195-196) | `RH.DigammaSeries` | verbatim from PrimeNumberTheoremAnd (Apache 2.0, © 2026 Robby Sneiderman), J11 |
| `Def_RH_Ostmann_DensityDigammaTerm` | `densityDigammaTerm` (474-475) | `RH.Ostmann` | used only inside U42's inline helpers (unit 3 made `Rmaj` a bundle in the same situation) |
| `Def_RH_WeilWindow_PrimeTermOf` | `primeTermOf` (WeilWindow:67-68) | `RH.WeilWindow` | |
| `Def_RH_WeilWindow_WeilOf` | `archTermOf`, `weilOf` (88-92) | `RH.WeilWindow` | the pole-free Weil form |
| `Def_RH_WeilWindow_WeilCriterionOf` | `WeilCriterionOf` (100-102) | `RH.WeilWindow` | per-target named criterion |
| `Def_RH_WeilWindow_WindowPositive` | `WindowPositive` (106-108) | `RH.WeilWindow` | |
| `Def_RH_WeilWindow_RowCoeff` | `rowCoeff` (113-119) | `RH.WeilWindow` | **J2 (as unit 3's EtaCoeff):** body cites the sealed `RH.CMStrip.StripTarget.a_zero` and the field `RowFamily.window`; bundle imports `Theorems.Thm_RH_CMStrip_StripTarget_a_zero` (sealed), so no wave wait |
| `Def_RH_ScatteringChannel_Delta` | `Dscat`, `delta` (ScatteringChannel:34-39) | `RH.ScatteringChannel` | **taken as definitions**: the derivation of δ_p^± from Γ₀(p)'s scattering matrix is in the thesis note, not in Lean |
| `Def_RH_Zeros` | `IsNontrivialZero`, thesis `RiemannHypothesis` (Zeros.lean) | `RH.Zeros` | **J2-names:** rename the thesis predicate (proposal `RH.Zeros.StripRH`) so no second constant called `RiemannHypothesis` enters the repository; drops the `set_option linter.dupNamespace` line |
| `Def_RH_Xi` | `xi` (Xi.lean:38-39) | `RH.Xi` | precedent `Def_RiemannHypothesis_Xi` |
| `Def_RH_MoebiusDoor_Mertens` | `mertens`, `MertensSqrt` (MoebiusDoor:77-83) | `RH.MoebiusDoor` | precedent had one bundle with all four; split per concept |
| `Def_RH_MoebiusDoor_MoebiusIntegral` | `moebiusIntegral`, `mf` (MoebiusDoor:105-106, 289) | `RH.MoebiusDoor` | |
| `Def_RH_LeeYangBridge_XiLine` | `Xi_line` (LeeYangBridge:93) | `RH.LeeYangBridge` | only this definition of LeeYangBridge is needed by waves 2 |
| `Def_RH_LaguerrePolya_RealRootedApprox` | `RealRootedApprox` (LaguerrePolya:63-66) | `RH.LaguerrePolya` | |
| `Def_RH_SpectralDoor_Approx` | `SpectralApprox`, `HermitianApprox`, `EichlerApprox` | `RH.SpectralDoor` | |
| *(wave 3)* `Def_RH_LeeYang_IsingZ` | `isingZ`, `isingWeight`, `updateEdge` (NSpinFull) | `RH.LeeYang.NSpinFull` | |
| *(wave 3)* `Def_RH_LeeYang_IsingDiag` | `isingZ_diag`, `isingWeight` (Brandt167:90-96), `conj` (Proof:46, an `abbrev` used in statement text) | `RH.LeeYang.Brandt167` | Brandt167 imports `BrandtData` (the 167 matrix); the two definitions are generic and need none of it |
| *(wave 3)* `Def_RH_LeeYangDoor_Approximant` | `weightedFugacity`, `weightedApproximant`, `centeredApproximant` | `RH.LeeYangDoor` | |
| *(wave 3)* `Def_RH_LeeYangDoor_Representation` | `LeeYangRepresentationWeighted`, `LeeYangRepresentationCentered` | `RH.LeeYangDoor` | |

22 new bundles (37 definitions) in waves 1–2, 4 more in wave 3; 0 instances; 0 Def-embedded theorems; one J2 bundle (RowCoeff,
citing a sealed node only).

## 3. The nodes, in processing order (all tier Theorem)

**Section context** the statements are quoted in (stubs keep it, as in units 2–3): WeilParity `noncomputable section`,
`open MeasureTheory Complex`, `open scoped ContDiff`; FreeItems DigammaSeries `open Filter Topology Finset Nat Complex`, Ostmann
`open Complex BrandtBridge.DigammaSeries`, Arch section `open MeasureTheory Complex`, `open scoped FourierTransform ContDiff Real`,
`open Bridge.WeilParity`; WeilWindow `open Complex Filter Topology ArithmeticFunction`, `open Bridge.WeilParity Bridge.BrandtProbe
Bridge.BrandtTower Bridge.CMStrip`, `variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}`; PencilGaps sections Vec/Window
`variable {p : ℕ} (B : BrandtTower p)`, Sectors `variable {p q : ℕ} (B : BrandtTower p) (B' : BrandtTower q)`; KreinLanger
`variable {p : ℕ} (B : BrandtTower p)`, `open Bridge.WeilWindow Bridge.WeilParity in`; ScatteringChannel `open Real Filter Topology`.
Thesis: MoebiusDoor `open Complex Filter Topology MeasureTheory`, `open scoped ArithmeticFunction.Moebius`; LeeYangBridge, LaguerrePolya,
SpectralDoor `open Complex Filter Topology` (+ `Matrix` in SpectralDoor).

**Entry format.** `U<k> name` — source:lines · edges (U = this unit; `(2b)`, `(u3 N14)` = earlier units) · inline (single-use helpers
in that node's solution) · bundles (★ new). Forbidden-token scan of every node span and inline span: none (column omitted; §5).

### Wave 1 — brandt_bridge (Mathlib-only), 52 nodes

#### Level 0

**U1 `RH.DigammaSeries.norm_natCast_add_one`** (helper) — FreeItems:41-45 · edges: none
```lean
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1
```
The complex number n + 1 has norm n + 1.

**U2 `RH.DigammaSeries.sum_inv_natCast_add_one`** (helper) — FreeItems:47-52 · edges: none
```lean
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ)
```
Σ_{m<n} 1/(m+1) is the n-th harmonic number.

**U3 `RH.DigammaSeries.inv_add_one_sub_inv_eq`** (helper) — FreeItems:61-66 · edges: none
```lean
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹
```
If z + m ≠ 0 then 1/(m+1) − 1/(z+m) = (z − 1)/((m+1)(z+m)).

**U4 `RH.DigammaSeries.summable_one_div_natCast_add_one_sq`** (helper) — FreeItems:115-119 · edges: none
```lean
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2)
```
Σ 1/(m+1)² converges.

**U5 `RH.WeilParity.conv_eq_convolution`** (helper) — WeilParity:196-203 · bundles ★Conv
```lean
theorem conv_eq_convolution (g k : ℝ → ℝ) :
    conv g k = convolution g (fun t => k (-t)) (ContinuousLinearMap.lsmul ℝ ℝ) volume
```
The correlation (g ⋆ k̃)(u) = ∫ g(y) k(y − u) dy is Mathlib's convolution of g with t ↦ k(−t).

**U6 `RH.WeilParity.hasCompactSupport_comp_neg`** (helper) — WeilParity:210-212 · edges: none
```lean
theorem hasCompactSupport_comp_neg {k : ℝ → ℝ} (hkc : HasCompactSupport k) :
    HasCompactSupport (fun t => k (-t))
```
Reflecting a compactly supported function keeps compact support.

**U7 `RH.ScatteringChannel.Dscat_ge`** (helper) — ScatteringChannel:41-44 · bundles ★Delta
```lean
theorem Dscat_ge (p r : ℝ) (hp : 1 ≤ p) : (p-1)^2 ≤ Dscat p r
```
For p ≥ 1: D(r) = p² − 2p cos(2r log p) + 1 ≥ (p − 1)².

**U8 `RH.WeilParity.weil_comp_neg`** — WeilParity:113-116 · edges: none · inline: `poleTerm_comp_neg`, `primeTerm_comp_neg`,
`cosTransform_comp_neg`, `archTerm_comp_neg` · bundles ★Weil
```lean
theorem weil_comp_neg (g : ℝ → ℝ) : weil (fun u => g (-u)) = weil g
```
The Weil distribution W(g) = poles − primes + archimedean term is even: W(g ∘ (−·)) = W(g) for every real function g.

**U9 `RH.WeilParity.weil_add_odd`** — WeilParity:150-189 · inline: `integral_odd` · bundles ★Weil
```lean
theorem weil_add_odd {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hodd : ∀ u, k (-u) = -k u) :
    weil (fun u => f u + k u) = weil f
```
For continuous compactly supported f and k with k odd, W(f + k) = W(f).

**U10 `RH.WeilParity.nonvanishing_of_ratio_bound`** — WeilParity:334-341 · inline: `ne_zero_of_norm_lt`
```lean
theorem nonvanishing_of_ratio_bound {g h w : ℂ} (hg : g ≠ 0) (hw : ‖w‖ < 1) (hratio : ‖h‖ ≤ ‖g‖) :
    g + w * h ≠ 0
```
If g ≠ 0, |w| < 1 and |h| ≤ |g| then g + w h ≠ 0 (the thesis's Lee–Yang ratio engine).

**U11 `RH.WeilParity.blaschke_norm_le`** — WeilParity:351-359 · inline: `blaschke_identity`
```lean
theorem blaschke_norm_le {a z : ℂ} (ha : Complex.normSq a ≤ 1) (hz : Complex.normSq z ≤ 1) :
    ‖starRingEnd ℂ a + z‖ ≤ ‖1 + a * z‖
```
For |a|, |z| ≤ 1: |ā + z| ≤ |1 + a z|.

**U12 `RH.WeilParity.weil_add`** — WeilParity:397-428 · bundles ★Weil, ★ArchIntegrable
```lean
theorem weil_add {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hk : Continuous k)
    (hkc : HasCompactSupport k) (haf : ArchIntegrable f) (hak : ArchIntegrable k)
    (hsum : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n)))
    (hsumk : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (k (Real.log n) + k (-Real.log n))) :
    weil (fun u => f u + k u) = weil f + weil k
```
W is additive on continuous compactly supported functions whose archimedean integrands are integrable and whose prime sums converge.

**U13 `RH.WeilParity.primeSummable`** — WeilParity:430-456
```lean
theorem primeSummable {f : ℝ → ℝ} (hfc : HasCompactSupport f) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n))
```
For compactly supported f the prime sum Σ Λ(n) n^{−1/2}(f(log n) + f(−log n)) has finitely many nonzero terms, hence converges.

**U14 `RH.WeilParity.isTest_parts`** — WeilParity:458-474 · bundles ★IsTest
```lean
theorem isTest_parts {g : ℝ → ℝ} (hg : IsTest g) :
    IsTest (fun u => (g u + g (-u)) / 2) ∧ IsTest (fun u => (g u - g (-u)) / 2)
```
The even and odd parts of a smooth compactly supported function are smooth and compactly supported.

**U15 `RH.WeilParity.sectors_of_weilPositive`** — WeilParity:495-497 · bundles ★Positivity
```lean
theorem sectors_of_weilPositive (h : WeilPositive) : EvenSectorPositive ∧ OddSectorPositive
```
Weil positivity (W(g ⋆ g̃) ≥ 0 for every test function) gives positivity on even and on odd test functions.

**U16 `RH.WeilWindow.L_ne_zero_of_windows`** — WeilWindow:134-155 · bundles ★WeilOf, ★WeilCriterionOf, ★WindowPositive, EtaCoeff,
CMStrip_StripTarget, ★IsTest, ★Conv
```lean
theorem L_ne_zero_of_windows (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (hW : WeilCriterionOf T a' k) (hpos : ∀ N : ℕ, WindowPositive (etaCoeff T) a' k N)
    (s : ℂ) (hs : 1 / 2 < s.re) : T.L s ≠ 0
```
For a strip target T (an entire L-function, never ζ), a Dirichlet inverse a′ of its coefficients and a weight k: if the named Weil
criterion for (T, a′, k) holds and the pole-free Weil form is nonnegative on every window N, then T.L has no zero on Re s > 1/2.
(Every test function lies in some window, so the hypotheses are the full criterion's hypotheses.)

**U17 `RH.WeilWindow.primeTermOf_window`** — WeilWindow:70-85 · edges: (u3 N14) `vonMangoldtOf_window` · bundles ★PrimeTermOf, VonMangoldt
```lean
theorem primeTermOf_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hN : 0 < N) (hw : ∀ n, n < N → a n = c * b n)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log N ≤ |u| → g u = 0) :
    primeTermOf a a' g = primeTermOf b b' g
```
If a = c·b below N (c ≠ 0, a′, b′ Dirichlet inverses) and g vanishes for |u| ≥ log N, the prime combs of (a, a′) and (b, b′) against g agree.

**U18 `RH.PencilGaps.exists_vec_ip_self`** — PencilGaps:100-118 · edges: (2b) `ip_def` · bundles BrandtTower_Tower, BrandtTower_Metric
```lean
lemma exists_vec_ip_self (hH : 0 < B.H) {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : Fin B.H → ℂ, B.ip w w = (x : ℂ)
```
With H > 0, every nonnegative real is the Eichler square ⟨w, w⟩ of some vector.

**U19 `RH.PencilGaps.windowPositive_of_eichlerGram`** — PencilGaps:127-140 · edges: (2b) `ip_self_re_eq` · inline: `BrandtTower.ip_self_im`,
`BrandtTower.ip_self_eq_re` · bundles ★WindowPositive, ★WeilOf, BrandtTower_*, Euclid
```lean
theorem windowPositive_of_eichlerGram (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf a a' k (conv g g) = B.ip (v g) (v g)) :
    WindowPositive a a' k N
```
If on window-N test functions the pole-free Weil form of g ⋆ g̃ equals the Eichler square of some Brandt vector v(g), the window form is nonnegative.

**U20 `RH.PencilGaps.evenSectorPositive_of_eichlerGram`** — PencilGaps:193-199 · edges: (2b) `ip_self_re_eq`
```lean
theorem evenSectorPositive_of_eichlerGram (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (v g) (v g)).re) :
    EvenSectorPositive
```
If W(g ⋆ g̃) = Re⟨v(g), v(g)⟩ for every even test function g, the even sector is positive.

**U21 `RH.PencilGaps.oddSectorPositive_of_eichlerGram`** — PencilGaps:201-207 · edges: (2b) `ip_self_re_eq`
```lean
theorem oddSectorPositive_of_eichlerGram (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B.ip (v g) (v g)).re) :
    OddSectorPositive
```
The same for odd test functions.

#### Level 1

**U22 `RH.DigammaSeries.norm_inv_add_one_sub_inv_le`** (helper) — FreeItems:68-89 · edges: U3, U1
```lean
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2)
```
For 0 < a ≤ 1, a ≤ Re z and |z| ≤ R: |1/(m+1) − 1/(z+m)| ≤ (R+1)/(a(m+1)²).

**U23 `RH.DigammaSeries.cauchySeq_logGammaSeq`** (helper, promoted for size: U36 would assemble to ≈265 lines) — FreeItems:234-312 · edges: U1, U4
· inline: `logGammaSeq_succ_sub` · bundles ★LogGammaSeq
```lean
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z)
```
For Re z > 0 the sequence z log n + log n! − Σ_{m≤n} log(z+m) is Cauchy.

**U24 `RH.WeilParity.conv_continuous`** (helper) — WeilParity:205-208 · edges: U5
```lean
theorem conv_continuous {g k : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hk : Continuous k) :
    Continuous (conv g k)
```
The correlation of a continuous compactly supported g with a continuous k is continuous.

**U25 `RH.WeilParity.conv_hasCompactSupport`** (helper) — WeilParity:214-217 · edges: U5, U6
```lean
theorem conv_hasCompactSupport {g k : ℝ → ℝ} (hgc : HasCompactSupport g) (hkc : HasCompactSupport k) :
    HasCompactSupport (conv g k)
```
The correlation of two compactly supported functions is compactly supported.

**U26 `RH.ScatteringChannel.Dscat_pos`** (helper) — ScatteringChannel:46-50 · edges: U7
```lean
theorem Dscat_pos (p r : ℝ) (hp : 1 < p) : 0 < Dscat p r
```
For p > 1, D(r) > 0.

**U27 `RH.WeilParity.weil_odd`** — WeilParity:143-148 · edges: U8 · inline: `poleTerm_neg`, `primeTerm_neg`, `cosTransform_neg`, `archTerm_neg`, `weil_neg`
```lean
theorem weil_odd {g : ℝ → ℝ} (hg : ∀ u, g (-u) = -g u) : weil g = 0
```
W vanishes on every odd function.

**U28 `RH.WeilWindow.brandt_primeTerm_window`** — WeilWindow:121-132 · edges: U17 · bundles ★PrimeTermOf, ★RowCoeff, EtaCoeff, BrandtProbe_RowFamily
```lean
theorem brandt_primeTerm_window (F : RowFamily B T.toTarget) (hN : 0 < F.N) (hc : F.c = 6)
    {a' r' : ArithmeticFunction ℂ} (ha : etaCoeff T * a' = 1) (hr : rowCoeff F hN * r' = 1)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log F.N ≤ |u| → g u = 0) :
    primeTermOf (etaCoeff T) a' g = primeTermOf (rowCoeff F hN) r' g
```
For a row family F of a Brandt tower with target T, window N > 0 and c = 6, and g vanishing for |u| ≥ log N: the target's prime comb
against g equals the one computed from the principal row's coefficients (both with their Dirichlet inverses).

**U29 `RH.PencilGaps.windowPositive_of_eichlerGram_pol`** — PencilGaps:142-150 · edges: U19
```lean
theorem windowPositive_of_eichlerGram_pol (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      (∀ u, Real.log N / 2 ≤ |u| → h u = 0) → weilOf a a' k (conv g h) = B.ip (v g) (v h)) :
    WindowPositive a a' k N
```
The polarised form: if the sesquilinear window form of (g, h) is the Eichler pairing ⟨v(g), v(h)⟩, the window form is nonnegative.

**U30 `RH.PencilGaps.windowPositive_iff_exists_eichlerGram`** — PencilGaps:152-174 · edges: U18, U19
```lean
theorem windowPositive_iff_exists_eichlerGram (hH : 0 < B.H) (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) :
    WindowPositive a a' k N ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
        weilOf a a' k (conv g g) = B.ip (v g) (v g)
```
With H > 0, window positivity is *equivalent* to the existence of a diagonal Eichler Gram representation (the diagonal hypothesis is vacuous).

**U31 `RH.PencilGaps.L_ne_zero_of_windows_of_eichlerGram`** — PencilGaps:176-184 · edges: U19, U16
```lean
theorem L_ne_zero_of_windows_of_eichlerGram (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (hW : WeilCriterionOf T a' k) (p : ℕ → ℕ) (B : ∀ N, BrandtTower (p N))
    (v : ∀ N, (ℝ → ℝ) → (Fin (B N).H → ℂ))
    (hG : ∀ N : ℕ, ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf (etaCoeff T) a' k (conv g g) = (B N).ip (v N g) (v N g))
    (s : ℂ) (hs : 1 / 2 < s.re) : T.L s ≠ 0
```
Given the named criterion for T and, at every window N, a Brandt tower (level p(N)) whose Eichler squares represent the window form,
T.L has no zero on Re s > 1/2.

**U32 `RH.PencilGaps.evenSectorPositive_of_eichlerGram_pol`** — PencilGaps:209-214 · edges: U20
```lean
theorem evenSectorPositive_of_eichlerGram_pol (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, g (-u) = g u) → (∀ u, h (-u) = h u) →
      weil (conv g h) = (B.ip (v g) (v h)).re) :
    EvenSectorPositive
```
If the real Weil pairing of two even test functions is Re⟨v(g), v(h)⟩, the even sector is positive.

**U33 `RH.PencilGaps.oddSectorPositive_of_eichlerGram_pol`** — PencilGaps:216-221 · edges: U21
```lean
theorem oddSectorPositive_of_eichlerGram_pol (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, g (-u) = -g u) → (∀ u, h (-u) = -h u) →
      weil (conv g h) = (B.ip (v g) (v h)).re) :
    OddSectorPositive
```
The same for odd test functions.

**U34 `RH.PencilGaps.evenSectorPositive_iff_exists_eichlerGram`** — PencilGaps:223-240 · edges: U20, U18
```lean
theorem evenSectorPositive_iff_exists_eichlerGram (hH : 0 < B.H) :
    EvenSectorPositive ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (v g) (v g)).re
```
With H > 0, even-sector positivity is equivalent to a diagonal Eichler Gram representation of W on even test functions.

**U35 `RH.PencilGaps.oddSectorPositive_iff_exists_eichlerGram`** — PencilGaps:242-259 · edges: U21, U18
```lean
theorem oddSectorPositive_iff_exists_eichlerGram (hH : 0 < B.H) :
    OddSectorPositive ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B.ip (v g) (v g)).re
```
The same for the odd sector.

#### Level 2

**U36 `RH.DigammaSeries.hasSum_digamma_of_re_pos`** — FreeItems:334-463 · edges: U23, U22, U2, U4 · inline: `exp_logGammaSeq` · ForMathlib candidate
```lean
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant)
```
For Re z₀ > 0: Σ_m (1/(m+1) − 1/(z₀+m)) = ψ(z₀) + γ (Mathlib's `Complex.digamma`, Euler's constant).

**U37 `RH.WeilParity.weil_parity_split`** — WeilParity:271-288 · edges: U24, U25, U9 · inline: `conv_add_left`, `conv_add_right`,
`conv_even_odd`, `conv_odd_even`, `conv_square_blocks`
```lean
theorem weil_parity_split {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) :
    weil (conv (fun y => ge y + go y) (fun y => ge y + go y)) =
      weil (fun u => conv ge ge u + conv go go u)
```
For continuous compactly supported g_e even and g_o odd: W((g_e+g_o) ⋆ (g_e+g_o)~) = W(g_e ⋆ g̃_e + g_o ⋆ g̃_o); the cross-parity coupling is zero.

**U38 `RH.ScatteringChannel.delta_residual_le`** — ScatteringChannel:79-116 · edges: U7, U26 · inline: `delta_add_eq`, `key_ineq`
```lean
theorem delta_residual_le (p r sgn : ℝ) (hp : 4 ≤ p) (hsgn : |sgn| = 1) :
    |delta p r sgn + Real.log p / π| ≤ 3 * Real.log p / (π * Real.sqrt p)
```
With δ_p^± defined by the thesis's closed form: for every real r, p ≥ 4 and sgn = ±1, |δ_p^±(r) + log p/π| ≤ 3 log p/(π√p) (W1).

**U39 `RH.ScatteringChannel.delta_sum_residual_le`** — ScatteringChannel:144-170 · edges: U7, U26 · inline: `delta_sum`
```lean
theorem delta_sum_residual_le (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 + delta p r (-1) + 2*Real.log p/π| ≤ 2*Real.log p*(p+1)/(π*(p-1)^2)
```
The sum channel: |δ⁺ + δ⁻ + 2 log p/π| ≤ 2 log p (p+1)/(π(p−1)²) for p > 1.

**U40 `RH.ScatteringChannel.delta_diff_le`** — ScatteringChannel:182-201 · edges: U7, U26 · inline: `delta_diff`
```lean
theorem delta_diff_le (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 - delta p r (-1)| ≤ 2*Real.log p*Real.sqrt p/(π*(p-1))
```
The difference channel: |δ⁺ − δ⁻| ≤ 2 log p √p/(π(p−1)) for p > 1.

**U41 `RH.KreinLanger.windowPositive_of_eichlerRealisation`** — KreinLanger:448-456 · edges: U29 · bundles KreinLanger_Realisation, ★WindowPositive, ★WeilOf
```lean
theorem windowPositive_of_eichlerRealisation (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : EichlerRealisation B Q)
    (hwin : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      (∀ u, Real.log N / 2 ≤ |u| → h u = 0) → weilOf a a' k (conv g h) = Q g h) :
    WindowPositive a a' k N
```
If a form Q on test functions has an Eichler realisation Q(g, h) = ⟨v(g), v(h)⟩ and agrees with the window form on window-N test functions, the window form is nonnegative.

#### Level 3

**U42 `RH.Ostmann.sharp_digamma_strip`** — FreeItems:508-599 · edges: U36, U22, U2, U4 · inline: `density_digamma_hasSum`,
`density_digamma_tail_bound`, `DigammaSeries.hasSum_sub_succ_of_tendsto_zero`, `DigammaSeries.tsum_one_div_natCast_add_add_one_sq_le`
· bundles ★DensityDigammaTerm · ForMathlib candidate
```lean
 theorem sharp_digamma_strip (z : ℂ) (hz : 1 / 8 ≤ z.re) (hz3 : z.re ≤ 3) :
    ‖Complex.digamma z - (Real.log (|z.im| + 2) : ℂ)‖ ≤
      59 + |Real.eulerMascheroniConstant|
```
On the strip 1/8 ≤ Re z ≤ 3: |ψ(z) − log(|Im z| + 2)| ≤ 59 + |γ|.

**U43 `RH.WeilParity.weil_lee_yang_partition`** — WeilParity:305-316 · edges: U37 · inline: `conv_smul_smul` · bundles ★ParityZ
```lean
theorem weil_lee_yang_partition {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    parityZ ge go z = weil (fun u => conv ge ge u + z ^ 2 * conv go go u)
```
The parity partition function Z(z) = W((g_e + z g_o) ⋆ (g_e + z g_o)~) equals W(g_e ⋆ g̃_e + z² g_o ⋆ g̃_o), an even function of z.

**U44 `RH.WeilParity.weilPositive_of_sectors`** — WeilParity:476-493 · edges: U24, U25, U14, U13, U12, U37 · bundles ★Positivity, ★ArchIntegrable
```lean
theorem weilPositive_of_sectors (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : WeilPositive
```
If every convolution square of a test function has an integrable archimedean integrand, positivity on the even and on the odd sector gives Weil positivity.

**U45 `RH.ScatteringChannel.delta_tendsto`** — ScatteringChannel:118-132 · edges: U38
```lean
theorem delta_tendsto (r sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun p : ℝ => delta p r sgn + Real.log p / π) atTop (𝓝 0)
```
For fixed r and sgn = ±1, δ_p^±(r) + log p/π → 0 as p → ∞.

#### Level 4

**U46 `RH.FreeItems.archWeight_abs_le`** — FreeItems:805-825 · edges: U42 · inline: `archWeight_eq_digamma` (an `rfl` against Mathlib's
`digamma := logDeriv Gamma`) · bundles ★Weil
```lean
theorem archWeight_abs_le (r : ℝ) :
    |archWeight r| ≤ (59 + |Real.eulerMascheroniConstant|) + Real.log (|r| / 2 + 2)
```
|Re ψ(1/4 + ir/2)| ≤ (59 + |γ|) + log(|r|/2 + 2) for every real r.

**U47 `RH.WeilParity.parity_oddPart_zero`** — WeilParity:318-324 · edges: U43
```lean
theorem parity_oddPart_zero {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) (z : ℝ) :
    (parityZ ge go z - parityZ ge go (-z)) / 2 = 0
```
The odd part of the parity partition function vanishes identically.

**U48 `RH.WeilParity.riemannHypothesis_of_sectors`** — WeilParity:499-505 · edges: U44 · bundles ★WeilCriterion, ★Positivity, ★ArchIntegrable
```lean
theorem riemannHypothesis_of_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : RiemannHypothesis
```
If Weil's criterion holds (Weil positivity implies Mathlib's RH), convolution squares of test functions have integrable archimedean
integrands, and both sectors are positive, then RH. **For the read-back:** the inputs together are RH-equivalent (§0.1).

#### Level 5

**U49 `RH.FreeItems.archIntegrable_of_isTest`** — FreeItems:882-888 · edges: U46 · inline: `cosTransform_decay`, `cosTransform_eq_fourier`,
`continuous_archWeight`, `archWeight_abs_le_linear`, `integrable_of_bounds`
```lean
theorem archIntegrable_of_isTest (f : ℝ → ℝ) (hf : IsTest f) : ArchIntegrable f
```
For a smooth compactly supported f, r ↦ (∫ f(u) cos(ru) du)·Re ψ(1/4 + ir/2) is integrable on ℝ.

**U50 `RH.WeilParity.parity_nonvanishing`** — WeilParity:361-372 · edges: U10, U47
```lean
theorem parity_nonvanishing {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) {w : ℂ} (hw : ‖w‖ < 1)
    (hg : (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0) :
    (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) +
      w * (((parityZ ge go 1 - parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0
```
Writing Z = g + w h with g, h the even and odd parts of Z at ±1: if g ≠ 0 and |w| < 1 then g + w h ≠ 0 (trivially, since h = 0).

**U51 `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`** — PencilGaps:261-271 · edges: U20, U21, U48
```lean
theorem riemannHypothesis_of_eichlerGram_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    RiemannHypothesis
```
Weil's criterion, archimedean integrability, and diagonal Eichler Gram representations of W on even (tower B) and odd (tower B′)
test functions give Mathlib's RH. (By U34/U35 the Gram hypotheses are the sector positivities.)

#### Level 6

**U52 `RH.FreeItems.archIntegrable_conv`** — FreeItems:899-901 · edges: U49, U5 · inline: `isTest_conv`
```lean
theorem archIntegrable_conv {g : ℝ → ℝ} (hg : IsTest g) : ArchIntegrable (conv g g)
```
For every test function g the convolution square g ⋆ g̃ has an integrable archimedean integrand: exactly the `harch` of U44/U48/U51.

### Wave 2 — the thesis doors, 16 nodes (edges read from the source; no Stage 1 graph yet)

#### Level 0

**U53 `RH.MoebiusDoor.mertens_abs_le`** — MoebiusDoor:85-102 · bundles ★Mertens · precedent node
```lean
theorem mertens_abs_le {x : ℝ} (hx : 1 ≤ x) : |(mertens x : ℝ)| ≤ x
```
|M(x)| ≤ x for x ≥ 1, M the Mertens function.

**U54 `RH.MoebiusDoor.abel_moebius`** — MoebiusDoor:128-174 · inline: `mertens_eq_sum_Icc_zero` · precedent node
```lean
theorem abel_moebius (s : ℂ) (hs0 : s ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      (mertens x : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Set.Ioc (1 : ℝ) x, (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)
```
Abel summation: Σ_{n≤x} μ(n) n^{−s} = M(x) x^{−s} + s ∫_1^x M(t) t^{−s−1} dt for s ≠ 0, x ≥ 1.

**U55 `RH.Xi.xi_zero`** (helper: inlined in U59 and, through `Xi_line_ne_zero`, in U63) — Xi.lean:47 · bundles ★Xi
```lean
@[simp] theorem xi_zero : xi 0 = 1 / 2
```
ξ(0) = 1/2, for ξ(s) = s(s−1)/2·Λ₀(s) + 1/2.

**U56 `RH.HurwitzZeros.im_eq_zero_of_limit`** (promoted, ForMathlib candidate; one consumer in wave 2) — HurwitzZeros:182-206 ·
inline: `isolatedZero_radius`, `zero_in_closedBall_eventually`
```lean
theorem im_eq_zero_of_limit {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ n, Differentiable ℂ (f n))
    (hg : Differentiable ℂ g) (hreal : ∀ᶠ n in Filter.atTop, ∀ z : ℂ, f n z = 0 → z.im = 0)
    (hF : TendstoLocallyUniformly f g Filter.atTop) (hg0 : g ≠ 0) {z₀ : ℂ} (hz₀ : g z₀ = 0) :
    z₀.im = 0
```
If entire f_n converge locally uniformly to an entire g ≢ 0 and eventually every zero of f_n is real, every zero of g is real (Hurwitz).

**U57 `RH.SpectralDoor.charpoly_roots_real_of_isHermitian`** — SpectralDoor:72-83
```lean
theorem charpoly_roots_real_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (z : ℂ)
    (hz : (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0
```
The complexified characteristic polynomial of a real symmetric matrix vanishes only at real points.

#### Level 1

**U58 `RH.MoebiusDoor.moebiusIntegral_eq_LSeries`** — MoebiusDoor:176-~287 · edges: U53, U54 · bundles ★MoebiusIntegral · precedent node
(drift patch `Function.comp` → `Function.comp_def`, recorded in the precedent ledger)
```lean
theorem moebiusIntegral_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    moebiusIntegral s = LSeries (fun n => (μ n : ℂ)) s
```
For Re s > 1, s ∫_1^∞ M(t) t^{−s−1} dt equals the Dirichlet series Σ μ(n) n^{−s}.

**U59 `RH.Xi.xi_zero_iff`** — Xi.lean:62-110 · edges: U55 · inline: `xi_one`, `xi_eq_completed` · bundles ★Xi, ★Zeros · precedent node
```lean
theorem xi_zero_iff (ρ : ℂ) : xi ρ = 0 ↔ IsNontrivialZero ρ
```
ξ(ρ) = 0 iff ρ is a zero of ζ in the open strip 0 < Re ρ < 1.

**U60 `RH.SpectralDoor.charpoly_roots_real_of_eichler`** — SpectralDoor:88-95 · edges: U57 · inline: `EichlerMetric.quasi_hermitian_real_spectrum`,
`exists_symm_conjugate_of_eichler`, `isHermitian_iff_isSymm_real` (ClassicalRH/Confluence/EichlerMetric:90-185)
```lean
theorem charpoly_roots_real_of_eichler {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (d : m → ℝ) (hd : ∀ i, 0 < d i)
    (hE : B * Matrix.diagonal d = Matrix.diagonal d * Bᵀ) (z : ℂ)
    (hz : (B.charpoly.map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0
```
If B·diag(d) = diag(d)·Bᵀ with all d_i > 0 (Eichler relation), every root of B's complexified characteristic polynomial is real.

**U61 `RH.SpectralDoor.spectralApprox_of_hermitianApprox`** — SpectralDoor:145-149 · edges: U57 · bundles ★Approx
```lean
theorem spectralApprox_of_hermitianApprox {f : ℂ → ℂ} (h : HermitianApprox f) :
    SpectralApprox f
```
A Hermitian approximating sequence is a spectral one.

#### Level 2

**U62 `RH.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one`** — MoebiusDoor:409-~503 · edges: U58, U53 · inline: `mf_meas`, `mf_bound_abs`,
`mf_locallyIntegrable`, `mf_eventuallyEq_zero`, `mf_isBigO_bot`, `mf_isBigO_top`, `mellin_mf_eq`, `moebiusIntegral_eq_mellin`,
`moebiusIntegral_differentiableOn` · precedent node (240-line solution)
```lean
theorem zeta_mul_moebiusIntegral_eq_one (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * moebiusIntegral s = 1
```
If |M(x)| ≤ C_ε x^{1/2+ε} for every ε > 0, then ζ(s)·F(s) = 1 on Re s > 1/2, s ≠ 1.

**U63 `RH.LaguerrePolya.rh_of_realRootedApprox`** — LaguerrePolya:79-94 · edges: U59, U55, U56 · inline: `eval_differentiable`,
`LeeYangBridge.{Xi_line_differentiable, Xi_line_ne_zero, Xi_line_at_I_div_two, affine_inverse, affine_inverse_im}`, `Xi.xi_differentiable`
(become nodes U73–U76 if wave 3 is taken) · bundles ★RealRootedApprox, ★XiLine, ★Zeros
```lean
theorem rh_of_realRootedApprox (h : RealRootedApprox Xi_line) :
    RiemannHypothesis.RiemannHypothesis
```
If t ↦ ξ(1/2 + it) is a locally uniform limit of polynomials with only real roots, every zero of ζ in the strip has real part 1/2 (thesis RH).

#### Level 3

**U64 `RH.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re`** (promoted; inlined in the precedent; J1, J10) — MoebiusDoor:505-511 · edges: U62
```lean
theorem riemannZeta_ne_zero_of_half_lt_re (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    riemannZeta s ≠ 0
```
Under Mertens square-root cancellation, ζ has no zero with 1/2 < Re s < 1.

**U65 `RH.SpectralDoor.rh_of_spectralApprox`** — SpectralDoor:99-114 · edges: U63
```lean
theorem rh_of_spectralApprox (h : SpectralApprox RiemannHypothesis.LeeYangBridge.Xi_line) :
    RiemannHypothesis.RiemannHypothesis
```
If ξ(1/2 + it) is a locally uniform limit of nonzero multiples of characteristic polynomials of real matrices with real spectra, thesis RH holds.

#### Level 4

**U66 `RH.MoebiusDoor.rh_of_mertensSqrt`** — MoebiusDoor:525-537 · edges: U64, U59 · inline: `nontrivialZero_one_sub` · precedent node
```lean
theorem rh_of_mertensSqrt (h : MertensSqrt) : RiemannHypothesis.RiemannHypothesis
```
Mertens square-root cancellation implies thesis RH (strip form).

**U67 `RH.SpectralDoor.rh_of_hermitianApprox`** — SpectralDoor:154-156 · edges: U65, U61
```lean
theorem rh_of_hermitianApprox (h : HermitianApprox RiemannHypothesis.LeeYangBridge.Xi_line) :
    RiemannHypothesis.RiemannHypothesis
```
The same with real symmetric matrices and no reality hypothesis.

**U68 `RH.SpectralDoor.rh_of_eichlerApprox`** — SpectralDoor:169-174 · edges: U65, U60
```lean
theorem rh_of_eichlerApprox (h : EichlerApprox RiemannHypothesis.LeeYangBridge.Xi_line) :
    RiemannHypothesis.RiemannHypothesis
```
The same with matrices satisfying an Eichler relation with positive weights.

(Statement texts in wave 2 name `RiemannHypothesis.RiemannHypothesis`, `RiemannHypothesis.LeeYangBridge.Xi_line`; under the RH.*
renaming they become `RH.Zeros.StripRH` (J2-names) and `RH.LeeYangBridge.Xi_line`; the precedent's stubs show the pin accepts the
texts otherwise unchanged.)

### Wave 3 (optional) — the corrected Lee–Yang doors, ≈18 nodes (estimate; Stage 1 on the thesis tree required first)

U69 `RH.LeeYang.AsanoLemma.asano_general` (AsanoLemma:79-~225; ForMathlib candidate) ·
U70 `RH.LeeYang.AsanoLemma.biaffine_split` (226-~300) · U71 `RH.LeeYang.Brandt167.isingWeight_compl` (107-117) ·
U72 `RH.LeeYang.Brandt167.isingZ_diag_eq_sum` (98-105) · U73–U76 `RH.LeeYangBridge.{Xi_line_differentiable, Xi_line_ne_zero,
affine_inverse, affine_inverse_im}` (promoted by the 2b rule once U63 and two door solutions inline them) ·
U77 `RH.LeeYangDoor.weightedApproximant_differentiable` · U78 `RH.LeeYang.NSpinFull.edge_step` (333-~515, size) ·
U79 `RH.LeeYangDoor.isingZ_inv` (72-118) · U80 `RH.LeeYangDoor.centeredApproximant_differentiable` ·
U81 `RH.LeeYang.NSpinFull.ruelle_core_aux` (516-~688, size) · U82 `RH.LeeYang.NSpinFull.ruelle_core` (689-694: "`isingZ n J β z ≠ 0`
whenever every `‖z k‖ < 1`, for `β > 0`, `J ≥ 0` symmetric" — the multivariate Lee–Yang circle theorem; ForMathlib candidate) ·
U83 `RH.LeeYangDoor.weightedApproximant_zeros_real` · U84 `RH.LeeYangDoor.centeredApproximant_zeros_real` (inline
`approximant_zeros_real`, `zeros_on_unit_circle`, `isingZ_diag_self_inversive`) · U85 `RH.LeeYangDoor.rh_of_leeYangRepresentationWeighted` ·
U86 `RH.LeeYangDoor.rh_of_leeYangRepresentationCentered`. Statements as in the source (LeeYangDoor:72-332, NSpinFull:333-694,
AsanoLemma:79-240, Brandt167:98-125, Proof:85-89); verbatim quotes go into the wave-3 plan once Stage 1 fixes the node set.
Axioms printed (planner's scratch compile and the built thesis tree): all `[propext, Classical.choice, Quot.sound]`; the stale
docstrings in `LeeYangBridge.lean` and `Brandt167.lean` saying `ruelle_core` "carries a sorry" are wrong (NSpinFull's own RESOLVED
note, 2026-09-03, and Lean agree).

### Port pending (OpenAI-tree-only; being ported by another agent)

| file | what it would add | axioms (printed in openai-math) |
|---|---|---|
| `Discharged.lean` (Weil part only) | P1 `weilPositive_of_sectors' (heven) (hodd) : WeilPositive`, P2 `riemannHypothesis_of_sectors' (hW) (heven) (hodd) : RiemannHypothesis`, P3 `riemannHypothesis_of_eichlerGram_sectors'`: each the unprimed node composed with U52 (one line). The ζ-side theorems (`contract_of_probe_bounds'`, `zeta_ne_zero_of_probe_bounds'`, `beta_le_of_probe_bounds'`, …) are on OpenAI's objects (`SourceExclusions`, `ProbeBoundsAt`, `HeckeFamily.O`) and have no Mathlib-only counterpart: out of scope. | standard |
| `ArchimedeanJoin.lean` | `gammaArg_polar`, `riemannSiegelTheta_hasDerivAt` (θ′ = ½ Re ψ(¼ + it/2) − ½ log π), `archWeight_eq` (= 2θ′ + log π), `archTerm_eq_phase`, `weil_eq_phase` (W(g) = poles − primes + (1/π)∫ Re ĝ θ′ given the named `CosineInversion`): a rewriting of U8's archimedean term as the Riemann–Siegel phase velocity. Imports `OAI.Thesis.RHProof.ThroatMeasure` (Mathlib-only, no axiom; does not import `RHProof.LeeYang`). No RH conclusion. | standard |
| `Throat.lean` | `throat`, `throat_pair`, `throat_posDef`: the Fourier side `1/√cosh` of the throat measure is positive definite; Mathlib-only imports. No RH conclusion. | standard |
| `LeeYangPrimes.lean` | `site`, `prod_sites`, `site_eq_heckePoly`, `euler_sites_nonzero` (finite Euler products of squeezed Hecke factors are Lee–Yang, nonzero on Re s > ½ — portable with brandt_bridge's `PhotonRenorm`); `riemannHypothesis_of_tailSubordinate` (RH from `TailSubordinate`, which its own docstring calls RH for ζ·L(χ₋₃); runs through OpenAI's `LevelTower` chain: unit-4 territory). | standard |

## 4. Open inputs → leaves

**No leaf is proposed (recommended).** Every input is a hypothesis of a node, quoted verbatim:
- `WeilCriterion` (U48, U51; Imported if it ever became a leaf: Weil 1952 / Bombieri 2000; its body is "Weil positivity ⟹ Mathlib's RH",
  so as a leaf the root would hang on a classical theorem plus RH-equivalent positivity).
- `EvenSectorPositive`, `OddSectorPositive` (U44, U48; Conjecture; jointly RH restated); the diagonal Gram hypotheses `hGe`, `hGo`, `hG`
  (U19–U21, U31, U51; equivalent to the positivities by U30, U34, U35); the polarised Gram hypotheses (U29, U32, U33, U41; Gram-type,
  nothing in any tree supplies them; §8 2026-10-24 `gram_dual`, `pontryagin_index`: measured closed).
- `harch` (U44, U48, U51): discharged by U52 (Theorem); the primed composition is port pending.
- `WeilCriterionOf`, `∀ N, WindowPositive` (U16, U31): per-target, for an abstract `StripTarget` never constructed; GRH for T restated.
- `MertensSqrt` (U62, U64, U66), `RealRootedApprox Xi_line` (U63), `SpectralApprox`/`HermitianApprox`/`EichlerApprox Xi_line` (U65, U67,
  U68): Conjecture, RH restated (classical); `LeeYangRepresentationCentered/Weighted` (wave 3): at least RH-strength.
- Structure fields (frozen in unit-2 bundles): `BrandtTower.{weight_pos, …}` (U18), `RowFamily.{window, principal_target}` (U28, RowCoeff),
  `StripTarget` fields through `etaCoeff`/`rowCoeff`.

**Option J1 (not recommended):** reduce the leaf by the Möbius door: new leaf `RH.MoebiusDoor.mertensSqrt : RH.MoebiusDoor.MertensSqrt`
(tier Conjecture, RH restated), leaf solution `S_RH_zeta_ne_zero_of_half_lt_re` = case split on `s.re < 1` into U64 and Mathlib's
`riemannZeta_ne_zero_of_one_le_re` (DAG composition, not from a source, ledger row `(none — DAG composition)`). `FinalCheck` would then
print `sorryAx` from `mertensSqrt` instead of from the leaf.

## 5. Forbidden constructs, non-ASCII, pipeline traps, Mathlib drift

**Forbidden constructs** (comment-stripped scan of every unit file): none in any node or inline span. Outside the unit:
`KreinLanger.lean:253` `set_option synthInstance.maxHeartbeats 400000` (flow block, unit 3 J5); `Xi.lean:112, 362`
`set_option maxHeartbeats 4000000` (the growth machinery `completedRiemannZeta₀_growth_on_strip`, `xi_growth`: not taken);
`Zeros.lean:34` `set_option linter.dupNamespace false` (disappears with the J2-names rename). Every brandt_bridge module ends in
`#print axioms` lines and uses `import Mathlib` (dropped / replaced by targeted imports). No `axiom`, `native_decide`, `decide` on data
(`Brandt167.B167_pair_sum_range`, `BrandtData` use `decide` and stay in intake), `unsafe`, `extern`, `implemented_by`, `partial`, `#eval`.

**Axiom census, printed:** brandt_bridge, every non-auxiliary declaration of WeilParity (52), ScatteringChannel (12), FreeItems (29),
WeilWindow (13), PencilGaps (21), KreinLanger (54), LocalWeil (31): **212/212 `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`**.
Thesis (built tree): MoebiusDoor (8 theorems), `Xi.xi_zero_iff`, `Xi.xi_differentiable`, `HurwitzZeros.im_eq_zero_of_limit`,
`NSpinFull.ruelle_core`, `Proof.zeros_on_unit_circle`, LeeYangBridge (3), LaguerrePolya (1), SpectralDoor (6): all standard; scratch
compile: LeeYangDoor (5) and `TypedDoor.typed_door_unsatisfiable`: standard. OpenAI tree: Discharged (3 Weil theorems),
ArchimedeanJoin (2), Throat (1), LeeYangPrimes (3): standard. **Non-standard axioms found in scope: none.** `sorryAx` found: only in
`SymmetricLevels.riemannHypothesis_of_symmetric` and `PhotonSector.riemannHypothesis_of_photon` (unit-4 sources, not in this unit).

**Non-ASCII / awkward names in scope:** none among node names. Left in intake: `DigammaSeries.norm_inv_add_one_sub_inv_le'` (prime;
unused). Non-ASCII binders (`z₀`, `ρ`, `ε`, `B'`, `ge`/`go`, …) kept, as in units 2–4. Name-clash risk: `RH.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re`
next to the leaf `RH.zeta_ne_zero_of_half_lt_re` (distinct names; the read-back should not confuse them). The thesis's
`RiemannHypothesis.RiemannHypothesis` must not enter as a constant named `RiemannHypothesis` (J2-names).

**Pipeline traps.**
- **Graph miss:** `BrandtTower.ip_def` (2b) is consumed by text inside `simp`/`rw` in U18 (as in units 2, 3); the edge is listed by hand.
- **Structure fields in `valueDeps`:** `BrandtTower.weight_pos`, `RowFamily.window`, `RowFamily.principal_target` are fields (bundles), not helpers.
- **J2-type bundle:** `RowCoeff` (cites the sealed `StripTarget.a_zero`); same treatment as unit 3's `EtaCoeff`.
- **Thesis tree has no Stage 1 graph:** wave 2's edges and inline lists are read from the source; Stage 1/2 must run on the thesis tree
  (v4.28, as the precedent did) before wave 2's Gate A. Thesis imports to drop in generation: `LeeYangBridge → ClassicalRH.LeeYang.Brandt167
  → BrandtData` (not needed by U63/U65), `HurwitzZeros → ConnesChainA → {PinningWire, TheSwing, TowerLimitClosed}` (only for
  `hurwitzOnLine_holds`, not taken), `SpectralDoor → EichlerMetric → BrandtData` (only `quasi_hermitian_real_spectrum` and its two helpers needed).
- **Duplicates across sources:** thesis `Proof.lean` has its own `nonvanishing_of_ratio_bound`, `blaschke_identity`, `blaschke_norm_le`,
  `ne_zero_of_norm_lt`; WeilParity re-proved them; take WeilParity's (U10, U11). `PhotonRenorm.heckePoly`/`quad_ne_zero` matter only for
  the LeeYangPrimes port.

**Mathlib drift at 0df444a** (three checks, read-only, Lean v4.33.1 binary with the pinned oleans on `LEAN_PATH`, scratch files outside
the repository): (1) every Mathlib constant occurring in the elaborated statements and proofs of all declarations of the five
brandt_bridge modules (1,474 constants) and of the thesis door closure (12 modules, 1,465 constants), collected by a metaprogram on the
built source trees and checked at the pin; (2) every dotted/underscored identifier in the source text (617 brandt_bridge tokens, 926
thesis tokens; 285 + 418 resolved to Mathlib constants at source) checked at the pin; (3) the same for field-notation suffixes (50 + 42).
Results:
- **brandt_bridge, unit-5 declarations: no missing name.** The only source names absent at the pin are `logDeriv_fun_mul`,
  `logDeriv_fun_comp`, both in `FreeItems.logDeriv_F_conductor` (unit 3's N106, already patched in unit 3's plan). Four instance-path
  internals (`AddMonoid.toAdd`, `Int.instPreorder`, `Int.instPartialOrder`, `PolynormableSpace.continuousSMul`) are re-synthesised at
  elaboration, not renames.
- **Thesis doors: no missing name in the source text.** Check (1) lists 56 pin-absent constants, all elaboration internals: 41
  `Mathlib.Tactic.Ring.*` and 5 `CancelDenoms.*` proof-term lemmas (regenerated by `ring`/`field_simp`), 6 `_simp_` auxiliaries, instance
  names (`Finset.instMembership`, `Monoid.toNatPow`, `AddMonoid.toNatSMul`, `Finset.instHasSubset`, `Finset.instHasSSubset`,
  `Set.instHasSubset`), and **`algebraMap`**: at the pin it is the structure field `Algebra.algebraMap`, re-exported (`export Algebra
  (algebraMap)`, `Algebra/Defs.lean:101`), so the source text `algebraMap ℝ ℂ` in U57, U60 and `Def_RH_SpectralDoor_Approx` still
  elaborates. Deprecated at the pin (warning only): `Set.mem_setOf_eq`, `setOf`.
- **Known behaviour drift:** the precedent's one patch, `Function.comp` → `Function.comp_def` under `simp` (U58). Whether every other
  wave-2 proof elaborates at the pin is a Gate B matter (the precedent's six built; LaguerrePolya, SpectralDoor, HurwitzZeros,
  EichlerMetric were never built at the pin).
- `Complex.digamma` exists at the pin (`Analysis/SpecialFunctions/Gamma/Digamma.lean:39`, `logDeriv Gamma`) but Mathlib there has no
  digamma series, so U36's copy is needed; `riemannZeta_one_ne_zero` and `riemannZeta_ne_zero_of_one_le_re` exist (for J1).

## 6. Judgement calls (Tom may flip any)

- **J1, the leaf.** Recommended: no reduction (§0.3). Alternative: reduce through the Möbius door (§4 option). Not possible without new
  glue for any other door.
- **J2-names, the thesis's `RiemannHypothesis`.** Rename the thesis predicate in `Def_RH_Zeros` (proposal `RH.Zeros.StripRH`;
  `IsNontrivialZero` → `RH.Zeros.IsNontrivialZero`). Keeping a second constant named `RiemannHypothesis` beside the root's target invites
  a read-back error. A further option: drop U66 (its conclusion is the strip predicate; U64 carries the content).
- **J2, theorem-citing bundle.** `RowCoeff` imports the sealed `a_zero` stub (unit 3's ruling for `EtaCoeff`); no wave split needed.
- **J3, Discharged.** Port the three Weil theorems into brandt_bridge (recommended; then three one-line nodes P1–P3), or generate from
  the OpenAI tree (built at v4.34.1; Stage 1 would have to run there), or skip (U48 + U52 carry the same content).
- **J4, the Gram block (13 nodes: U18–U21, U29–U35, U41, U51).** Taken because it records in Lean that the diagonal hypotheses are
  vacuous (U30, U34, U35) and states the non-vacuous polarised form (U29, U32, U33). Dropping it costs nothing on the RH side.
- **J5, ScatteringChannel (6 nodes).** A standalone component: `delta` is the thesis's closed form taken as a definition; Lean proves
  only elementary inequalities about it. W1 is "related to row 6 but a different object" (§7.14 row 7). Take or leave.
- **J6, the Fricke-parity recipe** (`LocalWeil.{OddWindowPositive, orbitVec, FrickeParityGram, orbitVec_frickeOdd,
  oddSectorPositive_windows_of_frickeParityGram}`): left in intake. It is the one untested recipe (assessment §4.1); its Sage test with
  a filled proposal block comes first; the theorem is conditional on a definition the gap sweep expects false.
- **J7, the typed Lee–Yang door.** `rh_of_leeYangRepresentation` stays in intake (vacuous). Record `typed_door_unsatisfiable` in §8 now;
  a `Refutations/` entry only if anyone ever proposes `LeeYangRepresentation` as a statement (recommended: never).
- **J8, wave 3.** The Ising/Lee–Yang library (`ruelle_core`, ≈1,400 source lines) is a genuine ForMathlib candidate, but the doors it
  serves have RH-strength inputs with the converse unknown and Brandt rows measured negative. Defer, or take as its own `replan/` wave
  after Stage 1 on the thesis tree.
- **J9, helper rule.** Unit 2b's rule (a lemma inlined in ≥2 solutions becomes a node), iterated to a fixed point on the Stage 1 graph,
  promotes 11 brandt_bridge helpers (U1–U7, U22, U24–U26); U23 is promoted for size. 9 of them are ≤6 lines (U1–U4, U6, U7,
  U24–U26). Alternative as in unit 3 J1: keep helpers of ≤6 lines duplicated inline (−9 nodes).
- **J10, promotions against the ≤10-line rule.** U15 (3 lines, the converse direction, named), U31, U45, U52 (endpoints), U56 (one
  consumer in wave 2, ForMathlib), U61, U64 (needed by J1, names the strip conclusion), U67.
- **J11, provenance and licences.** `DigammaSeries.*` are verbatim from PrimeNumberTheoremAnd (Apache 2.0, © 2026 Robby Sneiderman);
  `Ostmann.*` verbatim from OpenAI's `openai-math` tree (licence of that repository not checked by the planner). Generated headers and
  ledger notes should carry both attributions.
- **J12, `brandt167_charpoly_roots_real`** (SpectralDoor:120-126) needs the 15×15 matrix from `BrandtData` (`decide`-checked data):
  left in intake; a `Certificates/` question if ever wanted.
- **J13, namespaces.** `RH.WeilParity`, `RH.FreeItems`, `RH.DigammaSeries`, `RH.Ostmann`, `RH.WeilWindow`, `RH.PencilGaps`,
  `RH.KreinLanger`, `RH.ScatteringChannel` (unit-3 convention), and for the thesis `RH.MoebiusDoor`, `RH.Xi`, `RH.Zeros`,
  `RH.HurwitzZeros`, `RH.LaguerrePolya`, `RH.SpectralDoor`, `RH.LeeYangBridge`, `RH.LeeYangDoor`, `RH.LeeYang.*`. The precedent's
  `RHClose.*`/`RiemannHypothesis.*` names are not reused; the precedent branch stays a structure test.
- **J14, Möbius bundle split.** The precedent had one bundle (`mertens`, `MertensSqrt`, `moebiusIntegral`, `mf`); split into Mertens and
  MoebiusIntegral per the one-concept rule.

## 7. Left in intake, excluded, superseded

- **WeilParity, ScatteringChannel, WeilWindow:** nothing left (every declaration is a node, an inline helper, a bundle definition, or
  unit 3's) → move to `processed/` after the unit.
- **FreeItems (2):** `DigammaSeries.norm_inv_add_one_sub_inv_le'`, `DigammaSeries.sum_inv_natCast_add_one_real` (unused). With unit 3's
  N106 and this unit, FreeItems is otherwise consumed → `processed/` once those two are recorded `dropped`.
- **PencilGaps (2):** `brandtTower`, `brandt_coefficient_bound` (unit 3 left them; need TowerEvolution, add nothing Brandt-specific).
- **KreinLanger (36):** the flow block (35, unit 3 J5), `W_sq`.
- **LocalWeil (8):** the recipe (5, J6), `pen_photonFree_nonneg`, `pen_row_nonneg`, `pen_row_hecke_nonneg` (unit 3 J7).
- **TowerEvolution (5):** `LemmaA`, `signal_isBigO_of_lemmaA`, `evolution`, `evolution_coe`, `coefficient_bound` (a named Hilbert–Pólya
  input concluding a big-O, not RH; no consumer in this unit).
- **Thesis, not taken:** `LeeYangBridge.{LeeYangRepresentation, rh_of_leeYangRepresentation, approximant_differentiable}` (vacuous door,
  J7), `LaguerrePolya.leeYang_gives_realRooted_shape : True` (vacuous), `SpectralDoor.brandt167_charpoly_roots_real` (J12),
  `LeeYangDoor.{typedApproximant_phase_real, isingZ_diag_circle_conj}` and all of `TypedDoorUnsatisfiable` (feed only the refutation),
  `Xi.lean` growth/zero-count layer, `HurwitzZeros.hurwitzOnLine_holds`, `PhaseDoor`, `WaveDoor`, `PolyaSpectralGap`, and the many
  thesis "X ↔ RH" theorems (`TheSwing.stability_iff_rh`, `LambdaWeld.rh_iff_lambda_nonpos`, `CasimirHub.casimirFloor_iff_rh`, …): each
  is a restatement by its own name.
- **Excluded for inconsistent axioms (anything importing them):** `RHProof/LeeYang.lean:97` `axiom lee_yang_circle_theorem`
  (§8: false at n = 3; both copies, `thesis_lean_framework/rh_proof` and `openai_bridge/OAI/Thesis/RHProof`), `RHProof/GraphRH.lean`
  `deligne_bound`, `RHProof/GramPoints.lean` `gramPoint_exists_unique` (both proved inconsistent in `ThesisAxiomCheck`). Their importers:
  `RHProof.lean`, `RHProof/{LeeYangProof, Main, Transport, CCMDiscretization, GoldenEigenform}.lean`; hence `RHProof.Main.riemann_hypothesis`
  (7 axioms), `riemann_hypothesis_via_gram` (vacuous). 16 RHProof files declare axioms; none is imported by anything in this unit
  (checked: no `lean_rh_final` file imports `RHProof`; `ArchimedeanJoin` imports only `RHProof/ThroatMeasure`, which is Mathlib-only).
- **Superseded:** the precedent branch `infra/p2m-moebius-door` (names `RHClose.*`, thesis RH def under its own name); regenerate under
  J13/J14 rather than merge.

## 8. Order, files, gates

**Prerequisites.** Unit 3 wave 1 merged (bundles `VonMangoldt`, `EtaCoeff`, `KreinLanger_Realisation`; statement N14
`vonMangoldtOf_window`, U17's edge). Unit 2b statements are on main (`ip_def`, `ip_self_re_eq`).

1. **Wave 1, `replan/unit5-weil`, Gate A:** 15 brandt_bridge bundles and U1–U52 (or U1–U52 minus J4/J5 blocks). Blind read-back in two
   passes: (a)+(b)+(d) (U1–U17, U22–U28, U36–U40, U42–U50, U52) and (c) (the Gram block). Gate B in level order (levels 0→6), one
   `node/<id>` branch each, `sealed/<id>` tags.
2. **Wave 2, `replan/unit5-doors`, Gate A:** after Stage 1/2 on the thesis tree; 7 thesis bundles and U53–U68; blind read-back of the
   door statements with §0.1's verdicts beside them. Gate B in level order; U58 carries the recorded drift patch.
3. **Wave 3 (if J8 yes), `replan/unit5-leeyang`:** 4 bundles, U69–U86; U73–U76 promoted, U63 regenerated to import them.
4. **Port pending:** P1–P3 when `Discharged`'s Weil part exists in brandt_bridge.

**Files that move `raw/ → processed/` after the unit:** `WeilParity.lean`, `ScatteringChannel.lean`, `WeilWindow.lean`; `FreeItems.lean`
once its two dead helpers are recorded `dropped`; thesis `RHClose/{MoebiusDoor,LaguerrePolya}.lean`, `RiemannHypothesis/Zeros.lean`
(the intake LOG already plans MoebiusDoor/Zeros/Xi/XiConj for the precedent's merge). The rest keep leftovers (§7).

**Not produced here:** stubs, `nodes.yaml` entries, ledger rows, the rendered graph `dag/graphs/unit5_*.svg`, the §8 entry for
`typed_door_unsatisfiable` (all `replan/` work after Tom's confirmation).

## 9. Count

**68 nodes** in waves 1–2, all tier Theorem: wave 1 52 (40 primary, 12 helper), wave 2 16 (14 primary, 2 helper/promoted: U55, U56);
optional wave 3 ≈18 (estimate); port pending 3 · **0 leaves** (1 under J1) · **22 new Def bundles** (37 definitions, 0 instances,
1 theorem-citing: RowCoeff) + 4 in wave 3 · 9 reused bundles · ≈60 distinct inlined helpers · edges into earlier units: 2 unit-2b
statements, 1 unit-3 statement · axiom census 212/212 brandt_bridge declarations standard, all thesis and OpenAI-tree declarations
printed standard, 0 `sorryAx` in scope · 0 Mathlib names missing at the pin for unit-5 declarations (1 constant moved, `algebraMap` →
`Algebra.algebraMap`, text unaffected; 1 known behaviour patch) · 0 renames needed for ASCII · largest assembled solutions ≈ 240 (U62,
precedent), 186 (U42), 147 (U36), 140 (U49), 114 (U23).

**Not verified by the planner:** that any patched or regenerated proof elaborates at the pin (no build in rh-lean); the wave-2 and wave-3
node sets against a Stage 1 graph of the thesis tree (none exists; edges read by hand); the claim that each Weil sector alone is
RH-equivalent; that real-valued test functions suffice for the classical Weil criterion (argued, not cited); whether the corrected
Lee–Yang representations are implied by RH; the licence of the `openai-math` code copied into FreeItems' `Ostmann` section; the prose
readings (the blind read-back is their check); that unit 3 wave 1's uncommitted stubs (N14 and the three reused unit-3 bundles) will
merge as they stand in the working tree today.
