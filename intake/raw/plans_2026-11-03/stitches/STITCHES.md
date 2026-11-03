# Stitches: the twelve paths against each other and against the stitched route (2026-11-03)

Tom: "why did you not look at all of them, deploy sonnets on stitches". Written by the stitch Sonnet after reading in
full: `CLAUDE.md`, `FRAMING.md`, the §8 negatives from 2026-10-30 on (not re-run), hints register A0, and the statements and
docstrings of every file named in the brief. Lean: `Stitches.lean` next to this file (intake, not built; checked with
lean-lsp only; every theorem in it prints `propext, Classical.choice, Quot.sound` under `lean_verify`, no `sorry`, no new
axiom). Nothing here is a status; Lean is the only status.

## 0. The finding in four lines

1. **No stitch reduces the leaf below photon-free positivity (PFP).** Every path's open hypothesis is RH-strength
   (hub), so two paths' hypotheses are never "the same statement in different words" except where both are Props already
   equivalent to the leaf (E8 lines, ConnesRZ positivity, `WeilRRQ`, `PFAt`, `RealRooted 0`, SpecZ cohomology's *existence*).
   Where a path's hypothesis is a *structure* (cascade bridge, Hodge/natural realisation, SpecZ cohomology, companion
   unitarity) the stitches are one-way and give a strict order, below.
2. **The formal order of the hypotheses** (each arrow is a Lean term, `→` means "gives"):
   `SpecZCohomology` →(`specZ_to_hodge`, new) `HodgeRealisation` ←(`natural_to_abstract`, new) `NaturalHodgeRealisation`;
   `CascadeBridge` →(`cascade_imp_hodge`, new, through RH) `HodgeRealisation`; every one of them → PFP (sealed
   `rh_of_*`). On the Companion side `CompanionUnitary` ⟺ PFP ∧ `RamanujanBound` (new, §C): the companion path is
   *strictly stronger-looking than PFP by exactly the Ramanujan bound*, and that bound is RH-strength too.
3. **Two blockers recorded in the intake notes are removed.** (i) `companion/NOTES.md` §3 item 1 ("`WeilTriangle` needs the
   polar form of W, i.e. `ArchIntegrable`, not formalised"): false as a blocker, the sealed unconditional
   `ConnectWeil.weilForm_combo_all` is the polar form on windows; `weilTriangle_of_pf` proves Minkowski from PFP.
   (ii) The Companion charpoly, the Ihara closure (thermo_47) and the Eichler–Shimura Ramanujan window (es_tower) are one
   statement about `X² − aX + p` (`companion_root_norm_of_le`, `le_of_companion_root_norm`).
4. **What stays open at every cross-path join** is a named lemma in §2 (the (c) entries). The most useful ones are
   M1 (`U_weil` + exhaustion), M3 (the glue `weilDistribution (conv gC (starInv gC)) = weilForm x g` = "D1") and M5
   (char-0 Stepanov count).

Legend. **a** = proved now (sealed or intake-proved, cited). **b** = provable now, **proved in `Stitches.lean`** (name given).
**c** = needs a named missing lemma (named in §2). **d** = none found. Letters before `/` are the strongest honest reading.
`S` = the stitched route and doors (`Thm_RH_Stitch_*`, `Thm_RH_Thesis_Transfer_*`, `…Fib_zeta_ne_zero_of_golden_induction`,
`Thm_RH_Window_*`, `Thm_RH_Shot_*`, the hub). Bracketed numbers point into §2.

## 1. The 12 × 12 (+ S) table (upper triangle; the diagonal is the path itself)

|     | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | S |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **1** Companion | c [1] | c [2] | b/c [3] | b [3] | d | d | d | c [4] | c [5] | d | b [6] | b [7] |
| **2** Cascade | | a/b [8] | a/c [9] | d | b [10] | d | d | d | b [10] | d | d | a [8] |
| **3** Hodge/Natural/Even | | | a/c [11] | d | d | d | d | d | c [5] | d | b [12] | a [13] |
| **4** Eichler–Shimura tower | | | | a [14] | d | d | d | c [15] | d | d | c [16] | d |
| **5** Ihara closure | | | | | d | d | d | d | d | d | d | d |
| **6** Lattice ladder | | | | | | c [17] | d | d | b [10] | d | d | b [10] |
| **7** E8 slide | | | | | | | d | d | d | d | d | d |
| **8** Triangle ladder | | | | | | | | d | c [18] | d | c [18] | c [18] |
| **9** Stepanov chase | | | | | | | | | d | d | c [19] | d |
| **10** ConnesRZ | | | | | | | | | | a [20] | d | a [20] |
| **11** Pólya / de Bruijn–Newman | | | | | | | | | | | d | a/c [21] |
| **12** RR / Krein / SpecZ / BC | | | | | | | | | | | | a [22] |
| **S** doors lattice (S–S) | b [23] | | | | | | | | | | | |

(Row S: `S–2 … S–12` are the S column above; the single S–S entry is the lattice of doors.) Reading rule: a pair marked **a**
or **b** through `[8]`, `[10]`, `[13]`, `[20]`, `[22]` is a *conclusion-level* stitch (both ends reach the leaf through the
hub; sealed `Hub.leaf_iff_*`); the interesting off-leaf entries are `[3]`, `[6]`, `[7]`, `[12]`, `[14]`, `[23]` (proved) and
`[1]`, `[2]`, `[4]`, `[5]`, `[9]`, `[11]`, `[15]`–`[19]` (named gaps).

## 2. The non-(d) entries, one line each, exact names

Companion namespace is `RH.Plans.Companion` (intake), mine is `RH.Plans.Stitches` (intake), sealed names are as in `Theorems/`.

* **[1] 1–2 Companion × Cascade (c).** Cascade's `U_T : U (heckeW p g) = (L i).T p (U g)` is the Hecke intertwining that
  `Companion.trC_Fp_pow` / `Companion.Fp_sq` make exact on windows, and the level's `CascadeLevel.T_H`/`frobenius_sq` are the
  finite shadow. Missing **M1**: the `CascadeBridge` fields `vis_exhaust`, `U_weil`, `U_T` (RH-strength, untouched by ES).
  Consequence if M1 and `EichlerCorrespondence` hold: `CascadeBridge → RamanujanBound` (in the −B metric, the pencil bound
  `4ℓ⟨v,v⟩ − ⟨Tv,Tv⟩ ≥ 0` becomes `W(T_p g) ≤ 4p W(g)`), hence `CompanionUnitary` by `companionUnitary_of_pf_ramanujan`.
* **[2] 1–3 Companion × Hodge (c).** `CompanionUnitary → HodgeRealisation` directly: take `N x = windows`, `B x = −weilBilin x`
  (`ConnectWeil.weilBilin`, `weilForm_eq_weilBilin`); fails only at the photon: **M2** = a vector `H x` with
  `weilBilin x g (H x) = 0` for all photon-free `g` and `B(H,H) > 0`, i.e. the Krein ghost `x₀ = A₀⁻¹ c`
  (`KreinGuptaBleuler.physical_span_iff_index_one`), which exists on every finite span (`hx : gram x φ *ᵥ x₀ = poleVec φ`) but
  not on all windows. Via RH it is `rh_iff_nonempty_hodgeRealisation` (a).
* **[3] 1–4, 1–5 Companion × EsTower × Ihara (b, c).** (b) `Stitches.companion_root_norm_of_le : 0 < p → a² ≤ 4p → X² − aX + p = 0 →
  ‖X‖ = √p` and `Stitches.le_of_companion_root_norm` (the converse): the companion charpoly `X² − T X + p`
  (`Companion.Fp_eigen`, `photon_frobenius_charpoly`) has all roots of modulus `√p` iff `a² ≤ 4p`. This is
  `Thermo47.ihara_closed_norm` (strict) and `RH.EsTower.ihara_root_on_circle` (`≤`, `u = 1/X`) in one statement. (c) the
  global form: **M6** = `RH.EsTower.pencil_of_eichler` (`4ℓ⟨v,v⟩_m ≥ ⟨Bv,Bv⟩_m`, finite level, conditional on
  `EichlerCorrespondence`) ⟺ `Companion.RamanujanBound` on the windows of a cascade; needs M1.
* **[4] 1–9 Companion × Stepanov (c).** `StepanovChase.adams_lifts_frobenius` (ψ^p = `expand p`) is the λ-ring Frobenius;
  on the log chart the multiplicative Adams operation is `Companion.Vop p = √p τ_{log p}` (`Vop_mul`: completely
  multiplicative) and `Fp_sq` is its Cayley–Hamilton. Missing **M4**: the dictionary `expand p ↔ Vop p` on modes
  (`X ↦ X^p` ↔ `e_c ↦ p^{1/2+c} e_c`, `Companion.Hn_mode`) and `adams_collapse_mod_p` ↔ `Fp ≡ …` mod p (no integrality
  structure exists on windows).
* **[5] 1–10, 3–10 Companion/Hodge × ConnesRZ (c).** Missing **M3 = D1**:
  `ConnesRZ.weilDistribution (ConnesRZ.conv gC (ConnesRZ.starInv gC)) = (weilForm x g : ℂ)` for `IsWindow x g`
  (hand-computed in `prove2me_fetch/MANIFEST.md` §4, "not formalized in either repo"). With D1, translation invariance of
  `g ⋆ g*` and bilinearity, `RamanujanBound` follows from ConnesRZ positivity by parallelogram:
  `W(T_p v) = p W(u + w) = p(4W(v) − W(u − w)) ≤ 4pW(v)`, `u = τ_L v`, `w = τ_{−L} v` (so `RH → CompanionUnitary` with
  nothing but D1). Without D1 the only route is through RH on both ends (a).
* **[6] 1–12 Companion × Riemann–Roch (b).** `Stitches.euler_eq_lefschetz_sub_arch`: with `h⁰ = h² = M₀²`, `h¹ = W`
  (`RiemannRochAttack.chiW_eq`: `χ = 2M₀² − W`) and `Companion.weilForm_eq_arch_sub_lefschetz` (as hypothesis `hL`),
  `χ(g) = ⟨g, 𝓟_x g⟩ − (1/π)∫₀^∞ ĝ² k`: the Euler characteristic of a window is the Lefschetz trace of the companions
  (`Companion.trC_Fp_pow`, `comb_term_trace`) minus the Γ-integral. This is the Lefschetz–Riemann–Roch shape the Weil
  proof for curves uses; only RR's `h¹ ≥ 0` is open (`SpecZCohomology.h1_nonneg_iff_rh`).
* **[7] 1–S Companion × stitched route / hub (b, a).** `Stitches.weilTriangle_of_pf : PFP → WeilTriangle` (Cauchy–Schwarz
  from `ConnectWeil.weilForm_combo_all` on `Fin 2`), `Stitches.companionUnitary_of_pf_ramanujan : PFP → RamanujanBound →
  CompanionUnitary`; with `Companion.companionUnitary_imp_photonFree` and `companionUnitary_imp_ramanujan` this is
  **`CompanionUnitary ↔ PFP ∧ RamanujanBound`**, unconditional. (a) `Companion.companionUnitary_imp_mathlibRH`. Still open
  inside this path: `Companion.HeckeSelfAdjointW` (the polar identity `𝔚(T_p u, v) = 𝔚(u, T_p v)`; **M7** =
  `gram_heckeW_selfAdjoint`, needs `crossAutocorr (heckeW p u) v = crossAutocorr u (heckeW p v)` (a shift) and
  `cosTransform (heckeW p g) τ = 2√p cos(τ log p) ĝ(τ)`).
* **[8] 2–3, 2–S Cascade × Hodge (a/b).** `RH.CascadeBridge.rh_of_cascadeBridge` + `RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`
  = `Stitches.cascade_imp_hodge`; `Stitches.cascade_imp_leaf`. A direct construction of `HodgeRealisation` from a bridge
  (the directed colimit with `U x` on all functions) is not attempted: `vis i x` is a submodule, `U x` must be linear on all
  of `ℝ → ℝ`.
* **[9] 2–4 Cascade × EsTower (a, c).** (a) `EsTower.LevelData.toCascadeLevel` builds a `CascadeLevel` at any prime `q` from
  `LevelData`, `hodge` by Perron–Frobenius (`hodgeLap_hodge`), `L167data` is the sealed `level167`. (c) **M8** =
  existence of `LevelData q` for every prime q (es_tower §3 L1: Brandt matrices with `BrandtFacts` and Fricke for general q).
* **[10] 2–6, 2–10, 6–10, 6–S E8 lines / ConnesRZ / cascade (b).** `Stitches.E8Lines` (the `Re(s/8) ∈ {1/8, 7/8}` statement),
  `Stitches.e8Lines_iff_leaf` (sealed `RH.DLadder.e8_lines_of_rh` + `rh_strip_of_e8_lines` + hub), `Stitches.e8Lines_iff_connes`
  (E8 lines ⟺ `ConnesRZFrontier.weilPositive_iff_mathlib_RH`'s left side), `Stitches.cascade_imp_e8Lines`.
* **[11] 3–4 Hodge × EsTower (a, c).** (a) `EsTower.hodgeLap_hodge`/`pencilForm_hodge` give `HodgeHyp` at every level (no
  ζ-input); same shape as `NaturalHodge.finite167_even_hodge`. (c) tower → `NatData`/`EvenNaturalRealisation` needs the
  maps `U x` and `ι` (**M1** again).
* **[12] 3–12 Hodge × SpecZ (b).** `Stitches.specZ_to_hodge : SpecZCohomology → RH.HodgeRealisation.HodgeRealisation`
  (`N x = H x × ℝ`, Lorentzian form `r r' − ⟪v,v'⟫`, photon `(0,1)`, `U x g = (U x g, 0)`; Hodge hypothesis is `−‖v‖² ≤ 0`).
  The converse needs a completion of the semi-inner product `−B` on `H^⊥` (only through RH).
* **[13] 3–S.** `Stitches.natural_to_abstract : NaturalHodgeRealisation → RH.HodgeRealisation.HodgeRealisation` (the two
  structures of `HodgeRealisation.lean` and `NaturalHodge.lean` carry the same fields); (a) sealed `rh_of_natural`,
  `rh_of_natural_even`, `Stitches.natural_imp_leaf`, `Stitches.even_imp_leaf`, `Stitches.leaf_iff_hodge`.
* **[14] 4–5 EsTower × Ihara (a).** `Thermo47.ihara_closed_norm (lam² < 4q ⇒ ‖u‖ = 1/√q)` ⊂ `RH.EsTower.ihara_root_on_circle`
  (`lam² ≤ 4ℓ`); same quadratic `ℓu² − λu + 1`; Thermo47's `photon_gap` = es_tower's `(ℓ+1) − 2√ℓ` gap.
* **[15] 4–9 EsTower × Stepanov (c).** `ESWeilDatum`'s Weil input is `WeilConjectures.weil_conjectures_curves` (sealed
  `Thm_RH_P2M_WeilConjectures_weil_conjectures_curves`; the Stepanov engine `hasseDeriv_X_pow_card_eq_zero`). Missing **M9** =
  W1 (FLT function-field curve API ↔ `Scheme`s over `𝔽_q`) and W2 (Frobenius eigenvalue ↔ α ∈ α 1, Tate module); es_tower §1(b).
* **[16] 4–12 EsTower × Krein (c).** Finite-level Gram `pencilForm` has index ≤ 1 (`pencilForm_hodge`) = the finite shadow
  of `pfSpan_iff_index_le_one` (`KreinGuptaBleuler.physical_span_iff_index_one`). Missing **M10**: the finite Gram of the
  Brandt level *is* `ConnectWeil.gram` of some window family (this is `U_weil` restricted to a span).
* **[17] 6–7 Ladder × E8 slide (c).** Lean has `DLadder.Λ_E8_eq_zero_iff`, `ZE8cont_eq_Zfun`, `ZE8_eq_zeta` (Z_E8 = 240·2^{−s}ζ(s)ζ(s−3));
  fold_test_v2/VERDICT §1–3 (paper + numerics: on the photon-free Weil cone the folded E8 form is the multiplier
  `Λ_8(2+it)`, never zero, sign `ζ(−1) < 0`, so negative definite) is not in Lean. Missing **M11**: the Parseval fold
  `P_D[g] = ĝ(iD/4) + ĝ(−iD/4) + (1/2π)∫ĝ(t)Λ_D(D/4+it)dt`. §8 negative applies: it carries Λ, Weil needs Λ′/Λ.
* **[18] 8–10, 8–12, 8–S Triangle ladder × the archimedean kernel (c).** `TriangleGeometric.triangle_geometric_limit` has limit
  kernel `−(Re ψ(½+ir) + log 2π)/2π`; `weilForm` has `k(τ) = Re ψ(¼+iτ/2) − log π`. Duplication
  `ψ(2z) = ½(ψ(z) + ψ(z+½)) + log 2` at `z = ¼ + ir/2`: `Re ψ(½+ir) = ½(Re ψ(¼+ir/2) + Re ψ(¾+ir/2)) + log 2`, i.e. the
  triangle limit sees the **even (¼) and odd (¾) Heisenberg kernels together** (`LPMargin.arch_split`, intake). Missing
  **M12**: `Complex.digamma` duplication at this pin and the odd-sector kernel `Re ψ(¾+iτ/2) − log π` as a `weil` term.
  Consequence: the (2,3,n) remainder lives on the sum of the two parities; Weil positivity (`WeilParity.EvenSectorPositive ∧
  OddSectorPositive`) is its sectorwise version.
* **[19] 9–12 Stepanov × Riemann–Roch (c).** `RiemannRochAttack.eventually_h0_pos`, `euler_effectivity` (the integer
  Euler-characteristic argument) are the Riemann–Roch half of Stepanov; `StepanovChase.adams_collapse_mod_p` the collapse.
  Missing **M5**: the char-0 count (product formula / Siegel–Bombieri–Pila): an auxiliary window `F ≠ 0` with integrality at
  prime scales and archimedean smallness (CHASE.md §4). Not written, existence open.
* **[20] 10–11, 10–S ConnesRZ (a).** `RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH` (sealed) + hub; ConnesPositive →
  Stability needs no D1 (hub gives `RH → W ≥ 0` on windows); D1 only matters for the *structural* statements in [5].
  10–11: `Polya.rh_of_realRooted_near_zero` after RH, trivial composition.
* **[21] 11–S Pólya / de Bruijn–Newman (a, c).** (a) sealed `Polya.rh_of_realRooted_near_zero`; intake
  `RH.Bridge.DeBruijn.realRooted_zero_iff_rh` (`RealRooted 0 ↔ RH`), `stripAt_zero_of_sevenEighths` (OpenAI's 7/8 ⇒
  `StripAt 0 (3/8)`). (c) **M13** = `DeBruijnTransfer δ : StripAt 0 δ → ∀ t ≥ δ²/2, RealRooted t` (named hypothesis) and a
  bootstrap from `t ≥ 9/128` down to `t → 0`.
* **[22] 12–S RR/Krein/SpecZ × stitched route (a).** `RiemannRochAttack.nonempty_weilRRQ_iff_pfAt : Nonempty (WeilRRQ x) ↔ PFAt x`
  (`PFAt = Transfer.PFLevel`), `weilRRQ_le_two` (the stitched base gives `WeilRRQ` on 1 < x ≤ 2), `weilRRQ_iff_rh`;
  `KreinGuptaBleuler.rh_iff_physical_positive` (hub restated); `SpecZ.rh_of_specZCohomology`; `BostConnes.weilForm_eq_dirichlet`
  (W = D_x(g) + [2M₀² + arch − 2S_x‖g‖²], D_x ≥ 0 the Dirichlet form of the translation semigroup `τ_{log n}` = the
  `Vop` of the companion).
* **[23] S–S the doors form a lattice (b).** `Stitches.definite_to_photon`, `photon_to_krein`, `golden_to_krein`,
  `definite_to_square_plus`, `leaf_iff_definite_double`: definite ⇒ photon ⇒ Krein ⇐ golden; definite ⇒ square + nonneg;
  and the **leaf gives a definite double** (the vacuous diagonal `V = √W` into `ℝ`, valid because the leaf gives `W ≥ 0` on
  all windows, photon included), so all five `RH.Window.zeta_ne_zero_of_*` hypotheses are equivalent to the leaf; none is a
  reduction, only different shapes of the same inequality.

## 3. The three most promising chains toward the leaf

None of them is strictly weaker than PFP at the missing link (see §0.1); they are ranked by how much is proved and how
exactly the gap is named. Each line is an exact Lean statement; `✓` proved (sealed, intake-proved, or in `Stitches.lean`),
`✗` the gap.

### Chain I: Companion → Eichler tower → Cascade bridge (candidate C, then E)

1. ✓ `RH.CascadeBridge.rh_of_cascadeBridge : CascadeBridge → RiemannHypothesis`.
2. ✓ `RH.EsTower.LevelData.toCascadeLevel [Nonempty ι] : CascadeLevel` (with `hodge` by `hodgeLap_hodge`); `RH.EsTower.L167data`.
3. ✓ `RH.EsTower.pencil_of_eichler` and `lap_gap_of_eichler` (hypothesis `EichlerCorrespondence`): `4ℓ⟨v,v⟩_m ≥ ⟨Bv,Bv⟩_m`.
4. ✓ `Stitches.companion_root_norm_of_le`, `Stitches.le_of_companion_root_norm`; `Stitches.weilTriangle_of_pf`;
   `Stitches.companionUnitary_of_pf_ramanujan`.
5. ✗ **M1**: the fields `vis_exhaust`, `U_weil`, `U_T` of `CascadeBridge` (levels exhaust the windows; `weilForm x g = −B_i(U g, U g)`;
   `U (heckeW p g) = T_p (U g)`), with the levels from ✗ **M8** (`LevelData q` for every prime q).
6. Output: `Stitches.cascade_imp_leaf`, and as by-products `CompanionUnitary` (if M6 holds) and `E8Lines`.
Why it ranks first: M1 is a single structure with every other field supplied; ES + Companion together supply the Hecke
compatibility that `U_T` demands. Why it does not reduce: M1 contains PFP (`rh_of_cascadeBridge` uses only `U_weil`+`hodge`).

### Chain II: Euler characteristic = Lefschetz trace → Riemann–Roch → a char-0 Stepanov count (candidates C + D)

1. ✓ `Stitches.euler_eq_lefschetz_sub_arch`: `χ(g) = 2M₀² − W = ⟨g, 𝓟_x g⟩ − (1/π)∫₀^∞ ĝ² k`.
2. ✓ `Companion.trC_Fp_pow`, `Companion.comb_term_trace`: the p^k summand of 𝓟_x is `(log p / p^k)·Tr F_p^k`.
3. ✓ `RiemannRochAttack.rh_of_weilRRQ`, `nonempty_weilRRQ_iff_pfAt`, `weilRRQ_le_two`, `euler_effectivity`,
   `eventually_h0_pos`.
4. ✓ `StepanovChase.hasseDeriv_X_pow_ne_zero_charZero` (the obstruction), `adams_lifts_frobenius`, `adams_collapse_mod_p`.
5. ✗ **M5**: for each level x an auxiliary `F : ℝ → ℝ` (`IsWindow x`-type, `poleMoment F = 0`) with values at the prime scales
   `log p^k` integral and divisible by `p^ℓ`, archimedean-small by step 1; then product formula ⇒ `weilForm x F ≥ 0` is forced.
6. Output: PFP, hence the leaf (`RH.Hub.leaf_iff_photonFree`).
Why second: it is the only chain whose gap is an *argument* (the Weil-for-curves proof, whose every other step we now have
a window-side dictionary for) rather than a structure to be built; why not first: no auxiliary object with integrality
exists even in sketch (CHASE.md §4), and `parity_gap` margins 5e-23 at x = 6 mean the object must be exact.

### Chain III: zero-free region → de Bruijn–Newman → PFP (candidates 10, 11, OpenAI 7/8)

1. ✓ OpenAI's `Re s > 7/8` zero-free (marked Proved at our pin; local axiom check not completed, LIVE_PROOF 11-02).
2. ✓ `RH.Bridge.DeBruijn.near_line_of_zero_free'`, `stripAt_zero_of_sevenEighths : StripAt 0 (3/8)`, `realRooted_zero_iff_rh`.
3. ✓ `RH.Thesis.Polya.rh_of_realRooted_near_zero (h : ∀ ε > 0, ∃ t, 0 ≤ t ∧ t < ε ∧ RealRooted t)`.
4. ✗ **M13**: `DeBruijnTransfer (3/8)` (de Bruijn 1950 in this normalisation) gives `RealRooted t` for `t ≥ 9/128`, i.e. `Λ ≤ 9/128`;
   the leaf needs `Λ ≤ 0` (Rodgers–Tao: `Λ ≥ 0`, so equality). A bootstrap `StripAt t δ ⇒ StripAt t δ'` with `δ' < δ` along
   the flow is not known.
5. Output: the leaf through `RH.Hub.leaf_iff_mathlibRH`.
Why third: step 4 is a genuine quantitative gain on Λ (9/128 vs Weil's nothing) but the last step is exactly RH
(`realRooted_zero_iff_rh`); it is included because it is the only chain whose proved side improves a number.

## 4. What `Stitches.lean` contains (all proved, standard axioms)

§A `natural_to_abstract`, `cascade_imp_hodge`, `cascade_imp_leaf`, `natural_imp_leaf`, `even_imp_leaf`, `leaf_iff_hodge`,
`SpecZCohomology` (copy), `lorentz`, `specZ_to_hodge`. §B `definite_to_photon`, `photon_to_krein`, `golden_to_krein`,
`definite_to_square_plus`, `leaf_iff_definite_double`. §C copies of `CompanionQ`, `CompanionUnitary`, `RamanujanBound`,
`WeilTriangle`; `cs_of_quad`, `weilTriangle_of_pf`, `companionUnitary_of_pf_ramanujan`. §D `companion_root_norm_of_le`,
`le_of_companion_root_norm`. §E `E8Lines`, `e8Lines_iff_leaf`, `ConnesPositive`, `e8Lines_iff_connes`, `cascade_imp_e8Lines`.
§F `archPart` (copy), `euler_eq_lefschetz_sub_arch`.
The copies exist because intake files are not modules (same convention as `triangle_geometric/TriangleGeometric.lean` Part 0);
when `Companion.lean` and `SpecZCohomology.lean` are promoted, `Stitches.lean` should import them instead.
No RH is claimed: nothing here is a hypothesis-free theorem of type `RiemannHypothesis`; every `→ leaf` statement
is conditional on its structure argument.
