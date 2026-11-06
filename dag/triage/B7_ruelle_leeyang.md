# B7 ruelle_leeyang — triage

## Summary
- 17 files, 181 theorems (table: `B7_ruelle_leeyang.tsv`): 37 CANONICAL, 74 NEW, 36 SPECIAL_CASE_OF, 29 IN_DAG, 3 COPY, 2 IN_MATHLIB.
- **No code-level `sorry`/`axiom`/`native_decide`/`#eval`/`unsafe` in any of the 17 files** (comment-stripped scan; only `decide +kernel` in Ising167). `collectAxioms` over all 236 theorems/defs of the batch: every one is `[propext, Classical.choice, Quot.sound]` (a few `[propext]`). No `sorryAx`.
- All 17 modules compile at the pin once the RealZeroDoor import is mapped (below). Checked with `lean -R` into `work_scan/agent_B7/` (scratch, nothing else touched).
- The Ruelle work is genuinely new to the DAG (nothing in Theorems/Definitions/Solutions/Vendor mentions `isingZ`, Asano, Ruelle, primon ferromagnet). It is proved, not yet filed.
- Two new RH doors (neither on the live path, both RH-strength in their convergence hypothesis): `RH.ConnectRuelle.rh_of_primon_stages` and `RH.ConnectRuelle.rh_of_leeYang_ising_approximants`.

## The RealZeroDoor fix (module-name mapping, no edits)
`ruelle/LeeYangFamily.lean` line 2 `import Plans.Nov01.Ruelle.RealZeroDoor` should read
`import Scan.plans_2026_11_01.connect_leeyang.RealZeroDoor` (the scan module of `connect_leeyang/RealZeroDoor.lean`, namespace `RH.ConnectLeeYang`).
LeeYangFamily uses only `RH.ConnectLeeYang.xiLine` and `rh_of_realRooted_approximants` from it. Verified: with that single substitution LeeYangFamily, PrimonFerromagnet, Ising167, PrimonStages and `bostconnes/BCLeeYang` all compile with 0 errors and no sorry (the scan's "compile error" on those four is only this import chain).
Caveat at filing time: `RH.Thesis.Polya.rh_of_realRooted_approximants` (Vendor.Nov01.Polya) is the same door and `xiLine` there equals `RH.ConnectLeeYang.xiLine` (Lean: `xiLine t = Polya.xiLine t` by `xiLine_eq_xi_vendored` + `mul_comm`; the door closes from Polya's). So when RealZeroDoor is filed (most of it is IN_DAG via Polya), LeeYangFamily should point at `Vendor.Nov01.Polya` and `RH.Thesis.Polya.*` instead. XiHub and RealZeroDoor cannot both be imported (both define `RH.ConnectLeeYang.xiLine`, `xi_*`, `affine_inverse`).

## How Ruelle meets the sealed Lee–Yang door
Sealed door `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages (a) (ha : a p^2 ≤ 4p) (L) (hL : AnalyticOnNhd L {1/2<Re}) (hL2 : L 2 ≠ 0) (hLζ) (hconv : stage a → L locally uniformly on Re s>1/2) : RiemannHypothesis`, with `stage a N s = ∏_{p<N} (heckePoly (a p) p s)⁻¹`; its zero-freeness comes from sealed `site`/`prod_sites` (`RH.LeeYangPrimes.LeeYang` for `∏(1 − c_i z_i + z_i²)`, independent one-variable sites).
- Both it and Ruelle's `rh_of_primon_stages` are instances of the same sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`. They are **siblings, not nested**. The Ruelle one feeds F_k = `primonZ (n k) (J k) (β k) (p k)` (partition function ∑_S ∏_{i∈S} p_i^{1/2−s}·e^{−2β·cut(S)}, β>0, J≥0 symmetric, p_i>1 reals), zero-free on Re s>1/2 by `ruelle_core`; same L-hypotheses (hL, hL2, hLζ) and same locally-uniform convergence on Re s>1/2.
- The prose claim in CONNECTIONS.md/PrimonStages that the sealed door is the "J=0 case" is **not literally true**: at J=0, `primonZ = ∏(1+p^{1/2−s})` (partial Euler product of ζ(s−½)/ζ(2s−1)), while `stage` is a product of inverse squeezed Hecke polynomials. These are different functions (compare at p=2: they cannot agree for any `a`; checked numerically by hand, not in Lean). The hypothesis side is parallel, not implied either way.
- Statement-level link that IS Lean-checked: sealed `RH.LeeYangPrimes.site` (real c, c²≤4) follows from Ruelle-batch `Proof.lee_yang_two_spins` (complex a, |a|≤1) with z1=z2=w, a=−c/2. And `ruelle_core` is exactly the sealed predicate `RH.LeeYangPrimes.LeeYang (isingZ n J β)`. So Ruelle generalises the sealed per-site Lee–Yang to interacting sites; the sealed `prod_sites` has no interaction.
- Ising167: sealed `site` is also the Ihara factor (`ihara_factor_eq_site`); `ihara_rh_of_leeYang_site`/`brandt167_ihara_rh_via_site` restate sealed `ihara_root_on_circle`/`brandt167_ihara_rh` (rfl/exact in Lean) with a new proof via `site`.
- Composites (connect_leeyang) are one-line compositions of the sealed stage door with the Hub; `widenCore_of_leeYang_stages` shows the stage hypotheses discharge the live open `widen_core` (axioms trio).
- Cross-reference (not my batch, not examined): `doors/door3/Door3Gas.lean` imports `Plans.Nov01.Ruelle.PrimonStages` and by its header proves `no_scalar_gauge` (no ferromagnetic prime gas converges to ξ) and `rh_iff_coupledPrimonLimit`; it answers the open question in CONNECTIONS.md and must be filed after the Ruelle files. Its `door3_leeYang_spine : RiemannHypothesis` deserves the B8 batch's scrutiny.

## Doors / RH-concluding statements in this batch (not in the DAG; sealed ones excluded)
1. `ruelle/PrimonStages::rh_of_primon_stages` : RiemannHypothesis. Hyps: `L`, `hL : AnalyticOnNhd ℂ L {1/2<Re}`, `hL2 : L 2 ≠ 0`, `hLζ : ∀ s, 1/2<Re s → s≠1 → ζ s=0 → L s=0`, `n k`, `J k` (≥0, symmetric), `β k>0`, `p k i>1`, `hconv : TendstoLocallyUniformlyOn (primonZ (n k) (J k) (β k) (p k)) L atTop {1/2<Re}`.
2. `ruelle/LeeYangFamily::rh_of_leeYang_ising_approximants` : RiemannHypothesis. Hyps: `β k>0`, `J k ≥0` symmetric, `σ k>0`, `ω k i>0`, `c k≠0`, `hconv : TendstoLocallyUniformly (wZ (n k)(J k)(β k)(σ k)(ω k)(c k)) xiLine atTop`. Also `rh_of_xiIsLeeYangLimit` (same, packaged) and `rh_of_leeYang_ising_diagonal` (ω≡1). RH-strength (implied by, and implying, nothing known beyond RH).
3. `connect_leeyang/RealZeroDoor::rh_of_leeYang_approximants` (P_k Lee–Yang & self-inversive, `c_k·P_k(e^{iσ_k t}) → xiLine`), `::rh_of_siteProd_approximants` (products of squeezed sites `∏(1−c z+z²)`, c²≤4), `::rh_of_realRooted_polynomials`, `::rh_of_deBruijn_sequence`; and `::rh_of_realRooted_approximants` (IN_DAG via Polya). `rh_iff_realRooted_approximants` is an RH ↔ statement (NEW).
4. `connect_leeyang/XiHub`: `riemannHypothesis_of_zeroFree_xi_limit` (sealed Hurwitz with L=ξ), `zeroFree_xi_limit_iff`, `riemannHypothesis_iff_xiLine_real_zeros`, and `leaf_iff_xiLine_real_zeros`, `leaf_iff_xi_zeroFree`, `leaf_iff_xi_zeros_on_line` (↔ Leaf).
5. `connect_leeyang/Composites`: `leaf_of_leeYang_stages` (hyps = sealed stage door's), `photonFree_of_leeYang_stages`, `stability_of_leeYang_stages`, `widenCore_of_leeYang_stages`, and `widen_core_iff_riemannHypothesis` (open `widen_core` hypothesis ↔ RH).
6. `bostconnes/BCSpec::weilForm_nonneg_iff_dominance`: not a door; an exact reformulation of the open `widen_core` conclusion (`0 ≤ weilForm x g ↔ 2 S_x A(0) ≤ 2M₀²+arch+D_x`). Proves nothing about it.
No theorem in the batch concludes `ζ s ≠ 0` on Re s>1/2 (the closest is `L_ne_zero_of_stages`: L ≠ 0, not ζ).

## Real `sorry`/`axiom`
None, in code, in any file.

## Per-file recommendation
Ruelle files (file in dependency order Proof → Full/AsanoLemma → NSpinFull → BrandtData → Brandt167 → LeeYangFamily → PrimonFerromagnet → PrimonStages → Ising167):
- `ruelle/Proof.lean` — FILE except `ne_zero_of_norm_lt`, `nonvanishing_of_ratio_bound`, `asano_contraction`, `lee_yang_induction`, `blaschke_identity`, `blaschke_norm_le` (IN_DAG: sealed `RH.WeilParity.*`; rewrite the intake users to the sealed names) and `eichler_is_ferromagnetic` (Mathlib `vonMangoldt_nonneg`). Keep `conj` (abbrev), `lee_yang_two_spins` (also gives sealed `site`), `zeros_on_unit_circle`, `uncoupled_nonvanishing`. Routes: new doors 1, 2. Dead-end items (`lee_yang_three_spins_real`, `lee_yang_circle_two_spins`, `blaschke_real`) are harmless; skip if minimal.
- `ruelle/Full.lean` — FILE except the pairwise-only statements (`brandt_ising_nonvanishing_real`, `lee_yang_at_framework_level` (duplicates), `uncoupled_base`, the `RealCoupling` structure); keep `single_edge_nonvanishing`, which `edge_step` uses.
- `ruelle/AsanoLemma.lean` — FILE whole (CANONICAL `asano_general`).
- `ruelle/NSpinFull.lean` — FILE whole. `ruelle_core` is the Lee–Yang theorem for all finite ferromagnets; `lee_yang_n_spin_ferromagnetic`/`lee_yang_at_level_167` are redundant special cases (keep or drop; they are used downstream by Brandt167). Stale "sorry" prose in comments must be reworded for `forbidden-scan.sh` (lines 27, 622, 671, 721).
- `ruelle/BrandtData.lean` — FILE whole as supporting data (Brandt167 depends on `B167`); `B167 = brandt167` is proved in Ising167, so a later cleanup can replace it by the sealed matrix.
- `ruelle/Brandt167.lean` — FILE whole (`isingWeight_compl` needed by the inversion identity; the 167 results are instances of `ruelle_core`).
- `ruelle/LeeYangFamily.lean` — FILE whole, after the import mapping above (preferably onto Vendor.Nov01.Polya). Route: new door 2; contains the only non-RH-hypothesis results `wZ_zeros_real`, `wZ_eq_sum`, `leeYang_limit_realZeros`.
- `ruelle/PrimonFerromagnet.lean` — FILE whole (module `RHClose.PrimonFerromagnet` namespace; thesis-ported). Route: door 1.
- `ruelle/PrimonStages.lean` — FILE whole. Route: door 1 (`rh_of_primon_stages`).
- `ruelle/Ising167.lean` — FILE except the two re-derivations of sealed theorems (`ihara_rh_of_leeYang_site`, `brandt167_ihara_rh_via_site`: statements IN_DAG; keep the proofs only as lemmas if wanted). New and worth keeping: `B167_eq_brandt167`, `eichler_mass`, `ising167_*`, `ihara_factor_eq_site`, `ramanujan_iff_site`. Route: none (instance of Ruelle on the 167 graph, faithful but no new information).

connect_leeyang:
- `RealZeroDoor.lean` — FILE except the IN_DAG xi/Polya plumbing (`toT*`, `xiLine_toT`, `affine_inverse`, `xi_*`, `rh_of_realRooted_approximants`; use `Vendor.Nov01.Polya`/`RH.Thesis.Xi`). Keep `zeros_on_circle`, `realZeros_of_leeYang`, `rh_of_leeYang_approximants`, `siteProd*`, `rh_of_siteProd_approximants`, `rh_iff_realRooted_approximants` (CANONICAL; Door3.lean (B8) has copies of the first three). `rh_of_realRooted_polynomials` and `rh_of_deBruijn_sequence` are one-liners from vendored Polya.
- `XiHub.lean` — FILE only the NEW equivalences: `riemannHypothesis_iff_xiLine_real_zeros`, `leaf_iff_xiLine_real_zeros`, `leaf_iff_xi_zeroFree`, `leaf_iff_xi_zeros_on_line`, `zeroFree_xi_limit_iff`, `riemannHypothesis_of_zeroFree_xi_limit`, `xi_door_hyps`; skip the xi facts (IN_DAG) and `xiLine_differentiable` (copies in Jensen/FillDeBruijn).
- `Composites.lean` — FILE (small): every theorem is a short composition of sealed theorems; `widenCore_of_leeYang_stages` and `widen_core_iff_riemannHypothesis` connect to the live open input. Could also be left unfiled and rederived.

bostconnes (a "spec test" with mostly negative findings; none concludes RH):
- `BCGNS.lean` — SKIP (two thin Mathlib GNS wrappers, no route). 
- `BCPartition.lean` — SKIP except optionally `fermiGas_tendsto`, `bcZ_tendsto_atTop`, `one_add_eq_div` (NEW but elementary); `bcEuler` is Mathlib `riemannZeta_eulerProduct`; most others are Mathlib specializations.
- `BCSpec.lean` — FILE except `window_compact` (IN_DAG) and `window_continuous` (COPY elsewhere). Value: the exact dominance reformulation of the open `widen_core` and `autocorr_posDef`.
- `BCLeeYang.lean` — FILE after Ruelle (needs `PrimonFerromagnet`): `primeGas_zero_re`, `fermiGas_tendsto_lee_yang`, `fermiGas_limit_ne_zero`; minor.

## Method notes
Verdicts marked Lean-checked were closed by `example`s against the repo build (scratch files `work_scan/agent_B7/v1.lean`..`v4.lean`; axioms/dependency tables `ax.tsv`, `deps*.tsv`). Searches: `dag/dupscan.tsv`, grep of Theorems/Definitions/Vendor, `lean_leansearch` ("Lee-Yang circle theorem ferromagnetic Ising", "(1+p^-s) Euler product = ζ(s)/ζ(2s)"): no Mathlib or sealed version of `ruelle_core`/Asano. Not decided: whether `bcZ_eq_zeta`/`bcZ_residue` close in one line from Mathlib (marked SPECIAL_CASE_OF without a Lean proof); whether `rh_of_siteProd_approximants`' hypothesis is refuted by the sealed `stages_not_tendsto_xi`.
