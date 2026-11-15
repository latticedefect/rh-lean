# V316 independent frozen-source review (public copy)

Public copy of review/REVIEW.md (SHA256 6620e1f48d0117af2b4098ea2af6a0866b4bf2e9d371ad744f31886a57341517, kept local) with the one run token redacted; no other change.

2026-11-13. **PASS at the stated T1–T4 scope; no corrections required.** Independent reviewer: `/root/v316_frozen_independent_review`, Codex session `01a18975-991e-7943-af13-3845a7477801`; not the V316 author. This is one combined intended-object and fresh-build review. It does not promote canonical state.

## Authority and controlling scope

Official request `20261113T222053333303Z-claude-a758d1e7`, body SHA256 `49b421b9356062f1df1065aa56ca4aa85a3f5b285f58463b3cf07f7013bb65b2`. Driver revision 7 remains Claude. Exact-session task `v316-codex-review` grants: review `9f850dbe34684f98bea455bcbf8fc2cb`; fresh build `8b43d7bd842c4b499931ea4bdc375eaf`.

Controlling scope is `lattice-graph/research/collab-lanes/round13-L1-codex-genome/V316_UNIFORM_SHADOW_LOCALIZATION_LEAN_SCOPE_V1.md`, SHA256 `0391ae1ab6d09cea33440cdd169aa2b7d2b1a43f9ff2e504cfac9bd469682e15`; accepted finite PAPER review SHA256 `1c2a7dfcd70114294eb751618fdff6798959146b778927ae2fed52b608cd337e`. The later prime-only Rstar conversion is outside V316: no prime-power peel is required or claimed here.

Reused this turn's coordinator recovery PASS 115 manifests / 9,379 files (raw log SHA256 `5ad9f0e7461edc93dedc4c76c3a413deb669614d74755a6f8e3b9d6010b33f00`). Reviewed current workflow, brief, proof-map scope, exact sources and substantive suppliers; no repeated broad audit.

## Intended objects and statements

All filenames below are in the frozen candidate unless an upstream candidate is named. All V316 declarations have namespace `DesertTargetAudit.V316`.

| Obligation | Exact declaration and source | Review |
|---|---|---|
| T1 | `harmonicG_abs_le_valley`, `V316Shadow.lean:299` | Any discrete minimizing node in the actual block; every natural q≥1; exact factor 1−1/q and conditional diagonal absolute value. |
| T2 | `harmonicG_abs_le_uniform`, `V316Shadow.lean:331` | Every natural q, every real x≥256, both widths; original constant 4 M0 / √x. |
| T3 split | `Dtilde_eq_small_add_large`, `V316Split.lean:37` | Real x>0, arbitrary real w, natural Y≤N; exact negative Mangoldt-weighted partition. |
| T3 bound | `smallShadow_cutoff_abs_le`, `V316Split.lean:132` | Both stated inequalities, clipped natural floor cutoff, every real η. |
| T4 | `oneSided_iff_largeSender`, `V316Equivalence.lean:87` | Literal V305 predicate iff `LargeSenderBound σ`, same globally fixed real σ and all original quantifiers/guards. |

Actual objects are imported unchanged: `v282-window-lp-findings/WindowLPFindings.lean:33,36,44` gives f=Λ−1, the half-open ceiling block, and kW. `v298-projected-reader-r1/ProjectedReader.lean:15,18,20,22,25,27,35,36,97` gives ordinary-log projection, ktilde, Dtilde, B0/M0 and zero mean. `v313-block-zone-bookkeeping/V313Zones.lean:152,184,190,222` supplies harmonicG with multiplier j≥2, exact multiplier reindexing, the q>N zero case, and the complete signed shadow identity. `v305-one-sided-projected-rh-bridge/OneSidedProjectedMellin.lean:18` is the exact imported predicate, not a replacement definition.

T1's guards are proved in `V316Shadow:26–81`: L≥256, three nodes, endpoint membership, L+2≤R, R<wx and N<2x, retaining R=ceil(wx)−1 even at integral wx. `exists_min_node:86` supplies a discrete witness; `min_node_neg:91` uses V312's actual negative interior sample. `valley_left:104`, `valley_right:119` and `kernel_variation_eq:134` use V312 `ktilde_le_max` (`V312SignZones:366`) and telescope weak monotonicity, preserving ties and zero samples. `multiples_abs_le:252` uses the actual positive endpoints (`V312SignZones:317`). No continuous minimum replaces the discrete value.

`V316Sawtooth:18,34,72,80` retains natural division/subtraction, proves the centered residue bound, restricts the predecessor recurrence to n≥1, and retains both Abel boundary terms. `V316Shadow:168,193` applies zero mean and exact diagonal removal; the q≥1 guard prevents multiplicative reindexing degeneracy. `harmonicG_zero:229` and `harmonicG_one:239` prove q=0 and q=1 separately. Empty multiplier windows and q>N reuse the exact finite definitions/supplier. No empty-block minimum is asserted.

T2 uses `ProjectedKernel:135` at L,R,k and only at q when q lies in the block; nonnegative M0 and positive √x are explicit. Its diagonal remains present at width four for every prime power.

`V316Split:21,27,32` defines smallShadow, largeShadow and cutoff literally. The filtered complement handles Y=0,1,N and empty ranges; no Y<N hypothesis appears. Every sender q=p^a retains Λ(q)=log p, including higher powers; non-prime-powers retain zero weight. This is a sender-q cutoff, never a base-prime cutoff. `smallShadow_abs_le:99` uses only Λ≥0, Λ≤log q, cardinality≤Y, N<2x and T2. The natural-floor cast and positive-x real-power identity justify the unrestricted real η extension.

`V316Equivalence:22,25,28` fixes η=min(ε/2,1/4), Kε=4M0(log2+1/(ε−η)), and the exact quantifier order. `delta_pos:41`, `log_two_mul_le:53`, `smallShadow_cutoff_abs_le_rpow:66` justify absorption with δ>0. Both directions (`:91` and `:113`) instantiate the input at the same ε, retain the same X0 and both widths, and explicitly choose C+|σ|Kε. The source's weakened assumptions in `min_node_neg`, `log_two_mul_le`, `cutoff_cast_le` and unrestricted η in T3 are valid strengthenings. `largeSenderBound_zero:139` correctly documents why existential arbitrary σ is insufficient.

## Independent machine evidence

Fresh output: `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v316-uniform-shadow-localization/codex-review01`. Exact command (absolute paths abbreviated only in this display by ROOT/UNIT/OUT, defined here as the repository root, frozen candidate directory and fresh output above):

```text
python3 -B ROOT/tools/rh_collab/rh_collab.py run --host codex --session 01a18975-991e-7943-af13-3845a7477801 --task v316-codex-review --workspace OUT --memory-gb 12 --threads 4 --input UNIT/FREEZE.json --input UNIT/check.py -- python3 -B UNIT/check.py --output OUT --write-host codex --write-session 01a18975-991e-7943-af13-3845a7477801
```

Native pinned Lean 4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, binary SHA256 `2974847fff2e2621502841f4c2dbac4035b4847d6060a4f2087cbc0d04005e37`; Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, all nine package revisions checked. This explicitly authorized native route supersedes the packet's Docker route for this review. No download, toolchain change or new mathematical source.

Run 22:25:03–22:25:55 UTC; wrapper token [kept local], exec session 68790, exit 0. Freshly compiled all four proof modules plus V316Audit, all exit 0, no warnings/errors. Each module retained the checker's 900-second deadline and default Lean limits. All five source/object/log/raw-output identities independently checked; all five objects and the audit log are byte-identical to the author freeze. Forty-one accepted supplier source/object pairs were hash-checked and staged unchanged, not freshly rebuilt.

The compiled audit inventories every constant by defining module, including generated constants: Sawtooth 22, Shadow 43, Split 25, Equivalence 15, total **105**, each with exactly one transitive axiom record. All 680 direct-supplier records also match coverage. Union is exactly `{propext, Classical.choice, Quot.sound}`; no admissions, custom axioms, native shortcuts or raised limits. Exact type examples and printed imported definitions in `V316Audit:10–305` match the scope. The only directly used V305 mathematical object is its predicate (plus generated predicate auxiliaries); no RH theorem supplies a proof premise.

The runner admitted 12 GB / four threads / no GPU after clear reservation and legacy lock; all-process RSS preflight was 60.66 GiB, system memory pressure reported 80% free. Runner sampled peak 913,351,960 bytes; checker process RSS maximum 5,548,163,072 bytes is a distinct metric. Final status: available=true, claim=null, kernel_lock_held=false, legacy_lock=null. No live review job remains.

| Evidence in fresh output | SHA256 |
|---|---|
| BUILD_RESULT.json | `291cbba17f086cc8a498a505d14b6cfca14302039f3d5ace98594232470e778f` |
| AXIOM_AUDIT.json | `b31bf51a6031feae1a6550af76eca2bed024977ed69ae76ca377198f3b339d8b` |
| V316Audit.log | `ea56bf5fc840eb7149a7d2d5de704a409032b46ff9c1dd526dbe94b60d99310d` |
| runner.log | `0f774ea365f16cca1689dbb9ae15fe0e2fe90f6268298ffd74a52b9090e63133` |

## Reviewed freeze and limits

FREEZE.json SHA256 `21713eb5703d00395d004eff4945a54294d37208a79f280f96966d356a4ef3fe`. All 30 frozen members and three scope packets matched both before the build and immediately before this review write.

| Frozen input | SHA256 |
|---|---|
| V316Sawtooth.lean | `1e0f1cb76cd5c6d5f465d5acb512157611cb15159384e40b1b184114af4504fb` |
| V316Shadow.lean | `8334cc7a35a51343cf6d54d9839226b7cb39a1355e17f6f7a4db343ad9f7b07d` |
| V316Split.lean | `8086380065ca593867d06e2c3a14aca0b7be0b9c95483087f35a01c7ccb9e445` |
| V316Equivalence.lean | `4413b8de251ca2a9cd8b670b67d0fdc89bf17e1076aa4637021a4f73f6df0c34` |
| V316Audit.lean | `aba923c48c43dcfb61577981cea5211693d6e15cb8aa042fe0785d1c80bdca51` |
| check.py | `f2cea1d64bc03d0dc4a780e0a53d7ac906702959d51365dc35a3faf0dc21f056` |
| INPUTS.json (all supplier identities) | `c2882972ddfd3963708ba525a054a921bd14b6aa4c9afed799c1f5ca5111cf5f` |

There is no unresolved mathematical supplier inside the explicit T1–T4 statements. T4 proves an equivalence, not either signed predicate for σ=±1. **V305 remains OPEN**: no signed/absolute largeShadow estimate, prime-only Rstar theorem, eventual strict cutoff unsaturation, uniform transfer, signed one-height bound, moving-height implication or RH claim follows. The accepted actual-height connection and all separate RH obligations retain their prior status.

Only this review and authorized fresh-build outputs were written, with immediate exact-path check-write gates. Frozen sources, prior validation, original corpus, canonical maps and task packet were not edited. Next action belongs to the lead: integrate this scoped verdict and preserve the small task packet/coordination state, without promoting the open arithmetic premise.
