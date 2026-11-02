# Flips LEDGER: the AHK deformation principle for the photon-free Weil form (2026-11-01)

Files (this folder):
* `Flips.lean`: 635 lines, namespace `RH.Flips`.
  - 0 `sorry`, 0 errors, 0 warnings.
  - Imports `Mathlib`, `Vendor.Nov01.ConnectWeil` and the sealed theorems `Thm_RH_Stitch_B2_photonFree_le_two`,
    `Thm_RH_ConnectWeil_{pfSpan_iff_pfMat, pfSpan_iff_index_le_one, gram_succ, widenCore_iff_allSpans_all}`.
  - Compile with `lake env lean intake/raw/plans_2026-11-01/flips/Flips.lean` (about 5 s at the pin).
* `FLIPS_NOTES.md`: the translation table, answers to the brief, strength analysis, why AHK's hard Lefschetz does not
  transfer, the hard-Lefschetz candidates, de Bruijn–Newman, and what is not done.

Checks:
* The forbidden-pattern regex of `scripts/forbidden-scan.sh`, plus `\bsorry\b`, has no hit in `Flips.lean`.
* `#print axioms` was run on all 43 theorems from a scratch copy in `.lake/flips_scratch/` (deleted afterwards), with
  `lake env lean`. Every one depends on `[propext, Classical.choice, Quot.sound]`.
* No `lake build` was run. Nothing was installed or committed, and no branch was switched. Writes were made only in this
  folder and in the deleted `.lake/` scratch.

## Verdict in one line
The flip principle is proved: a continuous path, semidefinite at the start and non-degenerate on `c^⊥` throughout, is
definite throughout. It is transferred to the sealed Gram matrices along the dilation path from level 2, and gives
`PFMat n φ` / `WidenCore n`. **The non-degeneracy hypothesis is not weaker than RH**:
* along one path it is equivalent to definiteness (`pdOn_path_iff`);
* over all spans it is definiteness (`psdOn_of_anisotropic`);
* on a canonical chain it is equivalent to RH, classically.

AHK's source of non-degeneracy (an orthogonal flip decomposition with induction on dimension) has no window analogue.

## Proved (all `[propext, Classical.choice, Quot.sound]`)

### Abstract (Mathlib only)
| name | statement (short) |
|---|---|
| `PSDOn`, `PDOn`, `NondegOn` (defs) | `A` semidefinite / definite / zero radical on `c^⊥` |
| `bilin_symm`, `quad_expand` | symmetry of `u·Aw`; expansion of `(w+su)·A(w+su)` |
| `radical_of_psdOn` | semidefinite with `w·Aw = 0` ⟹ `w` in the radical on `c^⊥` |
| `pdOn_of_psdOn_nondegOn`, `nondegOn_of_pdOn`, `psdOn_of_pdOn` | semidefinite + non-degenerate = definite |
| `proj`, `comp` (defs), `dot_self_pos`, `c_dot_proj`, `proj_of_perp`, `comp_of_perp`, `proj_smul`, `comp_smul`, `comp_nonneg`, `comp_pos`, `comp_eq_zero` | the compressed form `(Pv)·A(Pv) + (c·v)²/(c·c)` on the whole space |
| `sInf_image_eq_of_isMinOn`, `comp_continuous` | helpers: the min equals the sInf; joint continuity of the compression |
| **`exists_threshold`** | continuous `A t` (symmetric), `c t ≠ 0` on `[a,b]`; definite at `a`, not semidefinite at `b` ⟹ `∃ t*`, semidefinite AND degenerate |
| **`pdOn_of_path`** | the flip principle: semidefinite at `a` + non-degenerate on `[a,b]` ⟹ definite on `[a,b]` |
| **`pdOn_path_iff`** | definite on `[a,b]` ⟺ semidefinite at `a` ∧ non-degenerate on `[a,b]` |
| **`psdOn_of_anisotropic`** | no isotropic vector in `c^⊥` + one positive vector ⟹ semidefinite |
| **`nondegOn_of_det_ne_zero`** | `det A ≠ 0`, `A x₀ = c`, `c·x₀ ≠ 0` ⟹ non-degenerate on `c^⊥` |
| `pos_of_ne_zero_path`, **`realRooted_of_no_collision`** | a non-vanishing continuous function keeps its sign; a quadratic family with no double root stays real-rooted |

### Windows (sealed imports)
| name | statement (short) |
|---|---|
| `dilate`, `σ`, `dilFam`, `pathGram`, `pathPole`, `undilate` (defs) | `g(·/s)`; `σ t = log t / log 2`; the dilated family; `A₀(t) = gram t φ^t`; `c(t) = poleVec φ^t`; the level-2 preimage |
| `dilate_one`, `dilate_dilate_inv`, `σ_two`, `σ_pos`, `log_eq_σ_mul` | bookkeeping |
| `isWindow_dilate`, `isWindow_dilFam`, `isWindow_undilate`, `dilFam_two`, `dilFam_undilate` | dilation maps level-2 windows to level-`t` windows; every level-`b` family is the end of a path |
| `pfMat_iff_psdOn` | `PFMat x φ ↔ PSDOn (gram x φ) (poleVec φ)` (definitional) |
| `pfMat_two` | `PFMat 2 ψ` for level-2 families (sealed `photonFree_le_two`, `pfSpan_iff_pfMat`) |
| `DilationContinuous`, `NondegAlong` (defs) | the analytic input; the remaining hypothesis |
| **`pdOn_of_dilation`** | level-2 `ψ`, `DilationContinuous ψ b`, `NondegAlong ψ b` ⟹ definite on `c(t)^⊥` for all `t ∈ [2,b]` |
| `pfSpan_of_dilation`, **`index_le_one_of_dilation`** | at the end: `PFSpan b φ^b`; with `x₀`, `R < 0`: index one (sealed `pfSpan_iff_index_le_one`) |
| **`pfMat_of_nondeg_dilation`** | any level-`(n+1)` family `φ` with continuous non-degenerate path ⟹ `PFMat n φ` (sealed `pfMat_succ_iff`) |
| **`widenCore_of_dilation_galerkin`** | canonical level-2 sequence `ψ k`: continuity + non-degeneracy for every truncation + density ⟹ `WidenCore n` (sealed `widenCore_of_galerkin_all`) |
| **`exists_degenerate_of_not_pfMat`** | `¬ PFMat n φ` (with continuity and nonzero photon) ⟹ a support `t* ∈ [2, n+1]` with a semidefinite degenerate photon-free form |
| `nondegAlong_of_det` | `det A₀(t) ≠ 0` and `R(t) ≠ 0` along the path ⟹ `NondegAlong` |

## Exact remaining hypotheses (not asserted)
1. `DilationContinuous ψ b := ContinuousOn (pathGram ψ) (Icc 2 b) ∧ ContinuousOn (pathPole ψ) (Icc 2 b)`. This is
   analytic and not RH-strength. Plan: dominated convergence, plus the endpoint vanishing `crossAutocorr_endpoint_zero`
   at each prime power.
2. **`NondegAlong ψ b := ∀ t ∈ Icc 2 b, pathPole ψ t ≠ 0 ∧ NondegOn (pathGram ψ t) (pathPole ψ t)`**, where
   `NondegOn A c := ∀ w, c ⬝ᵥ w = 0 → (∀ u, c ⬝ᵥ u = 0 → u ⬝ᵥ (A *ᵥ w) = 0) → w = 0`. Sufficient: `det A₀(t) ≠ 0` and
   `R(t) ≠ 0`.
   - Strength: along one path, equivalent to definiteness (`pdOn_path_iff`).
   - Over every family: unsatisfiable, since dependent families are degenerate. Over every span it would be definiteness
     (`psdOn_of_anisotropic`).
   - Over one canonical chain: equivalent to RH, given (1), density, and the classical strictness `W > 0` under RH.
3. For the global statement only: the Galerkin density `hdense` of `widenCore_of_dilation_galerkin`, as in the sealed
   `widenCore_of_galerkin_all`.
