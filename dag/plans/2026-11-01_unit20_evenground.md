> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 20 — a simple, even ground state and the photon split (2026-11-01; Tom: "attack it", "push the math further there are more hidden connections here", "lets stay focused on the integration")

**One pass, statements and solutions together.** Tom's standing instructions for statements proved verbatim from compiled
sources: frozen and sealed in one pass, no blind read-back, no stop for Gate A ("just jam it in there", "why the fucking
readback"). Branch `node/unit20-evenground` from main 5ee6789f.

## 1. Sources

Both from intake commit 5ee6789, written for this unit and compiled at the pin; Mathlib only, no rh-lean imports; each a whole
file, no preamble, no source patches:
* `intake/raw/plans_2026-11-01/evenground/EvenGround.lean` → module `Plans.Nov01.EvenGround` (namespace `RH.Thesis.EvenGround`).
* `intake/raw/plans_2026-11-01/evenground/PhotonSplit.lean` → module `Plans.Nov01.PhotonSplit` (namespace `RH.Thesis.PhotonSplit`).

The argument:
1. **EvenGround** (finite Perron–Frobenius). For a real symmetric `A` with `A i j ≤ 0` off the diagonal and λ a lower bound of
   its Rayleigh quotient: `⟨|v|, A|v|⟩ ≤ ⟨v, Av⟩`, so `|v|` of a minimiser is a minimiser; a minimiser is an eigenvector
   (first-variation argument, `minimiser_orth` → `minimiser_eigen`); for an involution σ with `A (σ i) (σ j) = A i j`,
   `|v| + |v| ∘ σ` is a non-negative, σ-even minimiser. If the off-diagonal graph is connected (every nonempty proper S has
   `i ∈ S`, `j ∉ S`, `A i j < 0`) a non-negative minimiser is strictly positive (its zero set would have a row with a strictly
   negative sum), and any second minimiser `v − c u`, vanishing at one index, would give a non-negative minimiser with a zero:
   the ground state is simple. Together: `simple_even_ground`.
2. **PhotonSplit.** For `x₀` with `A₀ x₀ = c` and `R = ⟨c, x₀⟩`, the decomposition `v = α x₀ + w` with `w ⟂ c` diagonalises
   `Q_t(v) = ⟨v, A₀ v⟩ + t ⟨c, v⟩²`: `Q_t(α x₀ + w) = α² R (1 + tR) + ⟨w, A₀ w⟩` (`photon_split`). Hence, for `R ≠ 0`,
   `Q_t ≥ 0` iff photon-free positivity (`⟨w, A₀ w⟩ ≥ 0` on `c⊥`, the shape of the hub's `PhotonFreePositivity`) and
   `R (1 + tR) ≥ 0` (`nonneg_iff_photonFree_and_resolvent`).

Why these, read with receipt `compute/receipts/2026-11-01_parity_gap/` (verdict MIXED; 2 bases × 186 runs = 372): the
archimedean-plus-prime part `A₀` of the Weil form has exactly one negative even eigenvalue for every x ≥ 1.5 and none in the
odd sector — one even ghost, with eigenvector ≈ `cosh(w/2)` (cosine with c 0.983 → 0.9992); the pole term `+2|cosh⟩⟨cosh|`
is its counterterm; and by the determinant lemma even-sector positivity is exactly `1 + 2R₊ ≤ 0`, i.e.
`⟨cosh, A₀⁻¹ cosh⟩ ≤ −½` (R₊ → −½ from the right side). Weinstein–Aronszajn sign agreement 372/372; determinant lemma 180/180
per basis where its hypothesis holds; secular zeros match the eigenvalues to rel ≤ 7e−113. `photon_split` is the exact finite
identity behind that reading, with `t = 2`; `simple_even_ground` is the Perron–Frobenius half (the off-diagonal kernels of the
archimedean and prime parts are non-positive, with the reflection `w ↦ −w`). Not proved here: that the Weil form itself
satisfies the hypotheses (the rank-one pole term breaks the Z-matrix shape) and the passage from finite truncations.

## 2. Nodes (11), no definitions

Every theorem of both files is a node (no inline helpers, no J1 promotions needed):
* `RH.Thesis.EvenGround`: `quadForm_abs_le`, `quadForm_reflect`, `minimiser_orth`, `minimiser_eigen`, `abs_minimiser`,
  `exists_even_nonneg_ground`, `ground_pos`, `ground_simple`, `simple_even_ground`.
* `RH.Thesis.PhotonSplit`: `photon_split`, `nonneg_iff_photonFree_and_resolvent`.

The section variable `[DecidableEq n]` of EvenGround is auto-included in every EvenGround statement (as in the source; Lean
warns it is unused in `quadForm_reflect` and `minimiser_orth`); the stubs carry the same `variable` line, so the frozen types
equal the source types.

## 3. Pipeline

* `scripts/pipeline/units/unit20.json` (source kind plan, `scoped_context`); layout, compile, Stage 1, used-modules pass and
  Stage 2 in the scratchpad exactly as unit 19 (both modules compile: 0 errors; 4 linter warnings in EvenGround).
* `stubs_plan.py --units unit20` wrote the eleven stubs (unchanged script; targeted Mathlib imports from the used-modules pass).
* `vendor.py unit20` (unchanged) wrote `Vendor/Nov01/EvenGround.lean` and `Vendor/Nov01/PhotonSplit.lean` (no frozen
  declarations to remove; they keep the sources' `import Mathlib`, as `Vendor/Oct31/FLTQuat.lean` does), the eleven one-line
  solutions and the closing lines.

## 4. Checks

Axioms of all eleven sealed statements: `[propext, Classical.choice, Quot.sound]`. statements.lock 716; roots; ledger 11 node
rows (stage verified); nodes.yaml 11 entries; blueprint chapter "A simple, even ground state and the photon split
(2026-11-01)" (11 `\inputleannode`). `lake build`: "Build completed successfully (11191 jobs)"; `lake build Vendor Definitions
Theorems`: ok (11492 jobs); forbidden-scan clean; lock-check ok; receipts-index 50 runs (INDEX unchanged); blueprint built and
declarations checked; `lake build FinalCheck` fails as expected:
`'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`. Open count unchanged.
