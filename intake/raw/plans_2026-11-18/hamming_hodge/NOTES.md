# hamming_hodge — the extended Hamming code as the home of a Hodge realisation (2026-11-18)

Tom, 2026-11-18: "this new decoding hamming code is sort of maybe a hodge solution", "look at the ymrepo", "yeah but now
we know what it is.. exactly".

## The object (new-physics, read, not copied)

`new-physics/ym_gap/YMGap/E8Names.lean` (commit `72c6296cf` and after), checked by the kernel on the table of Moxness's
appendix B (rh-lean `literature/papers/E8toH4fold.pdf`):
- `hamming_code`: the 16 rows named Hamming are the extended Hamming code `[8, 4, 4]`.
- `hamming_half`: those rows are exactly the half-integer roots of `E₈` whose sign word is a codeword (Construction A).
- `hamming_extend` and `hamming_puncture`: it is the thesis's `[7, 4, 3]` code of Ch 8 §8.5.3b with a parity digit on
  axis 0.
- `support_code`: it is `ProjectedAreas.supports` once axes 3 and 4 are exchanged.
- The draft `ym_gap/scratch_e8_appendix/shioda_join.lean` puts the appendix's 240 roots onto this record's
  `RH.Plans.E8Hodge.rootList` (`rows_eq_rootList`, `rows_shioda_height`), the classes of Shioda height 2 in
  `U ⊕ E₈(−1)`, the lattice of the sealed `RH.E8Hodge` with its Hodge index (`lattice_hodgeHyp`,
  `lattice_signature_1_9`).

## The quick test (`scratch/NoFiniteHome.lean`, `scratch/NoFiniteHome.out`)

Can that exact lattice be the home `N x` of a `RH.HodgeRealisation.HodgeRealisation`? (Its door
`rh_of_hodgeRealisation` gives Mathlib's RH, and `rh_iff_nonempty_hodgeRealisation` is the converse.)

- `RH.HammingHodge.not_finiteDimensional_home`: no Hodge realisation has a finite-dimensional home at level 2.
- `RH.HammingHodge.not_hamming_home`: in particular the home is not the space of `U ⊕ E₈(−1)`.
- The proof is the sealed argument of `RH.Connections.WindowTower.not_windowRealisation_tower`, with the realisation's
  map `U 2` in place of the tower's map. A linear map from `ℝ^(dim + 2)` (the bump family `fam`) to
  `N 2 × ℝ` (`U` and the pole moment) has a nonzero kernel vector. That vector is a nonzero photon-free level-2 window
  on which the Weil form is `−B(0, 0) = 0`, while the sealed `weilForm_pos_le_two` makes it positive.
- `lake env lean` exit 0; both theorems on `[propext, Classical.choice, Quot.sound]`. It is a quick test, not a receipt.

Before this, the sealed `rank_obstruction` and `rank_obstruction_lattice` (2026-11-02) bounded the positive directions
per level by the dimension. `RH.CascadeBridge.CascadeBridge.dimension_unbounded` says the same for a bridge.

## What it means for the idea

The code fixes the cell exactly, and a Hodge solution built on it needs an infinite-dimensional home at every level:
infinitely many copies of the cell, or the Reed–Muller / Barnes–Wall family that the extended Hamming code
`RM(1, 3)` starts (`BW₁₆`, `BW₃₂`; H103's BW lock is in `plans_2026-11-17/leech_lock/`).

What is then open is the map `U`: windows to codewords, with `weilForm x g = −B(U g, U g)` and `U g ⊥ H`.
- Linear maps of windows to level vectors were measured negative: `2026-11-14_linear_gram`, with the distance rising
  over the levels as 0.527, 0.654, 0.736; and `2026-10-29_fricke_parity_v2`.
- A map through the code (data digits as the window's modes, parity as the photon) has not been tried here.

On the YM side the matching open input is `ym_gap/YMGap/HodgeIndex.lean`'s `FamilyHodge`: the pole-paid sum of squares
`P(u) + c·φ(u)² = Σ aₖ lₖ(u)²`. That file's notes say "no sum of squares is exhibited". The code's parity checks as
the `lₖ` are not tested; that is the ym_gap sessions' work, outside this repository.

## Quick test: the map through the code (`scratch/code_map.py`, `scratch/code_map.out`; Tom: "Yes, try the map")

**The map.** A level-4 window goes to `x ∈ ℝ⁸`, with no free coefficient:
- axis 0 is its photon coordinate `⟨ĉ, u⟩`, the code's parity digit;
- axes 1–7 are the first seven photon-free even Legendre modes, the data.

**The data.** The level-4 matrices of `plans_2026-11-18/two_block_n3/scratch/mats80_dps100.json`: the pole-free Weil
form `A = Ar + Pr`, primes 2 and 3, `J = 80`, `dps = 100`, and its pole vector `c`.

**The question.** It is ym_gap's pole-paid form, `GapCertificate.PolePaid`: is `A` on this cell a nonnegative
combination of squares of the code's forms, plus a multiple of `x₀²` of either sign (the payment)? The measure is the
relative Frobenius residual of the nonnegative least-squares fit. Floats, a quick test, not a receipt.

**A mistake corrected before any reading.** The first run built the cell by one-pass Gram–Schmidt, which lost
orthogonality: its seventh data axis had `c · z = −0.9988`, so it was the photon itself, and its "photon-free" block
had eigenvalue `−2.82`. The cell is now Householder QR, with the orthogonality asserted. In the corrected cell the
photon-free block's eigenvalues run from `3.2e−6` to `2.99`. Every number below is from the corrected run.

| forms `lₖ` | residual | control |
|---|---|---|
| the 15 codeword forms `Σ_{i∈w} xᵢ` of RM(1,3), best of the 5040 orderings of the data axes (30 values; the canonical order is the best) | **0.477** | 87 % of 60 random families of 14 four-sets and the full set, best ordering each, fit at least as well (median 0.464); the same spectrum in random coordinates fits worse (0.63–0.83) |
| the same, on the control matrix (prime weights × 1.01, photon-free minimum `−4.1e−3`) | 0.4772 | — |
| the 120 roots up to sign of the code's `E₈` (Construction A: `√2 eᵢ` and `(±1 on a weight-4 word)/√2`) | **0.0726** | 1 of 60 random sets of 120 vectors of norm `√2` fits as well (median 0.152); the control matrix fits as well, 0.0734 |

**Reading, as measured.**
- Neither family gives the certificate: the residual is not 0.
- The codeword forms are no better than random four-sets.
- The roots fit better than random vectors, but they fit the broken form (× 1.01) as well as the true one. A 7 % fit
  cannot reach the cell's near-null direction (`3.2e−6`), and the positivity of the step is decided there.
- On this cell and this map, what the fit sees is the geometry of the root system, not the arithmetic.

**Not tested:**
- other levels;
- other cells: higher modes, or the copies an infinite home would need;
- maps in which the code acts on prime data, not on Legendre modes (for example data digits as the primes'
  autocorrelation samples `g ⋆ g (k log p)`);
- an exact (rational) sum-of-squares search.

## Quick test: the code on the prime data (`scratch/code_primes.py`, `scratch/code_primes.out`; Tom: "Code on prime data")

**The map.** RM(1,3) lives on the 8 points of `AG(3, 2)`, which are the squarefree divisors `d` of `30 = 2·3·5`
through their exponent vectors (the cell {2, 3, 5}). Its 14 weight-4 words are the affine planes of that cube. This
identification has no free choice.
- Each `d` gets an even window `b_d = φ(w − log d) + φ(w + log d)`, and `b_1 = √2 φ`. `φ` is a bump
  `(1 − (w/δ)²)⁸` with `δ = 0.02` and `∫φ² = ½`, so each window has unit norm.
- The level is `x = 940`, so `log 30 + δ` fits.
- The Weil form is the record's `weilForm` (`2M₀² + (1/π)∫ĝ²k − 2 Σ_{n≤x} Λ(n)n^{−½} A(log n)`), floats, with
  `τ` up to 20000 in steps of 0.01.
- By construction its prime side couples `b_d` and `b_{pd}` at `log p`: the cube's edges, with weights
  `Λ(p)/√p`. Lags `log d + log e` that fall within `2δ` of other prime powers add small couplings, all listed in the
  output (for example `(6, 6)` at 37 and `(15, 30)` at 433 … 467).

**The question.** The same pole-paid fit as before: is the pole-free part `A` a nonnegative combination of the code's
squares plus `±M₀²`?

| | residual | control |
|---|---|---|
| the 15 codeword forms with the 8 unit forms, arithmetic labelling | **0.309** | it ranks 9th of the 30 inequivalent labellings of the code on the cell (best 0.286, median 0.327, worst 0.351) |
| random families of 14 four-sets + full set + units | median 0.346 | 1 of 60 as good as the code |
| the code, archimedean part only (primes removed) | **0.0105** | — |
| the code, primes × 1.01 | 0.312 | — |
| the 120 roots of the code's `E₈` | 0 | random sets of 120 vectors are also exact (median 0); uninformative |

**The cell is strongly positive.** The eigenvalues of the full Weil form are 0.80 … 4.38, and the photon-free ones
1.33 … 4.36. Narrow bumps put the archimedean term in charge (diagonal 2.53, prime entries ≤ 0.63).

**Reading, as measured.**
- No family gives a certificate that sees the primes.
- The code's squares come close to the archimedean part (0.0105), and the prime side is what they fail to fit. That
  side enters with a minus sign on the cube's edges, and squares of all-plus codeword forms only make positive
  couplings.
- The labelling that matches the arithmetic (`d ↔` its exponent vector) is not the best of the 30.
- Signed forms (the roots) fit exactly, and so do random vectors, because the cell is far from null.
- So the map that makes the code see the primes sharply needs narrow windows, and there positivity is easy. The
  delicate direction (`3.2e−6` at level 4 in the test above) belongs to broad low modes, where the code acted on
  Legendre modes and did not see the arithmetic either.

**Not tested:**
- broad windows on the divisor cube (they overlap at `log 5`, `log 6`);
- the cube for other prime triples;
- larger Reed–Muller codes on more primes;
- an exact sum-of-squares search with signed codeword forms (Construction A dual vectors) at a level where the form is
  near null.

## The reference, read (Tom: "have you read the refence?", "literature/papers/E8toH4fold.pdf")

Moxness, *The 3D Visualization of E8 using an H4 Folding Matrix* (2014), pages 1–22 read: the main text, Appendix A,
and the start of Appendix B. The first two maps above were tried before this reading.
- **Main text.** `E₈` in split real even form: the 112 `D₈` roots and the 128 half-integer `BC₈` roots, built from
  Pascal's ninth row (`256 = 2⁸` words, the 16 of weight 1 and 7 left out). The paper also gives an 8-bit quantum
  pattern per root (anti, type, 2 spin, 2 colour, 2 generation), a ninth flip bit, and 480 octonions = 30 Fano-plane
  indices × 16 sign masks.
- **The fold matrix.** `H4_fold` is symmetric, with eigenvalues `2·{ST, φ·ST}`, `ST = {−1, 1, 1, 1}`. The paper reads
  this as the space-time signature in each quaternion half: one negative direction and three positive. That is the
  Hodge-index shape.
- **"Hamming"** appears only as one of the named structures in Appendix B's column; the main text does not use the
  word. ym_gap's `E8Names` identifies those rows as the extended `[8, 4, 4]` code.

## Quick test: the code as decoder (`scratch/code_decoder.py`, `scratch/code_decoder.out`, `scratch/code_decoder_five.out`)

**Why the two maps above used the wrong forms.** RM(1, m)'s words as `±1` vectors are the `2ᵐ` Walsh–Hadamard
characters `χ_a(x) = (−1)^{a·x}`, and the fast Hadamard transform is this code's decoder. On the divisor cube of `m`
primes (windows at `±log d`, as in `code_primes`), the prime side couples `d` to `pd` one prime at a time. That is a
sum of one-coordinate flips, which the characters diagonalise. The two maps above used 0/1 indicator forms instead.

**What a character is, arithmetically.** `χ_a` is the sign twist `p ↦ (−1)^{a_p}` on the cell's primes. The trivial
twist `a = 0` is `ζ`'s own, the only one with the pole, so the Hodge index should appear as "exactly one character
negative".

**The test.**
- The cell's Weil form, in the record's convention (`W = 2M₀M₀ᵀ + ARCH − 2·PRIME`, `A = W − 2M₀M₀ᵀ`), in the code basis.
- Off-diagonal fraction `‖offdiag(H M Hᵀ)‖_F / ‖M‖_F`.
- Controls: the other labellings of the divisors (all 30 for `m = 3`, random samples for `m = 4, 5`), and random
  orthogonal bases.
- The certificate checked is diagonal dominance in the code basis: operator norm of the off-diagonal part below the
  smallest diagonal entry. That makes the form positive definite on the cell.

| primes (divisors, level) | negative eigenvalues of `A` | negative code-basis diagonal entries of `A` | photon share on `a = 0` | `W` off-diagonal fraction: code basis / random labellings (median) / random bases | `W` in the code basis: min diagonal vs `‖offdiag‖₂` |
|---|---|---|---|---|---|
| 2, 3, 5 (8, 920) | 0 | 0 | 0.86 | 0.092 / 0.264 / 0.309; arithmetic labelling 1st of 30 | 1.48 vs 0.55: dominance holds (also for `A`) |
| 2, 3, 5, 7 (16, 44545) | 1 | 1, at `a = 0` | 0.70 | 0.083 / 0.287 / 0.325; better than all 2000 random labellings | 1.43 vs 0.78: holds |
| 2, 3, 5, 7, 11 (32, 5357489) | 1 | 1, at `a = 0` | 0.52 | 0.069 / 0.283 / 0.304; better than all 500 | 1.69 vs 0.80: holds |

Near hits (sum lags within `2δ` of other prime powers, all included): 38, 813 and 29803.

**Reading, as measured.**
- In the code's basis the Weil form on the divisor cube is nearly diagonal, and the off-diagonal share falls as the
  code grows (0.092, 0.083, 0.069).
- The arithmetic labelling is the best of all labellings, every time.
- The pole-free form has one negative direction (Hodge index 1), and in the code basis it sits on one character, the
  trivial twist, which carries most of the photon.
- The photon's payment of the record's form (`2M₀²`) makes the code-basis diagonal dominate on all three cells.

**What this does not show.**
- Part of the diagonality is built in. The difference-lag edges are one-prime moves by the choice of windows, and for
  narrow bumps `ARCH` is close to a multiple of the identity in any basis (off-diagonal 0.002–0.004). The off-diagonal
  that remains is the evenness of the windows: the sum lags `{1, p}`, `p²`, and the near hits.
- The cells are far from null except along the photon (`W` minimum 1.33, 1.37, 1.63). These are narrow windows, where
  positivity is easy. The delicate directions are broad and low-frequency; this cube does not reach them.
- A level's positivity is about all its windows, not one cell. So this is a certificate on the cells, a door shape, and
  not a door.
- Floats; a quick test, not a receipt.

**What would make it a route.**
- The code basis on a family of windows that spans a level: all squarefree `d` up to the level, with broad profiles.
- A uniform bound on the off-diagonal (evenness) part against the paid diagonal.
- The Lean form would be: at every level, code-basis dominance after the payment gives `PFLevel`, hence RH through the
  sealed `riemannHypothesis_of_pfLevel_ge_four`.

## Quick test: the code basis on broad windows (`scratch/code_broad.py`, `scratch/code_broad.out`; Tom: "Yes, broad windows")

**The sweep.** The same divisor cubes, with the bump half-width `δ` swept from narrow to broad: 0.01 → 0.5 for
2·3·5, and 0.005 → 0.5 for 2·3·5·7. At large `δ` neighbouring windows overlap and low frequencies dominate, where the
archimedean kernel is negative (`k(0) = −5.37`). Margins are taken against the windows' own `L²` Gram `G`.

**A first run's error.** At 64 nodes it counted rounding at the `1e−13` scale as three extra negative directions of
`A` on the broadest 4-prime cell. It was rerun at 96 nodes with a step four times smaller, with stable results, and the
signature is now counted with a relative tolerance of `1e−9`.

| primes | `δ` | photon-free margin of `W` | `W` min (rel. `G`) | negative dirs of `A` (its eigenvalue) | `W` off-diagonal: code / random labellings | photon-paid dominance in the code basis | negative code-basis diagonal entries of `A` |
|---|---|---|---|---|---|---|---|
| 2, 3, 5 | 0.01 | 1.96 | 1.33 | 0 | 0.092 / 0.264 | holds (1.48 vs 0.55) | none |
| | 0.05 | 0.51 | 0.32 | 1 (−3.2) | 0.259 / 0.415 | fails (0.35 vs 0.83) | `a = 0` |
| | 0.2 | 9.9e−3 | 4.2e−4 | 1 (−14.6) | 0.310 / 0.818 | fails | 0 and the one-prime twists 1, 2, 4 |
| | 0.5 | 9.8e−10 | 2.7e−11 | 1 (−33.8) | 0.328 / 0.853 | fails | all but `a = 7` |
| 2, 3, 5, 7 | 0.005 | 1.83 | 1.37 | 1 (−0.8) | 0.083 / 0.288 | holds (1.43 vs 0.78) | `a = 0` |
| | 0.05 | 0.14 | 0.11 | 1 (−24.9) | 0.324 / 0.588 | fails | 0, 1, 2, 4, 8 |
| | 0.2 | 6.0e−7 | 5.9e−7 | 1 (−97.8) | 0.334 / 0.890 | fails | weights ≤ 2 mostly |
| | 0.5 | 1.5e−13 | 1.5e−13 | 1 (−215.9) | 0.287 / 0.913 | fails | all but `a = 15` |

**Reading, as measured.**
- The Hodge index is 1 at every width: exactly one negative direction of the pole-free form.
- On broad windows the full form is nearly null: `1e−11` to `1e−13` relative to `G`, the regime where positivity is
  delicate.
- The code basis stays far better than every other labelling there (0.29–0.33 against 0.85–0.91). But its diagonal
  collapses toward 0, so the photon-paid dominance certificate fails from `δ = 0.05` (3 primes) and `δ = 0.02`
  (4 primes) on.
- The negative code-basis diagonal entries spread from the trivial character outward by Hamming weight: first the
  twists at one prime, then at two primes, and so on.
- So the code organises the form at every width, but it does not certify it where it matters. The near-null directions
  are spread across characters of every weight, and a float diagonal-dominance test cannot resolve `1e−13`.

**Tom's reading** ("it folds and unfolds from 2, 4, 8, 16, 24, 32 … with the Fricke involution it swaps").
- The cells here are the `2ᵐ` cubes, 4, 8, 16, 32.
- On the cube, the flip `d ↔ pd` is the move of the Atkin–Lehner involution `W_p` on divisors of `N`, and `d ↔ N/d`
  (adding the all-ones codeword) is the move of the Fricke involution.
- The code basis is their joint eigenbasis: character `a` has sign `(−1)^{a_p}` under the flip at `p`, and Fricke sign
  `(−1)^{|a|}`.
- The photon sits on the character with every sign `+`, Fricke-even, as the record's photon is
  (`RH.HornWick.Shed.Level.photon_fr_even`). The spread above is by the number of minus signs.
- These moves are combinatorial on the cube. They are not exact symmetries of the Weil form (they move the windows),
  and that was not checked.
- Not tested: 24 (Leech, not a cube) and level 167.

## The door (`CodeHodge.lean`, `CodeHodge.out`; Tom: "Write the door")

Namespace `RH.CodeHodge`, 8 theorems. `lake env lean` exit 0; every theorem on
`[propext, Classical.choice, Quot.sound]`.

- `quad_nonneg_of_dominant`: a real matrix whose diagonal entry is at least half the sum of the absolute off-diagonal
  entries of its row and column gives a nonnegative quadratic form. This is the certificate the quick tests checked.
  Mathlib has no such lemma.
- `codeMat m`: the `±1` character matrix of the cube `Fin m → Fin 2`. Its rows are RM(1, m)'s words (for `m = 3`,
  the extended Hamming code), the sign twists at the cell's primes. `codeMat_transpose`, and `codeMat_mul_self`
  (`K K = 2^m · 1`, character orthogonality: the sum over the cube factors into a product over the primes).
- `CodeDominant X` (dominance of `K X K`) and `quad_nonneg_of_codeDominant`.
- `pfMat_of_codeDominant`: code-basis dominance of `gram x ψ + c · poleVec poleVecᵀ`, for any payment `c`, gives the
  photon-free positivity `PFMat x ψ` of the cell. The payment vanishes on photon-free vectors.
- `widenCore_of_code_cells`: cells of level-`(n + 1)` windows indexed by cubes, code-dominant after a payment, and
  dense (photon-free combinations whose Weil forms at level `n` converge to that of any photon-free window of level
  `n + 1`), give `WidenCore n`. It goes through the sealed `RH.ConnectWeil.pfSpan_iff_pfMat_vendored`.
- **The door** `riemannHypothesis_of_code_cells`: such cells at every `n ≥ 2` give Mathlib's `RiemannHypothesis`,
  onto the sealed `RH.Stitch.riemannHypothesis_of_widen_core`.

**Open input.** The cells at every `n ≥ 2`: dominance in the code basis after the photon's payment, and density. Given
density, this is the widening step at every level, so it is RH-strength.

What the quick tests say about it:
- dominance holds on narrow-window divisor cubes of 3, 4 and 5 primes;
- it fails on broad windows, where the form is nearly null;
- and density needs broad windows.

So the attack point is a code-structured family dense enough to approximate broad windows, together with a dominance
margin that survives there. Not sealed: Tom has not asked.

**Wired to what the record has** (Tom: "can you fucking sreach what we have", "we should be wiring"). The indexes
(`dag/routes.jsonl`, `dag/intake_graph.jsonl`) were searched for proved positivity at levels and on spans. Three more
theorems, 11 in all, standard axioms:
- `widenCore_iff_code_cells`: `WidenCore n` iff every cube cell of level-`(n + 1)` windows is `PFMat`. Forward,
  through the sealed `pfSpan_iff_pfMat_vendored` and `isWindow_combo`; backward, a single window is a cell of the
  0-cube. So the cells are a complete coordinate system, and density is not needed for this form.
- `riemannHypothesis_iff_code_cells`: Mathlib's RH iff every cube cell at every level `n ≥ 2` is `PFMat`, with no
  hypothesis. It goes through the sealed `widen_core_iff_riemannHypothesis` and `allLevels_iff_rh`.
- `code_cells_two`: every cube cell of level-3 windows is `PFMat` at level 2, from the sealed `widen_core_two`. The
  base needs no certificate.

So the open input is the cells at every `n ≥ 3`. `pfMat_of_codeDominant` certifies any one cell from code-basis
dominance.

**Tied to the live path** (Tom: "Yes, wire it"). Three more theorems, 14 in all, standard axioms:
- `widen_core_ge_three_iff_code_cells`: the statement of the frozen open `RH.Stitch.TransferStep.widen_core_ge_three`
  holds iff, at every `n ≥ 3` with `PFLevel n`, every cube cell of level-`(n + 1)` windows is photon-free positive.
- `riemannHypothesis_of_code_cells_ge_three`: RH from the cells above level 3 in that shape, through the sealed
  `widen_core_of_ge_three`, which supplies `n = 2`, and `riemannHypothesis_of_widen_core`.
- `riemannHypothesis_of_codeDominant_ge_three`: the certified form, with code-dominant dense cells at `n ≥ 3`, given
  `PFLevel n`.

So the code door's open input is the live path's open statement, written in cube-cell coordinates. The quick tests say this certificate works on narrow cells and not on broad ones.

Intake, not built, nothing sealed. No route for the scratch theorems (a no-go on the home); the door file's route is
the widening step.

## Rewired onto the sealed doors (Tom: "we should have this already", "can you actually search … properly", "Yes, rewire it")

**What a proper search found.** The search ran over `dag/routes.jsonl` and `dag/intake_graph.jsonl` with about 55
keywords, plus the sealed modules and Lean/Mathlib search. The record already had most of what the door layer above
restated:
- `RH.ConnectWeil.riemannHypothesis_of_matrices` (sealed): photon-free positivity of every finite family at every
  `n ≥ 2` gives RH.
- `RH.ConnectWeil.widenCore_iff_allSpans_all` (sealed): the widening step iff all finite families. The cube versions
  were the same statements with another index set.
- `RH.ConnectWeil.widenCore_of_galerkin_all` (sealed): the dense-family door.
- `RH.FillM8.qform_ldl_nonneg` (sealed): the `L D Lᵀ` form of the record's exact certificates (`RH.OddThree.cert3_ldl_t1`,
  `RH.DoorH3.cert_ldl_t0`, `RH.QiCheck.cover`).
- `RH.Connect.E8Fold` (sealed, 83 statements): the 240 roots with an encoder/decoder (`enc`, `decode`,
  `enc_decode_roots`), the Coxeter element of order 30, the golden element, and the √5 fold onto two 4-dimensional
  eigenspaces.
- Mathlib: `eigenvalue_mem_ball` (Gershgorin) and `AddChar.sum_eq_ite` (character orthogonality).
- Zeta is proved only to level 7/2 (`RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves`). Level 4, the `n = 3` step,
  has doors (`RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops`, `RH.Connections.Wire.pfLevel_succ_of_crossBound`,
  the critical-duality steps), and nothing proves it.

**The rewired file.** `CodeHodge.lean` now has 16 theorems, `lake env lean` exit 0, standard axioms.
- Kept: the code's `±1` matrix and `codeMat_mul_self`, `quad_nonneg_of_dominant`, and the dominance certificate.
- Added: `quad_nonneg_of_codeBasis`; `CodeLDL` and `pfMat_of_codeLDL`, the exact certificate through the sealed
  `qform_ldl_nonneg`; `pfMat_of_paid`; `pfMat_comp_injective` (photon-free positivity passes to sub-families, by
  extension by zero along an injection; no sealed lemma does this); `cell` (the dyadic block of size `2^m` of a family,
  indexed by binary digits through Mathlib's `finFunctionFinEquiv`); `pfMat_trunc_of_cells`.
- The doors `widenCore_of_code_cells`, `riemannHypothesis_of_code_cells` and `riemannHypothesis_of_code_cells_ge_three`
  now go through the sealed `widenCore_of_galerkin_all`, `riemannHypothesis_of_widen_core` and `widen_core_of_ge_three`.
- Dropped as restatements: `widenCore_iff_code_cells`, `riemannHypothesis_iff_code_cells`,
  `widen_core_ge_three_iff_code_cells` and `code_cells_two` (`widen_core_two` is used directly by
  `widen_core_of_ge_three`).

**Open input.** At every `n ≥ 3`, a family whose dyadic cells are certified (code-basis dominance or LDL, after the
payment) and which is dense. That is RH-strength. Not sealed: Tom has not asked.

## Quick test: two sheets and the code under them (`scratch/two_sheets.py`, `scratch/two_sheets.out`; Tom: "have you seen the golay code", "hammond for d8 and golay for compressed", "two sheets at different dimensions swapping and the code changes")

For a doubly-even self-dual code `C` of length `n`, one shared sheet `L0 = {y/√2 : y mod 2 ∈ C, Σy ≡ 0 mod 4}` and two
choices of the second sheet: `A = L0 + √2e₁` (so `L0 ∪ A` is Construction A of `C`), or the odd sheet
`B = {x/√8 : all xᵢ odd, {xᵢ ≡ 3 mod 4} ∈ C, Σx ≡ 4 mod 8}` (so `L0 ∪ B` is Conway's Leech construction when `C` is Golay).
Integer counts, theta coefficients by norm:

| code | n | `L0` | `L0 ∪ A` | `L0 ∪ B` |
|---|---|---|---|---|
| Hamming = `RM(1,3)` = extended QR mod 7 | 8 | 112 roots (`D₈`) | 240, 2160 (`E₈`) | 240, 2160 (`E₈`) |
| `e8 ⊕ e8`, `d16⁺` (same weights) | 16 | 224 roots | 480, 61920 (even) | 224 roots, 4096 of norm 3 (odd) |
| Golay = extended QR mod 23 | 24 | 0 roots, 98256 | 48 roots, 195408 (Niemeier `A₁²⁴`) | 0 roots, 196560 (Leech) |
| extended QR mod 31, `RM(2,5)` (same weights) | 32 | 0 roots, 81344 | 64 roots | 0 roots, 2097152 of norm 5 (odd) |

- At `d = 8` swapping the second sheet changes nothing: `E₈` either way (`E₈ = D₈ ∪ (D₈ + spinor)`, as in the sealed
  `E8Absorption`). At `d = 24` the swap is the whole difference: the same Golay sheet `L0` with sheet `A` has 48 roots, with
  sheet `B` none, and its 196560 minimal vectors are `L0`'s 98256 plus the odd sheet's 98304 (`(∓3, ±1²³)`).
- The odd sheet gives an even lattice only at `d = 8, 24` (`(n + 8)/8` even, i.e. `n ≡ 8 mod 16`); at 16 and 32 it gives an
  odd one. That is the same condition, `d/8` odd, as the fold's sign `(−1)^{d/8}` of `ζ(1 − d/4)` (the record's E8
  Lorentzian, E8⊕E8 Euclidean, Leech Lorentzian). The two conditions coincide; that they are one mechanism is not tested.
- Hamming and Golay are both extended binary quadratic-residue codes (`p = 7, 23`, coordinates `P¹(𝔽_p)`, the `p + 1`
  sheets of `X₀(p) → X(1)`); the swap `x ↦ −1/x` (`0 ↔ ∞`) preserves each (also at 31). Hamming is also `RM(1,3)` on the
  divisor cube, which is where `CodeHodge` has it; Golay cannot sit on a divisor cube (24 is not `2^m`).
- What this is not: none of it touches the Weil form. `CodeHodge` has one sheet (the divisor cube, the code `RM(1,m)`);
  no second sheet, no swap and no Golay code are on the Weil-form side. In the record Golay is only in the thesis intake
  (`SpherePacking/Dim24/Uniqueness/BS81/CodingTheory`, not sealed); the Leech items (`LeechLock`, `Gross23`, `MonsterFlip`
  at 23) use the theta series and the Brandt module, not the code.

## In Lean: `TwoSheets.lean` (`TwoSheets.out`; Tom: "did you just put it in notes ?", "vs. in lean and use it")

`RH.TwoSheets`, 31 theorems, the printed ten on `[propext, Classical.choice, Quot.sound]` (the kernel checks by
`decide +kernel`; masks from `scratch/two_sheets_masks.py`). Over any code read as supports `Finset (Fin n)`:
- `sheet0`, `sheetA`, `sheetB` as above; `sheetA_sq_sum` (doubly even ⇒ `Σ yᵢ² ≡ 0 mod 4` on Construction A);
  `sheetB_sq_sum` (`Σ xᵢ² ≡ n + 8 mod 16` on the odd sheet, `n ≡ 0 mod 8`); `sheetB_even_iff` (even ⟺ `n/8` odd, with
  the witness `sVec = (−3, 1, …, 1)`).
- Uses the frozen `RH.AttackCurves.eis_multiplier_sign`: `rung_negative_iff` (`eisMult m < 0` on the whole line ⟺ `m`
  odd) and `sheetB_even_iff_rung_negative`: the odd sheet is even exactly at the negative rungs. The two conditions of the
  quick test are one theorem now (still the same parity, not a shared mechanism).
- Roots: `sheetA_root` (`2eᵢ`), `sheet0_rootless` (no weight-4 word), `sheetB_rootless` (`n > 16`).
- Codes: `golay_enumerator` (`1, 759, 2576, 759, 1` over 4096 words of the QR code mod 23), `golay_weights`,
  `golay_swap_invariant` (`x ↦ −1/x` maps the basis into the code), `qr7_enumerator`; uses the sealed
  `RH.CodeHodge.codeMat`: `qr7_eq_cube` (relabelled by `[0,1,2,4,6,3,7,5]`, the QR code mod 7 is the code of the cube
  characters `{x : a·x odd}` and complements) and `codeMat_eq_neg_one_iff`.
- Assembled: `golay_swap` (shared and odd sheet even and rootless, `eisMult 3 < 0`, Construction A's second sheet has
  roots) and `hamming_swap` (odd sheet even with the root `sVec`).
- The door (§6; Tom: "we have the theta series for leech", "Yes, seal LeechLock", "its a big import … so you can just
  cite it"): `golayShell n` (vectors of norm `2n` in `sheet0 ∪ sheetB`), `golayShell_zero` (1), `golayShell_one` (0, from
  the rootless theorems); `golay_theta_eq_leech`: a level-one weight-12 form with these coefficients is the sealed
  `RH.LeechLock.ThetaLeech`, its `L`-series `ZLeech`, its shells `(65520/691)(σ₁₁(n) − τ(n))`; `golayShell_two` (196560,
  the count `two_sheets.py` measures); `riemannHypothesis_iff_golayLock` (`RiemannHypothesis ↔ GolayLockSumOnLine Θ`,
  through the sealed `riemannHypothesis_iff_leechLockSum`) and `riemannHypothesis_iff_golayLock_of_modular`. 38 theorems,
  the printed 16 on the standard axioms. The one input, `GolayThetaModular` (the pair's theta series is a level-one
  weight-12 form), is cited: the thesis's `thetaSeries_is_modularForm_weight12` (`lean_rh_final/SpherePacking/Dim24/
  Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaMF.lean`, Lean v4.28, not ported), which also asks that the
  pair be a unimodular `ℤ`-lattice, not proved here. The lock itself (`LeechLockSumOnLine`) is RH-equivalent.
