# delta_step — 2026-12-14

Tom, 2026-12-14: "put the 24 to 48 delta step in the tree" (every 24 coordinates one more cusp direction `Δ` and one
more shell deleted: Leech at 24, the extremal lattices at 48; Golay at 24, QR(47) at 48).

The Lean is `Vendor/Whole/Dec14/DeltaStep/DeltaStep.lean` (`RH.DeltaStep`). This run re-derives its numbers in Sage,
independently of the Lean (Gleason's ring in `ZZ[x, y]`, Sage's `delta_qexp`, `ModularForms(1, k)` and its Victor
Miller basis, Sage's `LinearCode.weight_distribution`, PARI's `qfminim`), and reads the Lean file's own lists and
coefficient vectors to compare. Earlier runs of the idea: `2026-12-14_code_ladder` (Golay's distribution, Gleason at
24), `2026-12-14_code_descent` (the theta map to `q¹¹`, the Golay image `E₄³ − 672Δ`), `2026-12-14_prime_ladder`
(QR(47)^'s distribution and `d = 12`, by Sage). None solved the triangular system for general `m`, built the extremal
forms of weight 24 and 36, or compared the theta images of the extremal enumerators with the extremal forms.

## Proposal (written before the run)
- QUESTION: (a) in Gleason's ring `ZZ[W₈, D]`, `W₈ = x⁸ + 14x⁴y⁴ + y⁸`, `D = x⁴y⁴(x⁴ − y⁴)⁴`, is the matrix
  (`A_{4i}` of `W₈^{3(m−j)} D^j`), `i, j = 0..m`, lower unitriangular for `m = 1..8`, and what is the unique combination
  with `A₀ = 1`, `A₄ = ⋯ = A_{4m} = 0`? Do `c₀ = 1`, `c₁ = −42m` hold, is `A_{4m+4} > 0`, and do the `m = 1, 2, 3`
  coefficient vectors and `A`-lists equal the Lean's (`extC_one/two/three`, `L24`, `L48`, `L72`)? (b) Do the weight
  distributions of the Lean `golayGen`, extended QR(23) and extended QR(47) (built as the Lean `extQRGen p`) equal the
  `m = 1, 1, 2` extremal enumerators, with minimum distances 8, 8, 12? (c) With `E₄ = 1 + 240 Σ σ₃(n)qⁿ` and Sage's
  `delta_qexp`, is (`qⁱ` of `E₄^{3(m−j)} Δ^j`) lower unitriangular, what is the extremal form `1 + O(q^{m+1})` for
  `m = 1..4`, does it equal Sage's Victor Miller basis element `f₀` of weight `12m`, is `dim M_{12m} = m + 1`
  (`m = 1..10`), and do the `m = 1, 2, 3` coefficients equal the Lean's (`latExt_one/two/three`, `LT24`, `LT48`, `LT72`)?
  Is the weight-12 form `E₁₂ − (65520/691)Δ`? (d) With `θ₃(2τ)`, `θ₂(2τ)` as series in `s = q^{1/4}` to `s¹²³`: does `W₈`
  give `E₄` and `D` give `16Δ` to `q²⁹` with only powers of `q` (the Lean checks to `q¹¹`)? Are the images of the
  extremal enumerators (`m = 1, 2, 3`) the forms `Σ 16^j cⱼ E₄^{3(m−j)} Δ^j`, do they equal the Lean `LI48`, `LI72`, is
  `q¹ = 48m`, and is the Golay image minus the Leech form `48Δ`? (e) Construction A of Golay and of QR(47)^ with
  `½ x·y`: the numbers of vectors of norm 2 and 4 (PARI `qfminim`) against the `q¹`, `q²` coefficients of the images.
- HYPOTHESIS: (a) unitriangular for every `m ≤ 8`; `c = (1, −42), (1, −84, 246), (1, −126, 3015, −4398)`; `A`-lists equal
  the Lean; `c₁ = −42m`; `A_{4m+4} > 0` (759, 17296, 249849, 3217056, …). (b) Golay and QR(23)^: `1, 759, 2576, 759, 1`;
  QR(47)^: `1, 17296, 535095, 3995376, 7681680, …` (the `m = 2` list), `d = 12`. (c) unitriangular;
  `c = (1, −720), (1, −1440, 125280), (1, −2160, 965520, −27302400)`; `f₀` equal; dimensions `m + 1`; `q² = 196560`,
  `q³ = 52416000`, `q⁴ = 6218175600`; weight 12 equal. (d) `W₈ ↦ E₄`, `D ↦ 16Δ` to `q²⁹`; images equal;
  `q¹ = 48, 96, 144`; Golay − Leech `= 48Δ`. (e) `48, 195408`; `96, 4512`.
- REFUTES (stop, a Lean statement contradicted): any mismatch with a Lean list or vector in (a)–(d); a matrix not
  unitriangular in (a) or (c) (contradicts `genT_uniTri`, `latGen_uniTri`); the theta identities failing below `q¹²`
  (contradicts `theta_gen`). Not a stop: (b) failing for QR(47)^ (that identification is the receipt's, not the
  Lean's); the theta identities failing between `q¹²` and `q²⁹` (the Lean checks only to `q¹¹`; the identity itself is
  cited); (e) differing (the theta map for Construction A is cited); `A_{4m+4} ≤ 0` (Mallows–Sloane is cited).
- NODES: (none)

## Run
- command: `sage -python compute/sage/delta_step/delta_step.py > compute/receipts/2026-12-14_delta_step/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: b75b7a6776e8b610d0a1ac6d6d37ab14e1341694 (script, Lean module and this file uncommitted at the run)
- parameters: exact arithmetic over `ZZ`, `QQ`, `GF(2)`; (a) `m = 1..8`; (c) `q`-series to `q³⁰` (`PREC = 31`),
  extremal forms `m = 1..4`, dimensions `m = 1..10`, Victor Miller basis from `sage.modular.modform.vm_basis`; (d) `s`-series
  to `s¹²³`, so the theta identities are checked to `q³⁰` (the proposal said `q²⁹`; the run covers one more coefficient);
  (e) PARI `qfminim(G, 4)` on the Gram matrix `B Bᵀ/2` of Construction A (basis: Hermite normal form of the lifted code
  basis stacked on `2I`), every vector of norm ≤ 4 enumerated (one of each `±v`) and its norm recomputed.
- wall time: 12.7 s (19 s with Sage start-up)
- log: log.txt. Two runs. The first stopped at the start of (c) with an `AttributeError`: `ModularForms(1, k)` has no
  method `victor_miller_basis` in this Sage. The script was changed only there (the function is imported from
  `sage.modular.modform.vm_basis`); (a) and (b) had printed the same lines as in the second run. The second run is the log.
