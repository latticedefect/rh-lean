# leech_lattice — 2026-12-14

Tom, 2026-12-14: "copy it from sphere packing"; "the golay code would be linked to our proof though". The Leech lattice
of the math.inc Sphere-Packing-Lean corpus is ported into the tree (`Vendor/Whole/Dec14/LeechLattice/SP/`, under
`SPPort`) and tied to the tree's Golay code in `Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean` (`RH.LeechLattice`).
This run computes, from the same integer generator matrix `leechGeneratorMatrixInt` (`M`, read from the ported
`SP/Dim24/LeechLattice/Defs.lean`) and the tree's `golayGen` (read from `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`),
the lattice invariants and the certificates the Lean tie checks with `decide +kernel`.

## Proposal (written before the run)
- QUESTION: Is `Λ = span_ℤ(rows of M)/√8` even unimodular of rank 24 with minimum norm 4 and 196560 minimal vectors, and
  isometric to a Leech lattice built independently in Sage? Is the code read off its all-even vectors, `x/2 mod 2`, the
  tree's Golay code `rowCode golayGen` after one coordinate permutation σ, and is the even part of `√8 Λ` exactly
  `2 · {y ∈ constrA (golayGen ∘ σ) : Σ y ≡ 0 mod 4}`?
- HYPOTHESIS: `M Mᵀ = 8 G` with `G` integral, even, `det G = 1`; `min G = 4` with 196560 vectors of norm 4 and none of
  norm 2; `G` is isometric (PARI `qfisom`) to the Gram matrix of Conway's construction of the Leech lattice from Sage's own
  extended Golay code (`codes.GolayCode(GF(2))`); the code is a `[24, 12, 8]` code permutation equivalent to
  `rowCode golayGen` (Sage `is_permutation_equivalent`), with weight distribution 1, 759, 2576, 759, 1; the mod-4 kernel
  of `N = 8 M⁻¹` (`2y ∈ √8 Λ` iff `4 ∣ y N`) has the same column span mod 4 as `P = [2 G'ᵀ | 𝟙]` (`G' = golayGen ∘ σ`),
  certified by integer matrices `A, K, B, K'` with `N = P A + 4K`, `P = N B + 4K'`.
- REFUTES: `det G ≠ 1`, an odd diagonal entry, a vector of norm 2, a minimal count other than 196560, `qfisom` failing,
  the code not equivalent to Golay, or no integer certificate (then the even part is not `2 · {…}` and the Lean statement
  would be false).
- NODES: (none)

## Run
- command: `sage -python compute/sage/leech_lattice/leech_lattice.py > compute/receipts/2026-12-14_leech_lattice/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04), PARI through `sage.libs.pari`
- machine: Darwin arm64
- repo commit: 727d4a2b77997e285d0a3aec38c96d724f821703 (script, Lean modules and this folder uncommitted at the run)
- inputs: `leechGeneratorMatrixInt` parsed from `Vendor/Whole/Dec14/LeechLattice/SP/Dim24/LeechLattice/Defs.lean`,
  `golayGen` parsed from `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean` (no hand-typed matrices)
- parameters: PARI `qfminim(G, 2)` and `qfminim(G, 4)` (all vectors), `qfisom(G_sage, G)`; Sage
  `LinearCode.is_permutation_equivalent(..., algorithm="verbose")`; certificates by `solve_right` over `Integers(4)`,
  checked exactly over `ZZ`; a random control of the even-part statement on 22000 vectors (seed 14)
- wall time: 37 s
- log: `log.txt`. Lean literals (σ, `golayLeech`, `N`, the certificates `A, K, B, K'`, `G`, `G⁻¹`, `U`):
  `lean_literals.txt`, pasted into `Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean` by a generator and re-checked
  there with `decide +kernel`. The script was run three times. The first run doubled PARI's count (the script
  printed `2 × 196560`; `qfminim`'s first entry already counts `v` and `−v`) and crashed in the shape block (it had
  asked PARI for no vectors); both were fixed in the script. The second run printed a wrong column count (24, a
  printout bug); the third fixed that printout and is `log.txt`. σ, the certificates and the literals are identical across the runs.
