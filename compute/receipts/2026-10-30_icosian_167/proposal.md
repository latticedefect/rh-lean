# icosian_167 — proposal (registered 2026-10-29, before any computation; launch at the agent reset 2026-10-30 15:00)

Tom (pasted, 2026-10-29): "Instead: plan and register bit 11's first step, the Brandt matrices of the explicit level-(167)
Eichler order 𝕀 ∩ π𝕀π⁻¹ in (−1,−1)_{ℚ(√5)} (at least 465 classes; 2-neighbours with rank-8 isometry tests). Its recorded
predictions are the photon line ζ_{ℚ(√5)} with the Ward factor, and cusp eigenvalues −a − 3 at (2) (receipt 136).
Launch at the reset." Also: "Don't run the signature test" (the W-twisted form has negative index (n − S_p)/2 ≈ p/24;
counted 23: 0, 67: 2, 107: 2, 167: 2, 191: 2, 199: 4, control 103: 2; 1009: 37, 5003: 194, 20021: 792), so the
Hodge-sheet reading of 2026-10-29 is withdrawn as a closing route; `Certificates/Cert_hodge167.lean` stays as a fact.

## Object
𝕀 = the icosian ring, the maximal order of B = (−1,−1)_{ℚ(√5)} (class number one). π = an element of reduced norm 167
in the hexagonal plane ⟂ [111] for which the j = 0 cell's maximal order embeds (the other session's test: 12 such
elements, 6 with the full embedding, 2 distinct second sheets). O = 𝕀 ∩ π𝕀π⁻¹, index 167² in 𝕀: an Eichler order of
level (167) (167 inert in ℤ[φ]; LIVE_PROOF §7.2 bit 11: "not built").

## Construction (registered method)
1. Build 𝕀 explicitly (the 120 units, a ℤ[φ]-basis), π, and O = 𝕀 ∩ π𝕀π⁻¹; verify the index 167² and that O is Eichler of
   level (167) (its discriminant).
2. Enumerate the right ideal classes of O by 2-neighbours (the prime (2) of ℤ[φ], norm 4): start from O, take the
   N(2) + 1 = 5 neighbours of each class, test isometry of the rank-8 ℤ-lattices (with the trace form Tr_{ℚ(√5)/ℚ}∘nrd,
   scaled to be integral) up to the unit action; continue until closed. Expected class number ≥ 465 (from the mass formula;
   record the mass check Σ 1/|O_i^×/ℤ[φ]^×| against the formula).
3. Brandt matrices B(𝔭) for 𝔭 = (2), and the split primes of norm 11, 19, 29, 31 (and the inert (3), norm 9): entries =
   number of neighbours of class i in class j, weighted by unit indices; check the Eichler symmetry G·B(𝔭) symmetric,
   commutativity, and row sums N𝔭 + 1.

## Registered predictions (POS / NEG thresholds)
P1 (photon): the constant vector is an eigenvector of every B(𝔭) with eigenvalue N𝔭 + 1 (row sums), so the photon line's
   L-function is ζ_{ℚ(√5)}(s)ζ_{ℚ(√5)}(s − 1) up to the level-167 Ward factor. POS = exact for all computed 𝔭.
P2 (receipt 136): on the cusp part, the eigenvalues of B((2)) include −a − 3 as predicted in receipt 136. POS = present
   with the predicted multiplicity; NEG = absent.
P3 (Ramanujan, control): all cusp eigenvalues λ of B(𝔭) satisfy |λ| ≤ 2√N𝔭. Expected POS (Deligne / Blasius); a failure
   would mean a construction error, not mathematics.
P4 (Jacquet–Langlands, control): the cusp characteristic polynomials of B((2)) match the Hilbert newforms of parallel
   weight 2 and level (167) over ℚ(√5) where available (LMFDB), or are internally consistent across 𝔭 (commuting,
   simultaneous eigenvectors).

## Time and rules
Exact arithmetic (Sage over ℚ(√5) or plain integer rank-8 lattices); commit after every step on this branch; cap 2 hours;
shrink (fewer 𝔭) rather than run long. No Lean edits. Verdict line in RESULTS.md; §8 entry if NEG.

## Run notes (2026-10-30, appended after the run; the registered text above is unchanged)
- Deviation (π): the selection "π in the hexagonal plane ⟂ [111] for which the j = 0 cell's maximal order embeds" was
  not reproduced (the other session's embedding test is not in this repository). Taken instead: π = 9 − 7i + j + 6k,
  integral, pure part ⟂ (1,1,1), nrd π = 167 (the largest real part among the 24 such candidates). Every π ∈ 𝕀 of reduced
  norm 167 gives an Eichler order of level (167); they form one genus, so the class number, the weights and the Brandt
  matrices (up to relabelling the classes) do not depend on the choice.
- Not a deviation: both primes above each split norm 11, 19, 29, 31 were computed (ten B(𝔭) in all); nothing shrunk.
