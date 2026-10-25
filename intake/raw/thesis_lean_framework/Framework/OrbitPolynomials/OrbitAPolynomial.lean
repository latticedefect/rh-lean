/-!
# `OrbitAPolynomial` — the orbit-a polynomial `T² + T − 1`

## The claim

The orbit-a factor of `charpoly(B₂(167))` is the degree-2 polynomial

  `Q_a(T) = T² + T − 1`

with integer evaluations at small T:

  - `Q_a(−1) = (−1)² + (−1) − 1 = −1`
  - `Q_a(0) = 0² + 0 − 1 = −1`
  - `Q_a(1) = 1² + 1 − 1 = 1`
  - `Q_a(2) = 2² + 2 − 1 = 5`

Its two roots are `1/φ` and `−φ` (where `φ = (1 + √5)/2` is the golden
ratio), forming the **Elser-Sloane quasicrystal inflation** eigenvalues.
The roots lie in `ℚ(√5)`, so the orbit-a sector is the **golden / Elser-
Sloane projection** of E₈ over `ℚ(√5)` — algebraically disjoint from the
orbit-b matter sector (which lives over `ℚ(√−167) + wild`).

## Why this matters for the framework

`charpoly(B₂(167)) = (T − 3) · (T² + T − 1) · Q_b(T)` — the orbit-a factor
is the **golden / quasicrystal-inflation** sector, the framework's
arithmetic seat for the golden ratio φ. The presence of this factor IS
the framework's discriminator between 167 and the degenerate Heegner
predecessor 163: at p = 163, the Brandt charpoly has NO `T² + T − 1`
factor (no √5, no EM shear, no α). At p = 167, this factor is present —
condition 3 of the six-condition forcing for 167 (see
`fresh_start/51` §3 and memory `why-167-not-163-transition`).

The two orbit-a eigenvalues `{1/φ, −φ}` carry FIVE simultaneous readings:

1. **Golden inflation symmetry** of the Elser-Sloane projection (E₈ →
   H₄ ⊕ φH₄ over `ℚ(√5)`).
2. **Quasicrystal inflation factor** in the cut-and-project construction.
3. **First φ-conjugate E₈ exponent** `(m_1, m_29) = (1, 29)` lifts to
   `(1, −φ)` after the golden projection (Galois conjugate).
4. **Mass-tower base for leptons**: `m = m_e · φⁿ` uses this φ; n is fixed
   by framework integers (`n_e = 0`, `n_μ = 144/13`, `n_τ = 305/18`).
5. **Koide modulation factor** `√(6K − 2) = √2` of the lepton mass triple
   K = 2/3 sits on the same orbit-a / golden algebra (memory
   `koide-equals-hashimoto-equals-spin-half` for the cross-reading).

## Bug-fix discipline (this file enforces a correction)

A prior session conflated `Q_b(−1) = 1` (frustration conservation, the
orbit-b polynomial evaluated at T = −1) with `Q_a(−1)`. The actual orbit-a
evaluation at T = −1 is:

  `Q_a(−1) = (−1)² + (−1) − 1 = 1 − 1 − 1 = −1`

NOT 1. The two polynomials are different objects with different
evaluations at the same point; the bug was confusing them. Per AGENT_NOTES
("What I previously got wrong" #2, 2026-05-27): *"Lean caught it, reduced
to `(-1) = 1 → False`. Actual: Q_a(-1) = -1; Q_b(-1) = 1."* This file
captures the correct orbit-a values; `Framework/OrbitPolynomials/QbCoreIdentities.lean`
captures the orbit-b values.

## Tier discipline

- Integer evaluations of T² + T − 1 at specific T: **theorem-grade**
  (trivially decidable; this file's `by decide` proofs).
- Roots of T² + T − 1 are `{1/φ, −φ}` (irrational, in `ℚ(√5)`): **theorem-grade**
  via the quadratic formula; not captured here as the roots involve √5
  and would need `Real` or `Polynomial`-over-extension-field machinery.
- "This polynomial IS the orbit-a factor of `charpoly(B₂(167))`":
  **theorem-grade** (computation on the specific 15×15 matrix);
  Sage-verified; full Lean port pending Brandt-module infrastructure.
- "The orbit-a sector IS the Elser-Sloane / golden / quasicrystal projection":
  **identification-grade** for the cross-framework reading; theorem-grade
  for the individual algebraic facts.

## Source pointers

- `thesis/chapters/appendix_a_orbitb.md` (the orbit-b appendix also covers
  the orbit-a polynomial context).
- `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §4
  (the three spectral sectors): orbit-a is the golden sector at
  `T² + T − 1` with eigenvalues `{1/φ, −φ}`.
- Master brief `thesis_final/scratch/_global/fresh_start_51_spine_brief.md`
  §4 (the three spectral sectors).
- Memory `why-167-not-163-transition` for the golden-sector forcing condition.
- AGENT_NOTES.md "What I previously got wrong" #2 — the Q_a vs Q_b bug.

## Open follow-up

- `Framework/OrbitPolynomials/OrbitARootsGolden.lean` — the roots
  `{1/φ, −φ}` and the Galois conjugacy via `ℚ(√5)`; needs Polynomial over
  an extension field or Real arithmetic.
- `Framework/OrbitPolynomials/CharpolyFactorization.lean` — the full
  factorization `(T − 3) · (T² + T − 1) · Q_b(T)` for B₂(167); needs the
  matrix-level charpoly machinery.
-/

namespace Framework.OrbitPolynomials

/-- The orbit-a polynomial `Q_a(T) = T² + T − 1`.

    Evaluates to its golden roots `{1/φ, −φ}` over `ℚ(√5)` (irrational,
    not captured here); integer evaluations at small T are this file's
    theorem-grade content. -/
def Qa (T : Int) : Int := T^2 + T - 1

/-- `Q_a(−1) = −1` — orbit-a polynomial at T = −1 (NOT 1; that's the
    orbit-b evaluation in `QbCoreIdentities.lean`). Captures the correction
    from AGENT_NOTES "What I previously got wrong" #2. -/
theorem qa_at_neg_one : Qa (-1) = -1 := by decide

/-- `Q_a(0) = −1` — the constant term of the orbit-a polynomial. -/
theorem qa_at_zero : Qa 0 = -1 := by decide

/-- `Q_a(1) = 1` — orbit-a polynomial at T = 1, equals the value of the
    Fibonacci recursion T² = T + 1 (which `T² + T − 1` becomes at T = 1
    where `1 + 1 − 1 = 1`). -/
theorem qa_at_one : Qa 1 = 1 := by decide

/-- `Q_a(2) = 5` — the golden discriminant. The discriminant of
    `Q_a(T) = T² + T − 1` is `1² − 4·1·(−1) = 5`, and `Q_a(2) = 4 + 2 − 1
    = 5` is the matching evaluation that returns the discriminant value. -/
theorem qa_at_two : Qa 2 = 5 := by decide

end Framework.OrbitPolynomials
