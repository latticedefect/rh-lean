import Framework.OrbitPolynomials.QbCoreIdentities
import Framework.Brandt.WalkCountsToDeterminant

/-!
# `CharpolyFactorization` — `(T−3)·(T²+T−1)·Q_b(T) = charpoly(B₂(167))`, the
photon × golden-orbit-a × matter-orbit-b factorization, as a polynomial identity

## The claim and what it means physically

The characteristic polynomial of the 15×15 Brandt operator `B₂(167)` factors as

  `charpoly(T) = (T − 3) · (T² + T − 1) · Q_b(T)`,

a degree-`1 + 2 + 12 = 15` product — one factor for each of the three spectral sectors
that the 15 supersingular vertices split into. This is the framework's central spectral
statement: **the universe's discrete Hamiltonian has exactly three sectors, and they are
the photon, the golden orbit, and the matter polynomial.**

- `(T − 3)` — the **Eisenstein / photon eigenvalue** `λ = 3`. `B₂(167)` is 3-regular
  (every supersingular curve has exactly 3 degree-2 isogenies counted with the Eichler
  optimal-embedding weighting), so the all-ones-type Perron vector is an eigenvector with
  eigenvalue equal to the degree, `3`. This is the massless mode — the photon. (See
  `Framework/Brandt/BrandtMatrix167.lean` for the 3-regularity on the live matrix, and
  `Framework/Alpha/CavityBackbone.lean` for the photon's role in `α⁻¹ = NB₆ − b`.)
- `(T² + T − 1)` — the **golden orbit-a** factor. Its two roots are `(−1 ± √5)/2 = {1/φ, −φ}`,
  the algebraic shadows of the golden ratio. This is the source of the framework's `√5` and
  `φ` (the continuum projections of the integer charpoly — see memory
  `god-plays-with-integers-ground-axiom`: `φ`/`√2` are OUTPUTS of the integer operator, not
  inputs). Carried as `Q_a(T) = T² + T − 1` in `Framework/OrbitPolynomials/OrbitAPolynomial.lean`.
- `Q_b(T)` — the **degree-12 matter orbit-b** factor, with full `S₁₂` Galois group and all
  13 coefficients framework-named (`Framework/OrbitPolynomials/QbCoreIdentities.lean`). The
  12 matter eigenvalues of the operator. The orbit-b → F₄(26) matter bridge (memory
  `central-open-problem-orbitb-e8-state`) lives on this factor.

So the three factors are *photon (massless) + golden (the φ/√5 scale) + matter (the 12-fold
S₁₂ sector)*, and `1 + 2 + 12 = 15` is the supersingular vertex count `H(167) = 15`
(`Framework/Brandt/SupersingularCurveCount.lean`: `15 = 1 + 2 + 12`).

## The two levels of this result — and which one this file proves (honest tier)

There are two distinct statements bundled in "the charpoly factors":

**(A) The pure polynomial identity** — `(T − 3)(T² + T − 1) Q_b(T)` equals the explicit
degree-15 polynomial whose coefficients are the Faddeev–LeVerrier output of `B₂(167)`'s
walk counts. This is a `ring` identity over `ℤ`; it needs only `Q_b` and the 16 charpoly
coefficients, and **never touches Mathlib's `Matrix.charpoly`**. **This file proves (A),
theorem-grade.** The factorization is verified two ways here:
  - `charpoly_factorization` : the `ring` identity itself.
  - `flCoeffs_are_faddeevLeVerrier_charpoly` : the coefficient list IS the
    `(−1)ᵏ eₖ` transform of the proven elementary-symmetric vector
    `elemList walkCounts167 = [1,4,−17,…,−27]` (`Framework.Brandt.elem167`,
    `native_decide`). So this is not a hand-retyped polynomial that might diverge from the
    operator — it is machine-tied to the proven Faddeev–LeVerrier coefficients of the real
    15×15 matrix's walk counts (`Tr Bᵏ`).
  - `charFromFL_eq_coeffList` : the explicit polynomial `charFromFL` equals the Horner
    evaluation of that same coefficient list — binding the `ring`-friendly polynomial form
    to the list form, so all three theorems are about one object.

**(B) The matrix-level bridge** — that explicit polynomial equals `(B₂(167)).charpoly` in
the Mathlib sense. This is the genuinely heavy step: it is Newton's identities relating
`Tr(Mᵏ)` to the characteristic-polynomial coefficients
(`MvPolynomial.NewtonIdentities` + `Matrix.det_eq_sign_charpoly_coeff` + the trace–power-sum
identity), a real formalization on `Fin 15`. It is **NOT proved here** and remains
`open:fl-equals-det-bridge` (named in `Framework/Brandt/WalkCountsToDeterminant.lean`). The
commented placeholder `Framework.Brandt.CharpolyFactorization` in `Framework.lean` is
reserved for (B) — the `Matrix.charpoly` version — and is left for whoever takes the
matrix-charpoly machinery.

**Why (A) is still load-bearing without (B):** `elem167` already proves the walk counts
`pₖ = Tr(B₂(167)ᵏ)` (theorem-grade for `k ≤ 6` on the live matrix, Sage-sourced for
`k = 7…15`) run through Faddeev–LeVerrier to that exact 16-coefficient vector. (A) then shows
those coefficients factor as photon × golden × matter — i.e. **the spectrum splits into the
three sectors as a fact about the Faddeev–LeVerrier output.** The only gap (B) leaves is the
formal identification of that output with `Matrix.charpoly`; the spectral *content* (three
sectors, the eigenvalue `3`, the golden pair, the 12 matter roots) is captured here.

## Verification independent of Lean (the arithmetic, for the reader)

`(T − 3)(T² + T − 1) = T³ − 2T² − 4T + 3`. Multiplying by `Q_b` and collecting gives the
16 coefficients below (descending degree `T¹⁵ … T⁰`), each matching `(−1)ᵏ eₖ`:

  `[1, −4, −17, 78, 99, −578, −212, 2066, 10, −3778, 550, 3351, −710, −1113, 324, 27]`.

The constant term `+27 = charpoly(0) = (−1)¹⁵ · det B₂(167) = −(−27)` ties to
`det B₂(167) = −27` (`Framework.Brandt.det167_from_walkCounts`,
`Framework/Brandt/BrandtDet167.lean`). All cross-checked in Sage
`experiments/sage/ch06_alpha/03_walkcounts_to_charpoly_faddeev_leverrier.sage`.

## Source pointers

- Factorization: `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §4;
  thesis Ch 5 §5.1 / §5.3 (charpoly factorization, the three-sector split) and Appendix A.1.
- Faddeev–LeVerrier coefficients: `Framework/Brandt/WalkCountsToDeterminant.lean` (`elem167`),
  Sage script `ch06_alpha/03_walkcounts_to_charpoly_faddeev_leverrier.sage`.
- `Q_b`: `Framework/OrbitPolynomials/QbCoreIdentities.lean` (Appendix A.1 coefficient table).
- `Q_a = T² + T − 1`: `Framework/OrbitPolynomials/OrbitAPolynomial.lean`.
- Vertex split `15 = 1 + 2 + 12`: `Framework/Brandt/SupersingularCurveCount.lean`.

## Tier discipline (honest)

- `charpoly_factorization`, `charFromFL_eq_coeffList`,
  `flCoeffs_are_faddeevLeVerrier_charpoly`: **theorem-grade** (`ring` / `native_decide`,
  no axiom). They prove the polynomial identity (A) and its tie to the proven FL output.
- The identification of `charFromFL` with `Matrix.charpoly B₂(167)` (level B) is **NOT**
  asserted here: `open:fl-equals-det-bridge`.
- The physical *reading* of the three factors (photon / golden / matter) is
  **identification-grade**; each integer-coefficient fact is theorem-grade.
-/

namespace Framework.OrbitPolynomials

open Framework.Brandt (elemList walkCounts167)

/-- The 16 characteristic-polynomial coefficients of `B₂(167)`, descending degree
    `T¹⁵, T¹⁴, …, T⁰`. These are the signed elementary-symmetric functions `(−1)ᵏ eₖ` of the
    Faddeev–LeVerrier vector `elemList walkCounts167` (proven equal to the operator's walk
    counts in `Framework.Brandt.elem167`); the machine tie is
    `flCoeffs_are_faddeevLeVerrier_charpoly`. -/
def flCoeffs : List Int :=
  [1, -4, -17, 78, 99, -578, -212, 2066, 10, -3778, 550, 3351, -710, -1113, 324, 27]

/-- Horner evaluation of a coefficient list (highest degree first):
    `evalPolyInt [c₀,…,cₙ] T = ((…(c₀·T + c₁)·T + …)·T + cₙ)`. Used to bind the explicit
    polynomial `charFromFL` to the coefficient list `flCoeffs`. -/
def evalPolyInt (coeffs : List Int) (T : Int) : Int :=
  coeffs.foldl (fun acc c => acc * T + c) 0

/-- The explicit degree-15 characteristic polynomial of `B₂(167)`, written out for
    `ring`-friendly factoring. Its coefficients are exactly `flCoeffs` (proven by
    `charFromFL_eq_coeffList`), which are the Faddeev–LeVerrier output (proven by
    `flCoeffs_are_faddeevLeVerrier_charpoly`). -/
def charFromFL (T : Int) : Int :=
  T ^ 15 - 4 * T ^ 14 - 17 * T ^ 13 + 78 * T ^ 12 + 99 * T ^ 11 - 578 * T ^ 10
    - 212 * T ^ 9 + 2066 * T ^ 8 + 10 * T ^ 7 - 3778 * T ^ 6 + 550 * T ^ 5
    + 3351 * T ^ 4 - 710 * T ^ 3 - 1113 * T ^ 2 + 324 * T + 27

/-- **The factorization (level A).** `charpoly(B₂(167)) = (T − 3) · (T² + T − 1) · Q_b(T)` —
    photon (Eisenstein eigenvalue 3) × golden orbit-a (roots `{1/φ, −φ}`) × degree-12 matter
    orbit-b. A pure polynomial identity over `ℤ`, proved by `ring`; it does **not** invoke
    `Matrix.charpoly` (that bridge is `open:fl-equals-det-bridge`). The right-hand polynomial
    `charFromFL` is tied to the operator's proven Faddeev–LeVerrier coefficients by
    `flCoeffs_are_faddeevLeVerrier_charpoly` + `charFromFL_eq_coeffList`. -/
theorem charpoly_factorization (T : Int) :
    (T - 3) * (T ^ 2 + T - 1) * Qb T = charFromFL T := by
  simp only [charFromFL, Qb]
  ring

/-- The explicit polynomial `charFromFL` is the Horner evaluation of its coefficient list
    `flCoeffs` — binding the `ring`-friendly polynomial form to the list form so that
    `charpoly_factorization` and `flCoeffs_are_faddeevLeVerrier_charpoly` are about one
    object. -/
theorem charFromFL_eq_coeffList (T : Int) :
    charFromFL T = evalPolyInt flCoeffs T := by
  simp only [charFromFL, evalPolyInt, flCoeffs, List.foldl_cons, List.foldl_nil]
  ring

/-- **The coefficients ARE the Faddeev–LeVerrier output of the operator.** `flCoeffs` (as
    rationals) equals the signed elementary-symmetric transform `(−1)ᵏ eₖ` of
    `elemList walkCounts167` — the elementary-symmetric vector that `Framework.Brandt.elem167`
    proves from the walk counts `pₖ = Tr(B₂(167)ᵏ)`. So the polynomial factored in
    `charpoly_factorization` is the characteristic polynomial built from the real operator's
    walk counts, not a free-floating literal. (`native_decide` over `ℚ`, reusing the same
    Faddeev–LeVerrier recursion `elem167` evaluates.) -/
theorem flCoeffs_are_faddeevLeVerrier_charpoly :
    (List.range 16).map (fun k => (-1 : ℚ) ^ k * (elemList walkCounts167).getD k 0) =
      [1, -4, -17, 78, 99, -578, -212, 2066, 10, -3778, 550, 3351, -710, -1113, 324, 27] := by
  native_decide

end Framework.OrbitPolynomials
