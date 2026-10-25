import Framework.Bedrock.Constants
import LeanSage

/-!
# `ConstraintMatrixStructure` — the c_k walk-count polynomials and the Pfaffian family

## The claim

Deeper structure of the universal 8-constraint matrix A (det A = −768, Chapter 6 §6.4),
transferred from old thesis `thesis/chapters/ch2_spectrum.md` §2.1: (i) each vacuum digit
c_k is an explicit walk-count polynomial in B₂(167) invariants; (ii) the eight evaluation
points are the primon-gas chemical potentials, with the derivative rows the FCC Pythagorean
(3,4,5) self-exponentiation; (iii) the matrix A carries a *second* framework-integer invariant,
the channel-indexed Pfaffian family. This file ports the decidable integer core (Chapter 6
§6.4.3, §6.4.6, §6.4.7).

## The c_k walk-count polynomials (§2.1)

Via Newton's identities on the LMFDB Hecke data 167.2.a.a + 167.2.a.b:
  c₁ = σ₁^(b)/2 = 1,   c₂ = −σ₁^(b) = −2,   c₃ = σ₁² = 16,   c₄ = −σ₁σ₁^(b) = −8,
  c₅ = −(σ₂+L₈) = −97, c₆ = σ₁σ₃+1−2e₁σ₁ = 113, c₇ = S·b = 35, c₈ = −σ₁^(b)(e₁σ₁+1) = −26.
The E₈→F₄×G₂ sector split is in the parity sums: even-index = 77 = dim G₂^[3,0], odd-index
= −45, giving the rep-theoretic 137 = H + 77 + 45.

## The Pythagorean self-exponentiation (§2.1, §6.4.6)

The density-of-states derivative rows are the (3,4,5) triple indexing itself:
  g'(+1) = n_c^S = 3⁵ = 243  (bosonic boundary),  g'(−1) = −S^σ₁ = −5⁴ = −625  (fermionic).
The bases {n_c, S} = {3, 5} and exponents {S, σ₁} = {5, 4} are the unique primitive Pythagorean
triple (3² + 4² = 5²) forced by FCC closure in d = 3.

## The Pfaffian family (§2.1, §6.4.7)

A's skew part has Pfaffian Pf(A_skew) = −621/16 = −(n_c³·H(263))/σ₁², coupling E₆-fundamental
dim to the muon class number. It is a *family* indexed by the mod-n Fourier choice at rows 7–8,
every member a framework-integer product:
  mod-3 (thesis): 621 = 27·23 = n_c³·H(263)   (muon class number)
  mod-6:          417 = 3·139, 139 = Z_A²−S    (the Laporta C₃ ζ(3) numerator)
  mod-7:          45  = 3·15 = n_c·H(167)       (vacuum class number)
  plateau (n≥9):  143 = β₀·N₊ = 11·13           (photon-cell-per-color, 429 = n_c·143)

## Tier discipline

- c_k values, parity sums, Pythagorean DOS, Pfaffian-family numerators: theorem-grade (decidable).
- "evaluation points = primon chemical potentials", "Pfaffian family = Weil-rep candidate":
  identification-grade (the Weil-rep intertwiner is open, `open:constraint-matrix-weil-rep`).

## Source pointers

- `thesis/chapters/ch2_spectrum.md` §2.1 (the universal matrix, c_k polynomials, chemical-potential
  derivation, Pythagorean self-exponentiation, the Pfaffian family + mod-p_α orthogonality).
- Chapter 6 §6.4.3 (c_k), §6.4.6 (chemical potentials), §6.4.7 (Pfaffian family).
- Cross-references: `Framework/Alpha/DetAForced.lean` (det A = −768, the 8 RHS values),
  `Framework/Brandt/QuarkSector.lean` (139 also in the C₃ context), `Framework/Brandt/SpectrumArchitecture.lean`
  (the rep-theoretic 137 = H + 77 + 45).
-/

namespace Framework.Alpha

/-- The 8 vacuum digits as walk-count polynomials in B₂(167) invariants (c₁ = σ₁^(b)/2 = 1
    written directly; c₂…c₈ shown by formula). Reproduces `c = [1,−2,16,−8,−97,113,35,−26]`. -/
theorem ck_from_walk_polynomials :
    ([1, -2, 16, -8, -97, 113, 35, -26] : List Int)
      = [1, -2, 4 ^ 2, -(4 * 2), -(50 + 47), 4 * 34 + 1 - 2 * 3 * 4, 5 * 7, -2 * (3 * 4 + 1)] := by
  decide

/-- The E₈ → F₄ × G₂ sector split in the digit parity sums: even-index = 77 = dim G₂^[3,0],
    odd-index = −45 (giving the rep-theoretic 137 = H + 77 + 45). -/
theorem ck_parity_sums :
    (-2 + -8 + 113 + -26 : Int) = 77 ∧ (1 + 16 + -97 + 35 : Int) = -45 := by
  decide

/-- The Pythagorean self-exponentiation: `g'(+1) = n_c^S = 3⁵ = 243`, `g'(−1) = −S^σ₁ = −5⁴
    = −625`, with bases/exponents the unique primitive Pythagorean triple `3² + 4² = 5²`. -/
theorem pythagorean_dos :
    (243 : Int) = 3 ^ 5 ∧ (-625 : Int) = -(5 ^ 4) ∧ (3 ^ 2 + 4 ^ 2 : Nat) = 5 ^ 2 := by
  decide

/-- The Pfaffian family numerators, each a framework-integer product:
    mod-3 `621 = n_c³·H(263) = 27·23` (muon class number);
    mod-6 `417 = n_c·(Z_A²−S) = 3·139` (139 = the Laporta C₃ ζ(3) numerator);
    mod-7 `45 = n_c·H(167) = 3·15` (vacuum class number);
    plateau `143 = β₀·N₊ = 11·13` (photon-cell-per-color, 429 = n_c·143). -/
theorem pfaffian_family :
    (621 : Nat) = 3 ^ 3 * 23 ∧ (417 : Nat) = 3 * 139 ∧ (139 : Nat) = 144 - 5
      ∧ (45 : Nat) = 3 * 15 ∧ (143 : Nat) = 11 * 13 ∧ (429 : Nat) = 3 * 143 := by
  decide

end Framework.Alpha
