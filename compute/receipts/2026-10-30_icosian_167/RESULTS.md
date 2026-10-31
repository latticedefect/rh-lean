VERDICT: POS — the level-(167) Eichler order O = 𝕀 ∩ π𝕀π⁻¹ in (−1,−1)_{ℚ(√5)} is built (index 167², reduced discriminant (167)); it has h = 466 right ideal classes, mass 2789/6 = (167²+1)/60 exactly; B(𝔭) at (2), (3) and both primes above 11, 19, 29, 31 pass row sums, Eichler symmetry and all 45 commutators; P1 POS (photon eigenvalue N𝔭+1, multiplicity 1, at all ten 𝔭), P2 POS (−a−3, i.e. y² + 5y + 5, in the cusp spectrum of B((2)) with multiplicity exactly 1, its eigenspace the base change of 167a at all ten 𝔭), P3 POS (every cusp eigenvalue real, |λ| < 2√N𝔭 strictly, rigorous root isolation), P4 POS internal (base-change factor of degree 55 = 14 + 82/2 divides every cusp charpoly; the other 410 dimensions pair under Galois); LMFDB not consulted.

Proposal: `proposal.md` (registered 2026-10-29, commit 7a1f608, before any computation; dated Run notes appended for the one
deviation, the choice of π). Every number is in `data/` (see RUN.md). Exact arithmetic throughout (ℚ, ℤ, FLINT/PARI);
the only floating-point numbers are the eigenvalue summaries, and the Ramanujan check uses real-interval root isolation.

## 1. The object
- 𝕀 = ℤ-span of the 120 icosian units (code copied from `main:compute/sage/icosian_e8/icosian_e8.sage`); an order, 120
  elements of reduced norm 1, Gram det of 2·Tr(nrd) = 625 = d(𝕀) (reduced discriminant (1), maximal).
- π = 9 − 7i + j + 6k, nrd π = 167, pure part ⟂ (1,1,1) (24 such integral candidates; the one with the largest real part
  was taken). **Deviation:** the "j = 0 cell embeds" selection of the other session was not reproduced (see the Run notes in
  `proposal.md`). It does not affect any result: every π ∈ 𝕀 with nrd π = 167 gives an Eichler order of level (167), all of
  which lie in one genus, and the class set and Brandt matrices depend only on the genus (up to relabelling the classes).
- O = 𝕀 ∩ π𝕀π⁻¹: an order containing ℤ[φ] and 167𝕀; [𝕀 : O] = 27889 = 167² (as ℤ-lattices); d(O) = 625·167⁴, so the
  reduced discriminant has norm 167², i.e. it is (167) (167 inert). Squarefree reduced discriminant at a split place ⇒
  hereditary ⇒ **Eichler of level (167)**. |O^×/ℤ[φ]^×| = 1.

## 2. Classes (2-neighbours)
- BFS from O over the 5 neighbours per class at (2): closes at **h = 466** classes (19 s, 1865 exact equivalence tests).
- Eichler weights e_i = |O_l(I_i)^×/ℤ[φ]^×|: 464 classes with e = 1, one with e = 2 (class 461), one with e = 3 (class 464).
- **Mass:** Σ 1/e_i = 464 + 1/2 + 1/3 = 2789/6; formula 2^{1−n}|ζ_F(−1)|·h_F·(N(167)+1) = (1/60)·27890 = 2789/6. **Exact.**
- So dim S₂(level (167)) over ℚ(√5) (parallel weight 2) = h − 1 = 465 (≥ 465 as registered).
- The invariant (multiset of nrd(x)/ν over x with Tr(nrd(x)/ν) ≤ 40) separates all 466 classes (every bucket a singleton);
  every identification was still confirmed by the exact test (x ∈ (J:I)_l with nrd x = ν_J/ν_I).

## 3. Brandt matrices
Computed at (2) [norm 4], (3) [9], and both primes above 11 (3+φ, 4−φ), 19 (4+φ, 5−φ), 29 (5+φ, 6−φ), 31 (5+2φ, 7−2φ):
ten matrices, nothing shrunk (2 min wall, parallel). Checks, all ten: row sums N𝔭 + 1; diag(1/e)·B(𝔭) symmetric (Eichler
symmetry e_j B_ij = e_i B_ji); all 45 pairs commute; cusp spectrum real.

## 4. Predictions
**P1 (photon) — POS.** B(𝔭)·𝟙 = (N𝔭+1)·𝟙 exactly at all ten 𝔭, and N𝔭+1 is a simple eigenvalue at each (−(N𝔭+1) does not
occur). So the photon line's Euler factors at these 𝔭 are those of ζ_{ℚ(√5)}(s)ζ_{ℚ(√5)}(s−1). Not tested: the Ward factor
at (167) itself (no B((167)) / Atkin–Lehner operator was computed; the proposal did not list (167)).

**P2 (receipt 136, −a − 3 at (2)) — POS.** With a² + a − 1 = 0, −a − 3 are the roots of y² + 5y + 5. In the cusp
charpoly of B((2)) the factor y² + 5y + 5 occurs with **multiplicity exactly 1** (eigenvalues −1.382, −3.618), the predicted
multiplicity of the base change of the golden pair 167a (A_(2) = a₂² − 4). Its 2-dimensional eigenspace V carries exactly the
167a base-change eigenvalues at every other computed prime: B(3)|V: x² + 9x + 19 (= a₃² − 6), B(11a/b)|V: x², B(19a/b)|V:
x² − 20, B(29a/b)|V: x² − 8x + 11, B(31a/b)|V: x² − 6x + 4 (`data/golden.json`, all ten match).

**P3 (Ramanujan) — POS.** Every cusp eigenvalue is real and |λ| < 2√N𝔭 strictly (interval root isolation, 200 bits). Largest
|λ|/2√N𝔭: (2) 0.999996 (λ = 3.999985), (3) 0.99807, 11: 0.99720, 19: 0.99003, 29: 0.99707, 31: 0.98716.

**P4 (Jacquet–Langlands) — POS (internal consistency + base change); LMFDB not consulted.** Beyond commutativity, the
base-change prediction from ℚ was tested at all ten 𝔭: the forms over ℚ whose base change has level (167) are the 14 of
S₂(Γ₀(167)) and the 82 of S₂^new(835, χ₅) (in conjugate pairs f, f⊗χ₅ = f̄, so 41 base changes); predicted factor
∏(x − (a_ℓ² − 2ℓ)) · ∏_pairs(x − (a_ℓ² + 2ℓ)) at inert ℓ = 2, 3, ∏(x − a_p) at split 𝔭 | p. This degree-55 polynomial
**divides the cusp charpoly at every one of the ten 𝔭**; the remaining 410 dimensions are a perfect square at the inert (2),
(3) and charpoly B(𝔭) = charpoly B(σ𝔭) at 11, 19, 29, 31, as Galois pairs g ≠ g^σ of non-base-change forms require.

## 5. The B((2)) spectrum
Photon 5 (simple). Cusp: 465 real eigenvalues in [−3.99534, 3.99999], 260 distinct (to 4 dp). Cusp charpoly over ℚ:
(x + 2)² · (x² + 5x + 5) · f₁₂ · f₄₁ · f₉₃² · f₁₁₁², with f₁₂ = the base change of 167b (charpoly of T₂² − 4 on 167b),
f₄₁ = the χ₅ base changes, and f₉₃², f₁₁₁², (x + 2)² the non-base-change Galois pairs (at split 𝔭 they become irreducible
of degree 186, 222 and a quadratic: x² + 8x + 11 at 3+φ, x² + x − 11 at 4+φ). Rational cusp eigenvalue: −2 only
(multiplicity 2). Ramanujan: max |λ| = 3.9999854 < 4.

## What this does and does not show
The registered object is built and checked: the first Brandt / Hecke data for a level-(167) Eichler order over ℚ(√5), with
the receipt-136 eigenvalue present exactly once and identified as the base change of the golden pair. Everything found is
what Jacquet–Langlands and base change predict; no prediction failed and no new mathematics is claimed. Open: the Ward
factor at (167) (needs the Atkin–Lehner / B((167)) operator), and an external (LMFDB) comparison.
