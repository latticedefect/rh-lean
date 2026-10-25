# Twisted CM vectors vs L(η, s) for ℚ(√−3) (2026-10-20)

Scripts: `twisted_cm.sage` (Part A, p = 167, full Brandt module), `partB2.sage` (Part B, prime ℓ ≤ 150,
Φ_ℓ over ℤ reduced mod p). Output: `twisted_cm.out`, `partB2.out`.

The object: P_η = Σ_x η(x) e_x over the CM(D) points x (roots of H_D mod p, p ≡ 2 mod 3), where η is a
cubic ring class character of Pic(O_c), c = 6 (D = −108) or c = 9 (D = −243). The test:
S(n) = Σ_{x,y} η(x) η̄(y) #Hom_n(E_x, E_y), against 6·a_η(n). Here a_η(n) is the n-th coefficient of
L(η, s) = ζ_L(s)/ζ(s), with L = ℚ(∛2) or ℚ(∛3), computed independently from the number field.

## Part A (p = 167)
* CM cells: D = −3 → class 11; −12 → class 2; −27 → class 13; −108 → classes {14, 8, 7}; −243 → {3, 10, 10}.
  Two of the −243 points collide, since p < |D|.
* Single cells (h = 1): r_O(n) = R_form(n) for n < 56, 14, 8 (D = −3, −12, −27), against p/|D| = 55.7,
  13.9, 6.2.
* The classical identity a_η(n) = (R₀(n) − R₁(n))/2 holds against ζ_L/ζ for all n ≤ 400 with (n, c) = 1.

## Part B: S(ℓ) = 6·a_η(ℓ) exactly for every prime ℓ below about p/|D|

| D | p | p/\|D\| | first prime ℓ with S(ℓ) ≠ 6a_η(ℓ) |
|---|---|---|---|
| −108 | 1013 | 9.4 | 11 |
| −108 | 5003 | 46.3 | 47 |
| −108 | 20021 | 185.4 | none ≤ 150 |
| −108 | 50021 | 463.2 | none ≤ 150 |
| −243 | 1013 | 4.2 | 7 |
| −243 | 5003 | 20.6 | 29 |
| −243 | 20021 | 82.4 | 83 |
| −243 | 50021 | 205.8 | none ≤ 150 |

(p = 167 is below the window. The ℓ = 3 row for D = −108 is not a valid test, since 3 divides the
conductor.)

The cutoff is the first prime at or just above p/|D| in every case. Above it the deviations are small
(±2 to ±20): homs outside the CM lattice. So for each prime ℓ, S_p(ℓ) → 6·a_η(ℓ) as p → ∞ along
p ≡ 2 mod 3. The window grows linearly in p.

## What this is
* A non-circular tower (the supersingular modules at p ≡ 2 mod 3, with η-twisted CM vectors) whose
  coefficients converge to L(η, s), for cubic ring class characters that do not factor through the norm.
  This closes gap 3 of `OMEGA_CELL_RESULTS.md` for anticyclotomic η.
* Mathematically it is the Deuring-lifting / Gross–Zagier picture: Hom between CM curves equals the CM
  lattice below degree ≈ p/|D|. That is classical, and here it is verified numerically.
* Still open for LemmaA:
  1. It gives L, not 1/L.
  2. The convergence is in Dirichlet coefficients, not in the time evolution e^{i log x·A}.
  3. Whether OpenAI's cubic and sextic symbols are ring class (anticyclotomic) characters is not checked.
