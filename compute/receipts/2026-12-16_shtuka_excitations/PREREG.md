# shtuka_excitations — pre-registration (2026-12-16)

Written 2026-12-16 12:08 EST at repo commit `da81856fb08600195555ddda0ca84cf84f1d962e`, before any comparison with a
target was computed. The script `compute/sage/shtuka_excitations/shtuka_excitations.py` implements exactly this file;
anything it prints beyond this file is labelled "post hoc, not counted".

Tom, 2026-12-16: "it can't be one black hole, it's an excitation of the shtuka field ... use the stronger math now, take
the previous results as guidance, they lead us here, and see what you can do or find alpha".

## The question

The shtuka field at rank 8k is the even unimodular genus of rank 8k with its Kneser (Hecke) gluing at each prime p. The
photon is the constant eigenvector, eigenvalue `photonCount (8k) p`; the excitations are the other Hecke eigensystems; the
mass of an excitation x at p is its gap `Γ_x = N_n(p) − λ_x`. Do the lepton mass ratios or the fine-structure constant
appear in the exact excitation spectrum, with its Frobenius (Satake) data, under a small grammar fixed here?

## Targets (from the brief; CODATA 2022 / PDG 2024)

| target | value |
|---|---|
| mμ/mₑ | 206.7682830 |
| mτ/mₑ | 3477.23 |
| mτ/mμ | 16.8170 |
| α⁻¹ | 137.035999177 |

The values are the brief's, stated there as CODATA 2022 / PDG 2024. No network is used, so they are not re-checked
here (unchecked: the last digit of mμ/mₑ may be …827 in CODATA 2022; the difference is 1.5·10⁻⁹ relative, far below
every threshold used).

## Data: only what the tree has exactly (ranks 16 and 24; p = 2 and p = 3)

Rank 8 has no excitation (one class). Rank 32 has no spectrum in the tree. Primes other than 2 and 3 are not used.

Excitations `X(p)` with exact eigenvalues in the tree:
* `X(2)`, 24 excitations: rank 16, the one matter mode `Δ⊗[4] ⊕ [7] ⊕ [1]`, λ = 1800 (`RH.ExchangeCoupling.lam16_two`;
  `RH.Rank24Ladder.gaps_two`); rank 24, the 23 non-photon entries of `RH.ShtukaMassLaw.nebeVenkovT2`
  (`Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean` l.575), proved to be the spectrum of the 2-neighbour table
  `RH.ShtukaThree.nbr24TwoL` (`nv_eigen`, `charpoly_two`).
* `X(3)`, 3 excitations: rank 16, λ = 100800 (`lam16_three`; `gaps_three`); rank 24, the two modes whose trace at 3 the
  tree has as a formula in τ(3) = 252: `Sym²Δ₁₁ ⊕ [21]` (`sym2Mode`, gap 31381350400 by `gaps_three`) and `Δ₁₁[12]`
  (`deltaMode`, λ = 252·[12]₃). The other 21 rank-24 eigenvalues at 3 are not in the tree and are not used.

Photons: `N₁₆(p)`, `N₂₄(p)` = `photonPoly 16 p`, `photonPoly 24 p`.

Frobenius data of the cusp forms whose `a_w(p)` the tree has: (w, p) = (12, 2) τ(2) = −24, (12, 3) τ(3) = 252, (16, 2)
216, (18, 2) −528, (20, 2) 456, (22, 2) −288. For each: the Frobenius determinants `D⁻ = det(1 − Frob_p | ρ_f) =
1 + p^{w−1} − a` and `D⁺ = det(1 + Frob_p | ρ_f) = 1 + p^{w−1} + a`, and the Satake angle θ ∈ [0, π] with
`a = 2 p^{(w−1)/2} cos θ`.

Identified modes with a cyclotomic part (gap = `[k]_p · D⁻`, proved in the tree by `photonPoly_16_sub_rank16Matter`,
`photonPoly_24_sub_deltaMode`, `photonPoly_24_sub_ikedaMode`): rank-16 `Δ[4]` at 2 and 3 (k = 4); rank-24 `Δ₁₁[12]` at 2
and 3 (k = 12); `Δ₁₅[8]`, `Δ₁₇[6]`, `Δ₁₉[4]`, `Δ₂₁[2]` at 2 (k = 8, 6, 4, 2). Eight (mode, p).

Cross-checks (step 2; the run stops if any fails): row sums of the 2-neighbour table = 8390655; reciprocity with the
`|Aut|` weights of `RH.Rank24Ladder.niemeier`; the 24 integer eigenvectors `nvVecL`; characteristic polynomial =
∏(X − λ); trace 17924625; determinant = ∏λ; cusp determinant `Tr adj(N − B) = ∏ gaps`, divisible by the rank-24 mass
numerator 1027637932586061520960267; the seven tree-identified modes equal their `nebeVenkovT2` entries; rank 16:
eigenvalues 32895 and 1800 of `[[N − b, b], [c, N − c]]` (b = 18225, c = 12870), reciprocity `b/|Aut E| = c/|Aut D|`,
691 ∣ b + c; `gaps_three` values; τ(2), τ(3), a_w(2) recomputed from q-expansions.

## The grammar (fixed now)

Ratios of two objects are always larger over smaller (every target is > 1). Transforms: id, √, ln.

| rule | values | transforms | count |
|---|---|---|---|
| R1 same-prime gap ratio | every unordered pair of `X(p)`, `Γ_x/Γ_y`: p = 2, C(24, 2) = 276; p = 3, C(3, 2) = 3 | id, √, ln | 279 × 3 = 837 |
| R2 cross-prime gap ratio | every (x ∈ X(3), y ∈ X(2)), `Γ_x(3)` vs `Γ_y(2)`: 3 × 24 = 72 | id, √, ln | 72 × 3 = 216 |
| R3 photon over gap | `N_n(p)/Γ_x`, x ∈ X(p), its own rank n: 24 + 3 | id | 27 |
| F1 Frobenius determinant over cyclotomic factor | `D^±/[k]_p` for the 8 identified (mode, p), both signs | id | 16 |
| F2 Frobenius determinant ratio | every unordered pair of the determinants `{D^±_w(p)}` at the same p: p = 2, 10 determinants, 45 pairs; p = 3, 2 determinants, 1 pair | id, √ | 46 × 2 = 92 |
| F3 Satake angle | every unordered pair of the 6 angles, `θ_i/θ_j` (15), and `π/θ` (6) | id | 21 |

1209 values, each compared with each of the 4 targets: **4836 comparisons**. (Many values cannot reach any target, e.g.
every ln and every F3 value; they are counted anyway.)

## Hits, success, verdict

* Hit: `|v/T − 1| < 1%` (loose) and `< 0.1%` (tight); α⁻¹ also at `< 0.01%`.
* Success criterion, either of:
  * (S1) one rule (family and transform) gives mμ/mₑ and mτ/mₑ together within 0.1%: for the ratio families (R1, R2,
    F2), two values with the same denominator object e, `v(μ, e)` within 0.1% of mμ/mₑ and `v(τ, e)` within 0.1% of
    mτ/mₑ; for the one-object families (R3, F1, F3), any two values of the same rule and transform within 0.1% of the
    two targets;
  * (S2) any value within 0.01% of α⁻¹.
* VERDICT: **positive** if the criterion is met and the fraction of null draws that meet it is below 1% under both
  nulls; **inconclusive** if it is met with a null fraction ≥ 1% under either null, or if it is not met but the number of
  0.1% hits exceeds the 99th percentile of both nulls; **negative** otherwise.

## Null models (fixed seed 20261216, 20000 draws each)

* **Null A, log-uniform spectra and random Frobenius data.** Each (rank, p) block of gaps is redrawn with the same count,
  iid log-uniform on [min, max] of the true block ((24, 2): 23 gaps; (24, 3): 2 gaps); a block with one gap ((16, 2),
  (16, 3)) on [Γ/2, 2Γ]. Photons fixed. Each cusp form's angle is redrawn from Sato–Tate `(2/π) sin²θ`, and `a`, `D^±`,
  θ follow. Brackets fixed. Every rule recomputed exactly as for the data.
* **Null B, random signs and permutations of the true spectrum.** Each excitation eigenvalue `λ_x → ±λ_x` (iid, photons
  kept), each `a_w(p) → ±a_w(p)`; in F1 the brackets `[k]_p` are randomly permuted among the identified modes at the same
  prime. (The value sets of R1, R2, F2, F3 are invariant under permutations of the spectrum, so for them only the signs
  act.) Every rule recomputed.
* Reported: the expected number of chance hits for the full grammar at 1% and 0.1% (and per family and per target), its
  95th and 99th percentiles, the fraction of draws with at least the observed number of hits, and the fraction of draws
  meeting (S1), (S2).

## What was seen before this file was written (disclosure)

The brief gave 135 (rank-24 Sym² gap over rank-16 gap at p = 2) and 4435 (the same at p = 3). Reading the tree, I worked
out by hand, before writing this file: `2073/15 ≈ 138.2` (D⁻ of Δ at 2 over [4]₂: an F1 value), `8488935/31095 = 273`
(R1), `6292323/31095 ≈ 202.4` (R1), `7075840/31095 ≈ 227.6` (R2), `32553/255 ≈ 127.7` (F1), `523833/32553 ≈ 16.09`
(F2), and, outside the grammar, `√4197825/15 ≈ 136.6` and `2¹¹/15 ≈ 136.5`. None of these is within 0.1% of a target. The
grammar was written to the brief's list (gap ratios, √ and log, Frobenius data against cyclotomic factors, cross-prime
ratios, photon/gap) and was not trimmed or extended because of them; the two values outside the grammar stay outside it.
