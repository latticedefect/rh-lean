# shtuka_mass_law: the mass numerator divides the cusp determinant, at every rank 8k and every prime (2026-12-14)

Tom, 2026-12-14: "put it all in the tree". The brief: one general law of the shtuka's genera, no level-by-level work
(not 167, not quaternion levels, not X₀(N)); statements for an arbitrary genus, any rank, any prime; instances only on
the shtuka's own rungs, the even unimodular genera of rank 8k.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean`, module
`Vendor.Whole.Dec14.ShtukaMassLaw.ShtukaMassLaw`, namespace `RH.ShtukaMassLaw`. It imports Mathlib and
`RH.ZetaLadder` (which brings `RH.Rank24Ladder`, `RH.ExchangeCoupling`, `RH.ShtukaFamily` and
`Definitions.Def_U64_GluedGenus`). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.ShtukaMassLaw.ShtukaMassLaw` (about 45 s, most of it the rank-32 `decide +kernel`).
`Axioms.lean` here prints the axioms of its 58 theorems into `axioms.out`: every one is within `[propext,
Classical.choice, Quot.sound]` (`aut16_weights`, `niemeierAut_pos`, `cuspGaps2_prod_dvd` use only `propext`;
`cuspGaps2_length` uses none). No `sorry`, no `axiom`, no `native_decide`. Not yet in `Vendor.lean` (the parent
session wires it). Receipt: `compute/receipts/2026-12-14_shtuka_mass_law/` (VERDICT: positive).

## Sources

* The tree, read for this module:
  * `RH.ExchangeCoupling` (`Vendor/Whole/Dec13/ExchangeCoupling/ExchangeCoupling.lean`): `autE` l.84, `autD` l.86,
    `rank16_reciprocity` l.95, `N16` l.107, `lam16` l.109, `mass_rank16` l.208, `exchange_two_691` l.216,
    `gap_dvd_691` l.220.
  * `RH.ShtukaFamily` (`Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`): `photonCount` l.155, `photonPoly` l.158,
    `Shtuka` l.181 with Kneser's count `kneser` l.185.
  * `RH.GluedGenus` (`Definitions/Def_U64_GluedGenus.lean`): `GluedGenus` l.140, `mass` l.161, `siegelMass` l.186,
    `BalancedAt` l.199, `nbr16Two` l.347, `rank16` l.360, `balancedAt_rank16_two` l.377.
  * `RH.Rank24Ladder` (`Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean`): `bracket` l.71, `deltaMode` l.83,
    `rank16Matter` l.110, `photonPoly_16_sub_rank16Matter` l.116, `sym2Mode` l.123, `ikedaMode` l.133, `modes_two`
    l.557, `siegelMass` l.643, `siegelMass_16` l.655, `siegelMass_24_num_den` l.674, `niemeier` l.780,
    `mass_eq_sum_inv_aut` l.806, `leech_row_eigen` l.853.
  * `RH.ZetaLadder` (`Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean`): `bT` l.90, `bernoulli_eq_bT` l.114, `zetaNeg`
    l.120, `breaks_primes` l.250, `siegelMass_24_num_eq_breaks` l.547.
* Mathlib (the route for the adjugate): `Matrix.adjugate_apply`, `Matrix.adjugate_transpose`,
  `Matrix.det_updateRow_add`, `Matrix.det_updateRow_smul`, `Matrix.exists_mulVec_eq_zero_iff` (a matrix with a nonzero
  kernel vector over a domain has determinant 0), `RingHom.map_adjugate`, `Finset.gcd_eq_sum_mul` (Bézout over a
  finset), `Matrix.charpoly_coeff_eq_sum_minors` and `Matrix.det_piecewise_one_eq_submatrix_det` (coefficients of
  `χ` as sums of principal minors), `Polynomial.natDegree_multiset_prod_X_sub_C_eq_card`, `Multiset.prod_map_neg`.
* Nebe–Venkov's 24 eigenvalues of `T₂` on the Niemeier genus, with Chenevier–Lannes' Arthur parameters, as tabled in
  Dummigan–Fretwell, arXiv:2003.08703v2, §3 (the PDF text the rank-24 reader downloaded, session scratchpad
  `../thesis_dig/scratch/ladder/dl/cl2003.txt` lines 408–432 (the paper: `literature/papers/2003.08703v1.pdf`); the same table as `gaps24.sage` l.3–11 there, cited
  in `intake/raw/plans_2026-12-14/rank24_ladder/NOTES.md`). Entered by hand in `nebeVenkovT2`; seven entries are
  checked against the tree's mode traces.
* No thesis text and no older thesis Lean were used. Every statement and proof is fresh.

## What it says

`L = N·I − B` is `cuspOp N B`, `g = Tr adj L` is `cuspDet N B`; `nbrZ G p` is the `p`-neighbour matrix of a glued genus
over `ℤ`; `N_k` is the numerator of `ζ(1 − k) = −B_k/k` (`RH.ZetaLadder.zetaNeg`).

| Theorem | Statement |
|---|---|
| `adjugate_col_prop` | over a domain, `A v = 0`, `v ≠ 0` ⇒ `v_{i'} adj(A)_{ij} = vᵢ adj(A)_{i'j}` (columns of `adj` ∥ any null vector); no rank hypothesis |
| `adjugate_row_prop` | `wᵀA = 0`, `w ≠ 0` ⇒ `w_{j'} adj(A)_{ij} = wⱼ adj(A)_{ij'}` (rows ∥ any left null vector) |
| `adjugate_eq_const_mul`, `trace_adjugate_eq_const_mul` | `A𝟏 = 0`, `mᵀA = 0`, `∑ uⱼmⱼ = 1` ⇒ `adj A = c·𝟏·mᵀ` with `c` in the ring, and `Tr adj A = c·∑ mᵢ` |
| `adjugate_eq_const_mul_of_field` | over a field any nonzero left null vector `m` gives `adj A = c·𝟏·mᵀ` |
| `cuspOp_mulVec`, `vecMul_cuspOp`, `cuspOp_mulVec_one`, `vecMul_cuspOp_eq_zero` | `L v = Nv − Bv`; row sums `N` ⇒ `L𝟏 = 0`; `mᵀB = Nmᵀ` ⇒ `mᵀL = 0` |
| `mulVec_eq_iff` | `Bv = λv ⇔ Lv = (N − λ)v`: the cusp gaps `N − λₐ` are `L`'s eigenvalues |
| `left_eigen_of_reciprocal` | reciprocity `mᵢBᵢⱼ = mⱼBⱼᵢ` and row sums `N` ⇒ `∑ᵢ mᵢBᵢⱼ = N mⱼ` |
| `cuspDet_eq_const_mul` | row sums `N`, `mᵀB = Nmᵀ`, `gcd mᵢ = 1` ⇒ `∃ c ∈ ℤ`, `adj L = c·𝟏·mᵀ` and `g = c·∑ mᵢ` |
| **`mass_dvd_cuspDet`**, `mass_dvd_cuspDet_of_reciprocal` | **the general theorem**: `(∑ᵢ mᵢ) ∣ Tr adj(N·I − B)`, from the left eigen equation or from reciprocity; `m` need not be positive |
| `cuspDet_fin_two` | two classes: `g = b + c` |
| `sum_powersetCard_pred`, `adjugate_self_eq_minor`, `trace_adjugate_eq_sum_minors` | `adj(M)ᵢᵢ` is the principal minor deleting `i`; `g` is the sum of the principal `(n − 1)`-minors |
| `charpoly_coeff_one` | `[X¹]χ_M = (−1)^{n−1} Tr adj M` |
| `trace_adjugate_eq_prod` | if `χ_L = X·∏ₐ(X − μₐ)` then `Tr adj L = ∏ₐ μₐ`: `g` is the product of the cusp gaps when the spectrum splits |
| `num_dvd_of_eq_mul` | `x = c·q` with `x, c ∈ ℤ` ⇒ `q.num ∣ x` |
| **`massNum_dvd_cuspDet`** | **the genus form**: classes with `|Autᵢ| > 0`, a gluing with row sums `N` and `Bᵢⱼ|Autⱼ| = Bⱼᵢ|Autᵢ|` ⇒ `(∑ 1/|Autᵢ|).num ∣ g` |
| `genus_mass_law` | on any `RH.GluedGenus` with constant row sums at `p` and `BalancedAt p`: `G.mass.num ∣ cuspDet N (nbrZ G p)` |
| **`shtuka_mass_law`** | **every rung `8k`, every prime `p`**: for `S : Shtuka k` with a reciprocal `p`-gluing, `S.G.mass.num ∣ cuspDet (photonCount (8k) p) (nbrZ S.G p)` |
| `shtuka_siegel_law` | with the hypothesis `mass = siegelMass (8k)` (Siegel's formula, cited): `(siegelMass (8k)).num ∣` the cusp determinant |
| `prod_Icc_one_eq_prod_range`, `siegelMass_eq` | the tree's two Siegel formulas agree: `RH.GluedGenus.siegelMass = RH.Rank24Ladder.siegelMass` |
| `aut16`, `aut16_pos`, `aut16_eq` | the rank-16 orders `2·696729600²`, `2¹⁵·16!` (`= RH.ExchangeCoupling.autE, autD`) |
| `aut16_weights` | `|Aut E|/gcd = 405`, `|Aut D|/gcd = 286`, `(|Aut E| + |Aut D|)/gcd = 691` |
| `mass16_eq`, `mass16_num` | `1/|Aut E| + 1/|Aut D| = siegelMass 16`, numerator 691 |
| **`rank16_mass_law`** | any integer gluing of the two classes with row sums `N` and `b·|Aut D| = c·|Aut E|` has `691 ∣ b + c`, at every `p` |
| `rank16_genus_law`, `rank16_two` | the same on `RH.GluedGenus.rank16` at any reciprocal `p`; at `p = 2`, `18225 + 12870 = 31095` with 691 from reciprocity |
| `not_dvd_one_add_sq`, `bracket_four`, `N16_sub_lam16` | `691 ∤ 1 + x²`; `[4]_x = (1 + x)(1 + x²)`; `N₁₆ − λ₁₆ = (1 + p + p² + p³)(1 + p¹¹ − τ)` for `RH.ExchangeCoupling`'s reals |
| **`rank16_ramanujan`** | if the matter eigenvalue `N₁₆(p) − (b + c)` is the `Δ` block `rank16Matter τ p` (cited), then `691 ∣ [4]_p(1 + p¹¹ − τ)`, and `691 ∣ 1 + p¹¹ − τ` whenever `691 ∤ 1 + p`: Ramanujan's congruence from reciprocity |
| `niemeierAut`, `niemeierAut_pos`, `sum_inv_niemeierAut` | the 24 orders of `RH.Rank24Ladder.niemeier`; `∑ 1/|Aut| = siegelMass 24` |
| **`niemeier_mass_law`** | any reciprocal integer gluing of the 24 classes, any `N`: `131·283·593·617·691²·3617·43867 ∣ g` and `691·N₁₂N₁₆N₁₈N₂₀N₂₂ ∣ g` |
| `shtuka24_breaks_law` | on `S : Shtuka 3` with Siegel's mass (hypothesis), `691·N₁₂N₁₆N₁₈N₂₀N₂₂ ∣ cuspDet (photonCount 24 p) (nbrZ S.G p)` at every prime |
| `nebeVenkovT2`, `cuspGaps2`, `cuspGaps2_length`, `photonCount_24_two` | the 24 cited eigenvalues; the 23 gaps `8390655 − λᵢ`; `N₂₄(2) = 8390655` |
| `nebeVenkov_tree_modes` | entries 1, 2, 3, 5, 11, 13, 24 are the tree's traces: photon, `Sym²Δ₁₁ ⊕ [21]`, `Δ₂₁[2]…`, `Δ₁₉[4]…`, `Δ₁₇[6]…`, `Δ₁₅[8]…`, `Δ₁₁[12]` |
| **`cuspGaps2_prod_dvd`**, `cuspGaps2_prod_dvd_breaks` | the rank-24 mass numerator, so `691·N₁₂ ⋯ N₂₂`, divides the product of the 23 gaps (`decide +kernel`) |
| `rank24_two_consistency` | for a reciprocal gluing with row sums `N₂₄(2)` whose `χ_L` is `X·∏(X − gapᵢ)` (cited spectrum): `g = ∏ gapᵢ`, and the law puts the numerator in it |
| `siegelMass_eq_bT` | for `4 ≤ n ≤ 102`, Siegel's mass read off the ζ ladder's table `bT` |
| `siegelMass_32_num_eq_breaks`, **`shtuka32_breaks_law`** | the rank-32 mass numerator is `3617·N₁₂N₁₆N₁₈N₂₀N₂₂N₂₄N₂₆N₂₈N₃₀`; it divides every rank-32 cusp determinant (Siegel's mass a hypothesis) |
| `exchange_eq`, `exchange_eq_mass` | `½∑ᵢ∑_{j≠i} πᵢBᵢⱼ/N = ½(1 − ∑ πᵢBᵢᵢ/N)` for `∑π = 1`; at `π = m/∑m` |
| `photonProj`, **`pow_eq_photon_add_matter`** | `P = 𝟏πᵀ`; with row sums `N`, `πᵀB = Nπᵀ`, `∑π = 1`: `B^{k+1} = N^{k+1}P + (B − NP)^{k+1}` |
| `closedWalks_eq`, `closedWalks_eq_mass`, `trace_pow_eq` | `(B^{k+1})ᵥᵥ = N^{k+1}πᵥ + ((B − NP)^{k+1})ᵥᵥ`, with `πᵥ = mᵥ/∑m` for a reciprocal gluing; `Tr B^{k+1} = N^{k+1} + Tr (B − NP)^{k+1}` |

## What this unifies

* **691 at rank 16.** `RH.ExchangeCoupling` had 691 in the gap from Ramanujan's congruence (`gap_dvd_691`) and at
  `p = 2` as an arithmetic fact (`exchange_two_691`). Here it is the mass numerator `(|Aut E| + |Aut D|)/gcd`, and it
  divides the gap of every reciprocal integer gluing, at every `p`, from reciprocity alone. Read backwards, with the
  cited identification of the matter eigenvalue, reciprocity gives Ramanujan's congruence at every `p ≢ −1 (mod 691)`.
* **The rank-24 mass primes.** `RH.Rank24Ladder.massPrimes_dvd_gaps` found each prime of the rank-24 mass numerator in
  one of five gaps at `p = 2`, one mode at a time. Here the whole numerator, with 691 squared, divides the product of
  all 23 gaps (`g`), at every `p`, for any reciprocal gluing: the mode-by-mode congruences are one law.
* **The Bernoulli breaks at every rung.** `RH.ZetaLadder` wrote the rank-24 mass numerator as the breaks
  `691·N₁₂ ⋯ N₂₂`. The law makes the mass numerator a divisor of the cusp determinant at every rung `8k`
  (`shtuka_siegel_law`), and the module spells the breaks out at rank 16 (691), 24 (`691·N₁₂ ⋯ N₂₂`) and 32
  (`3617·N₁₂ ⋯ N₃₀`).
* **The exchange.** `RH.ExchangeCoupling.coupling_eq` was the two-class exchange; `exchange_eq` is the `n`-class one.
  `pow_eq_photon_add_matter` splits the walk exactly into the photon `NᵏP` and the matter, so the photon's share of the
  closed walks at `v` is `Nᵏπᵥ` with `πᵥ` the mass weight, at every `k`, with no symmetrisation lemma needed.

## Proved, and what is cited or only an identification

Proved from Mathlib and the tree: everything in the table. The general theorem is proved in full generality (any
finite index type, any integer gluing with constant row sums, any integer left eigenvector with `gcd = 1`, no
positivity, no rank hypothesis); the genus form for any automorphism orders; the rung theorems for every `k` and every
prime; the numbers by `decide +kernel` and `norm_num`.

Cited or identified, not proved:
* **Siegel's mass formula in general**: `S.G.mass = siegelMass (8k)` is a hypothesis of `shtuka_siegel_law`,
  `shtuka24_breaks_law`, `shtuka32_breaks_law`. At rank 16 and rank 24 the tree's tables of automorphism orders add up
  to Siegel's value (`mass16_eq`, `sum_inv_niemeierAut`), so `rank16_mass_law` and `niemeier_mass_law` need no such
  hypothesis; they rest on the orders themselves (Conway–Sloane, cited in `RH.Rank24Ladder`).
* **The gluings**: that Kneser's `p`-neighbour counts form a reciprocal integer matrix with constant row sums is the
  `Shtuka` structure plus the hypothesis `BalancedAt p`; the module does not construct neighbours.
* **The rank-24 eigenvalues**: Nebe–Venkov's 24 eigenvalues of `T₂` (Chenevier–Lannes' parameters), from
  Dummigan–Fretwell's table. The Lean checks seven of them against the tree's mode traces and proves the divisibility
  of the product of the 23 gaps by computation. That this product is `Tr adj` of the actual 2-neighbour cusp operator
  is the hypothesis `hspec` of `rank24_two_consistency`; the 24 × 24 neighbour matrix is not in the tree.
* **The rank-16 matter eigenvalue**: that `N₁₆(p) − (b + c)` is the `Δ` block `rank16Matter τ(p) p` is the
  hypothesis `hmatter` of `rank16_ramanujan` (Chenevier–Lannes; `RH.Rank16Holonomy`'s `mu16`).

## Numerical check (receipt)

`compute/sage/shtuka_mass_law/shtuka_mass_law.py`, receipt `compute/receipts/2026-12-14_shtuka_mass_law/`
(VERDICT: positive). 3150 random reciprocal gluings (2 to 8 classes, positive, signed and disconnected weights) pass the
law, the structure `adj = c𝟏mᵀ` with `c ∈ ℤ`, and the `χ_L` coefficient. Two findings beyond the Lean:
* at rank 24 the primitive weights `lcm/|Autᵢ|` sum to exactly the mass numerator, and `c = g/∑m` at `p = 2` carries
  691 once more, so `691³` divides the product of the 23 gaps (observed, not proved);
* the mass numerator equals the full product `|N_{n/2}|·∏_{j<n/2}|N_{2j}|` only up to rank 32; from rank 40 the
  irregular prime 37 cancels against the denominator of `B₃₆` (then 59 and 67). The law holds at every rung regardless;
  the Lean writes the breaks out only at 16, 24 and 32, where the identity is true.

## Not done

* The limit form of the photon's share (`(Bᵏ)ᵥᵥ/Nᵏ → πᵥ`) is not stated: it needs the matter spectrum strictly inside
  `(−N, N)`, i.e. a connected and non-bipartite gluing; the exact split `pow_eq_photon_add_matter` is proved instead.
* `χ_L` is not related to `χ_B` by a Mathlib lemma at the pin (there is `charpoly_sub_scalar` but no `charpoly_neg`),
  so the split form is stated on `χ_L` directly, with `mulVec_eq_iff` for the eigenvector correspondence.
* No rung beyond 32 is written out; `siegelMass_eq_bT` reaches rank 96 for anyone who wants the numerators there.
* Not wired into `Vendor.lean`, `dag/` or `scripts/`; the parent session does that.
