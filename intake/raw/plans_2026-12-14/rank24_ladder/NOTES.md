# rank24_ladder: the shtuka's rung at rank 24 (the Niemeier genus), and the 691 pattern extended (2026-12-14)

Tom, 2026-12-14: "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean`, module
`Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder`, namespace `RH.Rank24Ladder`. It imports Mathlib, `RH.LeechLock`
(`Vendor/Whole/Nov17/LeechLock.lean`), `RH.ExchangeCoupling` and `RH.ShtukaFamily`. Pin: rh-lean's (Lean v4.33.1,
Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder` (about 5 s). `Axioms.lean`
here prints the axioms of its 103 theorems into `axioms.out`: every one is within `[propext, Classical.choice,
Quot.sound]` (eight use fewer), no `sorry`, no `native_decide`. Not yet in `Vendor.lean` (the parent session runs
`scripts/mk_roots.sh`). No receipt was written, as the brief asked.

## Sources

* Reader H of the thesis dig, `intake/raw/plans_2026-12-14/thesis_dig/LOOKED_AT.md` lines 113–125 (items 1–4 and 7).
* The reader's Sage scripts (session scratchpad, outside the repository, not copied):
  `../thesis_dig/scratch/ladder/niemeier_mass.sage` (mass formula l.5–11, the Niemeier table with `|G|` and `h` l.21–46, `|Co₀|`
  l.47–48, sum of `1/|Aut|` and the averages l.54–62, the Leech row, reciprocity and `v_L` l.74–87, the gaps and
  Leech counts l.89–106, the 240 bridge and `Θ_BW` l.125–133), `gaps24.sage` (the 24 `T₂` eigenvalues l.3–11, the
  mass primes l.13),
  `extra.sage`, `gaps32.sage`, `anisotropy_ladder.sage` (rank 32 and anisotropy; not used here).
* Dummigan–Fretwell, arXiv:2003.08703v2, §3 "Even unimodular 24-dimensional quadratic forms over Q", the table of
  `λᵢ(T₂)` with their Arthur parameters (the downloaded `../thesis_dig/scratch/ladder/dl/cl2003.txt`, lines 386–432). The eigenvalues are
  Nebe–Venkov's; the parameters Chenevier–Lannes' (*Automorphic forms and even unimodular lattices*, Ergebnisse).
* The 240 bridge: the thesis, Ch 14 Thm 14.8.1, l.959–974, as named in the brief. The thesis repository
  (`new-physics/thesis_final`) is not on this machine, so its text was not read; the identity is proved from Mathlib.
* Conway–Sloane, *SPLAG*, Table 16.1 (the glue orders `|G₁||G₂|`), and `|Co₀|`, `|M₂₄|`, `|M₁₂|`, as in the
  reader's table.
* In the tree: `RH.LeechLock` (`ThetaLeech`, `leech_coeff` l.560, `leech_coeff_thermo47` l.582, `tau_two` …
  `tau_four` l.529–539, `eq_zero_of_coeff_zero_one` l.478, `f16`, `bw_coeff` l.758, `bw_theta_unique` l.769);
  `RH.ShtukaFamily` (`photonPoly` l.158, `matterBlock` l.306, `matterBlock_boost` l.310, `mu16_eq_block` l.318);
  `RH.ExchangeCoupling` (`mass_rank16` l.208, `exchange_two_691` l.216, `gap_dvd_691` l.220).

Every number used was re-derived in Sage before it went into Lean (a quick test, not filed): `τ(2), τ(3), τ(4),
τ(9)`, the Leech shells, the five `a_w(2)`, the gaps and their factorisations, the masses at 8, 16, 24 and the
numerator's factorisation, the 24 automorphism orders and their sum, the two averages, the reciprocity, the bridge
constant. All of them are then proved in the Lean.

## What it says

`N₂₄ = photonPoly 24` (`= RH.ShtukaFamily.photonCount 24` at a natural number), `[k]_x = bracket k x`, `τ = RH.LeechLock.tau`,
`r_Λ(n)`, `r_BW(n)` the `q`-coefficients of `Θ_Λ = E₁₂ − (65520/691)Δ` and `Θ_BW = E₁₆ − (16320/3617)E₄Δ`.

| Theorem | Statement |
|---|---|
| `photonPoly_24`, `photonCount_24_prime` | `N₂₄(x) = [12]_x (1 + x¹¹)`; at a prime, `N₂₄(p) = [12]_p σ₁₁(p)` |
| `photonPoly_24_eq_deltaMode` | the photon is the `Δ₁₁[12]` shape `t [12]_x` at `t = 1 + x¹¹` (matter is the photon with `E₁₂` swapped for `Δ`) |
| `deltaMode_eq_blocks`, `deltaMode_eq_boosts` | `τ [12]_x = matterBlock τ x 0 + matterBlock τ x 4 + matterBlock τ x 8 = B + x⁴B + x⁸B`, `B` the rank-16 block |
| `photonPoly_24_sub_deltaMode`, `photonPoly_16_sub_rank16Matter`, `photonPoly_24_sub_sym2Mode`, `photonPoly_24_sub_ikedaMode` | the gap shapes: `[12]_x(1 + x¹¹ − t)`, `[4]_x(1 + x¹¹ − t)`, `(1 + x¹¹ − t)(1 + x¹¹ + t)`, `[k]_x(1 + x^{23−k} − a)` |
| `mu16_eq_rank16Matter` | `rank16Matter` is the tree's `RH.Rank16Holonomy.mu16` |
| `leech_coeff_prime` | `(691/65520) r_Λ(p) = 1 + p¹¹ − τ(p)` at every prime |
| `gap16_leech` | rank 16, every prime: `N₁₆(p) − λ₁₆(p) = [4]_p (691/65520) r_Λ(p)` |
| `gap24_sigma`, `gap24_leech` | rank 24, given `τ(p²) = τ(p)² − p¹¹`: `N₂₄ − λ(Sym²Δ₁₁ ⊕ [21]) = σ₁₁(p²) − τ(p²) = (691/65520) r_Λ(p²)` |
| `hecke_two`, `hecke_three`, `tau_nine`, `leech_coeff_nine` | the Hecke relation at 2 and 3 from the tree's `τ`; `τ(9) = −113643`, `r_Λ(9) = 2975551488000` |
| `gaps_two` | `p = 2`: `31095 = 3²·5·691 = 18225 + 12870` (rank 16), `4197825 = 3⁵·5²·691` (rank 24), each equal to its Leech count |
| `gaps_three` | `p = 3`: `7075840 = 2¹¹·5·691`, `31381350400 = 2¹¹·5²·691·887`, each equal to its Leech count |
| `gap_ge_of_touch`, `gap24_ge_touch` | if `|t| ≤ 2√P` then `(1 + P − t)(1 + P + t) ≥ (P − 1)²`; so under Deligne the rank-24 gap is `≥ (p¹¹ − 1)²` |
| `ramanujan_of_leech_int` | if `r_Λ(p)`, `τ(p)` are integers, `691 ∣ 1 + p¹¹ − τ(p)` |
| `bw_coeff_prime`, `eisenstein3617_of_bw_int`, `gap_w16_bw` | `(3617/16320) r_BW(p) = 1 + p¹⁵ − a₁₆(p)`; integrality gives `3617 ∣ 1 + p¹⁵ − a₁₆(p)`; `BW₃₂` counts the weight-16 gap `[8]_p (3617/16320) r_BW(p)` |
| `gap_w12_leech` | the `Δ₁₁[12]` gap is `[12]_p (691/65520) r_Λ(p)` at every prime |
| `bernoulli_values` (with `bernoulli'_six` … `bernoulli'_twentytwo`) | `B₂ … B₂₂` from Mathlib's recursion `bernoulli'_def` |
| `f18`, `f20`, `f22`, `ofMulDiscriminant_coeff(_one, _two)`, `E4_coeff_one`, `E6_coeff_one`, `mul_coeff_zero_one` | `E₆Δ`, `E₄²Δ`, `E₄E₆Δ` and their `q¹`, `q²` coefficients |
| `f16_coeff_two`, `f18_coeff_two`, `f20_coeff_two`, `f22_coeff_two` (and `_coeff_one`) | `a_w(2) = 216, −528, 456, −288` for `w = 16, 18, 20, 22`; `a_w(1) = 1` |
| `cuspForm_eq_of_coeff_one` | for `k < 24` a cusp form is fixed by its `q¹` coefficient, so these are the normalised cusp forms |
| `gap_dvd_of_eisenstein`, `gap_dvd_of_ramanujan` | at every `p`: `ℓ ∣ 1 + p^{w−1} − a` puts `ℓ` in the gap of `Δ_{w−1}[24−w] ⊕ [1] ⊕ [2w−25]` (and of `Δ₁₁[12]`) |
| `modes_two` | traces at 2: `N₂₄(2) = 8390655`; `−98280, 89640, 99792, 533160, 2098332` (the table's entries 24, 13, 11, 5, 3) |
| `gaps_modes_two`, `gaps_two_factor` | gaps at 2: `8488935 = 3³·5·7·13·691`, `8301015 = 3³·5·17·3617`, `8290863 = 3³·7·43867`, `7857495 = 3²·5·283·617`, `6292323 = 3⁴·131·593`; the Eisenstein factors `2073, 32553, 131601, 523833, 2097441` |
| `massNum_eq`, `massNum_primeFactors` | `1027637932586061520960267 = 131·283·593·617·691²·3617·43867`, prime factors exactly those seven |
| `massPrimes_dvd_gaps`, `massPrimes_by_weight`, `siegelMass_24_primes_dvd_gaps` | every prime of the mass numerator divides one of the five gaps; weight by weight `691, 3617, 43867, 283·617, 131·593` |
| `siegelMass`, `siegelMass_24`, `siegelMass_24_num_den` | `|B_{n/2}|/n · ∏_{j=1}^{n/2−1} |B_{2j}|/(4j)` at 24 is `1027637932586061520960267 / 129477933340026851560636148613120000000`, in lowest terms |
| `siegelMass_16`, `siegelMass_16_eq_rank16`, `siegelMass_8` | `691/277667181515243520000` = `RH.ExchangeCoupling.mass_rank16`'s sum; `1/696729600` |
| `RootComp`, `NiemeierClass`, `niemeier`, `coZero_eq`, `niemeier_length`, `niemeier_rank`, `niemeier_coxeter`, `niemeier_roots` | the 24 classes; every root system has rank 24, one Coxeter number `h`, and `24h` roots |
| `sum_inv_aut`, `mass_eq_sum_inv_aut` | `Σ 1/|Aut L| = siegelMass 24` |
| `sum_roots_aut`, `root_average`, `sum_coxeter_aut`, `coxeter_average` | mass-weighted root count `65520/691`, Coxeter number `2730/691 = −1/B₁₂` |
| `leech_row_two` | `r_Λ(2)/2 = 98280`, `r_Λ(4)/48 = 8292375`, sum `N₂₄(2)`; `1 + r_Λ(2)/2 + r_Λ(3)/2 + r_Λ(4)/48 = 2²⁴` |
| `leech_a1_reciprocity` | `8292375 · |Aut N(A₁²⁴)| = 4096 · |Co₀|` |
| `leech_row_eigen` | `98280 v_Λ + 8292375 v_{A₁²⁴} = 4192830 v_Λ`, `v_L = |R(L)| − 65520/691`; `λ(Sym²Δ₁₁ ⊕ [21]) = 4192830` at 2 |
| `E12_coeff_one`, `E16_coeff_one`, `bridgeConst` | `65520/691`, `16320/3617`; `240 + 65520/691 − 16320/3617 = 2⁷·3⁴·5³·7²·13/(691·3617)` |
| `e4e12_sub_e16` | the 240 bridge `E₄E₁₂ − E₁₆ = (2⁷·3⁴·5³·7²·13/(691·3617)) E₄Δ`, as functions on `ℍ` |
| `thetaBW_eq` | `Θ_BW = E₄ Θ_Λ − 240 E₄Δ` |

## Proved, and what is cited or only an identification

Proved from Mathlib and the tree: every identity, value and divisibility in the table, including the Bernoulli
numbers (from Mathlib's recursion), the masses at 8, 16 and 24, the five cusp-form coefficients, the gap shapes at
every `p`, the Leech and Barnes–Wall counts of the gaps at every prime (the rank-24 degree-one gap given Hecke's
relation), and the 240 bridge as an identity of modular forms.

Cited or identified, not proved:
* That `N₂₄ − λ` with these `λ` are gaps of the 2-neighbour operator on the genus: the `λ` here are traces of
  Arthur parameters at Frobenius, and that they are `T₂` eigenvalues is Nebe–Venkov's table with Chenevier–Lannes'
  parameters. The Lean checks that the traces computed from `τ(2)` and the `a_w(2)` match the table's entries 1, 2,
  3, 5, 11, 13, 24.
* The automorphism orders: the glue orders of Conway–Sloane Table 16.1, `|Co₀|`, `|M₂₄|`. The Lean checks that they
  add up to Siegel's mass, which is a strong check on the table but not a derivation of it.
* That `r_Λ(n)` and `r_BW(n)` count vectors of the Leech and Barnes–Wall lattices. The tree has the forms and their
  uniqueness (`RH.LeechLock.leech_theta_unique`, `bw_theta_unique`), not the lattices.
* The Leech 2-neighbour counts (98280 to `Λ`, 8292375 to `N(A₁²⁴)`); the Lean proves only the arithmetic.
* Hecke's relation `τ(p²) = τ(p)² − p¹¹` at a general prime (a hypothesis of `gap24_leech`; proved at 2 and 3), the
  touch `|τ(p)| ≤ 2p^{11/2}` (a hypothesis), the Eisenstein congruences of weights 18, 20, 22 at a general `p` (the
  hypothesis of `gap_dvd_of_eisenstein`), and the integrality of `r_Λ(p)`, `τ(p)`, `r_BW(p)`, `a₁₆(p)` at a general
  prime (hypotheses of `ramanujan_of_leech_int`, `eisenstein3617_of_bw_int`).
* That the cusp forms are Hecke eigenforms: the Lean proves each is the only normalised cusp form of its weight;
  that the space is Hecke-stable is not in Mathlib.

## Not done

* `decide +kernel` on `bernoulli 18` did not finish in reasonable time (stopped after 4.7 minutes; Mathlib's
  `bernoulli'` recursion is evaluated as a tree). The Bernoulli numbers are proved instead step by step from
  `bernoulli'_def` with `norm_num`, which takes a few seconds for all of them.
* Hecke's relation at a general prime and the integrality of `τ(n)` for every `n` are not in Mathlib at the pin; they
  stay hypotheses. Integrality of `r_Λ(n)` for every `n` could be proved from `RH.LadderRing`'s `E₄³ − 720Δ` (the
  `q`-coefficients need only `12 ∣ (E₄³ − E₆²)_n`), but was not done.
* The rank-32 rung, the anisotropy ladder and the mixing numbers in `extra.sage` are outside this module.
* Not wired into `Vendor.lean`, `dag/` or `scripts/intake_modules.tsv`; the parent session does that.
