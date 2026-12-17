# shtuka_three: the rank-24 member of the shtuka family, `shtukaThree : Shtuka 3` (2026-12-14)

Tom, 2026-12-14: "Yes, build them" (the rank-24 member of the shtuka family); the standing brief is "put it all in the
tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/ShtukaThree/ShtukaThree.lean`, module
`Vendor.Whole.Dec14.ShtukaThree.ShtukaThree`, namespace `RH.ShtukaThree`. It imports Mathlib,
`RH.ShtukaMassLaw` (which brings `RH.ZetaLadder`, `RH.Rank24Ladder`, `RH.LeechLock`, `RH.ShtukaFamily` and
`Definitions.Def_U64_GluedGenus`) and `RH.CodeLadder`. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.ShtukaThree.ShtukaThree` (about 9 s). `Axioms.lean` here prints the axioms of its 67
theorems and of `shtukaThree`, `rank24` into `axioms.out`: every one is within `[propext, Classical.choice,
Quot.sound]` (eleven use only `propext`, `B2_rec` only `propext` and `Quot.sound`). No `sorry`, no
`axiom`, no `native_decide`; the finite checks are `decide +kernel`. Not yet in `Vendor.lean` (the parent session wires
it). Receipt: `compute/receipts/2026-12-14_shtuka_three/` (VERDICT: positive).

## Sources

* **The 2-neighbour table at `p = 2`** (`nbr24TwoL`): G. Chenevier and J. Lannes, the list `[p, i, j, N(p, L(i), L(j))]`
  for `p ≤ 31`, `http://gaetan.chenevier.perso.math.cnrs.fr/niemeier/neighblist` (199552 bytes, sha256
  `842980b8e08428e8887ae699562dd5e10987b86df3cd92aa52f0d11fa85627ef`, fetched 2026-12-14 as data and never executed;
  the copy is in the session scratchpad, outside the repository). Their page `niemeier/niemeier.html` describes it:
  `N(p, L, M)` is the number of `p`-neighbours of `L` isometric to `M`, the classes numbered `1 = D₂₄, …, 23 = A₁²⁴,
  24 = Λ` (the tree's order), computed with PARI; at `p = 2` the counts "have essentially been computed by
  R. Borcherds" (thesis, 1985; see Nebe–Venkov, *On Siegel modular forms of weight 12*, Crelle 531 (2001)). The data
  are those of Chenevier–Lannes, *Automorphic forms and even unimodular lattices* (Ergebnisse 69, 2019) and
  arXiv:1409.7616. The Lean entries are the source's `p = 2` entries; the receipt parses the Lean literal and checks it
  equals the source, entry by entry.
* The tree, read for this module:
  * `RH.ShtukaFamily` (`Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`): `photonCount` l.155, `Shtuka` l.181
    (`kneser` l.185), `shtukaTwo` l.200 (the pattern followed), `photon_eigen` l.225, `photon_woven` l.264,
    `abs_eigen_le` l.326, `Connected` l.358, `eigen_lt_of_connected` l.391, `shtuka_every_dimension` l.577,
    `massGap_every_dimension` l.621.
  * `RH.GluedGenus` (`Definitions/Def_U64_GluedGenus.lean`): `GluedGenus` l.140, `mass` l.161, `heckeAt` l.173,
    `siegelMass` l.186, `BalancedAt` l.199, `IsHeckeEigen` l.223, `HasGaloisRep` l.286, `GlobalHolonomy` l.305,
    `rank16` l.360.
  * `RH.Rank24Ladder` (`Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean`): `gaps_two` l.232, `siegelMass_24`
    l.648, `NiemeierClass` l.746 (`aut` l.753, `rootCount` l.756), `niemeier` l.780, `sum_roots_aut` l.809,
    `leech_row_two` l.836, `leech_a1_reciprocity` l.848, `leech_row_eigen` l.853. Its docstring cites the Nebe–Venkov
    2-neighbour eigenvalues; the glue orders are Conway–Sloane Table 16.1.
  * `RH.ShtukaMassLaw` (`Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean`): `cuspOp_mulVec` l.154, `nbrZ` l.381,
    `siegelMass_eq` l.409, `niemeierAut` l.539, `sum_inv_niemeierAut` l.545, `shtuka24_breaks_law` l.564,
    `nebeVenkovT2` l.575 (Nebe–Venkov's 24 eigenvalues, cited there from Dummigan–Fretwell arXiv:2003.08703 §3),
    `cuspGaps2` l.580, `nebeVenkov_tree_modes` l.590, `rank24_two_consistency` l.623.
  * `RH.CodeLadder` (`Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`): `rung_on_family` l.1685.
  * `RH.LeechLock` (`Vendor/Whole/Nov17/LeechLock.lean`): `tau_eq_tauc` l.520, `tauc_value` l.523, `ThetaLeech` l.550,
    `leech_coeff` l.560, `leech_coeff_leechc` l.628; `RH.LadderRing.tauc` l.201 and `leechc` l.215 of
    `Definitions/Def_RH_Triangle_LadderRing.lean`.
* Mathlib (the route for the spectrum): `Matrix.eval_charpoly`, `Matrix.exists_mulVec_eq_zero_iff`,
  `Multiset.prod_X_sub_C_dvd_iff_le_roots`, `Polynomial.eq_of_monic_of_dvd_of_natDegree_le`,
  `Matrix.charpoly_natDegree_eq_dim`, `Module.End.eigenvectors_linearIndependent'`,
  `LinearIndependent.span_eq_top_of_card_eq_finrank`, `Submodule.mem_span_range_iff_exists_fun`.
* Not used: the thesis Lean (`intake/raw/thesis_*`), `LIVE_PROOF.md`.

## What it says

| Theorem | Statement |
|---|---|
| `rank24` (def) | the genus: `ι = Fin 24` in the order of `niemeier`, rank 24, `aut = niemeierAut`, gluing `nbr24Two` at 2 and the input `nbrOdd p` elsewhere, theta `theta24` |
| `aut24_pos`, `rank24_nbr_two`, `rank24_nbr_odd` | the automorphism orders are positive; the gluing at 2 is the table, at `p ≠ 2` the input |
| `rowSum_two`, `photonCount_24_two` | (a) every row of the table sums to `photonCount 24 2 = 8390655` |
| `balanced_two`, `balancedAt_rank24_two` | (b) `N(L, M)·|Aut M| = N(M, L)·|Aut L|` for all 576 pairs: `BalancedAt (rank24 _) 2` |
| `leech_row`, `a1_to_leech`, `leech_row_shells` | (d) the Leech row is `98280` to `Λ`, `8292375` to `N(A₁²⁴)`, zero elsewhere; these are `r_Λ(2)/2` and `r_Λ(4)/48` of `Θ_Λ`; the reverse count `4096` is the one reciprocity forces |
| `nv_eigen`, `nvVec_ne_zero`, `nvVal_injective`, `ofFn_nvVal` | (c) 24 nonzero integer vectors `eₖ` with `B₂ eₖ = λₖ eₖ`, `λₖ` Nebe–Venkov's 24 distinct eigenvalues |
| `charpoly_eq_prod_of_eigen` | general: a matrix over a domain with eigenvectors for `n` distinct eigenvalues has `χ = ∏ (X − μₖ)` |
| `charpoly_two`, `charpoly_two_list`, `prod_nvVal` | (c) `χ(B₂) = ∏ (X − λ)` over `nebeVenkovT2` |
| `trace_two`, `det_two` | trace `17924625 = Σλ`, trace of the square `94261092915285 = Σλ²`, `det B₂ = ∏λ` |
| `cusp_eigen`, `ofFn_cuspGaps`, `cusp_charpoly` | `N₂₄(2) − B₂` has characteristic polynomial `X · ∏ (X − gap)` over the 23 gaps of `cuspGaps2` |
| `B2_rowSum`, `B2_rec`, `cuspDet_two` | the hypotheses of `RH.ShtukaMassLaw.rank24_two_consistency` hold, so `cuspDet = cuspGaps2.prod` and the rank-24 mass numerator divides it |
| `eigen_eq_smul` | general: with a full set of eigenvectors for distinct eigenvalues, every eigenvector of `μₖ` is a multiple of `vₖ` |
| `eQ_ne_zero`, `eQ_zero`, `nvValQ_injective`, `hecke_two_apply`, `nv_eigen_Q` | the eigenvectors over `ℚ`, `e₀ = 𝟏`, for `heckeAt (rank24 _) 2` |
| `eigenvalue_two`, `eigen_two_eq_smul` | every eigenvalue of the gluing at 2 is one of the 24, every eigenvector a multiple of the matching `eₖ` |
| `nvVec_photonFree`, `nvVec_one_roots`, `nvVal_le`, `nvVal_ge`, `mass24_pos` | `e₁, …, e₂₃` are photon-free; `24 e₁(L) = 691 r_L − 65520`; `λₖ ≤ 4192830` for `k ≠ 0`; `λ ≥ −98280` |
| `massGap_two` | on every nonzero photon-free eigenvector at 2, `λ ≤ 4192830` and the gap `N₂₄(2) − λ ≥ 4197825` (no hypothesis) |
| `massGap_two_attained` | the bound is attained by the root-count vector `e₁`; `4197825 = 3⁵·5²·691 = (691/65520) r_Λ(4)` |
| `connected_of_tree`, `bfsPar`, `bfsDepth`, `bfs_ok`, `connected_two` | general: a spanning tree with two-way edges gives `Connected`; the 2-neighbour graph of the genus is connected (Leech at depth 5 from `D₂₄`) |
| `NiemeierOdd` (def) | the hypothesis at the odd primes: Kneser's count, reciprocity, commutation with the gluing at 2 |
| `shtukaThree` (def), `shtukaThree_G` | the member `k = 3` of the family, given `nbrOdd` and `NiemeierOdd nbrOdd` |
| `balanced_rank24` | reciprocity at every prime |
| `eigen_at_odd`, `heckeEigen_systems` | under `NiemeierOdd`, each `eₖ` is an eigenvector at every prime: 24 eigen-systems, `λₖ` at 2 |
| `globalHolonomy_iff` | `GlobalHolonomy (rank24 _)` iff each of the 24 eigen-systems has a 24-dimensional Galois representation |
| `mass_rank24` | the mass of the genus is `RH.GluedGenus.siegelMass 24` |
| `breaks_law` | at every prime `691·N₁₂N₁₆N₁₈N₂₀N₂₂ ∣ cuspDet` (`RH.ShtukaMassLaw.shtuka24_breaks_law`, every hypothesis discharged but `NiemeierOdd`) |
| `rung_three` | `RH.CodeLadder.rung_on_family` at `k = 3`: `E₈³` from three Hamming blocks, even unimodular of the member's rank, the class at index 2 |
| `leechc_values`, `leechc_eq`, `vals_nonneg`, `theta24_int`, `theta24_zero`, `theta24_one` | the theta coefficients below `q¹²` are `r_Λ(n) + r_L τ(n)`; `θ_L(0) = 1`, `θ_L(1) = r_L` |
| `theta24_eq_leech`, `theta24_eq_E12`, `theta24_leech` | `θ_L = Θ_Λ + r_L Δ = E₁₂ + (r_L − 65520/691) Δ` below `q¹²` (Mathlib's `Δ`, `RH.LeechLock.ThetaLeech`); the Leech class has `Θ_Λ` |
| `sum_inv_aut24`, `sum_roots_aut24`, `siegel_weil` | `Σ 1/|Aut L|` is Siegel's mass, `Σ r_L/|Aut L| = (65520/691)·mass`, and `Σ θ_L(n)/|Aut L| = mass·(65520/691) σ₁₁(n)` for `0 < n < 12` |
| `modes_eigen` | seven of the table's eigenvalues are the tree's mode traces (photon, `Sym²Δ ⊕ [21]`, the four Ikeda modes, `Δ₁₁[12]`) |
| `shtuka_three` | under `NiemeierOdd`: the photon at every prime and its `R₂₄`, `|λ| ≤ photonCount`, connectivity, the strict gap and `≥ 4197825` at 2, the 24 eigen-systems, Siegel's mass, the mass law at every prime |
| `family_at_three` | `RH.ShtukaFamily.massGap_every_dimension` and `shtuka_every_dimension` at `k = 3` (gap nonnegative, the `ε⁴` step to rank 32, the isotropic count) |

## What is proved, and what is cited

* **Proved from the table** (no hypothesis): the checks (a), (b), (d); the full spectrum (c): the characteristic
  polynomial is `∏ (X − λ)` over Nebe–Venkov's 24 eigenvalues, exactly, through 24 kernel-checked integer eigenvectors
  with distinct eigenvalues (not only the trace and product); simple spectrum; the mass gap `≥ 4197825` at 2 and that
  it is attained; connectivity at 2; the mass law at 2 with `rank24_two_consistency`'s spectral hypothesis discharged.
* **Proved from the tree's data**: Siegel's mass for the genus; the theta formula's consequences below `q¹²`; the
  Leech row against the Leech shells.
* **Cited, data**: the 576 entries of the table (Chenevier–Lannes; Borcherds at `p = 2`). The kernel checks are strong
  consistency checks (276 reciprocity identities against independently tabulated `|Aut|`, 24 row sums, the complete
  characteristic polynomial against an independently published eigenvalue list), not a derivation of the neighbour
  counts from the lattices. The receipt adds an independent Monte Carlo construction of 2-neighbours from `D₂₄⁺`.
* **Cited**: the glue orders (Conway–Sloane Table 16.1, as in `RH.Rank24Ladder`); that the 24 classes are the Niemeier
  lattices and Leech, and that `theta24` counts their vectors (the definition is the formula `θ_L = Θ_Λ + r_L Δ`); that
  `nbr24Two` counts Kneser neighbours of those lattices.
* **Hypothesis**: `NiemeierOdd nbrOdd` at the odd primes (Kneser's count, reciprocity, commutation of the Kneser
  operators). It is what makes `shtukaThree` a `Shtuka 3`; everything at `p = 2` above holds without it. The receipt
  checks that Chenevier–Lannes' tables at `p = 3, …, 31` satisfy all three parts exactly and are diagonal on the 24
  `eₖ`. The odd-prime eigenvalues themselves (Siegel eigenforms in Chenevier–Lannes' Arthur parameters) are not
  stated.
* **Not done**: the odd-prime tables are not put in the tree (they cannot cover every prime, and `Shtuka` asks for every
  prime); the table at 2 is not recomputed exactly from the lattices (the receipt's sampling is statistical).

From a session scratchpad, 2026-12-17: `gen_lean.py` generated the Lean tables; `neighblist` is the input fetched from Chenevier's page.
