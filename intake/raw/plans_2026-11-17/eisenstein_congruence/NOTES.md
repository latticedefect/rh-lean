# eisenstein_congruence — H102: Mazur's Eisenstein congruence on the sealed Brandt data

Hint H102 (`dag/plans/2026-10-26_hints_register.md`). Sources read in full: the thesis's §23.1–§23.2b
(`new-physics/thesis_final/14_number_theory/proof_classical_rh.md`) and its two scripts
(`thesis_final/experiments/sage/ch14_number_theory/096_mazur_eisenstein_83.sage`, `096b_eisenstein_tower.sage`). The thesis
computed on Sage's `BrandtModule(p)`. This folder computes on the sealed `RH.FillM8` certificates and proves the index in Lean.

Files: `EisensteinIndex.lean` (Lean, compiles; `EisensteinIndex.out`), `scratch/eis_index.sage` (`.out`, `.json`: the table
below), `scratch/carrier_fricke.sage`, `scratch/carrier_angles.sage`, `scratch/door_scan.py` (`.out`, `.tsv`: every door and
open statement). The scratch files are quick tests, not receipts.

## 1. The objects

- **The sealed data.** `Definitions/Def_RH_Tower_FillM8.lean`, `c11 … c293` (58 levels, every prime `11 ≤ q ≤ 293`):
  `BrandtCert n` with `B` the integer Brandt matrix `T₂` (rows sum to `3`), `mass` the masses `12/|Aut|` (values 6, 3, 2),
  `fr` the Fricke involution. `Good q` (dimension `ssCount q`, `2 Σ m = q − 1`, rows `3`, `mᵢBᵢⱼ = mⱼBⱼᵢ`, `fr` a symmetry) is
  sealed at every level (`Theorems/Thm_RH_FillM8_good<q>.lean`; `good23`, `good47`, …, `good293` in the definitions file).
- **The photon.** In the record a level's photon is its mass vector `m` (sealed `RH.RicciHorth.esForm_mass`: the form pairs
  `x` with `m` as `(Σx)(Σm)`; the Hecke flow converges to `(Σx/Σm)·m`). Here the photon is `v = m / gcd m`, the primitive
  integral vector on that line, the eigenvector of `Bᵀ` for `3`.
- **The cusp lattice.** `{x ∈ ℤⁿ : Σx = 0}`: the part orthogonal to the photon in the level's form (same lemma), stable under `Bᵀ`.
- **The thesis's convention** (096): `B` acting on columns, photon `1`, cusp lattice `ker mᵀ` (the left Eisenstein functional).
  It gives the same index at every level (column 5 of the table).

## 2. The measured table (quick test, `scratch/eis_index.sage`, 19 s)

Checked at all 58 levels before the table was written:
- the parts of `Good` used here (mass formula, rows, mass self-adjointness);
- that the sealed `B` has the characteristic polynomial of Sage's `BrandtModule(q).hecke_matrix(2)`, so the matrices are the
  Brandt `T₂` up to conjugation;
- that the Smith form of `[v; basis of the cusp lattice]` is `diag(1, …, 1, n_q)`;
- that the congruence vector of §3 satisfies `Bᵀw − 3w ≡ 0 mod n_q` and is not divisible by any prime of `n_q`.

Column 8 comes from Sage's decomposition of the cusp space into Hecke orbits. An orbit carries `r` if
`charpoly(T_ℓ | orbit)(ℓ + 1) ≡ 0 mod r` at each `ℓ = 2, 3, 5, 7` with `ℓ ≠ q` (Sage's matrices, not the sealed ones).
Column 9 uses the sealed `T₂`: the irreducible factors `f` of `charpoly(B)/(x − 3)` with `f(3) ≡ 0 mod r`.

| q | classes | n_q = num((q−1)/12) | index (photon m/g, Σx = 0) | index (photon 1, mᵀx = 0) | gcd m | cusp orbits (dims) | carrier orbit for each r ∣ n_q (ℓ = 2, 3, 5, 7) | T₂ factors with f(3) ≡ 0 mod r: (deg, v_r(f(3)), mult. of 3 mod r) |
|---|---|---|---|---|---|---|---|---|
| 11 | 2 | 5 = 5 | 5 | 5 | 1 | [1] | 5: [1] | 5: (1, 1, 1) |
| 13 | 1 | 1 = 1 | 1 | 1 | 6 | [] | — | — |
| 17 | 2 | 4 = 2^2 | 4 | 4 | 2 | [1] | 2: [1] | 2: (1, 2, 1) |
| 19 | 2 | 3 = 3 | 3 | 3 | 3 | [1] | 3: [1] | 3: (1, 1, 1) |
| 23 | 3 | 11 = 11 | 11 | 11 | 1 | [2] | 11: [2] | 11: (2, 1, 1) |
| 29 | 3 | 7 = 7 | 7 | 7 | 2 | [2] | 7: [2] | 7: (2, 1, 1) |
| 31 | 3 | 5 = 5 | 5 | 5 | 3 | [2] | 5: [2] | 5: (2, 1, 2) |
| 37 | 3 | 3 = 3 | 3 | 3 | 6 | [1, 1] | 3: [1] | 3: (1, 1, 1) |
| 41 | 4 | 10 = 2·5 | 10 | 10 | 2 | [3] | 2: [3]; 5: [3] | 2: (3, 2, 3); 5: (3, 1, 1) |
| 43 | 4 | 7 = 7 | 7 | 7 | 3 | [1, 2] | 7: [2] | 7: (2, 1, 1) |
| 47 | 5 | 23 = 23 | 23 | 23 | 1 | [4] | 23: [4] | 23: (4, 1, 1) |
| 53 | 5 | 13 = 13 | 13 | 13 | 2 | [1, 3] | 13: [3] | 13: (3, 1, 1) |
| 59 | 6 | 29 = 29 | 29 | 29 | 1 | [5] | 29: [5] | 29: (5, 1, 1) |
| 61 | 5 | 5 = 5 | 5 | 5 | 6 | [1, 3] | 5: [3] | 5: (3, 1, 1) |
| 67 | 6 | 11 = 11 | 11 | 11 | 3 | [1, 2, 2] | 11: [2] | 11: (2, 1, 1) |
| 71 | 7 | 35 = 5·7 | 35 | 35 | 1 | [3, 3] | 5: [3]; 7: [3] | 5: (3, 1, 1); 7: (3, 1, 1) |
| 73 | 6 | 6 = 2·3 | 6 | 6 | 6 | [1, 2, 2] | 2: [1]; 3: [2] | 2: (1, 1, 1); 3: (2, 1, 1) |
| 79 | 7 | 13 = 13 | 13 | 13 | 3 | [1, 5] | 13: [5] | 13: (5, 1, 1) |
| 83 | 8 | 41 = 41 | 41 | 41 | 1 | [1, 6] | 41: [6] | 41: (6, 1, 1) |
| 89 | 8 | 22 = 2·11 | 22 | 22 | 2 | [1, 1, 5] | 2: [1]; 11: [5] | 2: (1, 1, 1), (1, 2, 1), (5, 2, 5); 11: (5, 1, 1) |
| 97 | 8 | 8 = 2^3 | 8 | 8 | 6 | [3, 4] | 2: [4] | 2: (4, 3, 1) |
| 101 | 9 | 25 = 5^2 | 25 | 25 | 2 | [1, 7] | 5: [7] | 5: (7, 2, 1) |
| 103 | 9 | 17 = 17 | 17 | 17 | 3 | [2, 6] | 17: [6] | 17: (6, 1, 2) |
| 107 | 10 | 53 = 53 | 53 | 53 | 1 | [2, 7] | 53: [7] | 53: (7, 1, 1) |
| 109 | 9 | 9 = 3^2 | 9 | 9 | 6 | [1, 3, 4] | 3: [4] | 3: (4, 3, 1) |
| 113 | 10 | 28 = 2^2·7 | 28 | 28 | 2 | [1, 2, 3, 3] | 2: [1, 2]; 7: [3] | 2: (1, 2, 1), (1, 1, 1); 7: (3, 1, 1) |
| 127 | 11 | 21 = 3·7 | 21 | 21 | 3 | [3, 7] | 3: [7]; 7: [7] | 3: (3, 1, 3), (7, 3, 1); 7: (7, 1, 2) |
| 131 | 12 | 65 = 5·13 | 65 | 65 | 1 | [1, 10] | 5: [10]; 13: [10] | 5: (10, 1, 2); 13: (10, 1, 1) |
| 137 | 12 | 34 = 2·17 | 34 | 34 | 2 | [4, 7] | 2: [7]; 17: [7] | 2: (7, 2, 3); 17: (7, 1, 1) |
| 139 | 12 | 23 = 23 | 23 | 23 | 3 | [1, 3, 7] | 23: [7] | 23: (7, 1, 1) |
| 149 | 13 | 37 = 37 | 37 | 37 | 2 | [3, 9] | 37: [9] | 37: (9, 1, 1) |
| 151 | 13 | 25 = 5^2 | 25 | 25 | 3 | [3, 3, 6] | 5: [6] | 5: (3, 1, 1), (6, 3, 1) |
| 157 | 13 | 13 = 13 | 13 | 13 | 6 | [5, 7] | 13: [7] | 13: (7, 1, 1) |
| 163 | 14 | 27 = 3^3 | 27 | 27 | 3 | [1, 5, 7] | 3: [7] | 3: (1, 1, 1), (5, 2, 1), (7, 3, 1) |
| 167 | 15 | 83 = 83 | 83 | 83 | 1 | [2, 12] | 83: [12] | 83: (12, 1, 1) |
| 173 | 15 | 43 = 43 | 43 | 43 | 2 | [4, 10] | 43: [10] | 43: (10, 1, 1) |
| 179 | 16 | 89 = 89 | 89 | 89 | 1 | [1, 3, 11] | 89: [11] | 89: (11, 1, 1) |
| 181 | 15 | 15 = 3·5 | 15 | 15 | 6 | [5, 9] | 3: [9]; 5: [9] | 3: (9, 1, 1); 5: (9, 1, 3) |
| 191 | 17 | 95 = 5·19 | 95 | 95 | 1 | [2, 14] | 5: [14]; 19: [14] | 5: (14, 1, 1); 19: (14, 1, 1) |
| 193 | 16 | 16 = 2^4 | 16 | 16 | 6 | [2, 5, 8] | 2: [8] | 2: (8, 4, 1) |
| 197 | 17 | 49 = 7^2 | 49 | 49 | 2 | [1, 5, 10] | 7: [10] | 7: (10, 2, 1) |
| 199 | 17 | 33 = 3·11 | 33 | 33 | 3 | [2, 4, 10] | 3: [10]; 11: [10] | 3: (10, 3, 4); 11: (2, 1, 1), (10, 1, 1) |
| 211 | 18 | 35 = 5·7 | 35 | 35 | 3 | [2, 3, 3, 9] | 5: [2]; 7: [9] | 5: (2, 1, 2); 7: (9, 1, 1) |
| 223 | 19 | 37 = 37 | 37 | 37 | 3 | [2, 4, 12] | 37: [12] | 37: (12, 1, 1) |
| 227 | 20 | 113 = 113 | 113 | 113 | 1 | [2, 2, 2, 3, 10] | 113: [10] | 113: (10, 1, 1) |
| 229 | 19 | 19 = 19 | 19 | 19 | 6 | [1, 6, 11] | 19: [11] | 19: (11, 1, 1) |
| 233 | 20 | 58 = 2·29 | 58 | 58 | 2 | [1, 7, 11] | 2: [1]; 29: [11] | 2: (1, 1, 1), (11, 2, 4); 29: (11, 1, 1) |
| 239 | 21 | 119 = 7·17 | 119 | 119 | 1 | [3, 17] | 7: [17]; 17: [17] | 7: (17, 1, 1); 17: (17, 1, 1) |
| 241 | 20 | 20 = 2^2·5 | 20 | 20 | 6 | [7, 12] | 2: [12]; 5: [12] | 2: (12, 4, 5); 5: (12, 2, 1) |
| 251 | 22 | 125 = 5^3 | 125 | 125 | 1 | [4, 17] | 5: [17] | 5: (17, 4, 1) |
| 257 | 22 | 64 = 2^6 | 64 | 64 | 2 | [7, 14] | 2: [14] | 2: (14, 15, 7) |
| 263 | 23 | 131 = 131 | 131 | 131 | 1 | [5, 17] | 131: [17] | 131: (17, 1, 1) |
| 269 | 23 | 67 = 67 | 67 | 67 | 2 | [1, 5, 16] | 67: [16] | 67: (16, 1, 1) |
| 271 | 23 | 45 = 3^2·5 | 45 | 45 | 3 | [6, 16] | 3: [16]; 5: [16] | 3: (16, 2, 2); 5: (16, 1, 1) |
| 277 | 23 | 23 = 23 | 23 | 23 | 6 | [1, 3, 9, 9] | 23: [9] | 23: (9, 1, 1) |
| 281 | 24 | 70 = 2·5·7 | 70 | 70 | 2 | [7, 16] | 2: [16]; 5: [16]; 7: [16] | 2: (16, 5, 9); 5: (16, 1, 2); 7: (16, 1, 1) |
| 283 | 24 | 47 = 47 | 47 | 47 | 3 | [9, 14] | 47: [14] | 47: (14, 1, 1) |
| 293 | 25 | 73 = 73 | 73 | 73 | 2 | [8, 16] | 73: [16] | 73: (16, 1, 1) |

What the table says:
- **Index.** It equals `numerator((q − 1)/12)` at all 58 levels, in both conventions, and the quotient is cyclic. The
  thesis's three levels inside the range agree: 167 → 83, 197 → 49 = 7², 263 → 131. The thesis's other two levels, 349 and
  431, are above the certified range and are not checked here.
- **Carrier at 167.** Only the dimension-12 orbit carries 83; the golden dimension-2 orbit does not. In the Hecke field of
  its `T₂` factor, 83 splits with residue degrees 1, 2, 2, 2, 5, and `a₂ ≡ 3` holds at the degree-1 prime. This is 096b's
  result, reproduced on the sealed matrix.
- **Carriers at 197 and 263.** At 197, 7² is carried by the dimension-10 orbit alone: `v₇(f(3)) = 2` at a simple root mod 7,
  and 7 splits as 1, 2, 3, 4, so the whole 7² sits on one orbit at one prime of degree 1. At 263, 131 is carried by the
  dimension-17 orbit (131 splits as 1, 1, 2, 6, 7; `a₂ ≡ 3` at one degree-1 prime).
- **One carrier per prime.** With `ℓ = 2, 3, 5, 7` the carrier is a single orbit at every level and every `r ∣ n_q`, with one
  exception: at 113 and `r = 2` it is two orbits (dims 1 and 2). The `T₂` test alone over-counts at `r = 2, 3`, where
  `x = 3 ≡ 1, 0`; see 89, 127 and 163.
- **The Fricke side** (`scratch/carrier_fricke.sage`). At every level with an odd `r ∣ n_q` (53 levels) the carrier lies in
  the `fr = +1` part of the cusp space. The `T₂` test alone gives this at 51 levels; at 127 and 163 its `r = 3` test also hits
  the `fr = −1` part, and the `ℓ = 2, 3, 5, 7` test leaves only the `fr = +1` orbit. This is Mazur's `1 + w_p ∈ I` if `fr`
  acts as `−w_p` on the supersingular module (the standard identification, not checked here).
- **The angles** (`scratch/carrier_angles.sage`). Pooled over the 58 levels, the 471 Satake angles at 2 of the carrier orbits
  follow the 2-adic Plancherel law: KS `D = 0.056`, `√n·D = 1.21`, below the 5% line 1.36. So the carriers spread like every
  form at one prime, as `2026-11-12_born_exact` found for all forms. The other orbits' 190 angles deviate from that law
  (`√n·D = 2.64`) and from the carriers (two-sample `√n_eff·D = 2.83`). That sample is dominated by small orbits at low
  levels; not looked into.

## 3. Lean: `EisensteinIndex.lean`

Namespace `RH.FillM8.BrandtCert.Eisenstein`. Its area is "Brandt, quaternion and Hecke" through the prefix `RH.FillM8.BrandtCert`
that `scripts/viewer.py` already maps, so no `AREA_OF_PREFIX` line is needed. Imports `Definitions.Def_RH_Tower_FillM8`, five
Mathlib modules and, for the door (§4b), `Vendor.Whole.Nov16.RicciHorth` and `Vendor.Whole.Nov03.DoorWiden`. The file has 80
theorems, no `sorry`, and every theorem is on `[propext, Classical.choice, Quot.sound]` (`EisensteinIndex.out`: 68
`#print axioms` lines, no warnings). It compiles with `lake env lean` (exit 0).

General statements (any `n ≥ 1`, any integral vector; the Hecke part at any good level):

| theorem | statement |
|---|---|
| `photonLattice_eq_comap` | `ℤ·v + cusp = deg⁻¹(ℤ·deg v)` |
| `index_photonLattice` | `(ℤ·v + cusp).index = |deg v|` |
| `quotient_photonLattice` | `ℤⁿ ⧸ (ℤ·v + cusp) ≃+ ZMod |deg v|` (the content of the Smith form `diag(1, …, 1, |deg v|)`) |
| `deg_hecke`, `hecke_mem_cusp` | `deg (Bᵀx) = 3 deg x`; `Bᵀ` keeps the cusp lattice |
| `hecke_photon`, `gcd_photon` | `Bᵀv = 3v`; the photon is primitive |
| `eisenstein_congruence` | `w = N·e_{i₀} − v` (`N = deg v`) lies in the cusp lattice; `Bᵀw − 3w = N·u` with `u` in the cusp lattice; no `r ≠ ±1` dividing `N` divides every coordinate of `w` |

Per level:
- `mazur<q> : deg (photon c_q) = numerator((q − 1)/12)`, checked by `decide +kernel` at each of the 58 levels;
- `index_eq_num` turns each `mazur<q>` into the index and the cyclic quotient;
- `index167` (index 83, `ℤ¹⁵ ⧸ … ≃+ ZMod 83`) and `eisenstein_congruence167` (on the sealed `good167`) are the two
  statements written out at 167.

**Where the file departs from the brief.** The brief asked for explicit unimodular `U`, `V` with `U·M·V = diag(1, …, 1, n_p)` at
each level. The general theorem gives the index and the cyclic quotient for any vector at once. The per-level kernel check is
then one integer, the photon's degree, instead of 58 matrix products of size up to 25 × 25. The cyclic quotient is exactly
what the Smith form says.

**What the Lean says and does not say.**
- *The index is elementary.* It is the photon's degree, `((q − 1)/2)/gcd m` by the mass formula. It equals
  `numerator((q − 1)/12)` because of which elliptic classes occur, that is, which of the masses 6, 3, 2 appear.
- *The congruence vector gives the lower half of Mazur's theorem for `ℤ[T₂]` on this lattice.* `w` mod `N` spans a cyclic
  submodule of order `N` of `cusp/N·cusp` on which `T₂ = 3`. So there is a ring map `ℤ[T₂] → ℤ/N` with `T₂ ↦ 3`, and the
  index of the Eisenstein ideal is at least `N`.
- *Not proved here.* Mazur's equality: the index of the full Hecke algebra's Eisenstein ideal is exactly `N` (no deeper
  congruence). Emerton's identification of this module with the integral structure of `S₂(Γ₀(q))`. The carriers (Sage only)
  and the Fricke side (Sage only).

## 4. Doors: none of the record's doors applies, and none is constrained (the door written for it is §4b)

`scratch/door_scan.py` covers every door, equivalence and open statement:
- the sealed DAG (`dag/routes.jsonl`): 503 doors (`dag/ROUTES.md` §2), 86 equivalences, 5 open statements;
- the intake map (`dag/intake_graph.jsonl`): 153 doors, 34 equivalences, 12 open statements (one door is also open and is
  counted as open);
- 793 rows in all. Every row and its Brandt-facing hypotheses are in `door_scan.tsv`.

Two scans:
- **Brandt-facing hypotheses.** Hypotheses naming a Brandt certificate or level, Hecke or Brandt matrices, masses, the photon or
  cusp, integral lattices, towers, Gram, Born or height realisations: 64 rows (`door_scan.out`). Many are name clashes, for
  example `RH.Sections.mass` (a Mellin weight) and `RH.HilbertPolya.Tower`.
- **Arithmetic-type hypotheses.** A second scan for `ZMod`, divisibility, an index, ideals, `mod`, numerators or `ℤ`-valued
  vectors: 144 hypotheses. Every one is either `ℤ` as a Fourier index set (`RH.ConnesVSQuad` ground states,
  `RH.Letter.riemannHypothesis_of_theorem61_and_fact64`) or `¬ℓ ∣ N`, the coprimality of a Hecke prime and the level, in the
  two intake open statements `HeckeMatch.exists_primeHeckeSet_injective_cosets` and `HeckeMatch.geomFibreCount` (below).
- **Result.** No hypothesis in the record is an integral lattice, an index, a `ZMod` value or a congruence.

The routes the brief named, hypothesis by hypothesis:

**Brandt sites and couplings.** `RH.BrandtSites.rh_of_brandtCert_sites` and its Vitali form; in the DAG at
`Theorems.Thm_RH_BrandtSites_rh_of_brandtCert_sites`.
- `n`, `c`, `q`, `hg` (each `c k` good at `q k`): sealed at the 58 levels; the congruence adds nothing.
- `r`, `hr`: the sealed Ramanujan certificates.
- `F`, `lam`, `v`, `hv` (each `v k i` an eigenvector of `B` over ℝ for `lam k i`): `w` is integral but not an eigenvector,
  so it is not admissible.
- `hperp` (`m ⬝ v = 0`): the cusp side in the thesis's convention; any real cusp eigenvector meets it.
- `hne`, `σ`, `hσ`, `C`, `hC`: unrestricted.
- `hconv` (the open input: the site products converge locally uniformly to `xiLine`), or in the Vitali form `hbd` + `hseg`.
  These are statements about real eigenvalues and scales, where a congruence mod `N` is not visible.
- STATE §4 names this open input as "a choice of forms and scales made without the zeros". The carrier orbit is such a choice.
  Its angles follow the Plancherel law at 2 (§2), the spreading that row already records for all forms. So the congruence
  gives that choice nothing.

**Brandt ferromagnets.** `RH.BrandtSites.rh_of_brandtCert_ferromagnets` and its Vitali form.
- `c`, `q`, `hg`: as above.
- `β`, `σ`, `C` and their positivity: unrestricted.
- `hconv` (or `hbd`, `hseg`) on `wZ` with the real couplings `certJ (c k)`: integrality does not enter. Nothing is supplied.

**Tower limit.** `RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation` and `_wire`. Their hypothesis is
`limitWindowRealisation_statement = Nonempty LimitWindowRealisation`, with these fields:
- `p`, `I`: one prime for the whole system, so `n_p` is a single fixed number there and does not grow;
- `S : BrandtSystem p I`: each `B i : BrandtTower p` has complex matrices `T n`, real weights, and `photon_eigen`, `eichler`
  and `ramanujan` over ℂ; the fibre maps are linear maps over ℂ;
- `U`: a real-linear window map into the direct limit over ℝ;
- `orth`: `U g` is `limForm`-orthogonal to `photonLim`;
- `weil_eq`: `weilForm x g = −limForm(Ug, Ug)`.
None of these fields is integral. The congruence gives neither `orth` nor `weil_eq`. The unbundled door
`RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap` has the same inputs (`S`, `U`, `horth`, `hweil`).

**Born–height.** `RH.Thesis.BornHeight.riemannHypothesis_of_construction` and `nonempty_construction_iff`. `Construction`'s
fields:
- `E` (a real inner-product space) and `bornVec`;
- `F`, `heightForm` (bilinear over ℝ), `height_psd` and `heightVec`;
- `split`: `weilForm = ‖bornVec‖² + heightForm` on every pole-free window.
All are real. The congruence gives neither `height_psd` nor `split`. The H106 folder `plans_2026-11-17/gross_keating/` finds
`height_psd` free and everything in `split`.

**Hecke flow.** `RH.RicciHorth.rh_of_brandt_banach_clip` and `rh_of_brandt_banach_heckeClip`.
- `L` (real cascade levels), `p`, `hp`, `dt`, `N`, `X`: data.
- Photon-orthogonality of the clip: supplied by the sealed `B_heckeClip_H`. `w` lies in the photon-orthogonal part
  (`esForm_mass`), but that part needs no supply.
- `hbanach` (the open input: a uniform contraction `κ < 1` of the clipped forms toward the Weil form): analytic. Nothing
  is supplied.

**The other Brandt-data doors.**
- `RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya`: `h`, an eigenvector for `s(1 − s)` at each zero.
- The Gram doors (the Weil form as a Gram of `BrandtTower` vectors; the §7 negative "a Gram gives values of `L`"):
  `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (and its `Wire …_no_harch` form), `RH.WiringAuto.door_505`,
  `door_506`, `door_521`, `door_522`, `TestA.rh_of_eichlerGram_even`.
- `RH.WiringPass.riemannHypothesis_of_certified_gram_sectors`: `hc` and `hr` sealed; `he` and `ho` are the Weil form as
  tower Grams.
- `RH.YMPositivity.rh_of_brandt_realisations`: `hlim`, convergence of Gram kernels.
- `RH.Door4.rh_of_brandtZeroTrace`: arbitrary Ramanujan spectra, which its docstring says are explicitly not the Brandt
  spectra.
- `RH.WiringAuto.door_68`, `door_72`, `door_316`: `RamanujanBound`, on `weilForm` and `heckeW` windows over ℝ.
- `RH.HodgeRealisation.rh_of_hodgeRealisation`, the `RH.NaturalHodge` realisations, `RH.SymmetricLevels`,
  `RH.PhotonSector.riemannHypothesis_of_photonTower`, `RH.PhotonRenorm`, `RH.DoorCascade.rh_of_curveTowerLimit`,
  `RH.Shot.zeta_ne_zero_of_tower`: towers of real or complex data.
None has an integral field.

**The open statements.**
- Sealed: `widen_core_ge_three`; `windowRealisation_tower` (false as formalised: `windowRealisation_tower_false`);
  `goldenRH`; `sonin_trace_identity`; `eps_form_bound`. All are real-analytic.
- Intake: 12 open statements. Ten carry no Brandt hypothesis. The intake copy of `windowRealisation_tower` is the sealed one.
  Two in `plans_2026-11-07/weil_positivity/HeckeMatch.lean` do carry integral data:
  - `HeckeMatch.exists_primeHeckeSet_injective_cosets`: for a maximal order `Λ₁` and an Eichler order `R` in the definite
    quaternion algebra, `ℓ + 1` distinct elements of `R`'s prime Hecke set at `ℓ`;
  - `HeckeMatch.geomFibreCount`: the fibre count of the Hecke correspondence on `X₀(N)`.
  These are the local counts behind "rows sum to `ℓ + 1`", the inputs of the Weil–Eichler route (STATE §4, `HeckeMatch`'s
  two gaps). The congruence uses their consequence (the sealed row sums of `B₂`) and supplies neither.

**Verdict.** No door applies the congruence, and none is constrained by it. Every Brandt-facing hypothesis is a statement over
ℝ or ℂ (eigenvectors, forms, Gram realisations, convergence). Tensoring the integral lattice with ℝ forgets the index, the
quotient `ℤ/N` and the congruence. A door would need a hypothesis over ℤ, or over `ℤ_r`, on the Brandt lattices. That is the
thesis's missing "archimedean Eisenstein ideal" (§23), and no statement here has one.

## 4b. The door written (Tom: "Yes, write it"; "finish")

`rh_of_congruence_banach` applies the sealed `RH.Plans.DoorWiden.rh_of_brandt_banach`, on the Brandt–Banach (Hecke-flow) route.

| input | where it comes from |
|---|---|
| `nk`, `c`, `q`, `hq`, `hq2`, `hg` | any Brandt certificates good at primes `q k ≠ 2` (the sealed `c11 … c293` are such, with `good<q>`) |
| `L k` | `congrLevels`: the cascade level `(c k).cascadeLevel` |
| `U n k g` | `congrU`: `Σᵢ a n k g i · wᵢ/N_k`, the congruence vectors over the modulus; `cuspClass_eq`: `wᵢ/N = eᵢ − v/N`, the class's cusp component |
| `horth` (`B_k(U, H) = 0`) | **discharged**: `congrU_orth`, from `wᵢ ∈ cusp` (`eisenstein_congruence`, `sum_cuspClass`, `sum_congrSpan`) and the sealed `RH.RicciHorth.esForm_mass` |
| `hbanach` (a geometric contraction `κ < 1` of `|−B_k(U, U) − weilForm n g|` in `k`, at every `n ≥ 2` and pole-free window of level `n + 1`) | **open**, the door's named hypothesis; it carries all the content |

What the door does and does not use: the cusp components `wᵢ/N` of the classes span the whole cusp space over ℝ, so the
door is the sealed Brandt–Banach door with its vectors written in the congruence coordinates. It uses that each `wᵢ` lies in
the cusp lattice. It does not use the index or the congruence modulo `N`, which are invisible over ℝ. The same `horth` is
supplied on this route by the Hecke-flow clip (sealed `rh_of_brandt_banach_clip`, `_heckeClip`); the new door supplies it
without a flow.

Sealed whole on 2026-11-17: Tom ran `/usr/bin/python3 scripts/seal_whole.py seal EisensteinIndex`, which wrote `Vendor/Whole/Nov17/EisensteinIndex.lean`
(this file with only the header added), its `Vendor.lean` import, its `statements.lock` hash and its `dag/transfer.yaml` row,
and set the backlog row to `SEALED(whole file)`. Its output: `lake build Vendor` passes, 0 theorems outside the three standard
axioms.

## 5. Not read, not done

- The thesis's §23.3 onward, beyond its first two bullets, and §24, are not read.
- Levels 349 and 431, the thesis's other two, are not checked: they are outside the certified range.
- `T_ℓ` for `ℓ ≠ 2` on the sealed data: only `B₂` is sealed, so the `ℓ = 3, 5, 7` orbit tests use Sage's matrices.
- In Lean: Mazur's upper bound, the carriers, and the Fricke statement; `hbanach`.
- The lean-lsp axiom check was not run: other sessions' idle lean-lsp workers held 11 processes (five at 5.7 GB). The one
  compile was `lake env lean`, which exits and frees its memory; `#print axioms` in the `.out` is the kernel's answer.
