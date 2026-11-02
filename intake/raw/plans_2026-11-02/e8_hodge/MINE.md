# E8 / Hodge thread: mined from the thesis and the old thesis (2026-11-02)

Tom: "the e8 hodge to connect the two sides might be it" and "its not in lean really but in the thesis_final chapters and old thesis".
Read-only search; grep, then read the hits. Nothing built, nothing run. All quotes are from files read as data.

Paths. `TF` = `/Users/tomblackburn/Developer/new-physics/thesis_final`. `ARC` = `/Users/tomblackburn/Developer/new-physics/archive`. `P1101` = `intake/raw/plans_2026-11-01` in rh-lean.

## 0. Verdict first

- **The sentence "E8 Hodge connects the two sides" is not written anywhere in the corpus.** The word "Hodge" (as Hodge index, or Rosati) and the word "E8" meet in exactly one place that bears on RH: the closure mechanism of `TF/14_number_theory/proof_classical_rh.md` §5 (lines 135-179). The Mordell-Weil E8, the Hodge index and the 240-bridge sit in four other files, but the corpus never joins them. The join is a hypothesis Tom is making now. This file states it as such.
- "Langlands prime" does not occur as a phrase anywhere (grepped `new-physics`, excluding Refs). The nearest objects are Jacquet-Langlands at the level-167 and the golden primes. See §1.F. Ask Tom what he meant.
- "Hodge" in the old thesis (`ARC`) means Hodge duality of the exterior algebra in R^9, not the Hodge index. See §1.G.
- The NS lattice of a rational elliptic surface is the odd lattice I_{1,9}, not U + E8(-1). The even lattice U + E8(-1) = II_{1,9} has the same real form (signature (1,9)) and the same E8 piece. The thesis calls the Lorentzian version II_{9,1} = E8 + II_{1,1} (§1.D). Do not let the odd/even slip into a Lean statement.
- E8 has rank 8 and positive-definite Gram. The Weil form on pole-free windows has infinite rank. So E8 cannot be the whole cohomology; at best it models a finite-level (Hecke/Brandt) truncation. The thesis says the same (see §2, "honest disanalogy").

## 1. Tom's claims, with file:line

Tier key: **T** known theorem; **C** computation (receipt named); **K** conjecture or open; **A** prose analogy or identification.
Line numbers are for the file named; `TF` omitted after the first mention in each row where unambiguous.

### 1.A  E8 as the Mordell-Weil / Shioda lattice (elliptic curves + E8)

| # | Claim | Where | Tier |
|---|---|---|---|
| A1 | Tom: "rank is moveable, it's just on the template" = Shioda-Tate: "On every rational elliptic surface: MW rank + Σ(fiber degeneracy) = 8." | `16_riemann_hypothesis/rank_dft_writeup.md:66-68`; `proof.md:20589` | T (Shioda-Tate, rho=10); the reading is A |
| A2 | The pencil of cubics through 8 general rational points is the universal rational elliptic surface; "Shioda MW lattice = E8, the 240 minimal sections = the roots." Rank >= 8 per fibre "by geometry". | `rank_dft_writeup.md:72`; `proof.md:20552-20560` | T (Shioda 1990); C (receipt 215, `sage/_out/215*`, regulators 1.0e9, 4.6e8) |
| A3 | Rank >= 9 certified at fibre (1:20), epsilon = -1, regulator 516254.56. | `rank_dft_writeup.md:94,101,127`; receipt 219b | C |
| A4 | "Elser-Sloane question on the rank lattice is answered by theorem": section Gram is I + J, det 9, **index 3 in E8**; the golden fold gives shells 24+24+144+24+24. "Flag: the frame's index is 3 = n_c." | `rank_dft_writeup.md:102,111`; `proof.md` 2026-08-24 entry "222 SERIES SEALED"; `16_riemann_hypothesis/sage/222_elser_sloane_on_mordell_weil.sage`, `222b_es_mw_difference_gram.sage` | T (Shioda intersection formula); the n_c reading is A |
| A5 | Tom: "it's the projection that eats it." Fibration = projection; Shioda-Tate = accounting of the kernel; "same verb as Elser-Sloane on the crystal". | `rank_dft_writeup.md:112` | A |
| A6 | Second E8 copy = the Fricke fold t -> N/t; MW(unfolded) contains MW+ + MW-; "design work", not done. | `rank_dft_writeup.md:79` | K (design) |
| A7 | Rank = mean Frobenius deficit: "mean a_p = -1.06 - 0.93 rank (Pearson -0.911, n = 309)". "Mordell-Weil rank in the Frobenius signal a_p, clipped by Hasse." | `rank_dft_writeup.md:25,35` | C (receipts 212/212b) |
| A8 | Golden surface A_f has MW group Z[phi]P (rank 2, Kolyvagin-Logachev on the computed L'(f6,1) = 0.8196). Lepton ladder = unit orbit. | `05_brandt_hamiltonian/chapter.md:1003-1030` | T given the computed derivative; the mass reading is A |
| A9 | Néron-Tate height on A_f(Q) is the **trace form** Tr(w x^2) (positive definite), not the norm form Tr(w x xbar). "There is no lattice isometry exchanging the two E8 shells." | `11_qm_brandt_arithmetic/chapter.md:2678-2683`; `12_cosmology_gravity/chapter.md:159`; receipt 137(2) | T/C |
| A10 | Gross-Zagier: Néron-Tate height of the Heegner point proportional to L'(f,1)L(f x chi_D,1). "Hodge pairing (DY)" is an Eisenstein-degree term. | `16_riemann_hypothesis/L_AUTOMORPHIC_BRIDGE_2026-09-20.md:25,70,118,408,613` | T cited; the transfer is open |

### 1.B  E8 with the Hodge index / Weil / "the two sides" (the actual thread)

| # | Claim | Where | Tier |
|---|---|---|---|
| B1 | Tom (relayed by the coordinator): "the parabolic needs to be a complex plane, and our Wick rotations and [the Rosati involution]." Weil's RH for curves is mapped onto the construction. | `16_riemann_hypothesis/notes/parabolic_carrier_2026-08-31.md:396-405` | request; section is A + cited T |
| B2 | Hodge index on NS(CxC): signature (1, rho-1); Rosati positive definite; Frobenius pi pi' = [q] forces \|alpha\| = sqrt q. | `parabolic_carrier_2026-08-31.md:410-430` | T (Mattuck-Tate, Grothendieck, Mumford) |
| B3 | **Three different "one positive" statements, not to be conflated:** (1) Hodge index (1, rho-1); (2) the crystal's R3: deg(psi) = Nrd positive definite on Hom(E_i,E_j) = L_ij; (3) the project's Krein signature (8+, 7-), tr J = 1. | `parabolic_carrier_2026-08-31.md:463-486` | T for (1)(2), C for (3) |
| B4 | **The honest disanalogy:** "there is no evident finite-dimensional 'Néron-Severi group' for the continuous/Eisenstein spectrum - only the infinite-dimensional L2 positivity, which supplies SIGN (Ward) but not SHAPE." The Hodge-index statement for the parabolic object is "equivalent to Gap A" (RH-strength). | `parabolic_carrier_2026-08-31.md:491, 513-518` | K |
| B5 | **The closure mechanism.** "This is the function-field playbook (Weil's RH proof = Hodge index = intersection positivity) pointed at a specific variety: the O(2,32) Shimura variety of the rootless lattice, with the photon as the U(1) in E8 Cartan direction." | `14_number_theory/proof_classical_rh.md:151-157` | K (specified, not closed) |
| B6 | **Identification I** (the single missing step): the regularized Borcherds/theta lift on O(2,32) at the rootless lattice, restricted to the U(1) in E8 Cartan direction, "carries the completed L-function zeta(s)zeta(s-15)" so that Gross-Keating non-negativity "becomes the windowed positivity of zeta's Weil form (Lemma L)". Theorem C: Identification I => Lemma L => RH. | `proof_classical_rh.md:162-170, 179-184`; flagged `open:bw32-borcherds-lift-at-167` | K |
| B7 | The photon's home: BW32 (rootless, "no roots - no norm-2 vectors, hence no H(1) Heegner divisor, hence no mass term"); "the protection is purchased exactly (240 = \|Phi(E8)\| copies of f16)". | `proof_classical_rh.md:141-147` | T for the lattice facts, A for the physics |
| B8 | 240 bridge: Theta_BW32 = Theta_Lambda24 * Theta_E8 - 240 f16; f16 = E4 Delta. | `14_number_theory/chapter.md:578-597`; `007_240_bridge.sage` (named, not located) | T |
| B9 | The cascade E8 -> D16+ -> Lambda24 -> BW32; photon = Eisenstein spine L(E_{d/2},s) = zeta(s)zeta(s-(d/2-1)) "lives purely in the vapor". "The bridge from graph-RH to classical RH ... is the open identification." | `chapter.md:601-626` | T for the identities; A/K for the physics |
| B10 | Elser-Sloane positivity: E8 Cartan positive definite (det 1); golden cut gives G_par eigenvalues {0.541, 1.753, 2.350, 3.355} > 0. **Own caveat: "positivity of a different finite matrix does not close it."** | `chapter.md:818-840`; `experiments/sage/ch13_engagements/129_elser_sloane_positivity_descent.sage` | C; the bridge to Weil is K |
| B11 | Lorentzian extension: Boyle-Mygdalas II_{9,1} = E8 + II_{1,1}, discrete scale invariance under the Salem number lambda_0 (Perron eigenvalue of the E10 Coxeter element), offered as "the archimedean Frobenius", i.e. a q^Z module as an even self-dual lattice. Proposed consequence: S-uniformity. | `chapter.md:845-870`; `04_substrate/chapter.md` §4.5.4 | A (candidate) |
| B12 | The pincer: RH <=> mu_lambda >= 0 for every lambda (A_lambda = T*T, CCM). Gap = edge positivity of A_lambda; "matter (cuspidal) analogs hold with margin; the photon's holds with zero slack". | `proof_classical_rh.md:251-296` | T (CCM, Weil) + K |
| B13 | Tom 2026-09-04: "you could use E8" for the structural sources of real-rootedness: E8 Gram symmetric => real-rooted; limit is the problem ("level tower's limit is Plancherel, not the zeros"). | `16_riemann_hypothesis/BRIDGE_RECORD_2026-10-21_to_25.md:1099-1104` | A |
| B14 | Two quasicrystals "never joined": the geometric E8 -> H4 fold (receipts 65, 214, 215) and the arithmetic comma set (RH-equivalent constant C(S) = exp(o(k))). "Deuring window as acceptance window, Fricke dual as perpendicular side ... is not in the thesis and was not asserted." | `BRIDGE_RECORD_2026-10-21_to_25.md:863-868` | record of a non-claim |
| B15 | Tom's design principle: T built from two sharp packing termini (d8: E4 = Theta_E8; d24: Theta_Leech = E4^3 - 720 Delta), zeta = interpolation between them at the harmonic midpoint 12 = HM(8,24). Tom: "you aren't taking advantage of sphere packing." | `16_riemann_hypothesis/proof_digest.md:484-487, 702` | A (design) |
| B16 | Von Mangoldt 7/8 "IS b/rank(E8)" (b = 7). Whether more than coincidence "is open". | `14_number_theory/chapter.md:918-927` | C (numerology, own flag) |

### 1.C  E8 and the finite-place side (Brandt, icosians, CM)

| # | Claim | Where | Tier |
|---|---|---|---|
| C1 | "The gas is packed in E8" (Tom). 15 sites = 15 supersingular curves; cascade 1+2+4+8 = 15, one E8 shell per curve; Theta_E8 = E4 has real chemical potential (photon type). | `THE_PICTURE_2026-09-06.md:31-36` | T for Theta_E8 = E4; "packed" is A |
| C2 | Spinor bridge 240 = 15 x 16 (E8 roots = 15 Brandt states x 16-spinor); "positivity descent" is the identification. | `16_riemann_hypothesis/proof_digest.md:265` | C (sage 17/19) + A |
| C3 | Golden Euler element alpha = (a + i - phi j - 2k)/2 sits inside the icosian E8; Trd = a, Nrd = 2, Z[phi, alpha] is the full CM integer ring (disc 1025); exactly 60 norm-4 elements; the -7 and -8 charge forms come out as Gram dets 7 and 8; B_{167,inf} tensor Q(sqrt5) = (-1,-1)_F. | `E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md:5, 126`; `experiments/sage/icosian_cm_chemical_bridge.sage` (46 checks), `notes/Turok Correspondance/notebooks/136_icosian_basechange_167.sage` (81 assertions) | C, exact; the physics bridge is A |
| C4 | E8 golden plane has Gram 8I (stored metric), scaled by 1/2 equals the reciprocal-Eichler Gram 2I of the level-167 Brandt golden basis. "Finite q=2 metric/operator bridge ... not an RH proof." Lean exists in Tom's tree. | `16_riemann_hypothesis/lean_rh_final/RHClose/E8BrandtGolden167.lean` (321 lines), `E8TwoGoldenPlanes.lean`, `E8NodeTransfer.lean` | C + kernel-checked |
| C5 | Hurwitz/Ricci: Ricci-flow surgery 15 = 12 + 3 and the charpoly split (x-3)(x^2+x-1)Q12 are one decomposition. | `proof_digest.md:664` | C |
| C6 | K3 lattices: banana K3 lattice E8(-1)^2 + U^3 (as quoted); Apéry K3 NS = U + E8(-1)^2 + <-12>; Hassett L0 = A2 + U + U + E8 + E8. "E8^2 is NOT an electron-discriminating fingerprint" (generic K3 lattice). | `09_strong_yangmills_qed_precision/chapter.md:1644`; `.../review_checks_2026-10-18/m24_k3/README.md:64`; `agents.md:379-385` | T (lattices); identification flagged |

### 1.D  Ricci flow

| # | Claim | Where | Tier |
|---|---|---|---|
| D1 | Tom 2026-08-24, "closing identification": **Ricci flow IS the fibration's projection (Song-Tian)**; "Shioda-Tate = the projection's bookkeeping; Song-Tian = the same projection as a FLOW; the weld's mass normalization = its spectral twin." Boundaries stated: rational pencil (kodaira -inf) and K3 (kod 0) are outside Song-Tian's hypotheses. | `16_riemann_hypothesis/proof.md:21006-21020` | A with T anchor |
| D2 | Discrete Ollivier-Ricci flow on B2(167) gives surgery 15 = 12 + 3 (cuboctahedron + colour markers), decoupling Eisenstein and cuspidal sectors. | `16_riemann_hypothesis/Classical RH from Wick Rotation and Ricci Flow on Supersingular Isogeny Graphs.md` (abstract); `proof_digest.md:270` | C; the RH proof claim in that paper's abstract is the paper's, not graded here |
| D3 | One gravity: Ollivier-Ricci flow dw/dt = -kappa w = Connes-Chamseddine spectral action = Born/Ward normalization (r = 0.99). | `proof_digest.md:270` | C (r) + A |
| D4 | The chemical-potential/BPS phase flow vs the saved Ricci trajectory: sampled turnaround at flow time 30 "is incompatible with this autonomous fixed-charge, single-phase law". | `E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md:Sec 4`; `CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP_2026-09-06.md` (listed, not read) | C (negative) |
| D5 | Compression-only dynamics: "RH = the second law of the substrate applied to the zero configuration"; Riemann flow dg/dt = -2Rm; "RH = the stability theorem of the Riemann flow's steady soliton." | `14_number_theory/proof_classical_rh.md:769, 732-870` (§14, §14.1) | K |

### 1.E  Hopf fibration, octonions, S^15 -> S^8

| # | Claim | Where | Tier |
|---|---|---|---|
| E1 | Hopf S^1 -> S^7 -> CP^3: 6 observable real dimensions + the S^1 fibre over [111] as time; special-Fano varieties are hypersurfaces in the CP^7 projectivization. | `05_brandt_hamiltonian/chapter.md:694`; `04_substrate/chapter.md:497,678-681` | A; Hodge numbers of the hypersurfaces are C (below) |
| E2 | Tom's framing: "time = the Hopf S^1 fiber over [111] ... observable 3+1 is the SHADOW/projection of the higher-dim crystal". | `agents.md:475-478` | A |
| E3 | Hopf/cascade/jitterbug synthesis (Tom, 2026-07-09): cascade 23 -> 67 -> 107 -> 167 via T_k = 3,6,10,15, ends where T_5 = 15 matches CP^3; Wick = jitterbug = S-transform; 4 quarter-turns = one golden spiral turn. "One honest gap named": the closed loop at the cascade primes doesn't constrain other primes. | `proof.md:16925-16950` | A, gap stated |
| E4 | Discrete Hopf S^15 -> S^8 (octonionic S^7 fibres), Castro-Perelman 2024: Barnes-Wall 4320 = 18 x 240 (S^8 cross-polytope x E8 fibre); Leech 196560 = 3 x 240 x 273. Framework reads 3 as the E8^3 generation face, and 819 = 7*9*13. | `04_substrate/chapter.md:7253-7270`; `04_substrate/sage/57_castro_barneswall_leech_factorizations.sage` | T (factorizations), A (3 = generations) |
| E5 | The E8 Hopf-fibre 24-cell: 240 = 10 x 24 (`e8_ten_24cells`); quaternion frame of a D4 24-cell is the Clifford frame of the Dirac operator. | `10_sm_lagrangian/chapter.md:1288-1296` | C + A |
| E6 | Hodge numbers of the special-Fano hypersurfaces: P^8[3] has h^{4,3} = 84; P^5[3] gives 20+1; P^7[4] gives 1107+1. Two independent computations; fixes a "Hodge-label" error. | `05_brandt_hamiltonian/chapter.md:680-692`; `sage/02b_cp3_hodge_verification.sage`; `agents.md:459-465` | C (this is Hodge numbers, not Hodge index) |
| E7 | S6 octonionic eversion Lean note (listed, not read). | `16_riemann_hypothesis/S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md` | - |

### 1.F  Langlands

- **No "Langlands prime".** What exists: Jacquet-Langlands is used at every level in the corpus: Theorem 14.1.2 (`14_number_theory/chapter.md:88-93`), "Jacquet-Langlands exact" on charpoly(B2(167))/(x-3) = Hecke polynomial (`notes/Turok Correspondance/7_verification_ledger.md:122`), and the golden primes 167, 67, 73, 103, 193 (`16_riemann_hypothesis/RH_PROOF_PATH_2026-09-11.md:1663`). Level 197 is the unique level with a rational newform (elliptic curve E197) (`ARC/theory_gold/physical_picture.md:917`). Tier T for JL; the physical role is A.
- Likely referents for Tom's phrase (my guess, not in the corpus): the supersingular/golden primes where the quaternion algebra B_{p,inf} transfers to the modular side, or "Langlands" as a label for the Eisenstein/cuspidal split. Ask.

### 1.G  Old thesis (`ARC`)

- E8 = F4 x G2 branching: 248 = (52,1) + (1,14) + (26,7). The vacuum series at level p is "the character decomposition of the E8 adjoint ... organized by Hodge duality in R^{hvF4}, evaluated at the CM point of Q(sqrt(-p))" (`ARC/theory_gold/derivation_of_alpha/vacuum_deep_structure.md:291-313`); the 4x2 matrix pairing (c_k, c_{9-k}) is "Hodge duality in R^9", 9 = rank(E8) + 1 (`:116-122`; `fano_vacuum_structure.md:62-78`; `ARC/publications/alpha_derivation/alpha_from_d3.md:322`). 21 PASS in `ARC/experiments/exterior_algebra_e8.wl`. **This is exterior-algebra Hodge star, not the Hodge index.** Tier C (counts) + A.
- "Hodge structure" of E197: j(tau) = 240^3/197, period lattice (`ARC/paper_gold/paper_gold.md:911`). Language only.
- E8 branching + McKay + Fano: `ARC/paper_gold/verification/26_e8_branching_mckay_fano.sage`.
- No Hopf/E8 or Langlands/E8 prose of substance in `ARC` beyond the Elser-Sloane citation (`ARC/publications/paper3_precision/paper 3 research.md:57`).

### 1.H  Not read (only listed by grep)
`CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP`, `DIPOLE_INVOLUTION_WEDGE`, `CONNECT_CH*` (grepped for Hodge/Néron only), `proof_digest.md` (grepped), `Refs/*` (not read), `ARC/TOE`, `ARC/formalization`, `ARC/project`.

## 2. "The two sides", and the mechanism

The corpus uses "the two sides" for several different pairs. In decreasing order of fit to "E8 Hodge connects them":

1. **Matter/cuspidal/finite-place side (the done half) versus photon/Eisenstein/archimedean side (zeta, the open half).** This is the split Tom's Hodge-index language is aimed at.
   - Done half: Deligne bound = Rosati/Hodge positivity; Nrd positive definite; B2(167) cuspidal eigenvalues on the Ramanujan circle. (`notes/reiman_next.md:13` "per-prime Frobenius positivity is done"; `parabolic_carrier:463-486`; `proof_classical_rh.md:56-86` Prop sigma: zeta lives only in the Eisenstein sector.)
   - Open half: "the Eisenstein eigenvalue (q+1) is out of band - it has no Hasse/Hodge positivity" (`notes/reiman_next.md:13`).
   - Note: `reiman_next.md` is a pasted assistant reply, not Tom's prose. Its content matches Tom's relayed instruction in B1.
2. **Positivity side versus operator side** (explicit-formula): "The single OPEN step (the same wall from both sides): Positivity side: W(g) = pole + arch - primes >= 0 for all g. Operator side: H = xp self-adjoint with the golden boundary ... Closing EITHER closes RH." (`experiments/sage/ch13_engagements/RH_PICTURE_LOCKED_2026-05-31.md:54-61`.) Also pincer: RH <=> mu_lambda >= 0.
3. **Euclidean versus Lorentzian** (E8 versus II_{9,1} = E8 + U; Krein (8+,7-)); and **geometric E8 -> H4 quasicrystal versus arithmetic comma quasicrystal** ("never joined", `BRIDGE_RECORD:863`).
4. **The two termini d8 (E8, Theta = E4) and d24 (Leech, Theta = E4^3 - 720 Delta), with zeta as the interpolation** (`proof_digest.md:702`; `proof_classical_rh.md` §14 j-form, Z_Lambda/L_Delta = -65520/691).
5. RH and Yang-Mills ("one OS reconstruction, two prizes", `proof_classical_rh.md:859`). Probably not what Tom means here.

**The specific mechanism proposed (reading of 1 plus B5/B6, B14 as the closest text):**

> E8 is the object that sits on both sides at once. Its **Gram form is positive definite** and, through the Mordell-Weil/Shioda dictionary, it is the **negative-definite orthogonal complement of the trivial lattice** in a Lorentzian Néron-Severi-type lattice. That positivity is the Hodge index theorem. Its **theta series is E4 = 1 + 240 sum sigma_3(n) q^n**, an Eisenstein series, so its L-function is zeta(s)zeta(s-3). So one lattice carries (i) Rosati/Hodge positivity (matter, finite place) and (ii) the zeta Euler product (photon). The photon is the one positive direction (the ample class); the pole-free windows are its orthogonal complement; the open step is to realise the archimedean Weil form as the E8-type negative-definite form on that complement. The thesis's own route to that realisation is Identification I (theta lift on O(2,32), photon = a U(1) in the E8 Cartan, Gross-Keating positivity), unproved.

Everything past "negative-definite orthogonal complement" is my synthesis of the cited rows, not a quotation. The weakest link, in the thesis's own words: B4 (no finite-dimensional NS group for the Eisenstein spectrum; Ward gives sign not shape) and B10 (a different finite matrix is positive).

Further mathematical context, none of it in the corpus: Faltings-Hriljac (arithmetic Hodge index) gives positivity of the Néron-Tate pairing on arithmetic surfaces over O_K, a statement about heights, not about zeros of zeta. It applies to X -> Spec O_K of relative dimension 1. The surface that RH needs (Spec Z x_{F1} Spec Z, `reiman_next.md:27`) is not of that kind. Shioda's MW height on E8 is that same positivity for rational elliptic surfaces over a field.

## 3. Status of each claim

Known theorem: A1, A2 (Shioda), B2, B8, C1 (Theta_E8 = E4), E4 (factorizations), JL (§1.F), A8 given the derivative, A9.
Computation with receipt: A2 (215), A3 (219b), A4 (222 series; the E8 recovery numerically *failed* by Tate's O(1) and was answered by theorem), A7 (212/212b), B10 (129), C3 (icosian, 46 + 81 checks), C4 (kernel), C5, E6 (02b).
Conjecture or open: B4, B5, B6, B11, B12, A6, D5, B14.
Prose analogy or identification: A5, B13, B15, B16 (own flag), D1 (Song-Tian, with stated hypotheses outside the cases), D3, E1-E3, E5 (reading), C1 "packed", G (Hodge duality is a name only).
**Negative or cautionary records in the corpus, to keep:** B3 (three "one positive" statements, not to be conflated), B4, B10, `E8_CM_BPS:Sec 4` (flow turnaround), C6 (E8^2 generic), B14 (non-claim), A4 (numerical E8 recovery failed), `E8_CM_BPS:Sec 5` (D16+ has an extra eigenvalue 2).

## 4. Mapping onto our Lean objects

Our side (already in rh-lean or `P1101`):
- `RH.Hodge.HodgeHyp B H := ∀ D, B D H = 0 → B D D ≤ 0` (`P1101/hodge/Hodge.lean:42`); `hodge_index_abstract` (`:144`); `photonFree_iff_hodgeHyp` (`:180`) with `B = negForm A₀ = -toBilin' A₀`, `H = x₀`, `A₀ x₀ = c` (pole vector); `pfSpan_iff_hodgeHyp` (`:270`); `weil_hodgeHyp_iff_index_le_one` (`:278`).
- `RH.Paths.WeilHodge.rh_iff_weilHodgeIndex` (`P1101/paths/WeilHodge.lean:35`): `RiemannHypothesis ↔ ∀ x>1, ∀ g window, poleMoment g = 0 → ¬ (0 < -(weilForm x g))`.
- `RH.Paths.SpecZ.SpecZCohomology` and `rh_of_specZCohomology` (`P1101/paths/SpecZCohomology.lean`): `weilForm x g = ‖U x g‖²` on pole-free windows. Its header gives the dictionary: h⁰ and h² = the two poles (s = 1, s = 0); Serre duality = flip w ↦ -w; χ = 2M₀² - W; photon = ample class; h¹ = W_x.
- `RH.Paths.WeightDynamic.eisenstein_L` (`P1101/paths/WeightDynamic.lean:43`): L(σ_j, s) = ζ(s)ζ(s-j) for Re s > j+1; zeros appear twice, offset j/2 (E8: j = 3, zeros at 1/2 and 7/2).
- Sealed: `Thm_RH_Hub_leaf_iff_photonFree`, `..._leaf_iff_mathlibRH`, `Thm_RH_ConnectWeil_pfSpan_iff_index_le_one`, `..._pfSpan_iff_pfMat`, `Thm_RH_Thesis_PhotonSplit_photon_split`, `Thm_RH_KreinLanger_eichlerRealisation_posSemidef`, `Thm_RH_Stitch_B2_photonFree_le_two`, `Thm_RH_LocalWeil_orbitGram_posSemidef_of_photonFree`, `Thm_RH_Thesis_SigmaLocalization_sigma_localization` (k = 2), and `Thm_RH_Thesis_GoldenFive_{coxE8_pow_thirty, goldE8_eq, goldE8_golden}` with `Definitions/Def_RH_Thesis_GoldenFive.lean` (`coxE8`, `goldE8`, `brandt167`: bare integer matrices; **nothing sealed ties `coxE8` to Mathlib's `CartanMatrix.E₈`**).
- Already drafted, not verified by me: `intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean` (573 lines): E8 positive definite by an LDL certificate, `lattice_hodgeHyp` for `latB` = U ⊕ E8(-1) with `Hcls`, `lattice_signature_1_9`, `shioda_e8`, `height_int`, a 240-element `rootList`. Treat plan items 3 and 4 below as covered by that draft pending its check.

| Hodge.lean / Weil object | E8-side object | Basis in the corpus | Status |
|---|---|---|---|
| ample class H (photon, `x₀` with `A₀x₀ = c`) | the one positive direction of the Lorentzian lattice (the U / II_{1,1} factor of II_{9,1} = E8 + II_{1,1}); in Weil's proof H = f₁ + f₂ | B11, proof_classical_rh §5 ("time = Elser-Sloane projection", Krein tr J = 1); `Hodge.lean` §2 | identification; plan item 3 realises it as a lattice |
| pole-free windows `c ⬝ᵥ w = 0` = H^⊥ | the negative-definite complement: A1(-1)+E8(-1) for an H of norm 2 in II_{1,9}; E8(-1) exactly is the complement of the whole trivial lattice T = <O,F> | Shioda (A2); A1 | T for the lattice; no map from windows is given anywhere |
| two poles s = 1 and s = 0 (h⁰, h²) | the hyperbolic plane T = <O,F> or <f₁,f₂> (U: x·x = 0, x·y = 1) | `SpecZCohomology.lean` header; Weil on CxC | dictionary only (mine) |
| flip w ↦ -w (functional equation, Serre duality) | no counterpart found. The natural candidate is the inverse map P ↦ -P on the MW lattice (acts as -1 on E8) | none in the corpus (the Fricke fold t ↦ N/t, A6, is the thesis's own candidate for the second E8 copy) | open; do not assert |
| Weil form `weilForm x` (restricted to pole-free windows) | the **height pairing** -B|_{T^⊥} = E8 Gram on the MW lattice (finite place); at the archimedean place no counterpart | A4, A9 | the E8 Gram is a *finite-rank* object; the Weil form on a window span has an arbitrary-size Gram. Only a Hecke-level truncation can be E8 (B4) |
| `gram x φ` on a finite window span ι | B2(167) Eichler/Brandt Gram (15-dim) with photon = all-ones (B·1 = 3·1); 15 = 1 + 14; Krein (8+,7-); E8 golden plane Gram 2I equals the Eichler golden Gram | C2, C4, B3(3), sealed KreinLanger `eichlerRealisation_posSemidef` | finite-place Hodge, not the Weil form |
| `U x` in `SpecZCohomology` (isometry into a Hilbert space with `‖·‖² = weilForm`) | an isometry into R^8 with E8 Gram (or R^{1,9} with the Lorentzian form, landing in H^⊥) | the O(2,32) lift (B6) | specification only; rank obstruction above |
| `eisenstein_L` j = 3 | Theta_E8 = E4: coefficient 240 σ₃(n) = number of E8 vectors of norm 2n; L = ζ(s)ζ(s-3) | B8, B9, C1 | the one place where an E8 *positive-definite form* and ζ are joined by an **identity**, not an analogy |

Net: the E8-Hodge side is an exact, finite-dimensional Hodge-index instance (a positive-definite height pairing on the complement of an ample/trivial lattice). The Weil form is the same shape (one exceptional direction, definite complement), and `Hodge.lean` already proves that equivalence for it. What no file supplies is a linear map from windows to an E8 / Lorentzian lattice that is an isometry. That map would be the content of RH.

## 5. Lean formalization plan (up to 5 statements, ranked by value to RH via Hodge index)

Everything here is finite-dimensional or interface-level; none closes RH. The ranking is by how much each statement sharpens or tests the Hodge route.

1. **The Hodge-realisation interface (highest value).** Define a structure `HodgeRealisation` giving, for each support `x > 1`, a real vector space `N x` with a symmetric bilinear form `B x`, a class `H x` with `0 < B x (H x) (H x)`, `HodgeHyp (B x) (H x)`, and a linear `U x : (ℝ → ℝ) →ₗ[ℝ] N x` such that for every pole-free window `g`: `B x (U x g) (H x) = 0` and `weilForm x g = -(B x (U x g) (U x g))`. Theorem: a `HodgeRealisation` gives `WeilHodgeIndex`, hence `RiemannHypothesis` (via `rh_iff_weilHodgeIndex`); and the existing `SpecZCohomology` is the special case with a definite `B`.
   - What it uses: `Hodge.lean` (`HodgeHyp`), `WeilHodge.lean`, the sealed Hub leaves. About 40 lines.
   - Value: it states Tom's hypothesis in the type the Hodge route already uses, and makes "E8 or II_{1,9} as `N x`" a precise question. Add the instance statement "if `N x` is the lattice `U ⊕ E8(-1)` of item 3, then the hypothesis forces rank(U x) <= 10", then prove the corollary that this contradicts any window span of larger Weil-Gram rank. That records the rank obstruction as a theorem instead of a remark.
   - Mathlib: `LinearMap.BilinForm`, `Submodule`. Nothing new.

2. **The finite-place Hodge statement at level 167 (the "done half" as `HodgeHyp`).** For the Brandt/Eichler Gram `G` of B2(167) in the sealed Definitions and the photon vector `1` with `G 1 = 3·1` (or the sealed analogue), `HodgeHyp (negForm G) 1`, equivalently photon-free positivity on the 14-dimensional cuspidal block. Then `index_le_one_of_photonFree`: no two-dimensional negative subspace.
   - What it uses: `photonFree_iff_hodgeHyp`, sealed `eichlerRealisation_posSemidef`, `Thm_RH_Stitch_B2_photonFree_le_two` / `LocalWeil_orbitGram_posSemidef_of_photonFree` (whichever states the statement). About 60 lines of glue; the work is in locating the exact sealed form.
   - Value: this puts the proved half and the open half in the same HodgeHyp vocabulary, so the "two sides" differ only by whether `B` is the finite Eichler Gram or the Weil Gram. It makes Tom's split a Lean statement.

3. **The Lorentzian E8 lattice as a Hodge instance (the template).** On `Fin 10 → ℝ` (or `Sum (Fin 2) (Fin 8)`), `B = U ⊕ -E8` with `H = e + f`: `HodgeHyp B H`; `sigPos = 1`, `sigNeg = 9`; the complement of the trivial lattice `⟨e, f⟩` is `E8(-1)`; the height `h(v) = -B v v` on it is positive definite and even; height identity `h = 2·(v·E8·v)/2` over ℤ; 240 vectors of height 2.
   - Already drafted in `intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean` (`lattice_hodgeHyp`, `lattice_signature_1_9`, `shioda_e8`, `height_int`, `rootList_length = 240`). Needs a build and a review before use.
   - Mathlib: `CartanMatrix.E₈`, `E₈_det`, `E₈_transpose`, `Matrix.PosDef`, `QuadraticForm.sigPos/sigNeg` (`LinearAlgebra/QuadraticForm/Signature.lean`). Mathlib has the det and symmetry of E₈ but not positive definiteness; the LDL certificate in the draft supplies it.
   - State clearly in the docstring that this is the **even** lattice II_{1,9}; the rational elliptic surface's NS is the odd I_{1,9} with the same E8(-1) = T^⊥.
   - Value: it is the reference instance of the hypothesis in item 1, and the only form in which "E8 Hodge" is a literal theorem. Low direct value for RH; high for keeping the claim honest.

4. **E8's theta/Epstein function equals ζ(s)ζ(s-3) (the one identity joining a positive-definite form to ζ).** Two layers:
   - Layer a (now, Mathlib only): `LSeries` of the `E₄` q-coefficients `240·σ₃(n)` equals `240 ζ(s) ζ(s-3)` for `Re s > 4`, from `NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean` (coefficient `-(2k/B_k) σ_{k-1}`, with `B_4 = -1/30`) and `WeightDynamic.eisenstein_L` at `j = 3`. Check the Bernoulli normalization first.
   - Layer b (needs a vendor or port): `Θ_E8 = E₄`, i.e. `#{v ∈ E8 : ⟨v,v⟩ = 2n} = 240 σ₃(n)`. Route: weight-4 modularity of the lattice theta (Poisson summation for a unimodular even lattice) plus `ModularForm.dimension_level_one` (`M_4` has dimension 1, normalise by `a_0 = 1`). Mathlib lacks lattice theta. Tom's tree has `SpherePacking/Dim8/E8/Basic.lean` and `ThetaExtremal.lean` (kernel-grade, per `proof_digest.md:140,182`): a vendor candidate, to be read end to end first. Small cases `n = 1, 2` (240, 2160) are decidable on the draft's `rootList` and shell enumeration.
   - Value: it makes the weight dynamic concrete at n = 8, so the "photon = Eisenstein, real chemical potential" claim and the "E8 = Rosati-positive" claim are about the same object. This is the strongest honest content of Tom's idea.

5. **Sealed `coxE8`/`goldE8` against Mathlib's `CartanMatrix.E₈` (integrity, small).** `coxE8ᵀ * E₈ * coxE8 = E₈` (isometry) and `E₈ * goldE8 = goldE8ᵀ * E₈` (self-adjoint) by `decide`/`norm_num` on 8x8 integer matrices; optionally `goldE8` as the product of eight simple reflections `1 - e_i ⊗ row_i(E₈)` in some order. Then `G_par ≻ 0` for the golden cut as a corollary of item 3's positive definiteness restricted to the `goldE8` eigenspaces.
   - Value: right now the sealed `coxE8`/`goldE8` are bare integer matrices; this nails them to the actual E8 lattice and closes the loop with Elser-Sloane positivity (B10). Directly useful only for the golden/Brandt cross-check (`E8BrandtGolden167`). Per B10, it does not move RH.

Not recommended now (and why):
- Port of OpenAI's Seshadri development for the surface Hodge index (Hodge notes: 276 modules, 37.6k lines, ℂ only; Weil needs F̄_q).
- The O(2,32) theta lift / Identification I: needs Borcherds lifts, arithmetic Siegel-Weil, Gross-Keating positivity; none is in Mathlib; `intake/raw/thesis_lean_framework/.../GrossKeating.lean` is axioms-and-`True` per the Hodge notes.
- Salem/Coxeter element of E10 (Lehmer polynomial) as "Frobenius at infinity" (B11): decidable (charpoly of a 10x10 integer matrix) but there is no statement connecting it to the Weil form.

## 6. Suggested questions for Tom

1. Which two sides: finite-place vs archimedean (done vs open half), or positivity vs operator, or Euclidean E8 vs Lorentzian II_{9,1}? §2 gives the text support for each.
2. Is the photon the ample class (one positive direction, the Hodge.lean dictionary) or a U(1) inside the E8 Cartan (proof_classical_rh §5)? The first puts it outside E8, in the hyperbolic factor; the second inside, where every direction is positive.
3. "Langlands prime": which primes?
4. Is the target "an isometry from windows into R^{1,9}" (item 1 with the rank obstruction), or a Hecke-level statement at level 167 only (item 2)?
