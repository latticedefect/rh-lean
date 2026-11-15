# YM_MAP — Yang–Mills, the thesis and rh-lean on one page (2026-11-11)

> **Status (2026-11-12).** Not re-checked against Lean after Tom's review of 2026-11-11 (claims taken from docstrings and
> stale notes). For what is in Lean use `dag/STATE.md` §4 and `dag/INVENTORY.md`.

Tom 2026-11-11: "write the one map", after "the notes are … not well kept or updated … and scattered". This page indexes
every file in the repository that bears on the Yang–Mills comparison and says, ingredient by ingredient, what each side
has and whether the two are joined in Lean. Lean status is what the files compile to; Sage numbers are the thesis's own
runs unless a `compute/receipts/` folder is named. The proof's state is `dag/STATE.md`; this page is the side map.

## 1. The claim the map is organised around

Tom's thesis (`intake/raw/thesis_other/experiments/sage/ch13_engagements/RH_equals_YangMills_unification_2026-05-31.md`,
`THE_GAP_precise_2026-05-31.md`): one finite operator, the Hecke operator `T_q` on the Brandt module `B(p)` (15 × 15 at
`p = 167`), self-adjoint in the Eichler weights and gapped by Ramanujan–Deligne, `Δ(q) = (q + 1) − 2√q = (√q − 1)²`. RH is
its `q = 2` (photon) reading, Yang–Mills its `q = 3` (strong) reading. The finite half is proved for both; both reduce to
one open step, the continuum assembly keeping positivity and the gap (RH: the trace identity / Weil positivity; YM: the
constructive Osterwalder–Schrader limit of the lattice theory, which the thesis takes to be the Ihara = Kazakov–Migdal gauge
theory on the Brandt graph). `RH_YM_capstone_E_equals_nu_2026-05-31.md` gives Stone's theorem (unitary evolution ⇔
self-adjoint generator) as the reason.

OpenAI's submission (§3.1) is a formal proof of a continuum-assembly step of exactly this kind, for 4D Wilson lattice gauge
theory, with no gap. The Brandt side has a gap and no 4D continuum. Nothing in either repository maps one onto the other.

## 2. Four levels — keep them apart

| symbol | indexes | where |
|---|---|---|
| `p` | the Brandt prime: the graph's vertices are the 4D lattices (ideal classes) of the quaternion algebra ramified at `p` (15 at 167) | thesis; `RH.BrandtTower p` |
| `q`, `ℓ` | the Hecke prime: the graph is `(q + 1)`-regular; 2 = photon / EM, 3 = strong | `T ℓ`, `ham ℓ` |
| `x` | the Weil level: windows on `[−log x / 2, log x / 2]`, primes `n ≤ x` | `RH.Thesis.weilForm x g` |
| `a_N`, `L_p` | YM's lattice spacing and torus side | submission Theorem 4.1 |

YM's continuum is `a → 0`, then `L → ∞`. RH's is `x → ∞`. Serre's equidistribution (cited in the thesis's
`ContinuumLimit.lean`) is `p → ∞` at fixed `q`. The thesis's Born tower ties `p` to `x` (`scaffold_born_tower_transfer`);
that tie fails on the thesis's own numbers (§6).

## 3. Where everything is

### 3.1 OpenAI's Yang–Mills submission and the group's assessment
- `intake/raw/yangmills_ym/` (yang-mills-group/YM @ 55ba9fc, identical to upstream). `docs/assessment-1.pdf` (35 pp.,
  2026-11-10). Source: `submissions/openai-20261028/submission/` (`ChallengeSpec.lean`; `Solution.lean` proves it as
  `YangMills.jointExistence`).
- **Proves** (assessment §2, §4–7): renormalised local correlations converge as `a → 0` at fixed volume (Thm 4.1; slope
  `β / log(1/a) → 11 C / (24π²)`); a subsequential infinite-volume limit by compactness (Thm 5.1; the uniform bounds come
  from reflection positivity, chessboard estimates and a transfer-operator representation); a phase decomposition
  (Gelfand, Riesz–Markov) with OS axioms and Wightman reconstruction in every phase (Thm 6.1); stress tensor and Ward
  identity (13); trace law `3 dim g / π⁴` (Thm 7.1); running coupling (Thm 7.2); OPE (20). Their kernel replay: 100,168
  declarations, standard axioms.
- **Does not** (§2 item 4, §8): uniqueness of the infinite-volume limit; **a mass gap** ("no evidence for or against");
  Wilson loops and the area law; the particle spectrum.
- Compiled at our pin, verbatim: `NNKernel`, `Vitali`, `Distribution/Tests`, `Kolmogorov`, `Compact/State`,
  `Paley/{Line,Icon,Half}` (`intake/raw/plans_2026-11-11/ym_positivity/build_ym_cluster.sh`; output in `.lake/intake_ym/`).

### 3.2 Tom's Yang–Mills Lean framework (`intake/raw/thesis_lean_framework/Framework/YangMills/`, 23 files)
- `MassGapDeligne.lean`: `Δ(q) = (√q − 1)² > 0` for `q > 1` (real algebra; Deligne cited for the band).
  `MassGapPositivityInteger.lean`: `(q + 1)² > 4q` by `decide` at `q = 2 … 17`.
- `RicciFlowMassGap.lean`, `PerronFrobenius.lean`: `B₂(167)` connected (spanning tree, `native_decide`); Perron–Frobenius
  as `axiom perron_frobenius_simple_eigenvalue`; 3 `sorry`.
- `ContinuumLimit.lean`: `munch_entropy_monotonicity`, `perelman_surgery_monotonicity`, `serre_equidistribution` are
  `axiom … : True` placeholders; `continuum_limit_mass_gap` proves only the algebraic inequality at every `q`.
- `ClayGeometricMechanism.lean` (seven layers composed), `StrongResolventContraction.lean` (α_s a Banach fixed point),
  `GlueballSpectrum.lean`, `BrandtTraceSquaredAtQ.lean` (`Tr B₂² = 50`, `Tr B₃² = 72`), β-function and QED files.
- `Framework/Bedrock/PhotonGoldstone.lean` (the photon is the kernel of `L = 3I − B₂(167)`),
  `Framework/Brandt/WalkCountVector.lean` (`NB₆ = 144`).
- `native_decide`, `axiom` and `sorry` are on rh-lean's Never list, so none of this enters as is. Its algebra is
  reproduced in rh-lean by `RH.YMDictionary.gap_pos`.

### 3.3 Tom's RH thesis Lean (`intake/raw/thesis_rh/lean_rh_final/`)
- **`RHClose/BrandtUnitary.lean`** (365 lines, no `sorry`, no axiom): the flow `U(t) = exp(−itS)` on `ℂ¹⁵`,
  `S = D^{−1/2} B₂(167) D^{1/2}`. `U_add`, `U_mem_unitaryGroup`, `hasDerivAt_U` (Schrödinger), `U_mulVec_psi` (the
  photon is the stationary phase `e^{−3it}`), **`frequency_gap`** (every cusp eigenvalue has `3 − |λ| ≥ 3 − 2√2 = (√2 − 1)²`,
  from `ClassicalRH.SharpRamanujan167.B167_cuspidal_abs_bound`, no Deligne), the heat kernel `exp(−τS₂)` with
  `heat_trace_pos`, `Wc_commute_UB` (the golden cycle commutes with the flow). The YM transfer-matrix evolution at one level.
- `RHClose/GlobalBornSquareChannel.lean` (112): the square of a Fricke-odd mode is Fricke-even, its photon load is the
  weighted norm, `T_p² = T_{p²} + p I` on every `HeckeTower`.
- `RHClose/InvolutedBornWave.lean` (766, 34 theorems): the Fricke endpoint on the complete squared Hecke wave.
- `RiemannHypothesis/FiniteBornPositivity.lean`: `bornWitness`, `axiom scaffold_born_tower_transfer`.
- `RHClose/CenteredInvolutionGap.lean`: one centred plaquette as a sum of squares (not the integrated inequality).
- Second copies of the two Born files: `intake/raw/thesis_rh/lean_flt_base/rhclose_port/RHClose/`.

### 3.4 Tom's thesis notes and Sage
- `thesis_other/experiments/sage/ch13_engagements/`: the unification note, `THE_GAP_precise`, the `E = ν` capstone;
  receipts 97–110 (97: Eichler self-adjointness of `H = 3I − B` read as OS-3), 100 (one Ramanujan spectrum for RH and YM),
  105, 132 (RH and YM at `q = 2, 3`), 128 (Goldstone protection), 129 (Elser–Sloane positivity descent), 171 (Borcherds to
  Ihara).
- `thesis_other/experiments/sage/ch10_lagrangian/02_ihara_zeta_partition_function.sage`: the Bass determinant of `B₂(167)`,
  walk counts, `NB₆ = 144`; Ihara = Kazakov–Migdal = primon gas cited (Matsuura–Ohta; Hartnoll–Yang), not computed.
- Strong sector `C_A = 3`, `β₀ = 11` (ch09); `thesis_other/07_mass_spectrum/sage/68_elser_sloane_mass_gap.sage`;
  `thesis_other/experiments/sage/ch04_substrate/243_os2_isotropy_bound.sage` (E8 a 7-design, at OS-2).
- `thesis_rh/sage/307_born_witness_vs_weilform_transfer.sage`, `307b_transfer_negative_verification.sage`, `376_…`,
  `377_born_periodized.sage` (Born witness against the Weil form); `344_golden_tower_born_frame.sage`. Outputs in
  `thesis_rh/sage/_out/`.
- `thesis_other/notes/turok_send/email.md` §4: the Krein space `Π₇` at 167, `U(t)` Krein-unitary. `notes/wilson_action.md`
  is empty.

### 3.5 rh-lean, sealed
- `RH.BrandtTower p` (`Definitions/Def_RH_BrandtTower_Tower.lean`): Hecke family, Eichler self-adjointness `eichler`, photon
  law `photon_eigen`, Ramanujan at every prime `ramanujan` (Deligne, an input field), the level involution.
- `RH.KreinLanger`: `ham_selfAdjoint_ip`, `ham_photon`, `ham_cusp_bounds`, `ham_comm_T`, `ham_comm_W`, `kernel_posSemidef`
  (an orbit's time kernel is PSD in the Eichler metric), `kernelMat_stationary` (it depends on time differences only),
  `eichlerRealisation_posSemidef`, `windowPositive_of_eichlerRealisation` (an Eichler realisation of the window form gives
  window positivity), `pencilRealisation_card_negEigen_le_one`. `LIVE_PROOF.md` §7.12.15 (2026-10-25): this is
  BrandtUnitary's flow and the thesis's Krein space carried to every level, with the RH index `κ ≤ 1`.
- `RH.LocalWeil.pen_frickeOdd_nonneg`, `pen_add_photon_nonneg`; `RH.FillM8.BrandtCert.lap_gap_two` (the gap at `ℓ = 2` on
  certified levels); `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves` (Weil positivity for `1 < x ≤ 7/2`).

### 3.6 rh-lean intake, 2026-11-11 (`intake/raw/plans_2026-11-11/`; each folder has `NOTES.md` and a `.out`; all standard axioms)
| folder | Lean | role here |
|---|---|---|
| `vitali_leeyang/` | YM's `Vitali` verbatim; eleven Lee–Yang doors with convergence split into `hbd` (local bounds) and `hseg` (one segment) | YM's limit tool on our limit doors |
| `ym_dictionary/` | `RH.YMDictionary.finite_massGap` on every `RH.BrandtTower` (from the `ramanujan` field); a ten-row dictionary | Jaffe–Witten's `σ(H) ⊂ {0} ∪ [Δ, ∞)` on the Brandt side |
| `ihara_km/` | `RH.IharaKM.extended_ihara` (Matsuura–Ohta (2.11)), `gKM_det_eq_ihara`, `gKM_unitary` on an abstract graph | the thesis's Ihara = KM, as integrands |
| `ym_positivity/` | the YM cluster compiled; `RH.YMPositivity`: Weil kernel as `NNKernel`, unconditional for `x ≤ 7/2`; `rh_of_realisations`, `rh_of_brandt_realisations`, `rh_iff_gram_gt_seven_halves` | YM's positivity language on the Weil form |
| `e8_4d/` | `RH.FourD`: Hurwitz shells give the photon law; `ℤ⁴` star anisotropic at degree 4, Hurwitz star at 6 | the 4D lattice behind the Brandt vertices |
| `hurwitz_wilson/` | `RH.HurwitzWilson`: 24 links, triangle plaquettes, reflection; crossing Boltzmann weight an `NNKernel` | a Wilson action on the Hurwitz lattice |
| `born_floor/` | `RH.BornFloor`: `2 (∫ g)² ≤ bornWitness` for `qp1 > 1` | the thesis's Born tower against the Weil form |

## 4. The dictionary

| ingredient | YM submission | thesis | rh-lean | joined in Lean |
|---|---|---|---|---|
| finite lattice | Wilson theory on the 4D torus, Haar links (`YM.Wilson.law`) | Brandt graph `B_q(p)`; its vertices 4D lattices | `RH.BrandtTower`; Hurwitz lattice (`hurwitz_wilson`, `e8_4d`) | no gauge theory on the Brandt graph |
| partition function | Wilson `Z` | Ihara zeta = KM = primon gas (`02_ihara…sage`, cited) | `RH.IharaKM` (abstract graph); local Ihara factors (`RH.EsTower.ihara_root_on_circle`, `RH.WilsonPencil.pencil`) | integrands only; the Brandt graph is not an `IharaKM.Graph`; no Gaussian or Haar integral |
| transfer matrix / evolution | OS Hamiltonian from reflection positivity; transfer operator in the bounds of Thm 5.1 | `BrandtUnitary`: `U(t)`, heat kernel, at 167 | `RH.KreinLanger` flow at every level (`kernelMat_stationary`, `kernel_posSemidef`) | no YM transfer operator applied to a Brandt object |
| positivity at the cutoff (OS-3) | `YM.Slice.reflected_positive`, `NNKernel` | receipt 97; `S2_167_isHermitian` | `ham_selfAdjoint_ip`; `YMPositivity.gram_nnKernel`, `weilKernel_nnKernel_le_seven_halves`; `HurwitzWilson.crossing_boltzmann_nnKernel` | yes, in intake: YM's `NNKernel` on the Weil kernel and on the Hurwitz crossing weight |
| vacuum, Ward identity | Ward identity (13): stress flux generates translations; unique vacuum per phase | photon = Eisenstein vector, the stationary phase `e^{−3it}`; `PhotonGoldstone` | `ham_photon`, `photon_eigen`, `YMDictionary.ham_kernel`, `FourD.hurwitz_shell_odd` | different identities (translations vs a fixed zero mode) |
| **mass gap** | none | `BrandtUnitary.frequency_gap` (167, proved); `MassGapDeligne` (algebra); `ContinuumLimit` (placeholders) | `ham_cusp_bounds`, `YMDictionary.finite_massGap` (from `ramanujan`), `FillM8.BrandtCert.lap_gap_two` | finite Brandt gap only; no gap of any 4D theory in either repository |
| Euclidean invariance | §6.3: Ward identities, multi-plane reflection positivity; `ℤ⁴` symmetries | E8 7-design, Elser–Sloane (Sage 68, 129, 243) | `FourD.cubic_not_isotropic_four`, `hurwitz_moment_four`, `hurwitz_not_isotropic_six` | geometry only |
| Casimir, `β₀` | `YM.Gauge.casimir`; slope `11 C / (24π²)` | `C_A = 3`, `β₀ = 11`; `Framework/YangMills` β-function files | SL₂ Casimir only | normalisations not compared |
| asymptotic freedom | Thm 7.2 | receipt 239 (Ricci surgery raises the gap) | none | — |
| indefinite structure | none: positive at every cutoff | Krein space `Π₇` at 167 (Turok email §4) | `pencilRealisation_card_negEigen_le_one` (`κ ≤ 1`: the photon the one negative square) | — |
| **the limit** | Thms 4.1, 5.1, 6.1 | `ContinuumLimit` (`True` axioms); `scaffold_born_tower_transfer` (axiom) | `windowPositive_of_eichlerRealisation`; `rh_iff_gram_gt_seven_halves` (the limit statement is RH); Vitali doors | open on our side; theirs proved without a gap |
| tools | `NNKernel`, `Vitali`, `Kolmogorov`, Riesz–Markov, `Paley.supports` | — | compiled at our pin; `NNKernel` and `Vitali` in use | — |

## 5. Not joined, each a possible build

1. **`B₂(167)` as an `RH.IharaKM.Graph`**: `extended_ihara_regular` at the real graph, checked against the thesis's
   `02_ihara…sage` Bass determinant.
2. **`BrandtUnitary` against `KreinLanger`**: `BrandtUnitary` is the level-167 case of the sealed flow. A
   `RH.BrandtTower 167` instance would need every field, including `ramanujan` at every prime; the thesis has the bound at
   `ℓ = 2` (`SharpRamanujan167`). `frequency_gap` itself is the concrete gap `finite_massGap` assumes.
3. **`GlobalBornSquareChannel`, `InvolutedBornWave`, receipt 344**: read into nothing.
4. **The bridge, twice.** The sealed `windowPositive_of_eichlerRealisation` (2026-10) and the intake
   `rh_of_brandt_realisations` (2026-11-11) are the same idea in two languages; neither has a realisation to apply to.
5. **Reflection positivity as a measure statement** on a Hurwitz torus (`hurwitz_wilson` has only the crossing weight).
6. **`Framework/YangMills`** would have to be rebuilt without `native_decide`, axioms and `sorry`.

## 6. Negatives on this map

- **Born tower**: `307b` (2026-09-11) finds the photon floor `2 ĝ(0)²` at 105 and 19,953 times `weilForm` (`x = 2, 11`);
  `307`, `376`, `377` find `bornWitness / weilForm` from 10² to 10⁶. With `RH.BornFloor.weilForm_ge_of_born_tower`,
  `scaffold_born_tower_transfer` fails along real Brandt towers (thesis numbers, not an rh-lean receipt).
- **Golden Born frame**: `344` fails its one-eighth test in all 17 recorded tests.
- **Pencil Gram vs the Weil form**: `compute/receipts/2026-10-27_link5` (pencil Gram 0.60–0.96 from `Q_η`; 2–4 negative
  squares against at most one).
- **`THE_GAP_precise`'s three witnesses**: level-167 cusp L-functions are not ζ (receipt 73); ζ is in the photon
  sector, where Deligne says nothing (101); the bare continuum throat has no self-adjoint dynamics (Amsel 0906.2376).
- **Free Brandt levels add nothing**: `intake/raw/plans_2026-11-01/span/SPAN_AUDIT.md` T13, sealed `RH.Span.free_scale_match_iff`.
- **Prime stages never converge to ξ**: `intake/raw/plans_2026-11-10/coupled_nogo/CoupledNoGo.lean`.
- **The window tower's realisation field**: `intake/raw/plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean`.

## 7. Open inputs

- **rh-lean**: realisations of the windows whose Gram kernels converge to the Weil kernel at every level above `7/2`
  (equivalent to RH, `rh_iff_gram_gt_seven_halves`); Vitali's `hbd` and `hseg` on the Lee–Yang doors; the root's hole
  `RH.Stitch.TransferStep.widen_core_ge_three` (`dag/STATE.md`).
- **YM submission**: the mass gap; uniqueness of the infinite-volume limit.
- **Thesis**: the continuum-assembly lemma in both readings.
- **Between them**: no theorem in either repository maps a Brandt object into a 4D gauge theory, or a 4D gauge theory's
  transfer matrix onto the Brandt operator.

## 8. ym_gap (new-physics): the mass gap for their existence statement, reduced to one inequality (2026-11-15)

Added from the new-physics session, Tom 2026-11-15: "update the dag". This is a pointer; nothing from `ym_gap` is in
this repository's registry (`nodes.yaml`, `graph.jsonl`, `intake_graph.jsonl`), and it is at their pin (Lean 4.32.0,
Mathlib `81a5d257`), not ours. Five of its files are copied into intake, `intake/raw/plans_2026-11-15/ym_krein_pencil/`
(below, "Into this repository").

- **Where.** `~/Developer/new-physics/ym_gap/` (untracked there). The record is its `README.md`; the thesis-side
  account is `new-physics/thesis_final/09_strong_yangmills_qed_precision/OPENAI_YM_THESIS_MECHANISMS_2026-11-14.md`
  §3.11–§3.19. Their whole submission closure is copied in unchanged (9,467 modules, hashes checked) and their
  `YangMills.constructed` and `YangMills.jointExistence` build there on the three standard axioms.
- **The result.** `YangMills.jointExistenceWithGap_of_inequality : OneScaleInequality → JointExistenceWithGap`
  (`YMGap/TheirTheorem.lean`), using their `YangMills.constructed` for existence. `JointExistenceWithGap` is their
  `JointExistence` with `HasMassGap Δ` added. One `sorry` in the project, `oneScaleInequality` (`YMGap/Challenge.lean`,
  not in the default target). Last whole build 2026-11-15, 18,174 jobs, standard axioms.
- **The open statement** (`OneScaleInequality`, `LatticeBlockContraction`): for every family with their data `Final`
  there are a physical time `s > 0` and `κ < 1` such that every finite combination `F` of smeared words in the future
  half-space satisfies, under the Wilson law of the lattice, on all large volumes and in each all fine lattices, up to
  any `ε > 0`: `Re⟨(θF)^* F_s⟩ − |⟨F⟩|² ≤ κ (Re⟨(θF)^* F⟩ − |⟨F⟩|²)`.
- **The chain, all proved for the hierarchies of their construction:**
  - Euclidean vectors: `hierarchy_euclideanVectorsWith` (`ConstructedVectors.lean`);
  - lattice clustering passes to the continuum: `hierarchy_timeClusters` (`ConstructedTransfer.lean`, from their
    `PointLimits`);
  - clustering makes the vacuum of the mixed theory unique and the phase space a point: `uniqueHeat_of_timeClusters`,
    `subsingleton_phases`, `hierarchy_phasesAgree` (`ConstructedPhases.lean`);
  - one step of the transfer operator blocked in Euclidean time contracting off the vacuum gives the gap:
    `ContractsAt`, `hasMassGap_of_contractsAt`; uniform clustering gives it: `contractsAt_of_timeClusters`
    (`BlockContraction.lean`);
  - the same inequality on the Wilson lattice measures, equivalent to the one on the limit: `contractsAt_of_lattice`
    (`LatticeContraction.lean`), `latticeBlockContraction_of_contractsAt`, `constructedLatticeContraction_iff_block`
    (`SmearedVectors.lean`).
- **Strong coupling, not on their sequence.** For the Wilson weight, weight per lattice step `63 (e^{4|β|} − 1)`
  (`time_clustering`, `limit_channel_operator`); for any plaquette weight `w` with `0 < lower ≤ w ≤ upper`,
  `63 ((upper/lower)² − 1)` (`PlaquetteWeight.time_clustering`, `PlaquetteWeightClustering.lean`).
- **From this repository.** `GoldenResidue.lean` (§3.6 of this page, `plans_2026-11-08/golden_residue/`) is copied there
  adapted to their pin (ten lines, `GoldenResidue.pin.diff`) and used by `YMGap/GoldenArithmetic.lean`.
- **Into this repository: the open statement in the Brandt pencil's forms** (`intake/raw/plans_2026-11-15/ym_krein_pencil/`,
  copied 2026-11-15, not frozen; its `NOTES.md` has the dictionary, each row read against the sealed statement). The
  open statement there is `ContractsAt V ℓ w`: one transfer step `E_ℓ = e^{−ℓH}` contracts every vector orthogonal to
  the vacuum by `w`. The dictionary: Hecke operator `T_ℓ` ↔ transfer step `E_ℓ`, photon `𝟙` ↔ vacuum `Ω`, `2√ℓ` ↔ `w` in
  the form; as a rate `w` matches `2√ℓ/(ℓ + 1)`, because `T_ℓ 𝟙 = (ℓ + 1) 𝟙` and `E_ℓ Ω = Ω`.
  - `KreinPencil.lean`: `pencil V ℓ w u = w²‖u‖² − ‖E_ℓ u‖²` (the sealed `RH.BrandtTower.pen` on the diagonal).
    `ContractsAt` is: nonnegativity off the vacuum (`contractsAt_iff_pencil_nonneg`; sealed `pen_cusp_nonneg`);
    pole-paid positivity (`contractsAt_iff_pencil_paid`; `pen_add_photon_nonneg`); for `w < 1`, no negative-definite
    plane (`contractsAt_iff_no_negPlane`; `pen_noNegPlane`, `RH.KreinLanger.pencilRealisation_card_negEigen_le_one`,
    and for the Weil Gram matrix `RH.ConnectWeil.pfSpan_iff_index_le_one`, `RH.Bridge.Connect.pfSpan_of_noNegPlaneG`);
    under a swap fixing the vacuum, the odd sector with nothing subtracted and the even sector off the vacuum
    (`Swap.contractsAt_iff_even_odd`, `Swap.pencil_odd_nonneg`; `RH.LocalWeil.pen_frickeOdd_nonneg`; no swap of the
    chamber is constructed); contraction of every area, `gramDet (E_ℓ u) (E_ℓ v) ≤ w² gramDet u v`
    (`contractsAt_iff_area`; no sealed counterpart). `pencil_omega = w² − 1` is `pen_photon`. One level gives every
    level (`contractsAt_level`); `RH.Thesis.Fib.pfLevel_mono` goes one way only, and `PFLevel` is the Weil form, an
    analogy, not a map.
  - `ReplicaArea.lean`: the area statement on two copies of the Wilson lattice law, `LatticeAreaContraction`,
    equivalent to the one-scale statement (`constructedLatticeArea_iff_block`); terminal
    `jointExistenceWithGap_of_latticeArea`.
  - `WilsonPencil.lean`: the sealed `RH.WilsonPencil` (`q = 2`) at any `q`; the vacuum is the indefinite direction
    (`vacuum_metric`), and a positive metric is contraction by `2√q/(q + 1)` (`metric_nonneg_iff_contract`).
  - `TraceDoubling.lean`, `TraceConcentration.lean`: the doubling criterion for torus partition functions
    (`delta_double`, `delta_iterate`, `gap_of_delta`, under the hypothesis `Positivity`) and, for a finite spectrum, the
    concentration of the trace (`p_double_le`, `ratio_pow_le`); the doubling defect is the trace on the swap-odd part
    of two copies (`Spectrum.Z_sq_sub_Z_two_mul`). The Wilson partition functions are not identified with such traces.
  - Compiled here, one file at a time at our pin (`test.sh`): `WilsonPencil`, `TraceDoubling`, `TraceConcentration`
    (Mathlib only; `TraceConcentration`'s import of `YMGap.TraceDoubling` renamed to the folder's `TraceDoubling`): no
    errors, no warnings, 36 theorems on the standard axioms. `KreinPencil`, `ReplicaArea` import OpenAI's Yang–Mills
    library (`YMGap.BlockContraction`, `YMGap.SmearedVectors`) and do not compile here.
  - Not copied: OpenAI's two-dimensional `O(n)` decay proof, `openai-math/lean/OAI/Probability/ClassicalON/` (117
    files), which is not under `intake/raw/openai_bridge/`; Tom decides.
- **Effect on §7.** "YM submission: the mass gap" is now: their theorem plus `OneScaleInequality` gives the gap; the
  inequality is open and nothing proves it. Under the inequality there is one phase. Uniqueness of the subsequential
  infinite-volume limit itself is not addressed. The forms in `ym_krein_pencil/` restate the inequality; none proves it.
