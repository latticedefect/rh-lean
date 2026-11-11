# Yang–Mills ↔ Riemann: the thesis's lattice-gauge and gap calculations set against OpenAI's YM Lean

Tom 2026-11-11: "both YM and RH are about Weil positivity and showing that", "we have the calculation for the gap",
"that bridge object is totally in our repo and we have it gauged", "Yes, build that".

The thesis states the remaining step as one lemma with two readings (`intake/raw/thesis_other/experiments/sage/
ch13_engagements/THE_GAP_precise_2026-05-31.md`): the discrete, self-adjoint, Deligne-gapped Brandt operator must
survive assembly into the global object, ζ at `q = 2` and SU(3) Yang–Mills on ℝ⁴ at `q = 3`, with positivity and gap
intact. OpenAI's Yang–Mills Lean (`intake/raw/yangmills_ym/`, yang-mills-group/YM @ 55ba9fc) proves the assembly for
Wilson lattice gauge theory and does not prove a gap; the gap is what the Brandt side has. Below, item by item, the
Lean on each side.

## Built here

`FiniteMassGap.lean` (compiled at the pin, `FiniteMassGap.out`: no errors, no warnings, 9 axiom lines
`[propext, Classical.choice, Quot.sound]`). From the sealed `RH.KreinLanger.ham_selfAdjoint_ip`, `ham_photon`,
`ham_cusp_bounds` and the `RH.BrandtTower` inner-product statements:

- `RH.YMDictionary.finite_massGap`: for every `B : RH.BrandtTower p` and every prime `ℓ ∤ p`, `H_ℓ = (ℓ + 1)·1 − T_ℓ`
  is self-adjoint, `H_ℓ ≥ 0` (`ham_nonneg`), its kernel is the photon line (`ham_kernel`: a unique vacuum),
  `Δ = (√ℓ − 1)² > 0` (`gap_pos`), and every eigenvalue is `0` or real in `[(√ℓ − 1)², (√ℓ + 1)²]` (`ham_spectrum`).
  This is Jaffe–Witten's fourth requirement, `σ(H) ⊂ {0} ∪ [Δ, ∞)`, on the finite Brandt lattice.
- Its input is the structure field `RH.BrandtTower.ramanujan` (Deligne 1974 on the cusp space). There is no
  `RH.BrandtTower` instance in the DAG (`Vendor/Nov02/CascadeBridge.lean`); at `ℓ = 2` the gap is proved unconditionally
  for certified levels in the real Laplacian form `RH.FillM8.BrandtCert.lap_gap_two`. `Δ(2) = 3 − 2√2 ≈ 0.172`,
  `Δ(3) = 4 − 2√3 ≈ 0.536`.

## The dictionary

| # | item | OpenAI's YM Lean | ours | how they meet |
|---|---|---|---|---|
| 1 | the lattice and its partition function | `YM.Wilson.law` (Haar prior × `exp(−β·energy)`, `energy = Σ_faces price`), `YM.Wilson.partition`, `YangMills.wilsonFamily` on the periodic 4D lattice | Brandt graph `B_q(p)`, Hecke `T_ℓ`; Ihara zeta by the Bass determinant `Z_I(u)⁻¹ = (1−u²)^{r−1} det(I − uB + qu²I)`, equal to the Kazakov–Migdal lattice-gauge partition function on the graph (Matsuura–Ohta 2022, arXiv:2204.06424) and to the primon gas (thesis `ch10_lagrangian/02_ihara_zeta_partition_function.sage`, receipt `NB₆ = 144`). Lean: the local Ihara factor (`RH.EsTower.ihara_root_on_circle`, `Thermo47.ihara_closed_norm`, `RH.ConnectRuelle.ihara_factor_eq_site`, `RH.WilsonPencil.pencil` at `q = 2`) | both Haar-link lattice gauge theories; actions differ (Wilson plaquettes on ℤ⁴; KM hopping on a `(q+1)`-regular graph). Ihara = KM is now in Lean on our side: `RH.IharaKM.extended_ihara`, `gKM_det_eq_ihara`, `gKM_unitary` (`plans_2026-11-11/ihara_km/`, Matsuura–Ohta (2.11), (3.8)–(3.12)); YM's Lean has no KM model |
| 2 | gauge invariance, Haar | `YM.Wilson.law_gauge`, `prior_gauge`, `YM.Gauge.probHaar` | in KM's link integral (thesis, literature); no Lean | — |
| 3 | positivity at finite cutoff (OS-3) | `YM.Slice.reflected_positive` (`β ≥ 0`), through `YM.Analysis.NNKernel` (`portPos`) and `YM.OS.Schwinger.nonnegative` | `RH.KreinLanger.ham_selfAdjoint_ip` (from the field `eichler`), `RH.YMDictionary.ham_nonneg`; thesis receipt 97 (self-adjointness of `H = 3I − B` as OS-3) | same role: a nonnegative transfer / Hamiltonian at every cutoff. Theirs from a positive-definite Boltzmann kernel, ours from Eichler self-adjointness and Ramanujan |
| 4 | Ward identity and the zero mode | `YMReview.WardAudit.phase_translation_derivative` (stress flux generates translations), `windows_exist`, `phase_window_independent` | the field `photon_eigen` (row sums `σ₁(n)`), `RH.Thesis.Ward.row_sum_eigenvector`, `RH.KreinLanger.ham_photon` (`H·photon = 0`), `RH.PhotonRenorm.ward_one` (the Ward factor vanishes at `s = 1`) | theirs is the translation identity; ours is the massless vacuum direction a symmetry fixes |
| 5 | **the mass gap** | none (assessment, open question 3) | `RH.KreinLanger.ham_cusp_bounds`; `RH.YMDictionary.finite_massGap` (above); `RH.EsTower.lap_gap_of_eichler`; `RH.FillM8.BrandtCert.lap_gap_two` | **ours only** |
| 6 | unique vacuum | in each phase `ξ` (Theorem 6.1, item 1), not for the mixture | `RH.YMDictionary.ham_kernel` | ours at every finite level |
| 7 | Casimir and dimension | `YM.Gauge.casimir` (`C_A = −Σ tr(ad eᵢ ∘ ad eᵢ)/dim g`, `eᵢ` orthonormal for `⟨X,Y⟩ = −m⁻¹ Re Tr XY`), `casimir_pos`; slope `11·C_A/(24π²)` (`YM.Gauge.slopeConstant`, `WilsonRegularity.running`); trace law `3·dim_ℝ g/π⁴` (`Hierarchy.Properties.nonfree`) | thesis SU(3): `C_A = 3` (standard normalisation), `dim = 8`, `β₀ = 11` (`ch09_strong_yangmills/02_mass_gap_and_glueballs.sage`); in Lean only the SL₂ Casimir `casimir s = s(1 − s)` (`RH.Paths.Shedding`, `RH.Thesis.GraphCasimir`) | the `11` is the same one-loop coefficient (`β₀ = (11/3)·C_A`). YM's `casimir` is in its own trace normalisation, so its SU(3) value is not 3 (by hand `2N²`; not checked in Lean). `dim su(3) = 8` gives the trace amplitude `24/π⁴` |
| 8 | asymptotic freedom | `YangMills.WilsonRegularity.running` (`β/log(1/a) → 11 C_A/(24π²)`), Theorem 7.2 (`log(1/r) g_W(r)² → 1/(2b₀)`) | thesis receipt 239 (Ricci-flow surgery raises the spectral gap at seven cascade primes; Sage) | different statements, both ultraviolet |
| 9 | continuum assembly with positivity kept | Theorems 4.1 (UV limit), 5.1 (subsequential IR limit), 6.1 (OS axioms per phase, Wightman reconstruction): `YangMills.jointExistence`, `YMReview.Acceptance.combined_acceptance` | the open lemma (`THE_GAP_precise`); on the Lee–Yang route, uniform local bounds plus convergence on a segment (`plans_2026-11-11/vitali_leeyang/`) | **theirs only** |
| 10 | tools usable at our pin | `YM.Analysis.NNKernel` (Gram-PSD kernels closed under `+`, `×`, powers, limits, `exp`) and `YM.EveryPhase` (Vitali), compiled verbatim; `YM.Hilbert.Kolmogorov` (positive kernel → Hilbert space), not compiled yet | Vitali wired onto eleven Lee–Yang doors | — |

## Where the two halves meet

Items 5 and 9 are the two halves. The Brandt side has, in Lean, the finite gap in the Jaffe–Witten form at every
Hecke prime; the Yang–Mills Lean has the limit that keeps positivity. The thesis's single lemma asks for both at once.
Item 3 is the common ground: each side's finite-cutoff positivity is a nonnegative Hamiltonian, which is what the
limit must preserve.

## Not done

Ihara = Kazakov–Migdal (item 1) is in Lean as the identity of integrands (`plans_2026-11-11/ihara_km/`); the two integrals are not. No YM theorem is applied to a Brandt object; the
comparison of YM's `casimir` with `C_A = 3` (item 7) needs its normalisation computed. Not frozen; filed in
`dag/backlog.tsv`.
