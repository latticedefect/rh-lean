# Bridge mine: targeted hits (2026-11-01; grep + lean-lsp; nothing compiled)

A = intake/raw/openai_bridge/lean/OAI (copy of B Bridge + Thesis). B = new-physics/openai-math/lean/OAI/Bridge. Same files.
Sorry/axiom counts are code-level (docstring mentions excluded). "Imports Marked" = transitive import closure reaches
OpenAI's `Detector/DetectorInverseMarkedField.lean` (the known golden sorry). Closure only: not checked whether the
theorem actually depends on it (needs `lean_verify`; not run). Untaken = name absent from rh-lean Theorems/, Solutions/, Vendor/.
mathlib check (lean_leansearch): no Sylvester inertia / signature count, no Weil explicit formula, no Jensen/Turan in Mathlib.

## High-level picture
Bridge core idea: OpenAI's Dirichlet-L detector proof gives zero-free for Re s > 41999/48000; the Bridge bolts a Hilbert-Polya
tower on top. A "tower" is a sequence of finite levels (Brandt/quaternion Hecke modules at prime level p, Eichler inner product,
Hecke operators self-adjoint). Terminal reduction (`KappaRH.riemannHypothesis_of_kappaOne`): RH <= at every level the finite-height
window form of the level's symmetric Xi_k, with its ghost (pole) removed, has no negative plane on a resolving span.
That IS rh-lean's core (Weil form Lorentzian, photon = the one negative class, Krein index 1), at finite height, proved to
reduce to the Gram-signature statement; the statement itself is open ("for all levels it is RH").
Where it touches our core:
- Signature direction (proved, no sorry): `VisibleZeros.offline_pair_negPlane` (finite Sylvester lemma: an off-line zero pair
  in a one-ghost form forces a second negative plane), `visible_on_line_of_noNegPlane`, and via the argument principle
  `PhotonLevelExplicit.visible_on_line_of_kappa` (no negative plane + boundary zero-free => all zeros of height < T0 on Re = 1/2).
  This is "kappa <= 1 => zeros on line" in finite, checkable form: the converse leg of h1 >= 0.
- Finite-level Krein index one is a THEOREM there: `pen l u v = 4l<u,v> - <T_l u, T_l v>` on a Brandt module has the photon
  (Eisenstein vector, pen = -(l-1)^2) as its single negative direction, cusp space >= 0 by Deligne at l
  (`PontryaginPencil.pen_noNegPlane`, `card_negEigen_le_one`). Same shape as our Lorentzian-with-timelike-photon, with a Hilbert
  space and a unitary flow `flow l t = e^{itH}` (`KreinLanger`): a realisation W(g,h) = [g^(U)e0, h^(U)e0] would give positivity
  (Eichler) or kappa <= 1 (pencil). Rh-lean's `SpecZCohomology` is that realisation, for Spec Z.
- Honest gap the authors record (LIVE_PROOF 7.10 K2', 8): the Weil window form is NOT a Gram of Brandt vectors under any
  recipe tried (measured, `gram_dual`, `pontryagin_index` F); same index and same ghost, no Gram correspondence. kappa=1 for zeta,
  0 for eta measured at 60 digits (`pontryagin_index`).
- `PaymentPhoton/GramPhotonSplit`: tr(AB) = alpha*beta + tr((A-alpha P)(B-beta P)): photon split before Cauchy-Schwarz.
- Walls/negatives worth knowing: `HalfEulerWalls.marked_bound_half_false` (OpenAI's marked factor bound fails at Re x = 1/2);
  `DeBruijnLadder` (zero-free theta => Lambda <= (theta-1/2)^2/2, cites thesis LambdaWeld).

## Hits by search
Legend: STATUS = TAKEN (name in rh-lean Theorems/Solutions) / UNTAKEN / PLANS (named in intake/raw/plans_2026-11-01 only, no Theorem).

### 1. Non-degeneracy / signature / inertia
| file | theorem | statement | sorry/ax | imports Marked | status |
|---|---|---|---|---|---|
| A/Bridge/VisibleZeros | `offline_pair_negPlane`, `no_offline_of_noNegPlane` | form with an off-line pair (l0,a,b,pos_i independent) has a negative-definite plane | 0/0 | yes | UNTAKEN (PLANS) |
| same | `visible_on_line_of_noNegPlane` (+`_tower`), `exists_dual_vectors` | LevelZeroSum with no negative plane => visible zeros on Re=1/2 | 0/0 | yes | UNTAKEN |
| A/Bridge/PhotonLevelExplicit | `visible_on_line_of_kappa`, `QXi_eq_zero_sum` | argument principle on rectangle: window form = sum over zeros; no negative plane => zeros on line | 0/0 | yes | UNTAKEN |
| A/Bridge/KappaRH | `riemannHypothesis_of_kappaOne`, `visible_on_line_of_kappaOne`, `QXif_eq_zero_sum_partner` | RH from KappaOne at every level of a PreTower | 0/0 (2 docstring mentions) | yes | UNTAKEN (PLANS) |
| A/Bridge/PontryaginPencil | `pen_noNegPlane`, `le_one_negEigen_of_noNegPlane`, `card_negEigen_le_one`, `gram_noNegPlane` | Brandt pencil: one negative square; Hermitian matrix with no neg plane has <=1 neg eigenvalue | 0/0 | no | TAKEN |
| A/Bridge/LocalWeil | `orbitGram_card_negEigen_le_one`, `orbitGram_posSemidef_of_photonFree` | Hecke-orbit Gram: <=1 negative, PSD off the photon | 0/0 | yes | TAKEN (14 other lemmas untaken, T_pow algebra) |
Nothing found for hard Lefschetz, eigenvalue continuity, Wronskian non-vanishing (grep PosSemidef/IsHermitian/det: only the Pencil files above).

### 2. Hilbert space / unitary rep / GNS / positive-definite / trace realising Weil
| A/Bridge/KreinLanger | `flow_add`, `flowV_pen_isometry`, `kernel_card_negEigen_le_one`, `kernel_posSemidef`, `EichlerRealisation`, `PencilRealisation` | unitary group e^{itH}, kernel [e0,U(t)e0] Hermitian stationary, <=1 neg square; realisation => WindowPositive | 0/0 | yes | mostly TAKEN; 22 untaken (ham_*, flow_*, flowV_* group laws) |
| A/Bridge/PencilGaps | `windowPositive_of_eichlerGram_pol`, `windowPositive_iff_exists_eichlerGram`, `riemannHypothesis_of_eichlerGram_sectors` | polarized Gram of Eichler form => Weil positive; diagonal version is vacuous (equivalent to conclusion) | 0/0 | yes | TAKEN |
| A/Bridge/HilbertPolya | `Tower.evolution`, `coefficient_bound`, `signal_isBigO_of_lemmaA`, `riemannHypothesis_of_lemmaA` | self-adjoint tower => unitary matrix coefficients bounded uniformly => RH given LemmaA | 0/0 | yes | TAKEN (3) |
| A/Bridge/BrandtProbe/Spectral | `exists_cusp_spectral_data` (statement-only package O2) | joint eigenbasis of commuting Hecke family, spectral expansion of pairing | 0/0 | yes | UNTAKEN |
| A/Thesis/ClassicalRH/Confluence/CloseTarget | `rh_of_norm_identity`, `NormIdentityExists`, `psd_of_one_line_payment` | W_x(g)=||T x g||^2 on windows => RH (cites Weil 1952 as axiom upstream); one-negative-line + rank-one pole payment => PSD | 0/0 (upstream `StabilityTheorem` 1 ax) | no | PLANS only; same shape as `rh_of_specZCohomology`, finite-dim `psd_of_one_line_payment` is a clean lemma |
| A/Bridge/GramPhotonSplit, PaymentPhoton | `inner_eq_photon_add_cusp`, `norm_sq_cusp`, `norm_inner_le_split` | exact photon + cusp orthogonal split of an inner product | 0/0 | no | UNTAKEN |

### 3. Global explicit formula / zero-free from positivity
| A/Bridge/WeilParity | `weil_parity_split`, `weilPositive_of_sectors`, `weil_lee_yang_partition` | Weil distribution W(g)= pole - prime + arch defined; even/odd split; explicit formula itself NOT formalized | 0/0 | no | TAKEN (37) |
| A/Bridge/ArgumentPrinciple | `rectIntegral_mul_logDeriv_entire` etc. | rectangle argument principle for entire f | 0/0 | no | partly TAKEN (18); 15 lemmas untaken |
| A/Bridge/DeBruijnLadder | `zeros_near_line`, `near_line_of_zero_free` | zero-free Re>theta => zeros within theta-1/2 of line; uses OpenAI 7/8 | 0/0 | yes (OpenAI chain) | PLANS |
No compact-support global explicit formula `sum_rho h(gamma) = prime side` in either tree.

### 4. Higher Turan / Jensen / Laguerre-Polya
No hit (grep turan|jensen|laguerre: only HilbertPolya/JacobiTower names). `JacobiTower`: concrete Hilbert-Polya tower from the throat measure, 1 sorry, UNTAKEN, low value.

### 5. Eisenstein constant term / Maass-Selberg / scattering
| A/Bridge/ScatteringChannel | `delta_tendsto`, `key_ineq`, `Dscat_pos` | Fricke-split Gamma0(p) scattering phase delta_p -> -(log p)/pi with O(log p/sqrt p) error (matrix taken as definition) | 0/0 | no | TAKEN (10) |
No Maass-Selberg relation or genuine constant-term theorem.

### 6. Moment lemmas `marked`, `inverse-amplification`
| A/Bridge/GoldenEndpoint | `golden_certificate`, `rowCount_openai`, `rowCount_mono_cM`, `openai_fails_at_8741` | row-count certificate with phi inputs gives boundary 8741/10000; states plainly it does NOT prove the two moment estimates | 0/0 | no | UNTAKEN |
| A/Bridge/HalfEuler, HalfEulerWalls | `marked_bound_band`, `marked_bound_half_false` | OpenAI marked factor <= 16 on Re x >= 51/100; false at 1/2 (95/4) | 0/0 | no | UNTAKEN |
| B/NumberTheory/.../DetectorInverseMarkedField (outside Bridge) | `source_batch_inverse_marked` | the golden inverse-marked moment (c_M = 1/phi): a NAMED SORRY, the open input | 1 | n/a | not proved anywhere |
Proofs of the two moment lemmas are not in the Bridge; only the conditional certificate and a wall.

## Top 10 untaken, ranked
1. VisibleZeros `offline_pair_negPlane` / `visible_on_line_of_noNegPlane`: finite Sylvester inertia lemma, off-line pair => 2nd negative plane. Mathlib lacks inertia.
2. PhotonLevelExplicit `visible_on_line_of_kappa`: kappa<=1 + argument principle => zeros on line at finite height.
3. KappaRH `riemannHypothesis_of_kappaOne`: terminal reduction to per-level Krein index one (needs SymmetricLevels/Hurwitz upstream).
4. CloseTarget `psd_of_one_line_payment`: finite-dim one-ghost + rank-one pole payment => PSD (Hodge-index-style); `rh_of_norm_identity`.
5. KreinLanger untaken `flowV_*`/`ham_*` group laws: unitary flow commuting with Hecke + W, photon fixed.
6. BrandtProbe/Spectral `exists_cusp_spectral_data`: spectral expansion of the pairing (statement-only, proofs to fill).
7. GramPhotonSplit `inner_eq_photon_add_cusp`, `norm_sq_cusp`: exact photon/cusp split.
8. LocalWeil T_pow algebra (`T_pow_mul_T_pow`, `pen_orbit_eq`): Hecke recursion for orbit Gram.
9. GoldenEndpoint `golden_certificate` + HalfEuler `marked_bound_band`: moment-lemma certificate and wall (conditional only).
10. ArgumentPrinciple untaken rectIntegral lemmas / DeBruijnLadder `near_line_of_zero_free`.
