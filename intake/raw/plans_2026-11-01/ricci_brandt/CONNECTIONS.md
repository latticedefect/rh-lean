# Connections: the Ricci flow on B2(167) and what is sealed

Sealed (unit 23, importable): `Vendor/Nov01/Ramanujan167.lean` with the frozen `RH.Thesis.Ramanujan167.brandt167 / mass167 / frob167`:
`brandt167_ramanujan_vendored` (a real eigenvector of `B = brandt167` with `sum mass_i v_i = 0` has `lambda^2 <= 8`),
`brandt167_ihara_rh_vendored`, `brandt167_selfAdjoint_vendored` (`diag(mass) B` symmetric), `brandt167_row_sum_vendored` (`B 1 = 3`).
All theorems named below are in `Ricci167.lean` (namespace `RicciBrandt167`) unless a module is given; all are
`[propext, Classical.choice, Quot.sound]`. Status key: **proved** (no hypothesis beyond the sealed certificate), **conditional**
(quoted hypothesis), **open**.

## Wire (a): the Ricci fixed space at 167 is the photon line. PROVED.
`ricci_fixed_space_167 (w) : normalizedLaplacian A167 2 *v w = 0 <-> photonProjector (unitPhoton m167) *v w = w`.
It is `RHClose.RicciPhotonProjection.normalizedLaplacian_kernel_eq_photon` (tower-free port) with its explicit hypothesis discharged. The
thesis' hypothesis, quoted:
```
hRamanujan : forall w : Fin H -> R, packetPhoton M . w = 0 -> |w . (packetV S M q 1 *v w)| <= 2 * sqrt q * (w . w)
```
Here `A167 = N B N^-1` (`N = diag sqrt(mass167)`, the Eichler normalization = the thesis' `packetV`), `m167 = N 1 = (sqrt mass_i)` (= `packetPhoton`),
`q = 2`. Discharge, in two theorems: `A167_ramanujan_eigen` (an eigenvector `w` of `A167`, `m167 . w = 0` gives the `B`-eigenvector `v = N^-1 w`,
mass-orthogonal, and the sealed `brandt167_ramanujan_vendored` gives `lambda^2 <= 8`) and `A167_ramanujan_quad` (the hypothesis itself, by
`QuadBound.quad_abs_le_cusp`: a bound on all eigenvalues of a symmetric matrix on the photon-orthogonal complement is a quadratic-form bound,
spectral theorem; `A167_symm` from `brandt167_selfAdjoint_vendored`, `A167_photon : A167 m167 = 3 m167` from `brandt167_row_sum_vendored`).
Corollary content: the zero eigenspace of `3 - B` (Eichler-symmetrized) is exactly the photon; the flow step `1 - dt (3 - A)` fixes exactly the
rank-one projector. This is the simplicity of the Eisenstein eigenvalue 3, obtained from Ramanujan (no Perron-Frobenius).

## Wire (b): the spectral gap 3 - 2 sqrt 2 and the relaxation rate. PROVED.
* `ricci_gap_eigen`: photon-free `B v = lambda v` gives `3 - lambda >= 3 - 2 sqrt 2 > 0` and `|lambda| <= 2 sqrt 2`. (`3 - 2 sqrt 2 = (sqrt 2 - 1)^2` is
  `ClassicalRH.RicciFlow.spectral_gap_pos` at `q = 2`, used for positivity.)
* The operator the task calls RicciClip's is `H = M167R = (3 I - B) D`, `D = diag(w)`, `w_i mass_i = 6` (`eichlerWeights_mul_mass`).
  Its eigenvalues are NOT those of `3 - B` (H is `B`'s Laplacian twisted by `D`), so the gap is proved for H itself:
  `quadM_eq : x . (H x) = 6 z . ((3 - A167) z)`, `z = N^-1 x`, then the photon split of `z` (`split_photon`) and `max mass = 6` give
  `M167R_quad_lower : (3 - 2 sqrt 2)(x . x) <= x . (H x)` for every `x` with `sum mass_i x_i = 0` (= Euclidean-orthogonal to the kernel line `1/w`),
  and `M167R_quad_upper : x . (H x) <= 3 (3 + 2 sqrt 2)(x . x)` for all `x`. `M167R_eigen_bounds`: each eigenvalue `g` of `H` has `0 <= g <= 3(3+2 sqrt 2) < 18`
  and `g = 0` or `g >= 3 - 2 sqrt 2`. (It happens that the Euclidean gap of H equals the gap of 3 - B because min w = 1; that is a numerical fact of the weights, not a general identity.)
* **The flow.** `ricci_flow_gap_167 (dt) (0 <= dt <= 1/18) (x : Vec 15) : exists c, forall N, ||flowIter dt H167 N x - c . photonEuclid|| <= (1 - dt (3 - 2 sqrt 2))^N ||x||`
  and `ricci_flow_tendsto_167` (the iterates converge to a point of the photon line, for `0 < dt <= 1/18`). This is `RicciClip.flowIter_rate_gap` with its `hgap` discharged
  by `M167R_eigen_bounds`, and `RicciClip.H167_ker_eq_span_photon` identifying the limit. The rate is "at least `3 - 2 sqrt 2` per unit flow time" in the sense that the per-step
  factor is `1 - dt gamma`, `gamma = 3 - 2 sqrt 2 ~ 0.1716`; the step restriction `dt <= 1/18` comes from the top of the spectrum (`< 18`), not from Ramanujan.
* `ricci_mode_contraction_167` (IharaRicciOperator at `q = 2`): at `dt = 1/3` a photon-free mode is multiplied by `lambda/3`, `|lambda/3| <= 2 sqrt 2 / 3 < 1`.

## Wire (c): ConcreteRamanujan167 and the sealed certificate are about the same matrix. PROVED (with a correction to the brief).
`ConcreteRamanujan167.lean` contains no matrix: it is a statement about the polynomial `Q12` (and `T^2 + T - 1`), with the factorization
`charpoly(B2(167)) = (T - 3)(T^2 + T - 1) Q12(T)` as a docstring claim from Sage. The matrices are in `BrandtMatrix167` (`Framework.Brandt.B167`, the object of
`RicciFlowMassGap`) and `BrandtData` (`ClassicalRH.BrandtData.B167`, the object of `RicciClip`/`DelignePSD167`). Proved:
* `brandt167_eq_framework`, `brandt167_eq_brandtData` (`decide +kernel`, no permutation needed: the three are literally the same 15 x 15 integer matrix);
  `eichlerWeights_mul_mass : w_i * mass167_i = 6`; `B167R_eq`.
* `brandt167_annihilated` (`decide +kernel`): `(B - 3)(B^2 + B - 1) Q12(B) = 0` over `Z` with `Q12Mat` the polynomial of `ConcreteRamanujan167.Q12` evaluated at the matrix.
  This turns the docstring claim into the part Ramanujan needs (every eigenvalue is a root).
* `concrete_ramanujan_eigen`: any real eigenvector `v != 0` of `brandt167` with eigenvalue `lambda != 3` has `|lambda| <= 2 sqrt 2`, by
  `ConcreteRamanujan167.ramanujan_bound_167` (an independent proof of the sealed `lambda^2 <= 8`, through positivity certificates for `Q12` instead of the LDL^T of `N167`).
* `brandt167_connected_spanning_tree`: `RicciFlowMassGap`'s 14 edge facts, transported to `brandt167`.
Not proved: that the charpoly IS `(T-3)(T^2+T-1)Q12` (annihilation by the product is proved; equality of the charpoly, i.e. that no factor is missing a multiplicity, is not needed and not claimed).

## Wire (d): the Ihara pencil on the same operator. PROVED.
`pencil_photon_factor_167` (photon factor `(1-u)(1-2u)`), `ricci_kills_photon_167`, `ricciStep_167` (`dt = 1/3` step is `B/3`), `pencil_eigen_167` (the pencil acts on a real
eigenvector by `1 - u lambda + 2 u^2`), `ihara_pencil_kernel_on_circle` (the pencil kills a photon-free eigenvector only on `||u||^2 = 1/2`, via the sealed `brandt167_ihara_rh_vendored`).

## Conditional / open
* **Conditional on a hypothesis, stated and not discharged here:** none of the above carries one. The thesis hypotheses that remain are the tower ones:
  `RicciPhotonProjection` for a general outer level needs "the spectral estimate ... established at each outer level" (thesis docstring) -- only q = 2 at level 167 is discharged.
* **Open:** (1) the tower: the thesis statements over `InvolutedHeckeTower` (all `T n`, all primes `q`, the Markov normalization `normalized_ricciStep_eq_markov`) are not ported; at 167 only `T_2`.
  Ramanujan for `T_q`, `q = 3, 5, ...`, at 167 is not in the sealed unit (the Framework `B3_167` is ported but no Ramanujan certificate for it is proved here).
  (2) The bridge from this finite Ricci flow to `RH.Thesis.weilForm` / to zeta's RH. Nothing here touches zeta: Ramanujan at level 167 is the Ihara RH of one graph.
  (3) The continuous-time statement (`exp(-tH)`, `RHClose.BrandtUnitary`, `RicciFlowSurgery`) is not ported.
  (4) The flow rate is for the thesis' discrete flow; no Perelman/Munch entropy monotonicity (`flowIter_energy_antitone` is ported but not specialised to 167).
