# ghost_parity — Turok's weak ghost symmetry and a host for the Weil form in which the reflection is manifest

Tom, 2026-11-17: "can we apply weak ghost symmetry to the weil form", then "try building the host where the reflection is
manifest". The source is Bateman–Turok 2026, "Escape from Ostrogradsky via Hidden Ghost Parity" (arXiv:2607.00096), as
read in the thesis's note `thesis_final/notes/Turok Correspondance/1_their_work/12_2607.00096_hidden_ghost_parity_2026_READ.md`.
The paper's text is not in `new-physics`, so it was not read. In the paper:
- `Prob(A) = tr(A†A)` in a Krein space with ghost parity κ;
- `A = B + C` with `B = κBκ` and `C` null and orthogonal gives `Prob(A) = tr(B†κBκ) ≥ 0`;
- the decomposition is produced by a Bogoliubov map from an O(1,1) host in which κ is the manifest charge conjugation
  `Ω ↔ Υ`.

**Verdict.** Two hosts are built, and in both the reflection is manifest. Neither turns weak ghost symmetry into anything
weaker than the Weil form's own positivity. In the zero-side host, a window's ghost part has Krein square
`−Σ m (sinhPart)²`, which is null only if it vanishes. In the prime-side host, the windows sit in the κ-even part, and
the host's image has every zero-side coordinate equal to 0. So the null vectors the host supplies carry no ghost
component and cannot absorb one. Turok's escape needs a null part that does carry the ghost component; for the Weil form
such a part exists exactly when `W(g) ≥ 0` (`scratch/WeakGhost.lean`, `weakGhost_iff`). Every pole-free window
weakly ghost-symmetric is photon-free positivity, which is RH. This is NEG for transferring Turok's mechanism.

Lean: `GhostHost.lean`, namespace `RH.GhostParity`, 17 declarations, no `sorry`, all on
`[propext, Classical.choice, Quot.sound]` (`GhostHost.out`, `lake env lean` at the pin, exit 0, no warnings). It has
no door.

## 1. The zero-side host (`RH.GhostParity.ZeroHost`)

The sealed explicit formula (`RH.EFBridge.weilForm_eq_onLine_add_offLine`, `offLineSum_eq`, `Vendor/Whole/Nov05/EFBridge.lean`)
is `W_x(g) = Σ_{on} m_ρ ĝ(γ)² + Σ_{off} m_ρ (A_ρ(g)² − B_ρ(g)²)`, with `A = coshPart`, `B = sinhPart`. The host is this
formula with its symmetry made explicit:
- **Coordinates and form.** `ZeroHost ι` has coordinates indexed by the zeros, the reflection `σ : ρ ↦ 1 − ρ̄` as a
  permutation of the index, and weights `m` (multiplicities). The Krein form is `[u, v] = Σ m_i u_i conj(v_{σ i})` and the
  ghost parity is `κ u = u ∘ σ`. `krein_kappa_self`: `[u, κu] = Σ m |u|² ≥ 0`, so κ is a fundamental symmetry.
  `krein_conj_symm`: the form is Hermitian.
- **The generator.** `D` multiplies by the spectral parameter `γ_ρ` (`lam ∘ σ = conj lam`). `krein_D`: D is
  κ-self-adjoint. `krein_null_of_eigen`: an eigenvector at a non-real value is null. The basis vector of an off-line
  zero is such an eigenvector. So an off-line pair `ρ, 1 − ρ̄` spans a hyperbolic plane with null basis, and in that
  basis the window's coordinates are Turok's light-cone pair `(Ω, Υ) = (u_ρ, u_{1−ρ̄})`.
- **Windows.** `window_vector_reflect`: a window's vector `u_ρ = A_ρ + i B_ρ` is real, `u_{1−ρ̄} = conj u_ρ`, because
  `coshPart_reflect` and `sinhPart_reflect` (reflection fixes A and negates B). `re_sq_window_vector`:
  `Re u_ρ² = A² − B²`, the sealed payment.
- **The canonical split.** For a real vector, `u = evenPart u + ghostPart u` (`Re u` and `i Im u`). The two parts are
  orthogonal (`krein_even_ghost`). `krein_self_of_isReal`: `[u, u] = Σ m (Re u)² − Σ m (Im u)²`.
  `krein_ghost_self`: `[ghostPart u, ghostPart u] = −Σ m (Im u)²`. So a window's ghost part is `i · sinhPart` at the
  off-line zeros; it is never null unless it vanishes, and it is orthogonal to the even part.
- `weakGhost_nonneg`: Turok's (8) in the host.

## 2. The prime-side host (Schwartz functions, κ = Fourier transform)

- `fourier_dilate`, `poisson_dilate`: `Σ_n f(c n) = c⁻¹ Σ_n 𝓕f(n / c)`, from Mathlib's
  `Real.tsum_eq_tsum_fourier_of_rpow_decay`.
- `theta f w = e^{w/2} Σ_{n ∈ ℤ} f(n e^w)`. Its `n = 0` term is `e^{w/2} f(0)`, the photon.
- **`theta_fourier`: `theta (𝓕 f) w = theta f (−w)`.** The theta map carries the host's Fourier transform to the
  reflection `w ↦ −w` of the log line. This is the archimedean functional equation (Tate's local reflection
  `s ↦ 1 − s`), and Poisson summation makes it manifest.
- `theta_fourier_fourier`: on the theta image `𝓕` is an involution. `theta_even_of_fourier_eq`,
  `theta_odd_of_fourier_eq_neg`: κ-even host vectors give even functions of `w` (the Weil form's windows are even),
  κ-odd ones odd functions.
- The image has Mellin transform 0 at every zero of `ζ` in the strip. This is the record's Sections route: the
  regularised Poisson image `periodizedReg` and its dilates, `RH.Sections.hasMellin_section_of_zeta_eq_zero`, intake
  `plans_2026-11-14/sections/`. So every zero-side coordinate of the image is 0. In the zero-side host the image is the
  zero vector: radical, null and orthogonal to everything.

## 3. Why the hosts give no escape

Turok's absorber `C` has to be null, orthogonal to the even part, and carry the ghost-odd component. Here:
- **The prime-side host's null vectors** (the theta image) have every zero-side coordinate equal to 0. They carry no
  ghost component, so adding them to a window changes none of its coordinates at the zeros.
- **The zero-side host's canonical ghost part** is `i · sinhPart`, with negative Krein square. It is not null.
- **A general absorber** with `c₋` equal to the window's ghost part and a `c₊` of equal κ-norm orthogonal to the rest
  exists exactly when `W(g) ≥ 0`. In the scratch model this is `weakGhost_iff`; with one even direction the
  decomposition is strictly stronger than `W(g) ≥ 0` (`not_weakGhost_one_one`).
- **No hidden ghost.** An off-line zero gives a pole-free window with negative form: the sealed
  `RH.OneSided.exists_photonFree_window_neg_of_offLine` (`Vendor/Whole/Nov15/PhotonFreeDoor.lean`). By
  `weakGhost_nonneg` that window is not weakly ghost-symmetric.

So the host makes the reflection manifest, puts the windows in its κ-even part, and supplies only radical null vectors.
The ghosts (off-line zeros) are visible only through the map from windows to zero coordinates, and that map is what RH
is about. What Turok has and the Weil form lacks is a restricted class of observables. The Weil form must be positive on
every pole-free window, and the windows see every zero.

## 4. What else is in the record on this

- The Π₁ / `KappaOne` route (`LIVE_PROOF.md` §7.10, §7.14): the photon is the one negative square, and an off-line pair
  adds an indefinite rank-2 piece. That piece is the hyperbolic plane of §1.
- Sealed `RH.KreinLanger.kernel_card_negEigen_le_one`, `RH.PencilGaps.pencilGram_card_negEigen_le_one`.
- H51 (Tom: "Krein and the ghost space, Born rule or Ward identity").
- The sibling folder `plans_2026-11-17/zero_model/` (H104, not committed when this was written) proves the door "no
  off-line zero's `B²` beats its `A²` on any pole-free window ⇒ RH" on the same sealed formula. The ghost-null condition
  `B = 0` is a special case of it, so no door is repeated here.

## 4b. The host is the record's own theory, wired in Lean (Tom: "its alreayd everywhere if you fucking srerach", "its not door but another peice of the theory")

The search turned up pieces the host was rebuilding. The file now states the host in their terms (`GhostHost.lean`,
last section, 29 declarations, all on standard axioms):
- **The ghost parity is `RH.Thesis.Reflection.reflect`** (`sinhPart_reflect'`, `windowVector_reflect'`). Its fixed set is
  the critical line (sealed `reflect_fixed_iff`). "No ghost sector" is the sealed `rh_iff_reflect_fixed`, in Mathlib's
  form as `rh_iff_ghost_free`.
- **An off-line zero's payment is the record's hyperbolic form `RH.DoorCascade.qHyp`** on `(coshPart, sinhPart)`
  (`payment_eq_qHyp`). It is the same `qHyp` as the edge form of `shell_lattice` (there on a two-dimensional `E`,
  signature (2,2); here `E = ℝ`, one hyperbolic plane per off-line zero). The record's
  `qHyp_isotropic_of_W_invariant` (a `Wswap`-closed set where `qHyp ≥ 0` is isotropic) and
  `RH.ZQSwitch.hyp_isotropic_axis` / `Witt.hyp_neg_vector` are the hyperbolic-plane facts of §1.
- **The ghost coordinate is the window's reading of the record's helicity** `RH.Helicity.helicity ρ = (Re ρ − ½) Im ρ`.
  It vanishes wherever the helicity does (`sinhPart_eq_zero_of_helicity`). Both are odd under `reflect` (sealed
  `helicity_one_sub_conj`), and `rh_iff_no_antiAligned` is the same no-ghost statement in chirality terms.
- **The photon is the real reflection pair `{0, 1}`** (`reflect_one`). A window's coordinate there is its pole moment
  (`coshPart_one`, `sinhPart_one`, `windowVector_one`). So the Gupta–Bleuler gauge condition of the sealed
  `RH.Paths.Krein` (`poleMoment g = 0`) is the vanishing of that coordinate (`poleMoment_eq_zero_iff`). The record's
  single scalar-photon ghost (Gupta–Bleuler, Krein–Langer index one, the pencil's photon) is the coordinate at the
  photon pair. The off-line zeros' coordinates are the further ghosts that a second negative direction would need.
- **Gupta–Bleuler physical positivity is the zero-side Krein square** (`physicalPositive_iff_zeroSide`):
  `RH.Paths.Krein.PhysicalPositive x` iff the on-line squares plus `qHyp` at the off-line zeros is nonnegative on every
  pole-free window.

So Turok's ghost parity, the record's reflection, helicity, the DoorCascade hyperbolic form and the Gupta–Bleuler
photon are one structure seen from the zero side. The file has no door of its own. Its route is the sealed
`RH.Paths.Krein.rh_iff_physical_positive` (and `RH.EFBridge.riemannHypothesis_of_offLine_zero`), which its statements
now feed.

## 5. Not done

- The zero-side host is finite-index, an algebraic model of finitely many zeros; the infinite sum is the sealed formula.
- The Krein form on the Schwartz host (`[f, h] = ⟨f, 𝓕h⟩`) is not stated, since Fourier inversion was not needed.
- The Mellin identity for the theta image (`2 ζ(s)` times the transform of `f`) is cited from the Sections route, not
  re-proved here.
- No computation was run.
