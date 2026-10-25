# The pencil, pushed into every gap (2026-10-24, ~22:30; Tom: "shove [the pencil] into our gaps and see")

Read-only analysis. No Lean was built and no Sage was run. Sources: `LIVE_PROOF.md` §7.9, §7.10 (tracks K, L), §7.12.6,
§7.12.10, §7.13, §7.14, §8; `lean/OAI/Bridge/PontryaginPencil.lean`, `BrandtProbe/DualConductor.lean`,
`ScatteringChannel.lean`, `BrandtTower.lean`, `BrandtProbe.lean`, `BrandtProbe/{StripRow,ForwardZeros,WeilWindow}.lean`,
`TowerProbe.lean`, `SymmetricLevels.lean`, `PhotonLevelCM.lean`, `PoleCheck.lean`, `PhotonContinuation.lean`; the definition
of every open input in its own file; `lean/scripts/wiring_report.txt`; the cached data under
`research/sage_2026-10-24/{forward_zeros,level_explicit,pontryagin_index,gram_dual,brandt_rows}/`, read as JSON with plain
`python3`.

**Verdict in one paragraph.** The pencil's content is Deligne at one prime ℓ, read as a sign: the Brandt module has
inertia `(H−1, 0, 1)` under `pen ℓ`, the photon is the negative direction, and every pencil Gram matrix has at most one
negative eigenvalue. Deligne is already a field of `BrandtTower` and already does all the analytic work in the tree
(`cusp_norm_bound`, `pairing_bound`, the uniform coefficient bounds behind `strip_tendsto`). So the pencil adds only
**sign structure**, and sign structure acts only on statements of the form "this Hermitian form has κ negative squares".
Two facts settle most of the gaps. (i) **Sylvester embedding:** a Hermitian m×m matrix with ν ≤ 1 negative and π ≤ H−1
positive eigenvalues *is* the `pen ℓ` Gram matrix of some m Brandt vectors. So "the form X is a pencil Gram" is
*equivalent* to κ(X) ≤ 1, and the bare transfer is always a restatement. This is the Π₁ version of the Cholesky remark in
§7.10 L5, which only covered the PSD case. (ii) **The pencil works one prime at a time and is blind to weight 1**
(`p₁ ≡ 0`, `weight_aspect`), so it carries no archimedean information. Each analytic gap needs either the infinite place or
uniformity over all primes at once. Result: for every listed input, the hypothesis left over after the pencil goes in is
the input itself, unless the input is already a statement about the inertia of a finite form. Three gaps are of that kind
or can be made so: the Weil-sector and window positivities (WeilParity, WeilWindow), the level-intrinsic field
`visible_on_line` (SymmetricLevels, TowerProbe), and, through L3 and DualConductor, the forward route's input. For these
the pencil file's machinery (and, for the Weil sectors, its content) gives provable Lean statements now; they are listed
in §3 and §4.

---

## 0. What exactly goes in

The pencil Π₁ structure (`PontryaginPencil.lean`, proved, standard axioms):
`pen ℓ u v = 4ℓ⟪u,v⟫ − ⟪T ℓ u, T ℓ v⟫`; `pen_cusp_nonneg` (Deligne at ℓ); `pen_photon = −(ℓ−1)²·mass`;
`pen_noNegPlane`; `gram_noNegPlane` / `pen_gram_noNegPlane`; `le_one_negEigen_of_noNegPlane`, `card_negEigen_le_one`.

Four readings follow from the existing fields and do not need new mathematics. All of them can be proved in Lean now.
1. **The pencil Gram of an ℓ-power Hecke orbit is the local (one-prime) Weil form with the photon as the pole.**
   `T_rec` at k = 0 gives `T ℓ · T ℓ = T(ℓ²) + ℓ`, so `4ℓ − T_ℓ² = 3ℓ − T(ℓ²)`, and
   `pen ℓ (T(ℓ^j) v) (T(ℓ^k) v) = Σ_{i ≤ min(j,k)} ℓ^i ⟪v, (3ℓ − T(ℓ²)) T(ℓ^{j+k−2i}) v⟫`, an explicit combination of the row
   coefficients `S(ℓ^m)`. In the spectral form, with `λ_f(ℓ) = 2√ℓ cos θ_f`, the weight is `4ℓ − λ_f² = 4ℓ sin²θ_f` (the
   local Plancherel/Sato–Tate density). The cusp forms give squares at real `θ_f`. The photon (`cos θ = (ℓ+1)/2√ℓ > 1`,
   θ imaginary, `sin²θ < 0`) gives the single negative square. This is exactly how the pole enters Weil's formula. So
   at each prime the "Gram correspondence" of K2 *exists and is exact*. What fails (K1 F, `gram_dual`) is the global one,
   which needs all primes at once and the infinite place.
2. **Pole-paid positivity holds locally.** `ip_mulVec_split` at n = 1 and n = ℓ² gives
   `pen ℓ u u = −(ℓ−1)² ‖⟪𝟙,u⟫‖²/mass + pen ℓ (cusp u) (cusp u)`, so `pen ℓ u u + (ℓ−1)²‖⟪𝟙,u⟫‖²/mass ≥ 0`: the
   thesis's "one ghost, pole-paid" as a theorem at the level.
3. **Fricke parity sectors.** `T p` is an Eichler-self-adjoint involution that fixes the photon (`photon_level`,
   `eichler` at n = p). Hence a Fricke-odd vector (`T p u = −u`) is orthogonal to `𝟙`, and `pen ℓ ≥ 0` on the odd sector:
   κ = 0 there. The even sector carries the photon: κ = 1. This mirrors WeilParity, where the pole direction `cosh(u/2)`
   is even, the odd sector is positive with a margin of 15 (receipt 210), and the even sector sits at zero.
4. **Every `T m` is `pen ℓ`-self-adjoint** (`T m` commutes with `T ℓ` and is Eichler-self-adjoint). But all eigenvalues
   are already real in finite dimension, so Pontryagin's theorem ("at most κ non-real pairs") adds nothing at a single
   level.

What the pencil is used *together with*:
* **Dual conductor** (`DualConductor.F_eq_conductor_form`, proved): on `Re s < −½`,
  `F = −(D N₀/(cN₀))·((q/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1 + R(2−s))`. The η level's conductor is `q/N₀ ≈ |D| = 108`.
* **The level's own explicit formula** (`level_explicit`, measured; L3 not yet in Lean):
  `Σ_ρ H(ρ) = A_S + A_D − comb_S − comb_D`, `comb_D = log N₀·ĥ(0)/2π + comb_D^rem`, and `comb_D^rem` = Γ-correction +
  a second (mirror) copy of `comb_η` + a constant. In this form the level's formula equals L(η)'s term by term
  (agreement 3e−13 at σ = 1).

A structural caution that affects several entries. The Lean `photonLevels` (`PhotonLevelCM`: `q = 3j`, window `N = j`,
`θ_S(t) = 36 θ_b(t/√j) θ_b(t√j)`) are lattice thetas. They are not `BrandtTower` terms, so `pen_*` does not apply to them
as built. *My reading, not in the tree:* for j = p ≡ 2 mod 3 the quaternary form is the norm form of the level-3 Eichler
order `ℤ[ω] + ℤ[ω]j`, `j² = −p`, in `B_{p,∞}`. That makes the photon level a diagonal Brandt entry at level 3p. Applying
the pencil would need that Brandt module as a term (O8-type). Also, the cached p = 5003/20021 "photon" data are CM(−108)
Brandt rows from the Sage side, which are a different family from the Lean `photonLevels`.

Classification used below. **R** = a restatement: equivalent to the input under existing lemmas, or RH-equivalent through
the proved Hurwitz/Weil equivalences. **W** = strictly weaker than the input. **F** = a different kind of statement:
finite-level, checkable, or a classical theorem not yet formalized.

---

## 1. Each open input

### A. OpenAI's contract and its splits (β ≤ θ, ζ ≠ 0 right of θ)

**`ForceHalf.UniformCommonProbeAt θ c`.** (1) If θ < β, then for every primitive η there are a masked χ, an Euler
correction H analytic and within ½ of 1 right of θ, and a probe J with `J = O(x^{θ+c+ω})` and
`J − signal(χ,H,c) = O(x^{β+c−σ})`. (2) The pencil does not act on OpenAI's sextic probe, which contains no Brandt module.
On the Brandt-lifted probe the pencil is the Deligne pairing bound, and the exact certificate of `brandt_lp` gives
`θ ≥ (1+s)/2` with s ≥ 1 (dimension wall). So: pencil ⇒ low clause at θ = 1 only, and what remains is the clause at
θ < 1. (3) R below ~0.875. F in the sliver `θ* ≈ 0.8749570 < θ ≤ 41999/48000`, where OpenAI's own exact LP leaves room
(a re-optimisation of their lengths, not pencil work). (4) No finite check decides an O-bound. The sieve-constant fits in
`brandt_rows/post.log` (normalised constant ∝ K^{0.54}) are the nearest data.

**`MotiveEuler.UniformCommonProbeMotive θ c`.** (1) The same contract, with H required only to be nonzero at zeros of
L(η) right of θ and within ½ of 1 only right of 7/8. (2) The pencil gives the same as above, nothing toward the Euler
clause. (3) R (implied by `UniformCommonProbeAt`; the low clause is the binding part). (4) None.

**`ContractSpine.PhotonSplitAt θ c`.** (1) For OpenAI's source data at the current β: an Euler correction on Re s > θ
plus three O-bounds (probe low, photon-principal rows against the signal, free rows). (2) "Photon" here is OpenAI's
principal row `L(η₀,6z)`. The pencil's photon is the same Eisenstein line (§7.14 row 16), but the pencil's only output
is the sign `−(ℓ−1)²`, which says nothing about the size of the principal-row error. Nothing transfers. (3) R. The
register already notes it is vacuous when β ≤ θ and equivalent to β ≤ ½ at θ = ½. (4) None.

**`MotiveSpine.PhotonSplitMotiveAt θ c` / `PhotonSplitThreeAt θ c`.** (1) The split with clause 1′ (the motive's
continuation is nonzero at zeros of L(η)) and OpenAI's own correction, respectively the three probe clauses alone,
which suffice for θ ≥ 2/3. (2) Nothing; same reason. (3) R. (4) None.

**`EulerHalf.PhotonSplitMotiveHalf c`.** (1) `PhotonSplitMotiveAt (½) c` (definitionally, `photonSplitMotiveAt_half_iff`).
(2) Nothing. (3) R: equivalent to β ≤ ½ (register, 10-24 08:15). (4) None.

**`MotiveHecke.NoCommonZeroAt θ` / `PhotonSplitZeroAt θ c`.** (1) For primitive η, OpenAI's `L(ψ_η θ_{−6}, 6s−3)` is
nonzero at every zero of L(η,s) with θ < Re s ≤ 2/3; PhotonSplitZeroAt is that plus `PhotonSplitThreeAt`.
(2) Nothing. The sextic motive is not a Brandt object, and the pencil says nothing about simultaneous zeros of two
L-functions. (3) NoCommonZeroAt is F: it is not RH, it is implied by GRH for either factor, and it is proved for
θ ≥ 2/3 (`noCommonZeroAt_of_two_thirds_le`). The conjunction is R because of the three clauses. (4) Not from Brandt
caches. `euler_half/README.md` checked no common zero up to Im s = 50 for trivial η (PARI).

**`HalfRange.PhotonSplitZeroRange`.** (1) For every ½ < θ ≤ 41999/48000, some c with `PhotonSplitZeroAt θ c`.
(2) Nothing. (3) R: it gives RH, and under GRH every clause is vacuous or true. (4) None.

**`ProbeOnly.ProbeBoundsAt θ c S hS`** (with **`EulerClauseTheta.TailTheta θ S`**). (1) For 2/3 < θ ≤ 1, the two probe
bounds with the masked character and OpenAI's correction for S. TailTheta asks that the excluded-prime tail sum be at
most 1/6. (2) The pencil gives nothing for the probe bounds. TailTheta is provable as it stands: EulerClauseTheta l.206
builds it from a set containing all small primes, so it is a finite numerical fact. (3) ProbeBoundsAt: R below θ*,
F in (θ*, 41999/48000]. TailTheta: F, dischargeable. (4) None from the Brandt caches.

### B. The Grassmann / Ward route

**`WardGrassmann.WardConvergence` / `Corner.WardBounded`.** (1) The Ward-renormalised partial Euler products
`R_n(s) = ∏_{p<n}(1−p^{−s})·e^{K_{log n}(s)}` converge locally uniformly on Re s > ½, equivalently (Vitali, proved) are
locally bounded there. (2) The pencil is the GL₂ local factor's Ramanujan sign. The GL₁ analogue (each factor `1−p^{−s}`
vanishes only on Re s = 0) is already used (`eulerPartial_ne_zero`). The input asks for uniformity over all primes,
which no one-prime statement supplies. (3) R (WardBounded ⟺ RH, by its own docstring). (4) None at p = 5003/20021; the
object is ζ's Euler product, not the level.

### C. Photon-level towers (Hurwitz forms)

**`TailOpenAI.LevelContinuation levels`.** (1) `R_k − L(η₀)` extends analytically to 0 < Re s < 4 and tends to 0 locally
uniformly. (2) Not needed. (3) **Already closed** for the constructed levels: `PhotonContinuation.levelContinuation_photonLevels`,
no sorry. With it, `riemannHypothesis_of_photonLevels_strip` keeps only the strip-box hypothesis for ω ≤ 17999/48000.
(4) n/a.

**`TailEventually.TailEventually` / `TailGolden`.** (1) For each ω, one M such that for every box height Y (respectively
Y = φⁿ), eventually in k, `1/R_k` extends over `[½+ω,3]×[−Y,Y]` with `‖·‖ ≤ M e^{(Im w)²/2}`. (2) The pencil does not
apply: `photonLevels` are not `BrandtTower` terms (§0 caution). Granting `LevelContinuation`, TailEventually reduces to
L(η₀) = ζ·L(χ₋₃) having no zeros on each box together with the standard bound for 1/L there. (3) R (RH for ζ·L(χ₋₃) in
local form, per the file's docstring). (4) Per box this is numerical RH for ζ and L(χ₋₃), with no Brandt data involved.

**`LeeYangPrimes.TailSubordinate`.** (1) The same, but for *every* k on boxes of height `√(5 log N_k)` (not
"eventually"). (2) Nothing. (3) R in strength, and stronger than TailEventually (one bad early level falsifies it). Each
level instance is F. (4) Per-level instances need the zeros of the Lean `photonLevel j` itself, which are not cached.
The cached p = 5003/20021 photon data are the CM(−108) Sage family.

**`PhotonRenorm.RenormalizedTower.LocallyZeroFree` / `PhotonSector.PhotonTower.LocallyZeroFree`.** (1) Each compact
subset of Re s > ½ is eventually zero-free for the regularised levels (R̃_k or Φ_k). (2) Nothing for abstract towers. For
a Brandt-built tower the pencil gives only uniform coefficient bounds, which are needed for convergence and already
assumed. (3) R. The structure is inhabited by `PoleCheck.constTower`, for which this field is RH. (4) RHTie's docstring
records the measured counts 6 → 3 → 0 zeros in [0.55,1.5]×[0.5,20] across the three levels. That is suggestive, not
decisive, because the statement is asymptotic.

**`RHTie.PhotonWall P c`.** (1) For each ω, one B such that on every renormalised level the signal satisfies
`‖signal_k(x)‖ ≤ B x^{½+c+ω}` on its window X ≤ x ≤ N_k. (2) Nothing. Per level the bound is trivially true with
k-dependent B (finite window); the content is the uniformity of B, which is what the tower must transport. (3) R.
(4) Exponents 0.881 → 0.580 → 0.535 → 0.499 (`PHOTON_RESULTS.md`) up to p = 100019.

**`TowerProbe.TowerZeros` (`visible_on_line`) and `SymmetricLevels.SymmetricLevelTower` (`visible_on_line`).** See §2.
Summary: per level, F. Over all levels, R. These are the only gaps whose content is a field about one finite level.

### D. Hilbert–Pólya

**`HilbertPolya.LemmaA T η c`** (with **`HilbertPolya.Tower`**, inhabited by `JacobiTower.jacobiTower`). (1) OpenAI's
signal `x^{−½−c}·signal(η)(x)` is the k-limit of coefficients `⟪u_k, e^{i log x·A_k} v_k⟫` of self-adjoint towers, with
vectors of bounded norm. (2) The pencil supplies a concrete Π₁ tower: `T ℓ/√ℓ` is pen-self-adjoint with cusp spectrum
in [−2, 2]. But this is the wrong spectrum: the Satake angles at one prime, whose tower average is Plancherel (H-283),
not the zero ordinates γ, which are unbounded. A "Π₁ LemmaA" is no weaker either: pen-coefficients are Eichler
coefficients of `(4ℓ − T_ℓ²)v` and are bounded the same way. (3) R (the docstring says LemmaA is as strong as what it
gives). (4) None.

### E. Weil's criterion and window positivity

**`WeilParity.WeilCriterion`** and **`WeilWindow.WeilCriterionOf η a' k`.** (1) Weil 1952: positivity of the Weil form
on convolution squares implies RH, respectively zero-freeness of L(η) on Re s > ½. (2) The pencil proves the local
analogue in both directions at the level: `pen_noNegPlane` (Ramanujan ⇒ local Weil Π₁) and, at q = 2,
`WilsonPencil.ramanujan_of_metric` (local metric PSD ⇒ Ramanujan). (3) F: a classical theorem, not an open input.
Formalizing it is large but RH-free. (4) n/a.

**`WeilParity.EvenSectorPositive` / `OddSectorPositive`.** (1) `W(g⋆g) ≥ 0` for every even, respectively odd, test
function g (ζ's Weil distribution, pole included). (2) Precisely provable now: the Fricke-odd sector of the Brandt module
is pen-positive (κ = 0), and the even sector is pole-paid, `pen + (ℓ−1)²‖⟪𝟙,·⟫‖²/mass ≥ 0` (§0 items 2–3). The
remaining hypothesis is a transfer from the even/odd test-function sectors to the Fricke ±-sectors that carries the
sector forms to pencil Grams. Existentially this is R (Sylvester). As a specific recipe it is F. The natural recipe
pairs test-function parity (γ ↦ −γ, i.e. s ↦ 1−s) with the Fricke sign (the level's own functional-equation involution).
**It has not been run.** Every Gram run so far (K1 F, `gram_dual`) ignored the Fricke split. (3) Each sector is
RH-strength: off-line pairs are seen in both parities. (4) Decidable from caches: `gram_dual` already uses
`W P_η = phase·P_η̄` (phase 1 at 5003, ω at 20021). Form the Fricke-odd row `P_η − phase·P_η̄`, take its Hecke-orbit
pencil Gram (`rows_<p>.npz`, `pencil_level_<p>.npz`), and compare it with Q_η on odd cosines. Expect a negative for the
W1 reason (no archimedean term), but it is the one parity-respecting comparison not yet made.

**`WeilParity.ArchIntegrable f`.** (1) `cosTransform f · archWeight` is integrable. (2) n/a. (3) F: true for
`f ∈ C_c^∞` (Schwartz decay against `Re ψ = O(log)`). Provable now; missing classical analysis, not open mathematics.
(4) n/a.

**`WeilWindow.WindowPositive (etaCoeff η) a' k N`.** (1) L(η)'s pole-free Weil form `weilOf` is ≥ 0 (and real) on
`conv g g` for test functions g supported in `|u| < (log N)/2`. (2) The η row is photon-free (`RowFamily.photon_free`), so
it lies in the cusp space, where `pen ℓ` is PSD: any pencil Gram of η-orbit vectors is PSD, which is exactly the sign
GRH(η) predicts (κ = 0, no pole). The comb side matches exactly on the window (`brandt_primeTerm_window`, proved). The
remaining hypothesis is "Q_η restricted to the window span is a pen- or Eichler-Gram of cusp vectors". Existentially
this is R (Cholesky). Each tested recipe failed: `pontryagin_index` F gave d = 0.77–0.95, `gram_dual` gave 0.88–1.00.
(3) **For fixed N, F and not RH**: positivity only on support (log N)/2. At N = 2 the comb is empty and it is a purely
archimedean statement for the kernel `2Re ψ(½+iτ) + log(108/4π²)` (the η analogue of Connes–Consani's 2021 positivity for
ζ on `[2^{−1/2}, 2^{1/2}]`). For all N it is R through `WeilCriterionOf`. (4) Already measured: κ = 0 at N = 46, 185, 463
(the windows of p = 5003, 20021, 50021), with 60-digit confirmation and smallest eigenvalue 2.08e−15
(`pontryagin_index/mp_window_{46,185,463}.json`).

### F. The Brandt forward route

**Input of `StripRow.brandt_rows_zeroFree_iff` / `ForwardZeros.strip_zeroFree_iff(_at)`.** (1) For every compact K in
Re s > θ, eventually in k the forward Brandt level `(levels k).F` has no zero on K. (2) The pencil gives the uniform
Deligne bound `|S(n)| ≤ 6d(n)√n`. That is already what makes `strip_tendsto` uniform, and on its own it gives zero-freeness
only for Re s ≳ 2.3 by absolute dominance (trivial). DualConductor together with L3 makes the level's explicit formula
equal L(η)'s term by term, up to the front error. So once a compact K lies inside the front, zeros of F_k on K are
pinned to zeros of L(η), and the input becomes GRH(η) on K. That equivalence is already proved. (3) R
(`brandt_rows_zeroFree_iff`). (4) Per level F: `forward_zeros/zeros_<p>.json`. In 0 < Im s ≤ 40 the η-level zeros have
max Re 0.716 / 0.687 / 0.584, none with Re ≥ 1, and inside the front only ½ + O(1e−7). For example, K = [0.6, 1.5] × [0, 3]
is zero-free at all three levels.

**`BrandtProbe.beta_le_of_clauses` hypotheses (`brandt_low_bound`, RowSieve, DualRow).** (1) The two probe clauses on
the Brandt rows. (2) The pencil = Deligne gives the trivial pairing bound only. (3) R (`brandt_lp`: the sorry is
RH-strength, θ = (1+s)/2). (4) The sieve ratios in `brandt_rows/inverse_<p>.json`.

### G. Structure inputs

* `PhotonLevels.PhotonLevel`: constructed (`PhotonLevelCM.photonLevels`, all fields proved; lattice thetas, `q = 3j`).
  Not open.
* `PhotonSignal.PhotonSignalTower`: provided from PhotonLevel (`LevelTower.levelTower`). Not open. Its content lives in
  `PhotonWall` / `TowerZeros`.
* `HalfConnect.SignalTower`: provided (`signalTowerOfPhotonLevels`, `ofTower`, `ofPhoton`). Not open.
* `PhotonRenorm.RenormalizedTower`, `PhotonSector.PhotonTower`: inhabited (`constTower`, `toPhotonTower`); content in
  `LocallyZeroFree`. `renormalizedTower_exists` / `photonTower_exists` are sorry'd but RH-equivalent through the constant
  tower.
* `HilbertPolya.Tower`: inhabited (`jacobiTower`).
* `CMWindow.LevelOf` (and `CMTower.Tower`): trivially inhabitable (a one-form Level with window N = 1). The content of
  `CMLevels/CMShift/CMTower.riemannHypothesis_of_*` is their uniform WindowBound hypothesis: R. The pencil would make a
  *Brandt* LevelOf (`exists_level_full`), but that needs a `BrandtTower` term (O8, not built).
* `EulerClauseTheta.TailTheta`: F, dischargeable (§1A).
* `TowerProbe.TowerZeros`, `SymmetricLevels.SymmetricLevelTower`: §2.

---

## 2. The level-intrinsic field, and κ of the level's own window form

**The two fields.**
* `TowerZeros.visible_on_line`: every level zero with `γ² < (β−5/6)² + (β−½) log N_k` has β ≤ ½. For β ∈ (½, 1] (the
  `strip` field caps β at 1) the visible height is at most `√(1/36 + ½ log N_k)`.
* `SymmetricLevelTower.visible_on_line`: every zero of the symmetric real level `Ξ_k` with `|Im s| < H_k` lies on Re s = ½,
  with `H_k → ∞` free to choose.

**What the cached data say (new).**
1. TowerZeros' visible region is nearly empty at every accessible level. N = 46, 185, 463 gives visible height ≤ 1.39,
   1.62, 1.76. The η-level's lowest zero is at height 2.821 at all three levels (`zeros_<p>.json`), and a direct scan finds
   **no visible zero at p = 5003, 20021, 50021**. So the field holds vacuously there, *although* the 5003 level has a zero
   at `0.500584 + 2.82093i`, right of the line (T4: +5.84e−4). Height 3 would need log N ≈ 18, i.e. p ~ 10¹⁰. All of the
   field's content is asymptotic. Separately, the `strip` field (0 ≤ Re ρ ≤ 1) is violated by the level's far-left zeros
   at Re ≈ −7.5 … −8.6 (`level_explicit` vii), which agrees with the L3 caveat on `visible_zero_le`.
2. For the symmetric levels Ξ_p, take `H_k` = front height. `PHOTON_RESULTS.md` (prolate_gate127, l.100–119) has the
   off-line zeros of Ξ_p only at the collided pairs 11.25/11.33 (5003, front 5.2) and 15.70/15.86 (20021, front 10.5), and
   all 16 zeros on the line at 50021. **So visible_on_line with H = front height holds at p = 5003 and 20021 from cached
   data.** Per level this is a finite argument-principle-plus-sign-change certificate (`real_on_line` makes a simple zero
   on the line a sign change).

**Is κ(Q_level | windows narrower than the front) ≤ 1 equivalent to visible_on_line?**
* *Symmetric level Ξ_k: yes, under two explicit side conditions, and the equivalence is provable once L3 is in Lean.*
  With L3, `Q_Ξk(φ⋆φ̃) = Σ_ρ h(γ_ρ)` over Ξ_k's zeros. A zero on the line contributes `|φ̂(γ)|²`. An off-line quadruple
  contributes `φ̂(γ)·conj φ̂(γ̄) + c.c.`, a rank-2 form of signature (1, 1). The pole/regularisation term gives κ₀ ∈ {0, 1}.
  Finite Sylvester (the lemma in §3, A1): if the evaluation functionals at the visible zeros, together with the pole
  functional, are linearly independent on the span V, then κ(Q_Ξk | V) = κ₀ + #(visible off-line quadruples) +
  κ(tail contribution). The side conditions are:
  (a) **resolution**: V separates the visible zeros. This is a Paley–Wiener rank condition on the support (log N)/2.
  (b) **tail domination**: the zeros above H contribute less, on V, than the smallest positive eigenvalue of the visible
  part. "Windows narrower than the front" cannot mean frequency-localised: compactly supported g has ĝ of exponential type
  that is never band-limited. So (b) is the quantitative stand-in. It fails as windows widen; the thesis saw the smallest
  positive eigenvalue fall from 8e−8 to 3e−24.
  Under (a)+(b), κ ≤ κ₀ ⟺ no visible off-line zero. Without (b) only one direction survives: a visible off-line pair
  forces κ ≥ κ₀ + 1 on a resolving span, provided the tail's positive part is small on those directions.
* *η strip level (non-self-dual): no.* Λ_S is symmetric under s ↔ 2−s *between S and D*, not under s ↔ 1−s, so the
  zeros have no reflection partner. Every zero off Re s = ½ gives an indefinite piece, and the η level has many such
  zeros at every finite p even if GRH holds: the front zeros displaced by ε_p (5.8e−4 at 5003), the above-front zeros at
  Re 0.39–0.72 (32/16/14 of them), and the far-left zeros at Re ≈ −8. Through DualConductor and L3, the level's form on
  a window span is `Q_η + E_p` with `‖E_p‖ → 0` (front error). So κ(Q_level | V) = κ(Q_η | V) once ‖E_p‖ is below Q_η|V's
  smallest |eigenvalue|, i.e. it is GRH(η) on V, a restatement. It is neither equivalent to nor implied by TowerZeros'
  field, which is vacuous at these levels. Today the error (1e−5 to 1e−9) exceeds the 1e−15 eigenvalues of the 16-dim
  span, so the 5003/20021 caches cannot settle κ(Q_level) on that span. On the 6-dim thesis span they might.
* *Is κ(Q_level) ≤ 1 provable from Π₁ plus the explicit formula?* **No.** Π₁ bounds κ only for pencil Grams. By the
  Sylvester embedding, "Q_level | V is a pen-Gram" ⟺ κ(Q_level | V) ≤ 1 (and π ≤ H−1, automatic since H ≈ p/12 exceeds
  the span dimension). So the transfer is the statement itself, and the specific recipes are measured false. What *is*
  provable after L3 is the bookkeeping: the inertia-count lemma, which turns visible_on_line into a per-level matrix-inertia
  statement and back, under (a)+(b). It uses the pencil file's machinery (`NegPlaneG`, `le_one_negEigen_of_noNegPlane`),
  not the pencil's content.

---

## 3. The best targets, and the Lean statements to attempt next

**Target A: `SymmetricLevelTower.visible_on_line` (and TowerZeros' field).** Why: it is the only gap that is a field of a
single finite level. It is checkable per level, and with H = front height it passes at 5003 and 20021 from cached data.
Its κ form needs only finite linear algebra plus L3. It does not become a theorem for all k (H_k → ∞ makes it RH), but it
is the one place where a per-level certificate is the right shape. The statements, in order:

A1. Finite Sylvester count: an off-line pair forces a second negative square. Provable now, pure linear algebra; place it
in `PontryaginPencil.lean` next to `NegPlaneG`.
```lean
theorem offline_pair_negPlane {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ℓ₀ a b : V →ₗ[ℂ] ℂ) (pos : Fin r → V →ₗ[ℂ] ℂ)
    (hind : LinearIndependent ℂ (Fin.cons ℓ₀ (Fin.cons a (Fin.cons b pos)) : Fin (r+3) → V →ₗ[ℂ] ℂ))
    (Q : V → V → ℂ)
    (hQ : ∀ u v, Q u v = ∑ i, conj (pos i u) * pos i v - conj (ℓ₀ u) * ℓ₀ v
                          + (conj (a u) * b v + conj (b u) * a v)) :
    ∃ u v, NegPlaneG Q u v
```
(Proof: take dual vectors e₀, e_a, e_b. Then u = e₀ and w = e_a − e_b give Q(u,u) = −1, Q(w,w) = −2, Q(u,w) = 0.)
Corollary `noNegPlane_forces_no_offline`: under `∀ u v, ¬ NegPlaneG Q u v`, the off-line part is empty.

A2. Visible zeros on the line from the inertia of the level's form. Named-input form until L3 lands:
```lean
/-- L3's output for one symmetric level on a finite span: the window form is the zero sum, split at height `H`. -/
structure LevelZeroSum (Ξ : ℂ → ℂ) (H : ℝ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  Q : V → V → ℂ
  ev : {s : ℂ // Ξ s = 0 ∧ |s.im| < H} → V →ₗ[ℂ] ℂ        -- φ ↦ φ̂((s − ½)/i)
  pole : V →ₗ[ℂ] ℂ
  tail : V → V → ℂ
  tail_psd : ∀ v, 0 ≤ (tail v v).re                       -- (b), in its crudest form
  resolves : LinearIndependent ℂ (Sum.elim ev (fun _ : Unit => pole))   -- (a)
  explicit : ∀ u v, Q u v = (zero sum over visible zeros) - conj (pole u) * pole v + tail u v
theorem visible_on_line_of_noNegPlane (T : SymmetricLevelTower) (k : ℕ) (Z : LevelZeroSum (T.Ξ k) (T.H k) V)
    (hκ : ∀ u v, ¬ NegPlaneG Z.Q u v) : ∀ s, |s.im| < T.H k → T.Ξ k s = 0 → s.re = 1 / 2
```
`tail_psd` is too strong as written, because the tail also contains off-line quadruples above H. The honest version
replaces it with a norm bound against the visible part's smallest eigenvalue. A1 is the engine either way.

**Target B: the Weil sectors and window positivity (`EvenSectorPositive`, `OddSectorPositive`, `WindowPositive`).**
Why: this is where the pencil's *content* gives the most. Every structural feature of the global statement has an exact,
provable local counterpart at the level: one ghost = photon = pole, pole-paid positivity, κ = 0 in the Fricke-odd sector,
κ = 0 on photon-free (η) rows, and the local Weil criterion in both directions. What remains is one transfer. It is R
existentially, but there is one specific, untested, parity-respecting recipe that the caches can decide. Statements,
provable now in `PontryaginPencil.lean`:
```lean
/-- Pole-paid positivity at the level. -/
theorem pen_add_photon_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (u : Fin B.H → ℂ) :
    0 ≤ (B.pen ℓ u u).re + ((ℓ : ℝ) - 1) ^ 2 * ‖B.ip (photon B.H) u‖ ^ 2 / B.mass
/-- The Fricke-odd sector is pencil-positive (no ghost). -/
theorem pen_frickeOdd_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ)
    (hu : B.T p *ᵥ u = -u) : 0 ≤ (B.pen ℓ u u).re
/-- The pencil Gram of the ℓ-power orbit is the local Weil (Chebyshev) form of the row coefficients. -/
theorem pen_orbit_eq (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i *
        (3 * ℓ * B.ip v (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v)
          - B.ip v (B.T (ℓ ^ 2) *ᵥ (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v)))
```
(`pen_frickeOdd_nonneg`: `⟪𝟙,u⟫ = ⟪T p 𝟙, u⟫ = ⟪𝟙, T p u⟫ = −⟪𝟙,u⟫`, then `pen_cusp_nonneg`. `pen_add_photon_nonneg`:
`ip_mulVec_split` at n = 1 and n = ℓ², with `σ₁(ℓ²) + ℓ − 4ℓ = (ℓ−1)²`.) With `pen_orbit_eq` and the window, the η row's
local orbit Gram is an explicit PSD matrix in `a_η(ℓ^m)`, `ℓ^{j+k+2} < N`. That is a finite, decidable matrix, and it
makes the "local Gram correspondence exists" claim of §0 item 1 a theorem. Then the transfer, stated as a specific recipe
and not as an existential:
```lean
/-- The Fricke-parity recipe (named input, finite-level, checkable): the odd-sector window form of `L(η)` on a span of
odd cosines equals, up to a positive scalar, the pencil Gram of the Fricke-odd row's Hecke orbit at frequencies `log n`. -/
def FrickeParityGram (F : RowFamily B η) (ℓ : ℕ) (N : ℕ) : Prop := ...
```
It would give `OddSectorPositive`-on-windows from `pen_frickeOdd_nonneg`. Expect it to be false for the W1 reason, but
it is the only untested recipe that respects the one symmetry the two sides share.

**Target C: the forward route's input, through L3.** Why: the dual conductor gives the infinite place on the level
(conductor q/N₀), which is the one ingredient the pencil cannot give. With L3 the level's own explicit formula becomes a
Lean object, and that is the prerequisite of A2. Next statement, provable now from `F_eq_conductor_form` and Mathlib's
`logDeriv` algebra:
```lean
theorem logDeriv_F_conductor (L : StripLevel η) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0)
    {s : ℂ} (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0) :
    logDeriv L.F s = -Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
      - logDeriv Complex.Gamma (2 - s) - logDeriv Complex.Gamma s
      - logDeriv (fun w => 1 + R L N₀ w) (2 - s)
```
After that come L3 proper (the residue theorem on Λ_S over a rectangle, with `completed_swap` giving the left side) and
the named remainder input `comb_D^rem = Γ-correction + comb_η(1−s) + log(p/108N₀)·ĥ(0)/2π`. That remainder is measured
to 1e−9 (`level_explicit/dual_<p>.json`). It is **not** RH-strength: it is a statement about the dual coefficients
beyond N₀ that holds in the limit from `strip_tendsto` and L(η)'s functional equation. It is F-type and could become a
theorem.

---

## 4. Ranked: the three gaps the pencil comes closest to

1. **`SymmetricLevels.SymmetricLevelTower.visible_on_line` (with `TowerProbe.TowerZeros.visible_on_line`).** The distance
   between what is provable and what is needed is smallest here. Per level the field is a finite statement, the κ form
   follows from L3 plus a finite Sylvester lemma, and the cached Ξ_p data pass below the front at 5003 and 20021.
   TowerZeros' version is vacuous at all accessible levels (visible height < 1.8 < 2.82). Remaining: per-level inertia, F.
   Over all levels: R. Next Lean: **`offline_pair_negPlane`** (A1), then `visible_on_line_of_noNegPlane` (A2) against a
   named `LevelZeroSum`.
2. **`WeilParity.EvenSectorPositive` / `OddSectorPositive` and `WeilWindow.WindowPositive`.** The pencil's content
   reproduces every structural feature locally. Remaining: one transfer, R existentially and F per recipe. The
   Fricke-parity recipe is untested and decidable from `rows_<p>.npz` + `pencil_level_<p>.npz` at 5003/20021. Next Lean:
   **`pen_frickeOdd_nonneg`**, **`pen_add_photon_nonneg`**, **`pen_orbit_eq`**, then the named `FrickeParityGram`.
3. **The forward-route input of `brandt_rows_zeroFree_iff`** (and, same shape, `RenormalizedTower.LocallyZeroFree`).
   The pencil contributes only the uniform Deligne bound (already used). The dual conductor and L3 supply the infinite
   place and make the level's formula equal L(η)'s, so the input is pinned to GRH(η): R, with per-level zero-freeness on
   compacts checkable from `forward_zeros/zeros_<p>.json`. Next Lean: **`logDeriv_F_conductor`**, then L3 and the named
   (non-RH) remainder identity.

Not on the list, with the reason. OpenAI-contract family (no Brandt object in it; `brandt_lp` caps any Brandt lift at
θ = 1). Ward (uniformity over all primes). Tail*/PhotonWall (the Lean photonLevels are not Brandt terms; uniformity in k
is the content). LemmaA (the pencil's spectrum is Satake angles, not zero ordinates). NoCommonZeroAt (a two-L-function
statement, F but pencil-free). Free items, provable without new ideas: `ArchIntegrable`, `TailTheta`, and LevelContinuation
(already closed for photonLevels).
