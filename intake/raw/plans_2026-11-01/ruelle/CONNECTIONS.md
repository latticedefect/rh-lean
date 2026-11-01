# CONNECTIONS — `ruelle_core` against what is sealed

Folder `intake/raw/plans_2026-11-01/ruelle/` (untracked; nothing built with `lake build`, nothing committed). Pin Lean v4.33.1 /
Mathlib `0df444a3`. Build and drift log: `NOTES.md`. Every theorem named below compiled with `lake env lean -o`, no `sorry`/`axiom`/
`native_decide`/`#eval`, and prints `[propext, Classical.choice, Quot.sound]` (`eichler_mass`: `[propext]`).

## 0. What `ruelle_core` is

```lean
lemma ruelle_core (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β) (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_symm : ∀ i j, J i j = J j i) (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) : isingZ n J β z ≠ 0
-- isingZ n J β z = Σ_{S ⊆ Fin n} (∏_{i∈S} z i) · exp(-2β · Σ_{i∈S, j∉S} J i j)
```
The multivariate Lee–Yang theorem (Lee–Yang 1952; Asano 1970; Ruelle 2010) for the ferromagnetic Ising model with arbitrary
non-negative symmetric couplings: the partition function has no zero when every fugacity is inside the unit disc. By the
inversion identity `Z(z) = (∏ z_i) Z(1/z)` (ported, `isingZ_inv`) it also has none when every fugacity is outside. It is a
theorem about **all** finite ferromagnets; it has no content specific to 167 or to the primes. The rest of this file asks what
that universal statement buys against the sealed objects.

---

## (a) Lee–Yang on the sealed 167 graph — PROVED (`Ising167.lean`)

* `B167_eq_brandt167 : B167 = brandt167` (`decide +kernel`). The thesis's `ClassicalRH.BrandtData.B167` **is** the sealed
  `RH.Thesis.Ramanujan167.brandt167`, same row order, no permutation. `eichler_mass : ∀ i, eichlerWeights i * mass167 i = 6`, so the
  thesis's Eichler weights are `6 / mass167`. `J167_eq_Jsealed : J167 = Jsealed`, `Jsealed i j = (brandt167 i j + brandt167 j i)/6`.
* Two couplings: the thesis's `Jsealed = (B + Bᵀ)/6`, and the mass-symmetrised `Jmass i j = mass167 i * brandt167 i j` (integer,
  symmetric by the sealed `brandt167_selfAdjoint`, `Jmass_symm`; `Jmass_nonneg` by `decide +kernel`). `Jmass` is the natural
  graph-intrinsic one (it is the matrix whose symmetry the sealed theorem asserts); it needs no `/6`, because `ruelle_core` does not need `J ≤ 1`.
* Theorems, for every `β > 0`:
```lean
theorem ising167_ne_zero (β) (hβ : 0 < β) (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) : isingZ 15 Jmass β z ≠ 0
theorem ising167_ne_zero_sealed ... : isingZ 15 Jsealed β z ≠ 0
theorem ising167_zeros_on_circle (β) (hβ : 0 < β) : ∀ z : ℂ, isingZ_diag 15 Jmass β z = 0 → ‖z‖ = 1
theorem ising167_zeros_on_circle_sealed (β) (hβ : 0 < β) : ∀ z : ℂ, isingZ_diag 15 Jsealed β z = 0 → ‖z‖ = 1
theorem brandt167_two_circle_theorems :
    (∀ β, 0 < β → ∀ z, isingZ_diag 15 Jmass β z = 0 → ‖z‖ = 1) ∧
    (∀ v lam, brandt167.map (Int.cast) *ᵥ v = lam • v → (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 →
      ∀ u : ℂ, 2 * u ^ 2 - lam * u + 1 = 0 → Complex.normSq u = 1 / 2)
```
  `isingZ_diag 15 J β z` is the partition function with one fugacity `z` on all 15 sites (a degree-15 self-inversive polynomial;
  self-inversivity is `Brandt167.isingZ_diag_self_inversive`, from complement symmetry of the weights).
* **Honest reading.** This is an instance of a universal theorem. The Lee–Yang circle at 167 holds for *any* non-negative symmetric `J`
  on 15 sites; nothing about the supersingular graph is used except non-negativity and symmetry. It is a faithful statement
  about the graph, not new information about it.

### Related to Ihara-RH or only parallel?
**Related at the level of the local factor; unrelated as theorems about the whole graph.** Proved in `Ising167.lean`:
* `ihara_factor_eq_site`: with `w = √2·u` and `c = lam/√2`, `2u² − lam·u + 1 = 1 − c·w + w²` — the sealed Ihara factor of a
  photon-free eigenvalue **is** the sealed Lee–Yang site `RH.LeeYangPrimes.site` (`c² ≤ 4 ⇒ 1 − c w + w² ≠ 0` for `‖w‖ < 1`).
* `ramanujan_iff_site`: the Ramanujan bound `lam² ≤ 8` is exactly the site hypothesis `c² ≤ 4`.
* `ihara_rh_of_leeYang_site` / `brandt167_ihara_rh_via_site`: the sealed `site` (no root with `|w| < 1`) plus the reflected root
  `w⁻¹` (no root with `|w| > 1`) gives `|√2 u| = 1`, i.e. `‖u‖² = 1/2`: the Ihara circle theorem at 167 re-derived from the Lee–Yang
  circle theorem of one site. (This reproves sealed `brandt167_ihara_rh`; it adds the identification, not strength.)
* Not related: the Ising partition function `Σ_S ∏_{i∈S} z_i e^{-2β cut(S)}` and the Ihara determinant `det(1 − uT)` of the edge
  operator are different objects; no theorem here (or in the thesis or OAI trees) links them. The classical link is Kac–Ward/Sherman
  (Ising partition function squared = a determinant of a rotation-weighted non-backtracking operator) for *planar* graphs; it is not
  formalised, and I do not claim it applies to `B₂(167)`. So: the two circle theorems share the quadratic site, and are otherwise parallel.

---

## (b) Feeding the RealZeroDoor — CONDITIONAL on one hypothesis (`LeeYangFamily.lean`)

The family: `wFug σ ω t i = exp(I·σ·ω_i·t)` and
```lean
def wZ (n) (J) (β σ : ℝ) (ω : Fin n → ℝ) (c : ℂ) (t : ℂ) : ℂ :=
  c * Complex.exp (-(I * ((σ * ∑ i, ω i : ℝ) : ℂ) * t / 2)) * isingZ n J β (wFug σ ω t)
```
(one-variable case: `ω ≡ 1`, i.e. `c·e^{-iσnt/2}·Z(e^{iσt})`, the thesis's *centered* approximant; the thesis's uncentered "typed" version
is refuted by `TypedDoorUnsatisfiable` — a rotating phase against a real Ξ — so the phase `e^{-iσΩt/2}` is in the approximant.)

Proved:
* `wZ_differentiable`: entire.
* `wZ_zeros_real` (this is where `ruelle_core` is used, not only its diagonal case): for `β, σ, ω_i > 0`, `J ≥ 0` symmetric, `c ≠ 0`:
  `wZ … t = 0 → t.im = 0`. `Im t > 0`: every fugacity has norm `exp(−σω_i Im t) < 1` — `ruelle_core`. `Im t < 0`: every fugacity has
  norm `> 1` — `isingZ_ne_zero_of_norm_gt_one` (inversion identity + `ruelle_core`). With distinct `ω_i` the fugacities have distinct moduli, so the
  full multivariate theorem is needed, not just the circle theorem for a polynomial in one variable.
* `wZ_eq_sum`: `wZ … t = c · Σ_S exp(−2β cut(S)) · exp(I·σ(ω(S) − Ω/2)·t)` — the Fourier transform of a finite **positive atomic measure**.
* `rh_of_leeYang_ising_approximants` (and the diagonal corollary `rh_of_leeYang_ising_diagonal`): plugged into the sealed-Hurwitz door
  `rh_of_realRooted_approximants` of `connect_leeyang/RealZeroDoor.lean`, **everything is discharged except the convergence**.
* `ising167_centered_zeros_real`: at level 167 (`n = 15`, `J = Jmass`) the centered approximant is a real-rooted entire function.

The exact remaining hypothesis (`XiIsLeeYangLimit` in the file, `rh_of_xiIsLeeYangLimit : XiIsLeeYangLimit → RiemannHypothesis`):
```lean
theorem rh_of_leeYang_ising_approximants
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ) (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hω : ∀ k i, 0 < ω k i) (hc : ∀ k, c k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t) RH.ConnectLeeYang.xiLine atTop) :
    RiemannHypothesis
```
i.e. **`Ξ(t) = ξ(1/2 + it)` is a locally uniform limit on ℂ of centered ferromagnetic Ising partition functions** (nothing else is assumed).

**Strength.** `hconv` implies RH (proved). It is *not* known to follow from RH: the family is a proper subclass of the Laguerre–Pólya
closure (exponential sums whose weights are `exp(−2β cut(S))` with `cut` the coupling across `S`), and RH is equivalent to Ξ lying in
the full Laguerre–Pólya class (`RealZeroDoor.rh_iff_realRooted_approximants`). So `hconv` is **RH-strength or stronger**. Two sanity
points: (i) for real `c`, `wZ` is real on the real axis (weights are complement-symmetric), so the reality obstruction that killed the
typed door does not apply; (ii) Ξ(t)/Ξ(0) is positive-definite (it is the transform of the positive kernel Φ), so the positive-weights
shape is not obstructed either; and the stage-door no-go (`connect_leeyang/NoGoXi.lean`, boundedness on the real ray) does not apply
because `c k` and the phase are free. I found nothing that refutes `hconv`, and nothing that proves it. The matching requirement
(realising the atoms of Φ as the cut-weights of a single Ising system) is the real content and is out of reach here.

### The same family in the s-plane (`PrimonStages.lean`) — CONDITIONAL
* `primeFugacity_eq_wFug`: with `ω_i = log p_i`, `σ = 1`, `t = I(s − 1/2)`, the prime fugacity `p_i^{1/2−s}` equals `wFug`. So the thesis's
  `primonZ` (s-plane; `PrimonFerromagnet.primonZ_zero_re`: zeros only on `Re s = 1/2`, ported verbatim) and `wZ` (t-plane; zeros real) are
  the same function up to a nowhere-zero phase: *the primon ferromagnet's critical-line theorem is the real-zero property of this family.*
* `rh_of_primon_stages`: the sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` fed by **coupled** stages `primonZ (n k) (J k) (β k) (p k)`
  (zero-free on `Re s > 1/2` by `ruelle_core`). The sealed `riemannHypothesis_of_leeYang_stages` is its `J = 0` case. Remaining
  hypothesis: `TendstoLocallyUniformlyOn (fun k s => primonZ …) L atTop {1/2 < Re s}` for some `L` with `AnalyticOnNhd`, `L 2 ≠ 0`,
  `ζ s = 0 → L s = 0`. As for the sealed door, this is satisfiable exactly when RH holds (take `L = F = 1` under RH), so it is an
  equivalence-shaped door, not progress toward RH; and `NoGoXi` shows `J = 0` stages cannot converge to ξ. I did not examine whether
  coupled stages escape that no-go (the bound `|Z| ≤ ∏(1+|z_i|)` suggests they do not when the bases are distinct integers; not proved).

---

## (c) Newman's bridge

### What is already formalised (searched)
* Thesis `RiemannHypothesis/PolyaKernel*.lean`, `PolyaTransform.lean`: `Phi`, `polya_even`, `polyaMellinIntegrable_holds`,
  `polyaTransform_holds : PolyaTransform` (Mellin window of Φ = ½ξ). Thesis `RHClose/DeBruijnNewman.lean`: `H_zero_eq_XiLine`;
  `RealRootedClosed`, `NewmanMonotone`, `NewmanGeneral`, `DeBruijnStrip`, `LambdaWeld`: the heat-flow family `H t`, Newman's
  monotonicity (real-rooted at `t₀` ⇒ real-rooted for `t ≥ t₀`, "newmanMonotone_approx"), `deBruijnLargeTime_sharp` (every `t ≥ 1/8` real-rooted,
  unconditional), `lambda_le_eighth`, `rh_iff_lambda_nonpos : RH ↔ Λ ≤ 0`, `rh_of_zero_mem`. That is **Newman's de Bruijn–Newman half**.
  None of these uses `ruelle_core` (the only users of `ruelle_core` in the thesis are `LeeYang/*`, `RHClose/PrimonFerromagnet`,
  `RHClose/LeeYangDoor`, `RiemannHypothesis/LeeYangBridge`).
* The **Lee–Yang half of Newman's bridge** (a single-spin measure with the Lee–Yang property has a Fourier transform with only real
  zeros; limits of finite Ising partition functions) is **not** formalised in the thesis: `LaguerrePolya.lean` states "Newman's ferromagnet
  theorem are not built" and its `leeYang_gives_realRooted_shape : True := trivial` is a placeholder; `DeBruijnBudget.lean` §2 states the
  trigonometric-integral Lee–Yang theorems (26/27) and says "remain targets". `LeeYangDoor.lean` has a weighted/centered door
  (`rh_of_leeYangRepresentationWeighted/Centered`) conditional on a representation hypothesis; `LeeYangFamily.rh_of_leeYang_ising_approximants` is that door
  re-derived without `LeeYangBridge`, on the sealed Hurwitz theorem.
* Newest OpenAI repo `OAI/Bridge/`: `LeeYangPrimes.lean` (the sealed sites; per the earlier `connect_leeyang` survey, docstring only: finite stages "do not
  reach the zeros"), `SqueezeHurwitz.lean` (the stage door; same survey), `DeBruijnLadder.lean` (read: a zero-strip ladder `(θ − ½)²/2`, not Lee–Yang). `grep` over `OAI/` finds no Lee–Yang-class measure,
  no Fourier-real-zeros theorem, no `ruelle_core`; the `Probability/FreeIsing` hits are a finite Ising Gaussian-energy computation, not Lee–Yang zeros.

### What composes with `ruelle_core` (`LeeYangFamily.lean`) — PROVED
* `wZ_eq_sum` + `wZ_zeros_real`: **finite-volume Newman**: the Fourier transform of the atomic measure `Σ_S exp(−2β cut(S)) δ_{σ(ω(S) − Ω/2)}`
  has only real zeros.
* `realRooted_limit_realZeros` / `leeYang_limit_realZeros`: **limit closure**: a locally uniform limit `F` of entire functions with only real zeros, or
  of such `wZ`, has only real zeros unless `F ≡ 0` (sealed `RH.Hurwitz.hurwitz_ne_zero` on the two open half planes; the limit is entire by
  Mathlib's locally-uniform-limit theorem). This is the "Lee–Yang class is closed under limits" step of Newman's argument.

### Which hypothesis is RH-strength
* **`XiIsLeeYangLimit`** (§(b)): Ξ is itself such a limit. This is exactly "the measure Φ(u)du lies in the closure of finite Ising spin
  distributions", the shape Newman's Lee–Yang criterion would need; it implies RH and is RH-strength or stronger.
* The weaker, *non-RH* use of the same mechanism would be: the heat-flowed Φ at a positive time (a Gaussian-damped, φ⁴-type single-spin
  measure) is such a limit. That would give real zeros of `Ξ_t` for `t ≥ t₀ > 0` only, which the thesis already has for `t ≥ 1/8`
  unconditionally by the strip route; pushing `t₀ → 0` is `Λ ≤ 0`, i.e. RH. Realising a continuum single-spin measure as a limit of
  block-spin Ising partition functions needs weak convergence of measures and a Fourier continuity theorem that is not in this tree: OUT OF REACH.
* `rh_of_primon_stages`' `hconv` (s-plane): equivalent to RH for the reason in §(b).

## Verdicts

| Use | Status |
|---|---|
| (a) Lee–Yang at 167, both couplings; thesis `B167` = sealed `brandt167`; two circle theorems side by side | **PROVED**. A faithful instance of a universal theorem; no 167-specific information. |
| (a) relation to Ihara-RH | **PROVED identification**: the Ihara factor is the sealed Lee–Yang site (`c = lam/√2`), Ramanujan = site hypothesis; as whole-graph theorems the two are only parallel. |
| (b) real-rooted family from `ruelle_core` into the RealZeroDoor | **PROVED up to one hypothesis**: `hconv : wZ … → xiLine` (`XiIsLeeYangLimit`), RH-strength or stronger. |
| (b′) coupled stages in the s-plane (`rh_of_primon_stages`) | **CONDITIONAL**, equivalence-shaped (RH-strength); not a reduction. |
| (c) finite-volume Newman and limit closure | **PROVED** (`wZ_eq_sum`, `wZ_zeros_real`, `leeYang_limit_realZeros`). |
| (c) Ξ (or Φ) in the Lee–Yang class; Newman's φ⁴/continuum step | **OUT OF REACH** here; the former is RH-strength, the latter gives only `t ≥ t₀ > 0`, already known. |
