# CONNECTIONS — Lee–Yang / ξ / Pólya–de Bruijn–Newman / Hermite–Biehler / Hurwitz  ⟷  main

Folder: `intake/raw/plans_2026-11-01/connect_leeyang/` (untracked, nothing built, nothing committed).
Pin: Lean v4.33.1, Mathlib 0df444a. Every glue file below compiles with `lake env lean <file>` against the built
Theorems/Definitions/Vendor oleans, no `sorry`/`axiom`/`native_decide`/`#eval`, and each main theorem prints
`[propext, Classical.choice, Quot.sound]` (scratch `#print axioms`, not left in the files).

Sources mined (read-only): the thesis itself, `/Users/tomblackburn/Developer/new-physics/thesis_final/16_riemann_hypothesis/`.
`lean_rh_final` there is file-for-file identical to `intake/raw/thesis_rh/lean_rh_final` except `RHClose/EisensteinFricke.lean`
(93 lines, Fricke-oddness of `E₂(z) − N E₂(Nz)`; "says nothing about the zeros of ζ", not a connection point) and build artefacts.
Further copies of the Lee–Yang library: `lean_flt_base/rhclose_port/ClassicalRH/LeeYang/*`. Newest OpenAI tree:
`/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/Bridge/` (`SqueezeHurwitz.lean`, `SqueezeBanach.lean`,
`PhotonLightUp.lean`, `LeeYangPrimes.lean`, `HalfFill.lean` — the last differs from the intake copy; `HermiteBiehler` is in `brandt_bridge`).
Statements marked "(survey)" below come from three read-only Sonnet survey passes over those trees and were not re-checked by
me; statements marked "(compiled)" are Lean in this folder.

## 1. The sealed RH-conclusion theorems and their exact hypotheses

```lean
-- Hurwitz door (Theorems/Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit.lean)
theorem RH.Hurwitz.riemannHypothesis_of_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ) (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re}) : RiemannHypothesis

-- Lee–Yang stage door (Theorems/Thm_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages.lean)
theorem RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn (stage a) L atTop {s : ℂ | 1 / 2 < s.re}) : RiemannHypothesis
-- stage a N s = ∏ p ∈ N.primesBelow, (heckePoly (a p) p s)⁻¹   (Definitions/Def_RH_LeeYangHurwitz_Stage.lean)
-- the stage door is the Hurwitz door with F := stage a, hF/hFne from sealed stage_differentiableOn / stage_ne_zero.

-- widening core (Theorems/Thm_RH_Stitch_riemannHypothesis_of_widen_core.lean; vendored form in Vendor/Nov01/WidenCore.lean)
theorem RH.Stitch.riemannHypothesis_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) : _root_.RiemannHypothesis

-- hub (Theorems/Thm_RH_Hub_*.lean): Leaf ↔ Mathlib RH ↔ thesis RH ↔ StabilityHypothesis ↔ PhotonFreePositivity ↔ SelfAdjointFace
def RH.Hub.Leaf : Prop := ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0
def StabilityHypothesis : Prop := ∀ x : ℝ, 1 < x → ∀ g, IsWindow x g → 0 ≤ weilForm x g
def PhotonFreePositivity : Prop := ∀ x : ℝ, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g
```
Every one of these hypotheses is RH-strength: the Hurwitz door is *equivalent* to RH (§2, `zeroFree_xi_limit_iff`), `widen_core` is
equivalent to RH (§4, `widen_core_iff_riemannHypothesis`), the hub is a TFAE. Nothing below reduces RH to something weaker.

## 2. Connection points — status table

| # | A ⟶ hypothesis of B | status | file |
|---|---|---|---|
| C1 | `RH.Thesis.Xi.xi` (+ thesis `Xi.xi_zero_iff`) ⟶ `hL`,`hL2`,`hLζ` of the Hurwitz door | **proved (compiled)**, L := ξ discharges all three | `XiHub.lean` |
| C2 | the same ξ ⟶ the **stage** door | **false: no-go (compiled)** — stages never converge to ξ | `NoGoXi.lean` |
| C3 | ξ ⟶ the hub (Pólya/ξ ↔ hub) | **proved (compiled)**: Leaf ⟺ ξ zero-free on Re>1/2 ⟺ zeros of ξ on Re=1/2 ⟺ Ξ(t)=ξ(1/2+it) has only real zeros | `XiHub.lean` |
| C4 | Lee–Yang / Laguerre–Pólya / de Bruijn–Newman real-zero approximants ⟶ sealed Hurwitz door | **proved (compiled)** one theorem, three faces; door ⟺ RH | `RealZeroDoor.lean` |
| C5 | sealed `LeeYangPrimes.site/prod_sites` ⟶ C4 (a genuine Lee–Yang instance) | **proved (compiled)**; remaining hypothesis is `hconv` | `RealZeroDoor.lean` |
| C6 | stage door ⟶ hub (PhotonFree, Stability, weilForm ≥ 0, widen_core) | **proved (compiled)**, pure composition | `Composites.lean` |
| C7 | `widen_core` ⟷ RH | **proved (compiled)** iff (⇐ is new; ⇒ sealed) | `Composites.lean` |
| C8 | `WeilParity` (sectors / Weil criterion) ⟶ hub/weilForm | **proved (compiled)**: `weil (conv g g) = weilForm x g` on windows; `EvenSectorPositive ⟹ RH` with no `WeilCriterion`, no odd sector, no `harch` | `WeilBridge.lean` |
| C9 | Hermite–Biehler `HBDominant` ⟶ `strip_zeroFree_iff_at` | **vacuous** (not Lean-glued, see §3) | — |
| C10 | thesis Pólya kernel Φ (`polyaTransform_holds`) ⟶ weilForm / widen_core | **open**, not glued; not compactly supported so not a window (§3) | — |
| C11 | stage convergence `hconv` ⟶ anything | **open**, "Deep RH" (§3) | — |

### C1 — ξ discharges the L-hypotheses (`XiHub.lean`)
Copied verbatim (namespace/def fixes only) from thesis `RiemannHypothesis/Xi.lean`: `xi_differentiable`, `xi_eq_completed`,
`xi_zero_iff`, `xi_zero`, `xi_one`. New:
```lean
theorem xi_door_hyps : AnalyticOnNhd ℂ xi {s | 1/2 < s.re} ∧ xi 2 ≠ 0 ∧
    ∀ s, 1/2 < s.re → s ≠ 1 → riemannZeta s = 0 → xi s = 0
theorem riemannHypothesis_of_zeroFree_xi_limit (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s | 1/2 < s.re}) (hFne : ∀ k, ∀ s, 1/2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F xi atTop {s | 1/2 < s.re}) : _root_.RiemannHypothesis
theorem zeroFree_xi_limit_iff : _root_.RiemannHypothesis ↔ ∃ F, (∀ k, DifferentiableOn …) ∧ (∀ k s, … F k s ≠ 0) ∧
    TendstoLocallyUniformlyOn F xi atTop {s | 1/2 < s.re}
```
**Honest reading:** the last line is an iff (take `F k = ξ`). Feeding ξ to the Hurwitz door is a *restatement* of RH; it removes
three hypotheses but all the content moves into producing the zero-free approximants `F k` and `hconv`.

### C2 — the stage door cannot take L = ξ (`NoGoXi.lean`)
```lean
theorem stages_not_tendsto_xi (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) :
    ¬ TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) RH.Thesis.Xi.xi Filter.atTop {s : ℂ | 1 / 2 < s.re}
```
Proof sketch: for real σ ≥ 4 each factor has `‖heckePoly‖ ≥ 1 − 3p⁻³`, so `‖stage a N σ‖ ≤ B` uniformly in N and σ; a pointwise limit is
then bounded on `σ ≥ 4`, but `ξ(2m) ≥ m(2m−1)/2 · (m−1)!/π^m → ∞`. (Proof written by a Sonnet pass; I re-compiled it and re-ran axioms.)
**Consequence for the `L` of the stage door:** the "canonical" L is impossible. Any admissible `L` is bounded by `B` on `σ ≥ 4` (indeed
`L(σ) → 1`), and must vanish at the ζ-zeros right of the line without carrying ξ's Gamma factor — that is why the OpenAI/Brandt side
takes `L(η₀) = ζ·L(χ₋₃)`-type objects (degree 2) and not ζ itself. `hLζ` cannot be discharged by ξ for this door.

### C3 — ξ against the hub (`XiHub.lean`)
```lean
theorem leaf_iff_xi_zeroFree : RH.Hub.Leaf ↔ ∀ s : ℂ, 1/2 < s.re → xi s ≠ 0
theorem leaf_iff_xi_zeros_on_line : RH.Hub.Leaf ↔ ∀ s : ℂ, xi s = 0 → s.re = 1/2
theorem leaf_iff_xiLine_real_zeros : RH.Hub.Leaf ↔ ∀ t : ℂ, xiLine t = 0 → t.im = 0     -- xiLine t = xi (1/2 + t*I)
theorem riemannHypothesis_iff_xiLine_real_zeros : _root_.RiemannHypothesis ↔ ∀ t : ℂ, xiLine t = 0 → t.im = 0
```
This extends the sealed 6-way hub by three faces (ξ zero-free right half-plane, ξ-zeros on the line, Ξ real-rooted — Pólya's form).
Pure reformulation; no new strength.

### C4 — the real-zero door (`RealZeroDoor.lean`) — one sink for Lee–Yang, Pólya–Laguerre and de Bruijn–Newman
```lean
theorem rh_of_realRooted_approximants (F : ℕ → ℂ → ℂ) (hF : ∀ k, Differentiable ℂ (F k))
    (hreal : ∀ k z, F k z = 0 → z.im = 0) (hconv : TendstoLocallyUniformly F xiLine atTop) : _root_.RiemannHypothesis
theorem rh_iff_realRooted_approximants : _root_.RiemannHypothesis ↔ ∃ F, … ∧ TendstoLocallyUniformly F xiLine atTop
```
Proof: `t = −i(s−½)` maps `Re s > ½` to `Im t < 0`; `G k = F k ∘ toT` is zero-free analytic there, `G k → ξ`, then the *sealed*
`riemannHypothesis_of_zeroFree_limit` with `L := ξ` (C1). The three faces, all compiled:
* **Lee–Yang**: `zeros_on_circle` (no zero in the open disc + reflection `z ↦ (conj z)⁻¹` of zeros ⟹ zeros on |z|=1; same math as thesis
  `ClassicalRH/LeeYang/Proof.zeros_on_unit_circle`), `realZeros_of_leeYang` (z = e^{iσt}), and
  `rh_of_leeYang_approximants (P) (hLY : ∀ k z, ‖z‖<1 → P k z ≠ 0) (hSI) (hconv : TendstoLocallyUniformly (fun k t => c k * P k (exp (I*σ k*t))) xiLine atTop)`.
  This is thesis `LeeYangBridge.rh_of_leeYangRepresentation` with `isingZ` abstracted to any Lee–Yang `P k`.
* **Laguerre–Pólya**: `rh_of_realRooted_polynomials` (real-rooted `ℂ[X]`).
* **de Bruijn–Newman**: `rh_of_deBruijn_sequence` (`H (t k)` real-rooted, `→ c·Ξ`; thesis `RealRootedClosed.rh_of_zero_mem`'s mechanism).

### C5 — sealed Lee–Yang instance (`RealZeroDoor.lean`)
`siteProd F c z = ∏ i∈F, (1 − c i z + z²)` is Lee–Yang by sealed `RH.LeeYangPrimes.prod_sites` (diagonal), self-inversive (palindromic with real
coefficients), hence `siteProd_realZeros` (zeros of `∏(1 − c_i e^{iσt} + e^{2iσt})` are real) and
```lean
theorem rh_of_siteProd_approximants (F : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ) (hc : ∀ k, ∀ i ∈ F k, c k i ^ 2 ≤ 4) (σ : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k t => C k * siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop) :
    _root_.RiemannHypothesis
```
**Remaining hypothesis:** exactly `hconv` (and the choice of `F k, c, σ, C`). Uncoupled spins give `∏(2cos(σt) − c_i)`: trigonometric
polynomials. Nothing proves such products converge to Ξ.

### C6 — stage door through the hub (`Composites.lean`)
`leaf_of_leeYang_stages`, `photonFree_of_leeYang_stages : PhotonFreePositivity`, `stability_of_leeYang_stages : StabilityHypothesis`,
`widenCore_of_leeYang_stages` (the exact `hcore` of `riemannHypothesis_of_widen_core`), and `L_ne_zero_of_stages : ∀ s, 1/2 < s.re → L s ≠ 0`
(sealed `ne_zero_of_zeroFree_limit`). **This is the answer to "link between Lee–Yang stage hypotheses and photon-free positivity / weilForm":
it exists only through RH.** The stage hypotheses imply every `weilForm ≥ 0` statement; there is no quantitative link. The reason is
structural: the stage's log-derivative is `Σ_p Σ_k (α_p^k+β_p^k) log p · p^{-ks}` (degree-2 local factors, `α_pβ_p = p`), whereas `weilForm`'s
prime comb is ζ's `Λ(n)` (degree 1, `α^k+β^k=1` impossible with `αβ=p`). So `stage` and `weilForm` see different prime sums.

### C7 — `widen_core` is RH (`Composites.lean`)
`widen_core_iff_riemannHypothesis : (hcore) ↔ _root_.RiemannHypothesis` (⇒ sealed vendored theorem; ⇐ hub + sealed `widen_core_iff` +
`pfLevel` at integer levels). Confirms the node docstring "the hypothesis is RH-strength".

### C8 — Weil sectors ⟷ weilForm (`WeilBridge.lean`; a Sonnet pass, I re-compiled and re-checked axioms)
```lean
theorem weil_conv_eq_weilForm (hx : 1 < x) (hg : RH.Thesis.IsWindow x g) (harch : ArchIntegrable (conv g g)) :
    RH.WeilParity.weil (RH.WeilParity.conv g g) = RH.Thesis.weilForm x g
theorem weil_conv_eq_weilForm' (hx) (hg) : …   -- harch discharged by sealed RH.FreeItems.archIntegrable_conv
theorem riemannHypothesis_of_evenSector (harch) (heven : EvenSectorPositive) : _root_.RiemannHypothesis
theorem riemannHypothesis_of_evenSector' (heven : EvenSectorPositive) : _root_.RiemannHypothesis
theorem photonFreePositivity_of_evenSector / riemannHypothesis_of_photonFreeEvenSector / stability_of_evenSector / weil_conv_nonneg_of_stability
```
Strengthens sealed `RH.WeilParity.riemannHypothesis_of_sectors`: no `hW : WeilCriterion`, no `hodd`, no `harch`. Uses sealed
`Base.plancherel_window`, `Base.fourier_window`, `FreeItems.archIntegrable_conv`. **Honest reading:** the surviving hypothesis
`EvenSectorPositive` is RH-strength (equivalent on windows to `StabilityHypothesis` via the identity). The "Lee–Yang partition"
`WeilParity.weil_lee_yang_partition` has `Z(z) = A + z²B` with `A = W(g_e⋆g̃_e)`, `B = W(g_o⋆g̃_o)`; sealed `parity_nonvanishing` proves
non-vanishing only from `h = 0`, i.e. it is a parity bookkeeping fact; the Lee–Yang content (A, B ≥ 0) is precisely sector positivity.

## 3. Unsealed material — what it does and does not give (thesis paths; "(survey)" = not re-checked by me)

All under `/Users/tomblackburn/Developer/new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/` (same as intake copies).

* **Hurwitz/ξ** `RiemannHypothesis/Xi.lean`, `XiConj.lean`: base layer, used (copied) in C1. `HurwitzZeros.im_eq_zero_of_limit` is Mathlib-only;
  superseded by the sealed Hurwitz.
* **Lee–Yang library** `ClassicalRH/LeeYang/{Proof,Asano,AsanoLemma,NSpin,NSpinFull,Full,Close,Brandt167}.lean`: (survey) `NSpinFull.ruelle_core`
  (`:689`, ferromagnetic Ising partition function ≠ 0 on the open polydisc) **is proved** — the `sorry` mentions are stale comments —
  closure ≈ 6 files. This is the real Lee–Yang theorem; it is the missing `hLY` input of C4 for coupled spins. Not sealed. Porting it is a new
  node, not glue. `OAI/Thesis/RHProof/LeeYang.lean` instead carries `axiom lee_yang_circle_theorem` (do not use).
* **`LeeYangBridge.rh_of_leeYangRepresentation`** (thesis `RiemannHypothesis/LeeYangBridge.lean:207`): a named-hypothesis wrapper (= C4 with
  `isingZ`). (survey) its typed hypothesis `LeeYangRepresentation` is **refuted**: `RHClose/TypedDoorUnsatisfiable.lean:536
  typed_door_unsatisfiable : ¬ LeeYangRepresentation` (a rotating phase `e^{isnt/2}` against a real non-constant Ξ). Phase-corrected
  versions (`LeeYangRepresentationWeighted/Centered`, `rh_of_leeYangRepresentationCentered`) are not refuted; the centered one is Newman's
  condition on Φ. Should be recorded in `LIVE_PROOF.md` §8 together with `HankelConvergenceObstruction.no_hankel_convergence` (`:41`:
  scaled Hankel charpolys cannot converge to Ξ). I did not check §8 for either.
* **Pólya kernel** `PolyaKernel.lean`, `PolyaKernelSchwartz.lean`, `PolyaTransform.lean`: (survey) `polyaTransform_holds` (`:703`:
  `mellinWindow Phi ρ = ½ ξ ρ`), `polya_even`, `polya_decay_two_sided`, `polyaMellinIntegrable_holds`, `groundEnergy_le_tail_unconditional`
  proved, slim closure ≈ 7 files. Connection to the hub is weak: Φ has `poleMoment Φ = ¼ ≠ 0` and is not compactly supported, so it is neither a
  photon-free nor an `IsWindow`; it gives only a ground-energy *upper* bound (how sharp any positivity proof must be). Candidate for a new node
  (Pólya's identity), not glue.
* **de Bruijn–Newman** `RHClose/{DeBruijnNewman,RealRootedClosed,DeBruijnStrip,LambdaWeld,StripZeros}.lean`: (survey) `H_zero_eq_XiLine`
  (`DeBruijnNewman:788`), `tendsto_H_locallyUniformly` (`RealRootedClosed:347`), `rh_of_zero_mem` (`:376`), `deBruijnLargeTime_sharp` (`DeBruijnStrip:923`,
  `t ≥ 1/8` real-rooted, unconditional), `rh_iff_lambda_nonpos` (`LambdaWeld:54`). The route is C4 face 3 with `F k = H(t_k)`: `hF` and `hconv`
  are available; the missing hypothesis is real-rootedness for `t_k ↓ 0`, i.e. `Λ ≤ 0`, i.e. RH. An equivalence, not a reduction.
  `XiStripApprox.stripApprox_half_Xi_line` builds its polynomials from ξ's own zeros (circular as a source of real-rooted approximants).
* **Hermite–Biehler** (`brandt_bridge/BrandtBridge/HermiteBiehler.lean`; sealed as `Def_RH_CMStrip_HBDominant`, `StripLevel.F_ne_zero_of_lt`,
  `completed_ne_zero_of_lt`): the file's own correction says `HBDominant` fails for θ<1 with real coefficients; (survey) it fails for every
  `StripLevel` with no reality assumption by the sealed `completed_swap` at `s = 1` (`Λ_S(1) = −Λ_D(1)` ⟹ equal norms), and `HBDominantOn` fails
  on the compact `K = {1}`. So the sealed HB lemmas can only ever fire for θ ≥ 1, where `T.L` zero-freeness is already known. They are about
  `T.L` of a `StripTarget`, not ζ, so there is no hub link either. No non-vacuous HB mechanism for ζ/ξ found anywhere (survey).
  I did not write a glue file: the would-be theorem `L_ne_zero_of_HBOn` is vacuous below 1.
* **DeBruijnBudget** (thesis) vs sealed `RH.Thesis.DeBruijnBudget.heightGram_*`: the sealed items are the Hecke height Gram (Hecke tower, Cauchy–Schwarz
  squares), not de Bruijn–Newman; no link. Thesis theorems 26/27 (trig-integral Lee–Yang, `BudgetInitialStrip.deBruijn_budget_poly_closed`,
  survey) give real-rooted `∫ e^{−λcosh²u}∏(1+c_νcosh u)cos(zu)du`; missing a factorisation of Φ into that form with λ→0 (= RH, per the file).
* **OpenAI newest** `OAI/Bridge/SqueezeHurwitz.lean` already ports this repo's `stage`, `stage_ne_zero`, `stage_differentiableOn`,
  `ne_zero_of_leeYang_stages_at` (door on `Re s > θ ≥ ½`) and `riemannHypothesis_of_leeYang_stages`, and uses it only through
  `SqueezeMotiveAt θ` (a motive `L(ψ_η θ_{−6}, 6s−3)` as a stage limit on `Re s > θ`) for OpenAI's Euler clause below 2/3. The convergence in
  `SqueezeMotiveAt` is open there too. `LeeYangPrimes.lean` (OAI) states the finite stages "do not reach the zeros… convergence on `Re s > ½` is
  Deep RH" (docstring, not a theorem). `SqueezeBanach` is a Banach contraction on the OpenAI exponent `θ*`, unrelated to ζ's zeros.
  `PhotonLightUp.strip_zeroFree_iff` duplicates sealed `CMStrip.strip_zeroFree_iff`.

## 4. The exact remaining hypotheses, quoted in Lean

* Stage door: `hconv : TendstoLocallyUniformlyOn (stage a) L atTop {s : ℂ | 1 / 2 < s.re}` with an `L` satisfying `hL hL2 hLζ`, `L ≠ ξ` (C2).
  Not provable here; (survey of OAI) strictly stronger than RH-for-ζ in the OpenAI instance.
* Hurwitz door with ξ: `∃ F, (∀ k, DifferentiableOn ℂ (F k) {s | 1/2<s.re}) ∧ (∀ k s, 1/2<s.re → F k s ≠ 0) ∧ TendstoLocallyUniformlyOn F xi atTop {s | 1/2<s.re}` (iff RH).
* Real-zero door: `∃ F, (∀ k, Differentiable ℂ (F k)) ∧ (∀ k z, F k z = 0 → z.im = 0) ∧ TendstoLocallyUniformly F xiLine atTop` (iff RH).
* Lee–Yang face: Lee–Yang `P k` (real symmetric ferromagnet; `ruelle_core` supplies `hLY`, unsealed) and
  `TendstoLocallyUniformly (fun k t => c k * P k (exp (I*σ k*t))) xiLine atTop` (the thesis's typed version is refuted; centered version = Newman on Φ).
* widen_core: `∀ n ≥ 2, PFLevel n → ∀ g, IsWindow (n+1) g → poleMoment g = 0 → 0 ≤ weilForm n g` (iff RH).
* Weil: `RH.WeilParity.EvenSectorPositive` (RH-strength).

## 5. Recommended next moves (each needs Tom's yes)
1. Seal `WeilBridge` (C8) as nodes: `weil_conv_eq_weilForm'` and `riemannHypothesis_of_evenSector'` — a real strengthening of a sealed theorem.
2. Seal C1/C3/C4 as small nodes (`xi_door_hyps`, `leaf_iff_xiLine_real_zeros`, `rh_of_realRooted_approximants`) and `stages_not_tendsto_xi` (C2).
3. Record `stages_not_tendsto_xi`, `typed_door_unsatisfiable`, `no_hankel_convergence` in `LIVE_PROOF.md` §8 (negatives). I did not edit §8.
4. Port `NSpinFull.ruelle_core` closure (≈6 files) and the Pólya transform closure (≈7 files) as new nodes if wanted; neither is glue.
