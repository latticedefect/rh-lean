> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 4: the ζ route (photon tower, symmetric levels, κ certificate). Planning document, Gate A draft

**Gate A draft. Nothing here is frozen until Tom confirms it and the blind read-back is done.**

Date 2026-10-25. Planner: Claude Opus, read-only. Sources:
- `intake/raw/brandt_bridge/BrandtBridge/{PhotonSector,PhotonRenorm,SymmetricLevels,Hurwitz,ArgumentPrinciple,LevelExplicit,PontryaginPencil}.lean`.
  These are byte-identical to `new-physics/brandt_bridge` at `406163015`. Lean v4.34.1, Mathlib `d13f23b7`, Mathlib-only, built.
- `intake/raw/openai_bridge/lean/OAI/Bridge/{KappaRH,VisibleZeros,PhotonLevelExplicit}.lean`.
  These are byte-identical to `new-physics/openai-math` `thesis-bridge`, last touched at `89ab47f47`. They build against OpenAI's trunk, and no Mathlib-only port of them exists.

Target pin: Lean v4.33.1, Mathlib `0df444a`.

Every Lean statement below is quoted from a source file with its binders and conclusion unchanged. Only declaration names are proposals. Some declarations do not yet exist in any source. Those are marked **PROPOSAL (not in any source)**, and each one needs Tom's yes for a port before it can be quoted from a source.

Axiom facts were checked in one of two ways. Some were printed by `lake env lean` on scratch files against the built brandt_bridge tree (`#print axioms`; outputs quoted in §5). The rest are marked "not printed".

## 0. The decision this unit forces

> **Tom's ruling (2026-10-25): "there is more work to do to connect kappa to RH."** The unit is not started. None of the
> options below is taken; in particular (b′) is not: its proposed leaf `kappaOne_tower_exists` would be RH restated with
> simplicity added (the §8 finding of 2026-10-20 on `symmetricLevelTower_exists`, again). The connection κ ⇒ RH is open
> mathematical work outside this repository until Tom says otherwise; the open leaf `RH.zeta_ne_zero_of_half_lt_re`
> stays as it is. This document remains the inventory of what the sources contain and what a port would need.
> What that work is, read from the Lean and §8: `2026-10-25_kappa_to_rh_assessment.md` (same folder).


**What the terminal theorem concludes, read from the Lean.**

`OAI.Bridge.KappaRH.riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis` (KappaRH.lean:296) concludes **Mathlib's `RiemannHypothesis`**, the statement about Mathlib's `riemannZeta`:
- Inside `namespace OAI` the name resolves to the root constant, since `grep` finds no `OAI.RiemannHypothesis` in openai-math.
- On the brandt twin of the chain, Lean prints `riemannHypothesis_of_symmetricLevels : ∀ (T : SymmetricLevelTower), RiemannHypothesis` under `pp.fullNames`, and `#print RiemannHypothesis` gives Mathlib's definition.

The *hypotheses*, however, are stated about OpenAI's object, not Mathlib's ζ. `PreTower.converges` (KappaRH:70-71) is:
```lean
converges : TendstoLocallyUniformlyOn Ξ (fun s => g s * (HeckeReciprocal.regularizedL η₀ s * E s)) atTop U
```
Here `regularizedL η₀` is OpenAI's regularised Hecke L-function of the trivial character of ℚ(√−3).

The bridge to ζ is used once, inside the proof of `OAI.Bridge.PhotonSector.riemannHypothesis_of_photonTower` (OAI PhotonSector:107-128). That proof calls the OpenAI trunk theorem `HeckeDirichlet.LFunction_eq_dirichlet_product` (`OAI/NumberTheory/DirichletL/Hecke/Dirichlet.lean:128`: `LFunction (character χ) s = χ.LFunction s * (baseChangeChar χ).LFunction s` for `s ≠ 0, 1`) at the modulus-1 character. It then applies `CMTower.riemannHypothesis_of_zeta_ne_zero`.

I did **not** print the axioms of that bridge theorem or of `KappaRH`:
- The caller's instruction was not to build the OpenAI tree.
- `KappaRH` has no `.olean` anywhere on disk.
- Its "standard axioms" claim comes from its docstring and LIVE_PROOF §7.10 L12 (commit `89ab47f47`).

**The Mathlib-only twin already exists for everything below `KappaRH`.**
- `brandt_bridge` PhotonSector *defines* `Leta0 s := riemannZeta s * DirichletCharacter.LFunction χ₋₃ s` and defines `regularizedL` from it. So no bridge theorem is needed there: the substitution is by definition.
- `SymmetricLevelTower.converges` is stated against that `regularizedL`.
- Printed on the built tree, all with `[propext, Classical.choice, Quot.sound]`: `riemannHypothesis_of_photonTower`, `riemannHypothesis_of_symmetricLevels`, `heckePoly_ne_zero`, `E_ne_zero`, `E_differentiable` and `SymmetricLevelTower.locallyZeroFree`.
- `KappaRH` itself, and the two files it needs that are not in brandt_bridge (`VisibleZeros`, and the bare part of `PhotonLevelExplicit`), have **no Mathlib-only port**. The pipeline cannot run on them as they stand.
- `intake/raw/research/unasked_port/` holds an earlier unrequested hand port of these files. Its own README says it does not compile and is a record only, so it is not a source.

**The honest status of the input.** On the obvious instance, the open input is RH, made somewhat stronger:
- The constant pre-tower, with `Ξ_k` = s(s−1)·ξ(s)·ξ(s, χ₋₃) completed, is entire, symmetric and real.
- With that tower, `KappaOne P k` holds for every k if all zeros of ζ·L(χ₋₃) up to height `H_k` are on the line and simple. The ghosted window form is then (positive semidefinite) − (one square), which has no negative plane.
- So `∃ P, ∀ k, KappaOne P k` is implied by RH plus simplicity, and it implies RH (this unit).

That paragraph is my own reasoning, not checked in Lean. It agrees with the source's own words ("for all levels it is the Riemann hypothesis itself", KappaRH:28) and with the §8 decision of 2026-10-20 (`symmetricLevelTower_exists` "RH restated"). The unit rewrites RH as a per-level finite Gram-signature condition, checked numerically at three levels. It does not weaken RH.

**How the unit attaches: three options. As the sources stand, only (a) is possible.**

The chain's last step is literally Hurwitz followed by `riemannHypothesis_of_zeta_ne_zero`. The ζ ≠ 0 statement on `Re s > ½`, which is the repository's open leaf, is proved *inside* `riemannHypothesis_of_photonTower` (PhotonSector:391-400) and then thrown away. No source declaration concludes `riemannZeta s ≠ 0` from tower data. No source declaration gives the converse `RiemannHypothesis → ∀ s, ½ < Re s → ζ s ≠ 0`; I searched brandt_bridge, the OpenAI Bridge and the thesis Lean.

- **(a) A separate component, as unit 2 was.** 13 nodes, the top three (N5, N9, N13) concluding Mathlib's `RiemannHypothesis` from structure hypotheses, with no leaf. They cannot be wired into the root, because the root already has its one solution. `FinalCheck` is unchanged.
- **(b′) A reduction of the open leaf. Recommended.** This adds three source declarations to the port and changes none:
  - X1, the trivial converse `zeta_ne_zero_of_riemannHypothesis`;
  - X2, the existence statement `kappaOne_tower_exists : ∃ P : PreTower, ∀ k, KappaOne P k` (sorry'd, tier Conjecture);
  - X3, a source theorem with exactly the leaf's statement, `zeta_ne_zero_of_half_lt_re`, assembled from X1, X2 and N13.

  Then `RH.zeta_ne_zero_of_half_lt_re` gets a generated solution that imports X1, N13 and the new leaf X2. The single `sorry` in the repository moves from the old leaf to `RH.KappaRH.kappaOne_tower_exists`. The route goes ζ ≠ 0 → RH → ζ ≠ 0, because N5 already uses the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`. That is not a cycle: the sealed node does not depend on the leaf. It is inelegant, but it changes no existing source statement.
- **(b) A reduction through ζ-forms.** The port splits `riemannHypothesis_of_photonTower` into `zeta_ne_zero_of_photonTower` and carries ζ-forms up through `SymmetricLevels` and `KappaRH`, plus X2 and X3. That is five new source declarations. It is cleaner, and the RH-forms N5, N9 and N13 become redundant for the DAG.

The options are Tom's call. Either way, the new leaf is at least as strong as the old one. What the unit buys is the *form* of the leaf: per level a finite statement that has been measured. It does not buy logical progress.

**Corrections to LIVE_PROOF §0.2 row 4, from the Lean:**
1. The source modules are not "all in the brandt_bridge tree". `KappaRH`, `PhotonTargetEta0`, `PhotonLevel*`, `PhotonFrontAny`, `PhotonContinuation`, `PhotonLightUp`, `PhotonCollective` and `CMTower` exist only in the OpenAI Bridge. Only `PhotonSector`, `PhotonRenorm` and `SymmetricLevels` are ported.
2. `KappaRH` imports only `PhotonLevelExplicit` and `SymmetricLevels`. These modules are **not on the spine**: PhotonTargetEta0, PhotonLevel(CM/Bound/Signal), PhotonFrontAny, PhotonContinuation, PhotonLightUp, PhotonCollective. They form a different route (constructed `PhotonLevel`s toward `L(η₀)`, built on OpenAI's `HeckeTheta.pair`). `PhotonLevel`s are not symmetric `Ξ` (KappaRH:30-32), so they do not construct a `PreTower`.
3. Of `CMTower`, only `riemannHypothesis_of_zeta_ne_zero` is used, and its brandt twin is already sealed as `RH.riemann_hypothesis_of_zeta_ne_zero`.
4. `VisibleZeros` and `PhotonLevelExplicit` (OpenAI side, port needed) and `ArgumentPrinciple`, `LevelExplicit` and `PontryaginPencil` (brandt, built; shared with unit 3) *are* on the spine. §0.2 omits them.
5. The two "open inputs" `symmetricLevelTower_exists` and `∀ k, KappaOne` are not a pair:
   - `∀ k, KappaOne P k` has a free `P`, so it is not a closed Prop.
   - `symmetricLevelTower_exists` alone already gives RH without KappaRH (`riemannHypothesis_of_symmetric`).
   - The leaf is one of them: X2, with KappaRH's content; or `RH.SymmetricLevels.symmetricLevelTower_exists : Nonempty SymmetricLevelTower`, which is in the source but has the on-line field built in.
6. Unit 2's 22 nodes are not load-bearing here. The spine uses only the sealed `RH.Hurwitz.hurwitz_ne_zero_local` from that work.

## 1. The route in one picture

```
[RH.zeta_ne_zero_of_half_lt_re]  existing open leaf; under (b′) its solution is generated from X3
 ├─ X1 zeta_ne_zero_of_riemannHypothesis        PROPOSAL: RH ⇒ ζ ≠ 0 on Re s > ½ (trivial converse)
 ├─ X2 kappaOne_tower_exists                    PROPOSAL, tier Conjecture: ∃ P : PreTower, ∀ k, KappaOne P k
 └─ N13 riemannHypothesis_of_kappaOne           PreTower + KappaOne at every level ⇒ RiemannHypothesis
     ├─ N12 visible_on_line_of_kappaOne         KappaOne at level k ⇒ zeros of Ξ_k below H_k on Re s = ½
     │   └─ N11 visible_on_line_of_kappaf       the per-level certificate for a bare entire f
     │       ├─ N7 visible_on_line_of_noNegPlane    LevelZeroSum + no negative plane ⇒ visible zeros on the line
     │       │   └─ N6 exists_dual_vectors           dual vectors for independent functionals (Mathlib-level)
     │       └─ N10 QXiVf_eq_zero_sum               the window form on the span = Σ over simple zeros
     │           └─ N8 QXif_eq_zero_sum_partner     the window form = Σ ord_ρ · conj(evAt Φ (1−ρ̄))·evAt Ψ ρ
     │               └─ P2 two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire   (unit 3: argument principle)
     └─ N9 riemannHypothesis_of_symmetricLevels SymmetricLevelTower ⇒ RiemannHypothesis
         ├─ N5 riemannHypothesis_of_photonTower  eventually zero-free photon tower ⇒ RiemannHypothesis
         │   ├─ RH.Hurwitz.hurwitz_ne_zero_local          SEALED (unit 2)
         │   └─ RH.riemann_hypothesis_of_zeta_ne_zero      SEALED (unit 1)
         ├─ N4 SymmetricLevelTower.locallyZeroFree  visible_on_line + H_k → ∞ ⇒ eventually zero-free on compacts
         ├─ N2 E_ne_zero                         E(s) ≠ 0 on Re s > ½
         │   └─ N1 heckePoly_ne_zero             Ramanujan quadratic 1 − a p^{−s} + p p^{−2s} ≠ 0 on Re s > ½
         └─ N3 E_differentiable                  E entire
Def bundles: D1 χ₋₃/Leta0/regularizedL · D2 U/PhotonTower · D3 heckePoly/E · D4 SymmetricLevelTower · D5 rect ·
D6 corners+reflectFn · D7 NegPlaneG · D8 LevelZeroSum · D9 pairing · D10 PreTower · D11 KappaOne (needs P1 finite_zeros_rect)
```

## 2. Definitions: 11 bundles (one per concept)

"brandt" means the source exists and is built. "port" means it exists only in the OpenAI Bridge, and the line numbers are OAI's. "shared/U3" means unit 3 needs the bundle too; whichever unit runs first creates it.

| bundle | contents (source lines) | source | notes |
|---|---|---|---|
| D1 `Def_RH_PhotonSector_Target` | `chiNeg3` (233), notation `χ₋₃` (235), `Leta0` (250), `regularizedL` (265-266) | brandt PhotonSector | `χ₋₃` is a non-ASCII notation ▸ §5 |
| D2 `Def_RH_PhotonSector_PhotonTower` | `abbrev U` (356), `structure PhotonTower` (360-364; field `Φ` ▸ `Phi`), `PhotonTower.LocallyZeroFree` (366-368) | brandt PhotonSector | |
| D3 `Def_RH_PhotonRenorm_E` | `heckePoly` (50-51), `E` (92) | brandt PhotonRenorm | |
| D4 `Def_RH_SymmetricLevels_SymmetricLevelTower` | `structure SymmetricLevelTower` (46-59; field `Ξ` ▸ `Xi`) | brandt SymmetricLevels | |
| D5 `Def_RH_ArgumentPrinciple_Rect` | `rectIntegral`, `rect`, `openRect`, `bdry` (50-62) | brandt ArgumentPrinciple, shared/U3 | |
| D6 `Def_RH_CMStrip_Window` | `llc`, `urc`, `llc_re`, `llc_im`, `urc_re`, `urc_im` (64-71), `reflectFn` (233) | brandt LevelExplicit, shared/U3 | namespace `RH.CMStrip.StripLevel` (source `Bridge.CMStrip.StripLevel`) |
| D7 `Def_RH_BrandtTower_NegPlaneG` | `NegPlaneG` (151-152) | brandt PontryaginPencil, shared/U3, U5 | namespace `RH.BrandtTower` |
| D8 `Def_RH_VisibleZeros_LevelZeroSum` | `structure LevelZeroSum` (197-219; fields `ε`, `ε_lt` ▸ `eps`, `eps_lt`) | port VisibleZeros | |
| D9 `Def_RH_SymmetricLevels_Pairing` | `evAt` (74), `hPairHalf` (78-79), `comb` (210), `evLin` (218-224, with its two `simp only` map proofs), `evLin_apply` (226, rfl simp) | port PhotonLevelExplicit | source namespace `Bridge.SymmetricLevels`, section variable `(Φ : Fin m → ℂ → ℂ)` |
| D10 `Def_RH_KappaRH_PreTower` | `structure PreTower` (62-77; `Ξ` ▸ `Xi`) | port KappaRH | port must replace `HeckeReciprocal.regularizedL η₀ s` by `regularizedL s`, exactly as the SymmetricLevels port did |
| D11 `Def_RH_KappaRH_KappaOne` | `QΞf` (110-112), `zerosΞf` (115-116), `QΞVf` (153-154), `KappaOne` (259-271) | port KappaRH | ▸ `QXif`, `zerosXif`, `QXiVf`. **`zerosΞf`'s body cites the theorem `finite_zeros_rect` (P1)** ▸ §6 J2 |

Four defs whose bodies cite theorems are kept out of the bundles. None of them appears in any statement, so each is inlined into its single consumer's solution (§6 J3):
- `SymmetricLevelTower.toPhotonTower` cites `E_ne_zero` and `E_differentiable`.
- `levelZeroSumΞf` cites `QΞVf_eq_zero_sum` and the `mem_zerosΞf` lemmas.
- `toTower_of_kappa` cites `visible_on_line_of_kappaOne`.
- `PreTower.toSymmetricLevelTower` cites only fields; it is inlined with `toTower_of_kappa`.

## 3. The nodes, in processing order (all tier Theorem)

Section context used by the statements:
- `SymmetricLevels` (namespace `SymmetricLevelTower`): `variable (T : SymmetricLevelTower)`.
- `KappaRH` `section Bare`: `variable (f : ℂ → ℂ)`.
- `KappaRH` `section Span`: `variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)`.
- `open scoped Real` in KappaRH (so `π` is `Real.pi`).

Notation in the prose:
- U = {Re s > ½}.
- regularizedL(s) = (s−1)·ζ(s)·L(s, χ₋₃) off s = 1, with value L(1, χ₋₃) at s = 1.
- E(s) = (1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}).
- evAt Φ ρ = Φ((ρ − ½)/i).
- R_{a,b,T₀} = [a,b] × [−T₀, T₀].

Names follow the repository convention: the prefix `BrandtBridge.Bridge.` becomes `RH.`, and the node id is the name with dots replaced by underscores. The port is assumed to keep OAI's namespaces under `BrandtBridge.Bridge.` (`KappaRH`, `VisibleZeros`, `SymmetricLevels`).

### Prerequisites from unit 3 (statements quoted; not counted as unit 4 nodes)

**P1 `RH.ArgumentPrinciple.finite_zeros_rect`**. Source: brandt ArgumentPrinciple:437-441. Inline: `finite_zeros_of_isCompact` (366-385). Axioms printed standard.
```lean
theorem finite_zeros_rect {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0)
    (z w : ℂ) : {s ∈ rect z w | f s = 0}.Finite
```
A nonzero entire function has finitely many zeros in any closed rectangle.

**P2 `RH.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`**. Source: brandt ArgumentPrinciple:505-512. Its proof is the whole argument-principle subtree (`rectIntegral_mul_logDeriv_entire` 448-500, `exists_factor_of_finite_divisor`, `rectIntegral_mul_logDeriv_of_factor`, `rectIntegral_mul_inv_sub`, `rectIntegral_inv_sub`, …). Unit 3 splits that subtree. Axioms printed standard. One Mathlib name drifts at the pin (§5). **Its statement mentions P1**, so this Thm stub would import a Thm stub (§6 J2).
```lean
theorem two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire {f h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hbd : ∀ s ∈ bdry z w, f s ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * π * I)⁻¹ * rectIntegral (fun s => h s * logDeriv f s) z w =
      ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset, (analyticOrderNatAt f ρ : ℂ) * h ρ
```
Argument principle for an entire f ≢ 0 that does not vanish on the boundary of the rectangle with corners z, w, and h differentiable on it: (2πi)⁻¹∮ h·f′/f = Σ over zeros ρ in the rectangle of ord_ρ(f)·h(ρ).

### Level 0

**N1 `RH.PhotonRenorm.heckePoly_ne_zero`**. Source: brandt PhotonRenorm:76-88, 14 lines. Inline: `quad_ne_zero` (54-73, 20 lines). Edges: D3.
```lean
theorem heckePoly_ne_zero {a : ℝ} {p : ℕ} (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) {s : ℂ}
    (hs : 1 / 2 < s.re) : heckePoly a p s ≠ 0
```
For p > 1 and a² ≤ 4p, the polynomial 1 − a p^{−s} + p (p^{−s})² has no zero with Re s > ½.

**N3 `RH.PhotonRenorm.E_differentiable`**. Source: brandt PhotonRenorm:110-111, 2 lines; promoted as a cross-file consumer (§6 J4). Inline: `heckePoly_differentiable` (102-108). Edges: D3.
```lean
theorem E_differentiable : Differentiable ℂ E
```
E(s) = (1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}) is entire.

**N4 `RH.SymmetricLevels.SymmetricLevelTower.locallyZeroFree`**. Source: brandt SymmetricLevels:82-90, 9 lines. Edges: D2 (`U`), D4.
```lean
theorem locallyZeroFree : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Ξ k z ≠ 0
```
For a symmetric level tower T: every compact K ⊆ {Re s > ½} is free of zeros of Ξ_k for all large k. (The proof uses the field `visible_on_line` and H_k → ∞.)

**N5 `RH.PhotonSector.riemannHypothesis_of_photonTower`**. Source: brandt PhotonSector:383-400, 18 lines. Edges: `RH.Hurwitz.hurwitz_ne_zero_local` (sealed), `RH.riemann_hypothesis_of_zeta_ne_zero` (sealed; the source cites it as `Hurwitz.riemannHypothesis_of_zeta_ne_zero`, so Stage 2 rewrites the reference), D1, D2. Inline: `regularizedL_eq` (268-269), `Leta0_ne_zero_of_one_lt_re` (254-257).
```lean
theorem riemannHypothesis_of_photonTower (T : PhotonTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis
```
Take functions Φ_k holomorphic on Re s > ½ that converge locally uniformly there to (s − 1)ζ(s)L(s, χ₋₃) (pole removed). Suppose every compact part of the half-plane is free of zeros of Φ_k for all large k. Then Mathlib's Riemann Hypothesis holds.

**N6 `RH.VisibleZeros.exists_dual_vectors`**. Source: port VisibleZeros:32-61, 28 lines. Edges: none. ForMathlib candidate.
```lean
theorem exists_dual_vectors {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → V →ₗ[ℂ] ℂ) (hf : LinearIndependent ℂ f) :
    ∃ e : ι → V, ∀ i j, f i (e j) = if i = j then 1 else 0
```
A finite linearly independent family of linear functionals on any complex vector space (of any dimension) has dual vectors.

**N8 `RH.KappaRH.QXif_eq_zero_sum_partner`**. Source: port KappaRH:131-147, 17 lines. Edges: P2, P1, D5, D6, D9, D11. Inline: `hPairHalf_differentiable` (PhotonLevelExplicit:81-84), `reflectFn_differentiable` (brandt LevelExplicit:235-239), `conj_gamma` (PhotonLevelExplicit:102-106), `hPairHalf_partner` (110-112).
```lean
theorem QΞf_eq_zero_sum_partner (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QΞf f a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀, (analyticOrderNatAt f ρ : ℂ) *
        (starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ ρ)) * evAt Ψ ρ)
```
Let f be entire and not identically zero, with no zero on the boundary of R_{a,b,T₀} (a ≤ b, T₀ ≥ 0), and let Φ, Ψ be entire. Then the window form (2πi)⁻¹∮ conj(Φ(conj γ))Ψ(γ)·f′/f, with γ = (s − ½)/i, equals the sum over the zeros ρ of f in the rectangle of ord_ρ(f)·conj(Φ at the partner 1 − ρ̄)·Ψ at ρ.

### Level 1

**N2 `RH.PhotonRenorm.E_ne_zero`**. Source: brandt PhotonRenorm:94-96, 3 lines; promoted as a cross-file consumer (§6 J4). Edges: N1, D3.
```lean
theorem E_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : E s ≠ 0
```
E has no zero on Re s > ½.

**N7 `RH.VisibleZeros.visible_on_line_of_noNegPlane`**. Source: port VisibleZeros:252-353, about 98 lines; with the helpers, about 150 lines. Edges: N6, D7, D8. Inline: `sylv_eval`, `sylv_linearIndependent`, `sylv_i0`, `sylv_ia`, `sylv_ib`, `sylv_other` (63-104, the `Sylvester` section with its `include` variables), `sum_two_support` (231-246).
```lean
theorem visible_on_line_of_noNegPlane {Ξ : ℂ → ℂ} {H : ℝ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hpartner : ∀ s, Ξ s = 0 → Ξ (1 - (starRingEnd ℂ) s) = 0) (Z : LevelZeroSum Ξ H V)
    (hκ : ∀ u v, ¬ NegPlaneG Z.Q u v) :
    ∀ s, |s.im| < H → Ξ s = 0 → s.re = 1 / 2
```
Let Ξ have the partner property: Ξ(s) = 0 implies Ξ(1 − s̄) = 0. Let Z be a zero-sum presentation of a form Q at height H: visible zeros listed and resolved together with one pole functional, and a tail at most ε < 1 times their energy. If Q has no negative-definite plane, every zero of Ξ with |Im s| < H has Re s = ½.

### Level 2

**N9 `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`**. Source: brandt SymmetricLevels:131-132, 2 lines; with the inlined defs, about 40 lines. Edges: N5, N4, N2, N3, D1-D4. Inline: the def `SymmetricLevelTower.toPhotonTower` (93-121) and `toPhotonTower_locallyZeroFree` (123-126).
```lean
theorem riemannHypothesis_of_symmetricLevels (T : SymmetricLevelTower) : RiemannHypothesis
```
Let Ξ_k be holomorphic on Re s > ½, with Ξ_k(1 − s) = Ξ_k(s) and Ξ_k(s̄) = conj Ξ_k(s). Suppose they converge locally uniformly there to g·(s − 1)ζ(s)L(s, χ₋₃)·E, with g holomorphic and zero-free. Suppose every zero of Ξ_k with |Im s| < H_k lies on Re s = ½, where H_k → ∞. Then Mathlib's Riemann Hypothesis holds.

**N10 `RH.KappaRH.QXiVf_eq_zero_sum`**. Source: port KappaRH:156-170, 15 lines. Edges: N8, D5, D6, D9, D11. Inline: `comb_differentiable` (PhotonLevelExplicit:212-215).
```lean
theorem QΞVf_eq_zero_sum (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (u v : Fin m → ℂ) :
    QΞVf f Φ a b T₀ u v =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀,
        starRingEnd ℂ (evLin Φ (1 - starRingEnd ℂ ρ) u) * evLin Φ ρ v
```
Same setting as N8, with a finite family Φ_i of entire transforms and all zeros in the rectangle simple. The window form on coefficient vectors u, v (transforms Σ u_i Φ_i, Σ v_i Φ_i) is Σ_ρ conj(ev_{1−ρ̄}(u))·ev_ρ(v).

### Level 3

**N11 `RH.KappaRH.visible_on_line_of_kappaf`**. Source: port KappaRH:218-233. The statement is 15 lines and the proof 2; with `levelZeroSumΞf` inlined, about 90 lines. Edges: N7, N10, D5-D9, D11. Inline: the def `levelZeroSumΞf` (173-214), `mem_zerosΞf` (118-120), `mem_zerosΞf_iff` (122-128), `openRect_eq` (brandt ArgumentPrinciple:282-284).
```lean
theorem visible_on_line_of_κf (hpartner : ∀ s, f s = 0 → f (1 - starRingEnd ℂ s) = 0)
    (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0)
    (hΦ : ∀ i, Differentiable ℂ (Φ i))
    (hsimple : ∀ ρ ∈ zerosΞf f hent hne a b T₀, analyticOrderNatAt f ρ = 1)
    (hstrip : ∀ s : ℂ, |s.im| < T₀ → f s = 0 → a ≤ s.re ∧ s.re ≤ b)
    (P : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hres : LinearIndependent ℂ
      (Sum.elim (fun s : {x // x ∈ zerosΞf f hent hne a b T₀} => evLin Φ s.1)
        (fun _ : Unit => P)))
    (hκ : ∀ u v : Fin m → ℂ, ¬ NegPlaneG
      (fun u v => QΞf f a b T₀ (comb Φ u) (comb Φ v) - starRingEnd ℂ (P u) * P v) u v) :
    ∀ s : ℂ, |s.im| < T₀ → f s = 0 → s.re = 1 / 2
```
Suppose:
- f is entire, not identically zero, and has the partner property;
- f does not vanish on the boundary of R_{a,b,T₀};
- the Φ_i are entire;
- the zeros of f in the rectangle are simple;
- every zero with |Im s| < T₀ lies in a ≤ Re s ≤ b;
- the evaluation functionals at the zeros, together with a ghost functional P, are linearly independent;
- the ghosted window form QΞf − conj(P u)·P v has no negative-definite plane.

Then every zero of f with |Im s| < T₀ is on Re s = ½.

### Level 4

**N12 `RH.KappaRH.visible_on_line_of_kappaOne`**. Source: port KappaRH:274-281, 8 lines. Edges: N11, D10, D11. Inline: `PreTower.partner` (97-100).
```lean
theorem visible_on_line_of_kappaOne (P : PreTower) (k : ℕ) (h : KappaOne P k) :
    ∀ s : ℂ, |s.im| < P.H k → P.Ξ k s = 0 → s.re = 1 / 2
```
If the k-th level of a pre-tower satisfies the κ certificate at height H_k, every zero of Ξ_k with |Im s| < H_k is on the line.

### Level 5

**N13 `RH.KappaRH.riemannHypothesis_of_kappaOne`**. Source: port KappaRH:296-297, 2 lines. Edges: N12, N9, D4, D10, D11. Inline: the defs `toTower_of_kappa` (286-287) and `PreTower.toSymmetricLevelTower` (82-94). This is the unit's endpoint under (a).
```lean
theorem riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis
```
Take a pre-tower: entire, not identically zero, symmetric, real levels Ξ_k with heights H_k → ∞, converging on Re s > ½ to g·(s − 1)ζ(s)L(s, χ₋₃)·E. Suppose every level satisfies the κ certificate at its height. That certificate is a window [a,b], a zero-free boundary, simple zeros inside the strip, a resolving span with one ghost, and a ghosted window form with no negative plane. Then Mathlib's Riemann Hypothesis holds.

### Option (b′) only: the three PROPOSAL declarations (not in any source; the text is the planner's)

**X1 `RH.KappaRH.zeta_ne_zero_of_riemannHypothesis`** (tier Theorem). The converse, about 8 lines:
- A zero with Re s > ½ is not a trivial zero −2(n+1).
- It is not s = 1, by Mathlib's `riemannZeta_one_ne_zero`.
- So RH forces Re s = ½, a contradiction.
```lean
theorem zeta_ne_zero_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0
```
**X2 `RH.KappaRH.kappaOne_tower_exists`** (tier Conjecture, the new leaf). This is the same text as the held stub in `unasked_port/`, which is a record, not a source.
```lean
theorem kappaOne_tower_exists : ∃ P : PreTower, ∀ k, KappaOne P k
```
**X3** `zeta_ne_zero_of_half_lt_re` in the port. Its statement is exactly the existing leaf's, and its proof is `obtain ⟨P, hP⟩ := kappaOne_tower_exists` followed by `exact zeta_ne_zero_of_riemannHypothesis (riemannHypothesis_of_kappaOne P hP) s hs`. It is the source of `S_RH_zeta_ne_zero_of_half_lt_re`, not a new node.

## 4. Open inputs → leaves

- **Under (a): no leaf.** Every input is a binder: `P : PreTower`, `hκ : ∀ k, KappaOne P k`, `T : SymmetricLevelTower` and `T : PhotonTower` with `hzf`. Nothing constructs a `PreTower` or a `SymmetricLevelTower`; `PhotonTower` is inhabited (`PhotonTower.const`, PhotonSector:371).
- **Under (b′):** X2 `RH.KappaRH.kappaOne_tower_exists` (Conjecture) becomes the single open leaf, and `RH.zeta_ne_zero_of_half_lt_re` becomes reduced. Strength: implies RH; implied by RH plus simplicity of the zeros of ζ·L(χ₋₃), with heights chosen between ordinates. That second claim is the planner's reasoning, not Lean (§0). Per level it is a finite statement, measured at p = 5003, 20021 and 50021 (LIVE_PROOF §7.12.5, §8 2026-10-20 TEST). Off-line collided pairs above the front exist at 5003 and 20021, so a constant `a, b` box fails at those levels unless H_k sits below the front.
- **Alternative leaf, in the source:** `RH.SymmetricLevels.symmetricLevelTower_exists : Nonempty SymmetricLevelTower` (SymmetricLevels:136, `sorry`). Taking it makes N6-N8, N10-N13 and D8-D11 unnecessary (N9 stays), but the on-line field is in the leaf itself. The §8 DECISION of 2026-10-20 calls it RH restated. Not recommended.
- **Never nodes:** `riemannHypothesis_of_symmetric` and `riemannHypothesis_of_photon` restate the root (`RiemannHypothesis` from a `sorry`). `photonTower_exists` and `renormalizedTower_exists` are RH-strength sorries off this spine.

## 5. Forbidden constructs, axioms, non-ASCII, pipeline traps

**Forbidden constructs.** `grep` over the spine files (brandt PhotonSector, PhotonRenorm, SymmetricLevels, Hurwitz, ArgumentPrinciple, LevelExplicit, PontryaginPencil; OAI KappaRH, VisibleZeros, PhotonLevelExplicit) found none of: `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial def`, `#eval`, `set_option`, `maxHeartbeats`.
- The `sorry`s in these files are only in `photonTower_exists`, `renormalizedTower_exists`, `symmetricLevelTower_exists`, and a docstring in OAI ArgumentPrinciple. None is on the spine.
- `chiNeg3_two` uses `decide` (allowed), but it is off the spine.
- Every module ends in `#print axioms` lines, which generation drops, and uses `import Mathlib`, which is replaced by targeted imports.

**Axioms printed on the built brandt tree** (`lake env lean` on a scratch file importing `BrandtBridge`). Each printed `[propext, Classical.choice, Quot.sound]`:
- `PhotonSector`: `riemannHypothesis_of_photonTower`, `regularizedL_eq`, `Leta0_ne_zero_of_one_lt_re`, `regularizedL_differentiable`, `PhotonTower.const`.
- `PhotonRenorm`: `quad_ne_zero`, `heckePoly_ne_zero`, `E_ne_zero`, `E_differentiable`, `heckePoly_differentiable`.
- `SymmetricLevels`: `SymmetricLevelTower.{locallyZeroFree, toPhotonTower, toPhotonTower_locallyZeroFree}`, `riemannHypothesis_of_symmetricLevels`.
- `Hurwitz`: `riemannHypothesis_of_zeta_ne_zero`, `hurwitz_ne_zero_local`.
- `ArgumentPrinciple`: `finite_zeros_rect`, `finite_zeros_of_isCompact`, `rectIntegral_mul_logDeriv_entire`, `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`, `openRect_eq`.
- `CMStrip.StripLevel`: `reflectFn_differentiable`, `llc_re`.

`photonTower_exists`, `riemannHypothesis_of_photon`, `renormalizedTower_exists`, `symmetricLevelTower_exists` and `riemannHypothesis_of_symmetric` print `sorryAx`.

**Not printed:** `KappaRH`, `VisibleZeros`, `PhotonLevelExplicit`, and OpenAI's `LFunction_eq_dirichlet_product`. No olean exists for KappaRH, and the OpenAI tree was not to be built. These must be printed on the port before Gate A of D8-D11 and N6-N13.

**Non-ASCII declaration names** (renamed, as unit 2 renamed `ι` to `iota`):

| source name | proposed |
|---|---|
| `PreTower.Ξ`, `SymmetricLevelTower.Ξ` | `Xi` |
| `PhotonTower.Φ` | `Phi` |
| `QΞf`, `zerosΞf`, `QΞVf`, `levelZeroSumΞf`, `mem_zerosΞf(_iff)` | `QXif`, `zerosXif`, `QXiVf`, `levelZeroSumXif`, `mem_zerosXif(_iff)` |
| `visible_on_line_of_κf` | `visible_on_line_of_kappaf` |
| `LevelZeroSum.ε`, `ε_lt` | `eps`, `eps_lt` |
| the scoped notation `χ₋₃` (syntax decl `«termχ₋₃»`) | ▸ drop it, and write `chiNeg3` in `Leta0`'s body. This changes the text of a def body, not a name. Tom decides. |

Binders (`κ`, `ρ`, `Φ`, `Ψ`, `T₀`, `hκ`, `hΦ`, …) are kept, as in unit 2.

**Pipeline traps:**
- Def-embedded theorem in D11: `zerosΞf` (§6 J2).
- A theorem statement citing a theorem: P2 cites P1.
- Four defs with theorem-citing bodies are inlined into solutions (§6 J3).
- The rfl simp lemmas `llc_re`, `llc_im`, `urc_re`, `urc_im` and `evLin_apply` are cited inside `simp only` / `simp [...]`, which is the same graph-miss pattern unit 2 hit with `ip_def`. The generator must carry them by text (they sit in D6 and D9).
- No Stage 1 graph exists for the ported modules yet. The graph in hand covers only the 32 brandt modules.

**Drift at 0df444a.** I spot-checked 21 Mathlib names used on the spine and its prerequisites, and 20 are present. The miss is `eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE`, used at ArgumentPrinciple:416 inside `exists_factor_of_finite_divisor`, which is on P2's proof path (unit 3). The pin has `mem_codiscreteWithin_iff_forall_mem_nhdsNE`. This is a Gate B matter for unit 3.

## 6. Judgement calls (Tom may flip any)

- **J1, attachment:** (a), (b′) or (b) from §0. The planner recommends (b′): it adds the fewest source declarations, changes none, and puts the unit below the open leaf. (b) is the cleaner shape if Tom prefers it.
- **J2, theorem used as data in a definition.** `zerosΞf := (finite_zeros_rect …).toFinset` appears in the statements of `KappaOne`, N8, N10 and N11. The options:
  - (i) D11 imports `Theorems/Thm_RH_ArgumentPrinciple_finite_zeros_rect` (a new edge type: Definitions → Theorems). Seal P1 before D11's Gate A, so nothing downstream carries `sorryAx` from it.
  - (ii) Carry `finite_zeros_rect` and `finite_zeros_of_isCompact` (about 25 lines of analysis) inside D11 as Def-embedded theorems.

  The same question arises for the stub of P2, whose statement cites P1 (Thm imports Thm). The planner leans to (i). No precedent exists in the repository.
- **J3, defs inlined into solutions** (`toPhotonTower` → N9; `levelZeroSumΞf` → N11; `toTower_of_kappa` and `PreTower.toSymmetricLevelTower` → N13). Each appears in no statement and has one consumer, and its body cites theorems. Unit 2 inlined only lemmas. Confirm that a solution may carry a local `def`.
- **J4, promotions.** These are against the ≤10-line rule:
  - N2 (3 lines) and N3 (2 lines), on cross-file and named-in-docstring signals. Inlining both into N9 makes N9 about 75 lines.
  - N4 (9 lines), as the content step "on-line field ⇒ eventually zero-free".
  - N8 and N10, kept separate rather than inlined into N11 (which would be about 125 lines).
  - N6, a ForMathlib candidate.
- **J5, namespaces.** Keep the source namespaces: `RH.PhotonSector`, `RH.PhotonRenorm`, `RH.SymmetricLevels` (also for the pairing defs, whose source namespace is `Bridge.SymmetricLevels`), `RH.VisibleZeros`, `RH.KappaRH`. Under that rule `NegPlaneG` lands in `RH.BrandtTower`. Its name says nothing about towers; moving it is ▸ Tom's call.
- **J6, the port's one substitution.** `PreTower.converges` must change only `HeckeReciprocal.regularizedL η₀ s` to `regularizedL s`. The `open` lines change (`SevenEighths…` removed), and so do the namespaces `OAI.Bridge` → `BrandtBridge.Bridge`. Anything more breaks "verbatim".
- **J7, kept verbatim although not needed:**
  - `∀ k, KappaOne P k`: only eventually-all k is used.
  - `KappaOne`'s `hsimple`, which quantifies over the closed rectangle.
  - `PreTower.analytic`, which is redundant given `entire`.

## 7. Left in intake

**brandt PhotonSector (26):**
- the `DualCancel` block (15);
- `chiNeg3_two`, `chiNeg3_ne_one`, `Leta0_differentiableAt`, `regularizedL_one`, `regularizedL_differentiable`, `PhotonTower.const`;
- `photon_LSeries`, `cm_dual_cancel_orthogonal_photon`, `cm_char_cusp`;
- `photonTower_exists` (sorry), `riemannHypothesis_of_photon` (restates the root).

**brandt PhotonRenorm (17):**
- `photonPoly`, `photonPoly_eq`, `heckePoly_two`, `heckePoly_three`, `ward`, `ward_two`, `ward_three`, `ward_one`, `E_eq_photon_div_ward`, `E_zero`, `Lstar`;
- `RenormalizedTower` (+`LocallyZeroFree`, `toPhotonTower`, `toPhotonTower_locallyZeroFree`), `riemannHypothesis_of_renormalized`, `renormalizedTower_exists` (sorry).

**brandt SymmetricLevels (4):** `real_on_line`, `zero_quadruple`, `symmetricLevelTower_exists` (sorry; the alternative leaf), `riemannHypothesis_of_symmetric` (restates the root).

**OAI KappaRH (3):** `QΞf_eq`, `zerosΞf_eq`, `toTower_of_kappa_Ξ`. These are rfl agreements with the PhotonLevelExplicit originals.

**OAI VisibleZeros (5):** `offline_pair_negPlane`, `no_offline_of_noNegPlane`, `visible_on_line_of_noNegPlane_tower`, `reflect_of_re_half`, `reflect_reflect`.

**OAI PhotonLevelExplicit (15):** `QΞ`, `zerosΞ`, `mem_zerosΞ(_iff)`, `QΞ_eq_zero_sum(_partner/_online)`, `QΞ_self_re_nonneg`, `QΞV`, `QΞV_eq_zero_sum`, `levelZeroSumΞ`, `levelZeroSumΞ_Q`, `visible_on_line_of_κ`, `hPairHalf_line`, `hPairHalf_of_re_eq_half`.

**Whole modules named in §0.2 but off the spine (stay in intake for a later unit or none):** PhotonTargetEta0, PhotonLevel, PhotonLevelCM, PhotonLevelBound, PhotonLevelSignal, PhotonFrontAny, PhotonContinuation, PhotonLightUp, PhotonCollective, PhotonLevelsRH, CMTower. Several of them conclude `RiemannHypothesis` from other open inputs: `riemannHypothesis_of_photonLevels`, `_strip_only`, `riemannHypothesis_of_levels_zeroFree`, `riemannHypothesis_of_narrow`, `riemannHypothesis_of_collective`. All are stated on OpenAI's `η₀` objects.

**No file moves `raw/ → processed/`.** Every spine file keeps live or `dropped` declarations. The two root restatements must be recorded as `dropped` in `dag/transfer.yaml` when their files are processed.

## 8. Order, files, gates

**Step 0, outside rh-lean; needs Tom's yes.** Port the following into `new-physics/brandt_bridge`, against brandt `PontryaginPencil.NegPlaneG`, `ArgumentPrinciple`, `LevelExplicit.{llc,urc,reflectFn}` and `PhotonSector.regularizedL`:
- `VisibleZeros`: `exists_dual_vectors`, the Sylvester section, `LevelZeroSum`, `sum_two_support`, `visible_on_line_of_noNegPlane`.
- `PhotonLevelExplicit` §1 and the `comb`/`evLin` part.
- `KappaRH`.
- For (b′), also X1-X3.

Then build, `#print axioms`, and run Stage 1/2 on the new modules. Nothing in unit 4 past D1-D4, N1-N5 and N9 can be generated before this step.

**Step 1.** Unit 3's prerequisites: D5, D6, D7, P1, P2 and P2's subtree. Either unit 3 first, or pulled forward here.

**Step 2, statements.** One `replan/zeta-spine` branch holds every statement, each with its registry entry, `@[blueprint]` and lock update:
- D1-D4 and D8-D11;
- N1-N13;
- under (b′), X1 and X2.

The blind read-back is in two clusters:
- the photon frame: D1-D4, N1-N5, N9;
- the κ certificate: D8-D11, N6-N8, N10-N13, X1, X2.

Gate A is Tom's merge.

**Step 3, solutions.** One `node/<id>` branch per node, in the order N1, N3, N4, N5, N6, N8 → N2, N7 → N9, N10 → N11 → N12 → N13 → X1. Under (b′), the existing leaf's solution comes last, generated from X3. That is a closing-line edit to the frozen `Thm_RH_zeta_ne_zero_of_half_lt_re`; Gate B applies.

**After (b′),** `lake build FinalCheck` still prints `sorryAx`. It now comes from `RH.KappaRH.kappaOne_tower_exists`, plus P1 or P2 if they are still open.

## 9. Count

- **13 nodes**, all tier Theorem (N1-N13). 6 can be generated from existing sources today (N1-N5, N9); 7 need the port (N6-N8, N10-N13).
- **2 prerequisites shared with unit 3** (P1, P2, plus P2's subtree).
- **2 sealed nodes reused** (`RH.Hurwitz.hurwitz_ne_zero_local`, `RH.riemann_hypothesis_of_zeta_ne_zero`).
- **Under (b′), 2 more nodes:** X1 (Theorem) and X2 (Conjecture, the single leaf). X3 is the solution source for the existing leaf.
- **11 Def bundles.** 4 are from existing sources, 3 are shared with unit 3, and 4 need the port. They hold 27 definitions, structures and abbrevs, 5 rfl simp lemmas, and 1 notation.
- **25 inlined helpers,** 4 of them defs.
- **Leaves:** none under (a); one under (b′) (`RH.KappaRH.kappaOne_tower_exists`); the alternative is `RH.SymmetricLevels.symmetricLevelTower_exists`.
- **70 declarations left in intake** in the spine files, plus 11 whole off-spine modules.
