# ξ, its zeros, Hadamard, the reflection, the graph Casimir, the Casimir moments, the Möbius door and the throat (intake, not built)

Tom: "you're missing all my work with lee yang, xi and a ton of work", "we have a lot of original work and established work to
connect", "copy and paste and see what needs fixing", "just jam it in there", and on the source: "so not what was copied, what is in
the thesis". Each file was read end to end, copied from the thesis tree (not the rh-lean intake copy), and compiled at **our pin**
(Lean v4.33.1 / Mathlib `0df444a3`). Statements are verbatim. Only the proofs that the version drift broke were edited: 20 sites,
listed below. Every file compiles with 0 errors.

## Sources (read-only)
Thesis: `new-physics/thesis_final/16_riemann_hypothesis/` @ new-physics `d2df593fa` (the files are clean in that tree).
`lean_rh_final/` is the thesis's Lean v4.28.0 tree.
* `lean_flt_base/rhclose_port/` (v4.33.0) has the five `RiemannHypothesis/` files below. Its `PORT_NOTES.md` says they are
  byte-identical, uncompiled copies of `lean_rh_final`.
* `lean_clean/` has none of these modules.
* So `lean_rh_final` is the source for each one. The rh-lean intake copies under `intake/raw/thesis_rh/lean_rh_final/` match it
  byte for byte (sha256 checked for all eleven).

| File here | Thesis path (`thesis_final/16_riemann_hypothesis/...`) | Module laid out |
|---|---|---|
| `Zeros.lean` | `lean_rh_final/RiemannHypothesis/Zeros.lean` (= `lean_flt_base/rhclose_port/...`) | `Plans.Nov01.Zeros` |
| `Xi.lean` | `lean_rh_final/RiemannHypothesis/Xi.lean` (= `lean_flt_base/rhclose_port/...`) | `Plans.Nov01.Xi` |
| `RealZeros.lean` | `lean_rh_final/RiemannHypothesis/RealZeros.lean` (= `lean_flt_base/rhclose_port/...`) | `Plans.Nov01.RealZeros` |
| `XiConj.lean` | `lean_rh_final/RiemannHypothesis/XiConj.lean` (= `lean_flt_base/rhclose_port/...`) | `Plans.Nov01.XiConj` |
| `Hadamard.lean` | `lean_rh_final/RiemannHypothesis/Hadamard.lean` (= `lean_flt_base/rhclose_port/...`) | `Plans.Nov01.Hadamard` |
| `Reflection.lean` | `lean_rh_final/RHClose/Reflection.lean` | `Plans.Nov01.Reflection` |
| `GraphCasimir.lean` | `lean_rh_final/RHClose/GraphCasimir.lean` | `Plans.Nov01.GraphCasimir` |
| `CasimirMomentPair.lean` | `lean_rh_final/RHClose/CasimirMomentPair.lean` | `Plans.Nov01.CasimirMomentPair` |
| `Andreief.lean` | `lean_rh_final/RHClose/Andreief.lean` (imported by CasimirMoments) | `Plans.Nov01.Andreief` |
| `CasimirMoments.lean` | `lean_rh_final/RHClose/CasimirMoments.lean` | `Plans.Nov01.CasimirMoments` |
| `MoebiusDoor.lean` | `lean_rh_final/RHClose/MoebiusDoor.lean` | `Plans.Nov01.MoebiusDoor` |
| `Throat.lean` | `new-physics/openai-math/lean/OAI/Bridge/Throat.lean` @ `d2df593fa` (OpenAI side; byte-identical to `intake/raw/openai_bridge/lean/OAI/Bridge/Throat.lean`) | `Plans.Nov01.Throat` |

`Zeros.lean` and `Andreief.lean` are imported by the listed files; the rest are the brief's list.

## Layout and compile
The flat layout of the hasse intake (`../hasse/NOTES.md`):
* `import RiemannHypothesis.X` / `import RHClose.X` → `import Plans.Nov01.X`. These import lines are not counted below.
* Compiled one file at a time in dependency order with `lake env lean -o`: rh-lean's packages on `LEAN_PATH`, plus a gitignored olean
  directory, `.lake/thesis_xi/build` (`.lake/thesis_xi/c.sh`).

Each file's final compile: exit 0, 0 errors. Remaining warnings are linter and deprecation only (`push_neg`, `Set.mem_setOf_eq`,
unused simp arguments, `haveI`). The trailing `#print axioms` lines of Andreief, CasimirMomentPair, CasimirMoments and Throat are kept
verbatim here. They print the pure trio, `[propext, Classical.choice, Quot.sound]`, for all 13 theorems they name.

The thesis definitions that rh-lean already freezes are those of `Definitions/Def_RH_Thesis_Zeros.lean` (`IsNontrivialZero`,
`RiemannHypothesis`) and `Definitions/Def_RH_Thesis_Xi.lean` (`xi`). Both were frozen in unit 11 from these same thesis files, under
the namespace rename `RiemannHypothesis` → `RH.Thesis`. The sealing pipeline states the ported theorems over those frozen constants;
it does not define them again (the unit-24 plan records how).

## Fixes for the pin (old → new, one per site)
Causes, in the order of the list:
* `WeakFEPair.toStrongFEPair.hasMellin` became `isStrongFEPair_toStrongFEPair.hasMellin`, which gives the integrability half.
* `rw`/`rwa` now type-check the motive at `implicit` transparency. In Hadamard, `XiZeros` is a semireducible `def` of a subtype,
  so the motive of every rewrite through `Finset.image Subtype.val` on a `Finset XiZeros` failed. Each is replaced by the same
  lemma used as a term (`Eq.trans`, `.mp`, `congrArg`).
* `simp` no longer unfolds `Function.comp`, so it is given `Function.comp_def`.
* `convert … using 1` against a `HasDerivAt.mul` now also splits on instance paths (`addCommGroup`, `Module`). It is replaced by
  `HasDerivAt.congr_deriv`, which leaves only the derivative equation.
* `field_simp`'s normal form changed. The goal it leaves at Hadamard:880 is closed by `ring`: the former `linear_combination`
  coefficient was exactly the residual.
* `borelCaratheodory` now takes `MapsTo g _ {z | z.re ≤ M}` (was `<`), so the strict bound goes through `MapsTo.mono_right`.
* `convert … using 2` on the Vandermonde determinant leaves the matrix equation, closed by `ext; simp [Matrix.vandermonde_apply]`.
* `Matrix` no longer unfolds to a Pi type under `rw [tendsto_pi_nhds]`; the term `tendsto_pi_nhds.mpr` still unifies.

The sites:
- `Xi.lean:240`: `P.toStrongFEPair.hasMellin (s / 2)` → `⟨(P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1, rfl⟩` (unit 11's recorded patch `Xi_L239`, the same text)
- `Hadamard.lean:323`: `rw [Finset.card_image_of_injective _ Subtype.val_injective]` → `exact congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_image_of_injective _ Subtype.val_injective).symm`
- `Hadamard.lean:475`: `rw [Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]` → `refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm`
- `Hadamard.lean:847`: `simpa using (Complex.hasDerivAt_exp (s / u.val)).comp s` → `simpa [Function.comp_def] using (Complex.hasDerivAt_exp (s / u.val)).comp s`
- `Hadamard.lean:850`: `convert this using 1` → `refine this.congr_deriv ?_`
- `Hadamard.lean:880`: `linear_combination ((m : ℂ) * s) * mul_inv_cancel₀ hx` → `ring`
- `Hadamard.lean:1710`: `borelCaratheodory hMpos hgd hReg h5Rpos hzmem` → `borelCaratheodory hMpos hgd (hReg.mono_right fun _ hz => le_of_lt (Set.mem_setOf.mp hz)) h5Rpos hzmem`
- `Hadamard.lean:2023`: as 475
- `Hadamard.lean:2308`: as 475
- `Hadamard.lean:2423`: `rw [Finset.mem_image] at hz` → `replace hz := Finset.mem_image.mp hz`
- `Hadamard.lean:2428`: as 2423
- `Hadamard.lean:2432`: `rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hG` → `exact (congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_image_of_injective _ Subtype.val_injective)).symm.trans_le hG`
- `Hadamard.lean:2658`: as 475
- `Hadamard.lean:3002`: `borelCaratheodory hMpos hgd hReg hRpos hzmem` → `borelCaratheodory hMpos hgd (hReg.mono_right fun _ hz => le_of_lt (Set.mem_setOf.mp hz)) hRpos hzmem`
- `MoebiusDoor.lean:231`: `simpa [Function.comp, show -(s.re - 1) = 1 - s.re by ring] using this` → `simpa [Function.comp_def, show -(s.re - 1) = 1 - s.re by ring] using this`
- `CasimirMoments.lean:159` (new line after `convert this using 2`): `ext i j; simp [Matrix.vandermonde_apply]`
- `CasimirMoments.lean:180`: `rw [tendsto_pi_nhds]; intro i` → `refine tendsto_pi_nhds.mpr ?_; intro i`
- `CasimirMoments.lean:181`: `rw [tendsto_pi_nhds]; intro j` → `refine tendsto_pi_nhds.mpr ?_; intro j`

The other eight files compiled unchanged: Zeros, RealZeros, XiConj, Reflection, GraphCasimir, CasimirMomentPair, Andreief and Throat.
Throat came from Lean v4.34.1 and needed nothing.

## Not ported (List 1b): a decision for Tom
`RHClose/NewmanGeneral.lean`, `RiemannHypothesis/PolyaTransform.lean` and `RiemannHypothesis/LeeYangBridge.lean` have clean
text of their own, but a module import brings in its whole closure. Counted from the thesis's import lines, with comments
stripped:

| Root | Thesis modules in the closure | SpherePacking modules | `axiom` declarations in the closure | modules with `sorry` |
|---|---|---|---|---|
| `RHClose.NewmanGeneral` | 250 (85,718 lines) | 120 (25,976 lines) | `RiemannHypothesis.WeilForm.weil_criterion_windows`; `RiemannHypothesis.BrandtTowerWitness.{scaffold_Tm167, scaffold_stable_tower_law, scaffold_stable_tower_law_deep}` | 7 |
| `RiemannHypothesis.PolyaTransform` | 215 (67,790 lines) | 120 | the same four | 6 |
| `RiemannHypothesis.LeeYangBridge` | 62 (32,149 lines) | 0 | `weil_criterion_windows` | 4 |

Porting any of them means removing those `axiom` declarations, and every declaration that depends on them, from intermediate
modules. That changes those files beyond version drift. It also means reading and porting the closure, with SpherePacking in two
of the three. They are left for Tom's decision.

## The Λ ≤ 1/8 audit (NewmanGeneral, read end to end, not compiled at the pin)
`RHClose.NewmanGeneral.lambdaDN_Phi_le_eighth : LambdaDN Phi ≤ 1 / 8`.
* `LambdaDN K := sInf {c | RealRootedApprox (transform (heat c K))}`, and `lambdaDN_Phi : LambdaDN Phi = LambdaClass.Lambda'`.
* `Lambda' := sInf {t | RealRootedApprox (H t)}`, with `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du` (`RHClose/DeBruijnNewman.lean:68`).
* `RealRootedApprox f` means f is a locally uniform limit of polynomials whose roots are all real (`RHClose/LaguerrePolya.lean:63`).
* The thesis kernel (`RiemannHypothesis/PolyaKernel.lean:130`) is `Φ(u) = Σ (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{−πn²e^{2u}}`. That is
  the classical Pólya kernel `Φ_cl(v) = Σ (2π²n⁴e^{9v} − 3πn²e^{5v}) e^{−πn²e^{4v}}` evaluated at `v = u/2`.
* Substituting `u = 2v`: `H t z = 2 H^cl_{4t}(2z)`, where `H^cl_λ(z) = ∫ e^{λv²} Φ_cl(v) cos(zv) dv` is the de Bruijn–Newman flow in the
  convention of de Bruijn, Newman and Polymath 15 (de Bruijn 1950: real-rooted for `λ ≥ 1/2`; Polymath: `Λ ≤ 0.22`). Consistently,
  `H 0 = ¼·Xi_line` (`RHClose/CasimirHinge.lean:312`), where classically `H^cl_0(z) = ⅛ Ξ(z/2)`.
* **So the thesis's Λ is the classical de Bruijn–Newman constant divided by 4.** It is taken on the approximation class
  (Laguerre–Pólya), which `LambdaClass.lambda_le_lambda'` and `TransformGrowth` identify with the real-rootedness set. `Λ ≤ 1/8` is de
  Bruijn's 1950 bound `Λ ≤ 1/2`, in the thesis's time normalization. The source says so: `realRootedApprox_H_eighth`'s docstring
  reads "de Bruijn 1950 for ζ, in the tree's normalisation".
* It is not a new result. Polymath's `Λ ≤ 0.22` would read `≤ 0.055` in this normalization. Since NewmanGeneral is not ported,
  nothing about it is sealed.

## Addendum (unit 24 seal)
* **Printed axioms for the Λ audit.** These come from the thesis's own built v4.28 tree, read only (a scratch file using
  `lean_rh_final/.lake/build` and its packages). They are not from rh-lean's pin: NewmanGeneral is not ported.
  `lambdaDN_Phi`, `lambdaDN_Phi_le_eighth`, `LambdaClass.lambda'_le_eighth`, `DeBruijnStrip.realRootedApprox_H_eighth` and
  `rh_iff_lambdaDN_Phi_nonpos` each print `[propext, Classical.choice, Quot.sound]`.
* `Throat.lean` here is not sealed by unit 24. The throat is unit 25's (`RH.Thesis.Throat`, `Vendor/Nov01/Throat.lean`, bundle
  `Def_RH_Thesis_Throat_Dilate`, from `../throat/Throat.lean`), and no other file here imports it.
