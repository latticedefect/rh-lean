# hzero: Door 3's `H_zero` (Polya 1926, `H 0 z = (1/4) Xi z`) proved at the pin (2026-11-01)

`HZero.lean` (1290 lines, 0 sorry, 0 errors, one `lake env lean` run of about 4 s). Statement `RH.Door3.H_zero`, character for
character as in `door3/Door3.lean`. `#print axioms RH.Door3.H_zero` (via `lean_verify`): `[propext, Classical.choice, Quot.sound]`.
Sanity check (python, midpoint rule): `int_0^inf Phi = 0.124280 = xi(1/2)/4`, so the constant 1/4 is right.

## Proof shape
`H 0 z = int_{u>0} Phi(u) cos(z u) du = (1/2) int_R Phi(w) e^{i z w} dw` (Phi even) `= (1/2) mellinWindow Phi (1/2 + i z)`
`= (1/4) xi(1/2 + i z)` for `Im z < -1/2`; both sides entire, identity theorem (`AnalyticOnNhd.eq_of_eventuallyEq` at `z = -i`).

## Source files (read-only, new-physics thesis, v4.28) and what came from where
`/Users/tomblackburn/Developer/new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/`
* `PolyaKernelSchwartz.lean` lines 364-390 (`summable_poly4_2_mul_exp_neg_sq`) and 470-905 (psi, `jacobiTheta_I_mul_eq`, `psi_S_transform`,
  term-by-term derivatives `psiD1`/`psiD2`, `phi_eq_psiD`, the two differentiated transformation laws, `polya_even`): verbatim.
* `PolyaTransform.lean` lines 100-123 (the `w -> exp(2w)` facts), 185-570 (`mellinWindow_eq_mellin`, `polyaA`/`polyaB` Mellin transforms via
  Mathlib `hasSum_mellin_pi_mul`, `phiLog_eq_combination`, `mellin_phiLog_eq_combination`, `mellinWindow_phi_eq_half_xi_ge1`): verbatim.
* `ExplicitFormulaWindows.lean` line 348: the one-line `mellinWindow` definition (copied, the module is not imported).
* `PolyaKernel.lean`: only `Phi` (identical to Door 3's `Phi`; Door 3's copy is used).
* `door3/Door3.lean` lines 128-288, 313-376: `poly_le_exp_two_mul`, `integrableOn_gauss_dexp`, `Phi_bound`, `norm_cos_le_exp`, `norm_sin_le_exp`,
  `Fi`, `Phi_measurable`, `Fi_meas`, `Fi_bound`, `Fi'`, `Fi'_bound`, `H_differentiable'`, `H_differentiable` (verbatim, so the file compiles alone;
  these already exist in Door3.lean: delete that block, and the three defs `xiLine`/`Phi`/`H` above it, when pasting).
* New (about 110 lines, section 3): `integrableOn_Phi_exp`, `integral_Phi_exp_split` (fold the two half-lines with evenness),
  `H_zero_eq_half_integral`, `H_zero_of_im_lt`, and `H_zero`.

## Not ported (and why it matters)
`PolyaKernel.lean` (imports `ZeroSideForm`, `KappaNoncollapsing`, `FlankStep`), `PolyaKernelSchwartz.lean` smoothness/`PhiC`/two-sided decay
(imports `ZetaThetaBridge`, `SpherePacking.ModularForms.JacobiTheta`), `PolyaTransform.lean` Section 2 (complex Gamma integral, unused) and Sections 7-8
(Mellin holomorphy via near-0 decay, the identity theorem for `PolyaTransform`, `polya_isNullOnZeros`, cut identity, ground energy). The Polya identity does
NOT depend on the `weil_criterion_windows` / `scaffold_*` axioms: those sit in the later modules (`PolyaTransform`'s consumers, `LeeYangBridge`), not in the
theta/Mellin pieces above. Analytic continuation off `Re rho > 1` uses Door 3's `H_differentiable` (parametric integral, entire in `z`) instead of the thesis'
Mellin holomorphy, which is why the near-0 decay of `PhiLog` is not needed.

## Drift fixes (v4.28 -> v4.33.1 / Mathlib pin); everything else compiled unchanged
1. Namespaces: `RiemannHypothesis.PolyaKernel` -> `RH.Door3.HZero`; `Xi.xi` -> `RH.Thesis.Xi.xi` (`open RH.Thesis.Xi (xi)`); `Xi.xi_eq_completed` -> `RH.Thesis.Xi.xi_eq_completed`
   (sealed Theorems stub `Thm_RH_Thesis_Xi_xi_eq_completed`); `xi_differentiable` from `Thm_RH_Thesis_Xi_xi_differentiable`.
2. `hasDerivAt_psi_inv`: `convert hcomp using 1; ring` replaced by an explicit value equation (`hval`) and `exact hcomp`.
3. `hasDerivAt_psiRHS`: `simpa [psiRHS1] using h1.add h2` failed on an instance mismatch; now `exact h1.add h2` (definitional).
4. `phi_eq_psiD` tail: `ring` fell back to `ring_nf` with a "Try this" note; now `ring_nf`.
5. `Set.mem_setOf_eq` is deprecated in this Mathlib; `Set.mem_ofPred_eq` in the final theorem. `intervalIntegral.integral_Iic_add_Ioi` is the namespaced name.
6. Dropped dangling docstrings left by the line slicing; `set_option maxHeartbeats 4000000` kept from `PolyaTransform.lean`.
Statements are verbatim throughout.

## Checks run
`lake env lean intake/raw/plans_2026-11-01/doors/hzero/HZero.lean`: no output. `lean_verify RH.Door3.H_zero`: trio. `grep` for sorry/axiom/native_decide/#eval/unsafe/extern/
implemented_by/partial def/skipKernelTC: none. No `lake build`; nothing outside this folder written except one `LEDGER.md` line in `door3/`.
