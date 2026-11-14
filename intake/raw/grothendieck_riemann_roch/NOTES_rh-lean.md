# grothendieck_riemann_roch — read against rh-lean (2026-11-14)

Tom: sent `https://github.com/grothendiecklabs/grothendieck-riemann-roch`; "YOU CAN PORT IT.. it will work"; "why not READ and
compare and see how useful it would be"; "WHY are we looking at it".

**Copy.** grothendiecklabs/grothendieck-riemann-roch @ 2287b558a9c535ed2247e27577508cb67f2dfc72 (2026-11-13), `git clone --depth 1`,
`.git` removed; 36 files, `GRR/*.lean` 9,232 lines; Apache-2.0. Lean 4.35.0, Mathlib 56a005855ea1, requires AxiomMath/Stacks @
c496df0. Nothing here is built or checked at our pin; its own claim is no `sorry`, standard axioms. Its scripts were not run.

**What it proves** (`GRR/Theorem.lean`): `GRR.grothendieck_riemann_roch` (projective `f : X ⟶ Y`, `X`, `Y` smooth, separated, finite
type over a field: `f_*((ch α · td T_X) ∩ [X]) = (ch(f_! α) · td T_Y) ∩ [Y]` in `CH_* ⊗ ℚ`), `GRR.hirzebruch_riemann_roch`
(`∫_X ch α · td T_X = χ(X, α)`), `GRR.closedImmersionFormula` (Riemann–Roch without tangent bundles), by Fulton ch. 15
(deformation to the normal cone, Koszul, projective bundles).

**Why it bears on the proof.** Weil's proof of RH for a curve is a Riemann–Roch argument on `C × C`: Riemann–Roch gives sections of
`nD` when `D² > 0`, sections give the Hodge index theorem, the Hodge index theorem gives Castelnuovo–Severi, and that is the
positivity of the Weil form. The DAG already has that argument sealed with Riemann–Roch as a hypothesis:
* `RH.RiemannRochAttack.eventually_h0_pos`: `2χ(nD) = n(n−1)q + 2nl + 2c`, `q > 0`, `h¹ ≥ 0`, `h² ≤ B + Cn` ⇒ `h⁰(nD) > 0`
  eventually. Hirzebruch–Riemann–Roch on a surface is exactly its hypothesis `hχ`.
* `RH.WeilCS.castelnuovo_severi`: from `HodgeHyp B (f₁ + f₂)`, `B D D ≤ 2 (B D f₁)(B D f₂)`. The Weil form has this shape:
  `2 M₊ M₋ − D²` with the two pole moments as `D·f₁`, `D·f₂`.
* `RH.RiemannRochAttack.exists_weilRR_iff_rh`, `rr_any_eff_iff_rh`, `h1_nonneg_iff_rh`: for `ζ`, with `h⁰ = (∫ g e^{−w/2})²`,
  `h² = (∫ g e^{w/2})²`, `h¹ = weilForm`.

**Exact matches** (identities, not analogies):
* The Todd series is our archimedean weight. `GRR.toddSeries = x/(1 − e^{−x})`; the intake `RH.ConnesVSQuad.levyW u =
  2 e^{−u/2}/(1 − e^{−2u})`, so `levyW y = e^{−y/2} · td(2y)/y`. With Binet, `ψ(s) − log s = −∫₀^∞ (td(t) − 1) e^{−st} dt/t`.
  So the archimedean term of the Weil form is a Todd-class term, and the form reads as a Riemann–Roch Euler characteristic:
  poles as `H⁰`, `H²`; primes as fixed points; the archimedean term as the Todd class at the real place.
* In the curve case the diagonal's self-intersection `2 − 2g` (the tangent bundle, `closedImmersionFormula`) is the term the
  archimedean one stands for.

**Where it stops for `ζ`.** The argument needs `h⁰(nD)` to be a count of sections: a positive integer gives an effective divisor,
which has positive degree. In our dictionary `h⁰` is a square and everything scales as `n²`, so there is no growth and the
argument is circular (`rr_any_eff_iff_rh`). What is missing is a space of sections attached to a window: Riemann–Roch on the
square of Spec ℤ. Candidates in the record, not tried: the untouched variants of `h⁰` in the 2026-11-08 entry (adelic theta sums
with `p`-adic coset data; the shift-invariant functional on the prime circles), Connes–Consani's Riemann–Roch over `𝕊`.

**The port, measured.** The proof's closure in Stacks is 15,245 modules, 4.67 million lines (Stacks @ c496df0 fetched to the
ignored `.lake/stacks_c496df0/`, 1.3 GB, 64,215 files). Probe at our pin, no version change: of 240 bottom-layer modules 179
compile untouched, 61 fail (proof breakages and Mathlib modules that do not exist at our pin). `GRR/ToddSeries.lean` (Mathlib
only) has 10 errors at our pin. No module of `GRR/` compiles here yet.
