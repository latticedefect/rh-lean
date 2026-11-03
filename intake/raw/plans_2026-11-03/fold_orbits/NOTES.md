# fold_orbits (2026-11-03) — gap-queue items 16 and 17

Tom: "the spin axes split the pairs into orbits"; "the [111] is the line but the others sit on other spin
axes in higher dimensions". File: `FoldOrbits.lean` (Mathlib only; self-contained: the fold_door base is
copied verbatim into `RH.FoldOrbits`; axioms propext, Classical.choice, Quot.sound; no sorry).
Only open object: the named Prop `LambdaGRH` (never assumed).

## Test 16 — orbit lemmas (all proved)

Setup. `ρ` a strip zero of ζ (`StripZero`: ζ ρ = 0, 0 < Re ρ < 1). `rungOrbit D ρ` = the 8 zeros of
`M_D = ζ(w)ζ(w − (S−½))` it produces: `{ρ, 1−ρ, ρ̄, 1−ρ̄}` on the first copy and the same shifted by `S − ½`
on the second. The rung symmetry is `σ_D(w) = D/2 − w` (with conjugation `c`); `σ_D` is the shift composed
with ζ's `s ↦ 1−s`, so it maps the zero set of `M_D` to itself (`rungM_rungRefl_zero`), the orbit is stable
(`rungRefl_mem_rungOrbit`, `conj_mem_rungOrbit`), and `rungOrbit D ρ = ⟨σ,c⟩ρ ∪ ⟨σ,c⟩(1−ρ)`
(`rungOrbit_eq_grp_union`: `1−ρ` is the zeta-side functional equation, not a symmetry of `M_D`).

| statement | Lean |
|---|---|
| on-axis (β = ½) orbit occupies exactly {½, S} | `orbitLines_onAxis` |
| orbit of β+iγ occupies {β, 1−β, β+S−½, S+½−β} | `re_image_rungOrbit` |
| the four lines are distinct iff β ≠ ½, D ≠ 2, D ≠ 4β, D ≠ 4(1−β) | `orbitLines_nodup_iff` |
| lines symmetric about D/4 (x ↦ D/2 − x) | `orbitLines_reflect` |
| midpoint D/4 meets the orbit iff D = 4β or D = 4(1−β) | `midpoint_mem_orbitLines_iff`, `rungOrbit_meets_midpoint_iff` |
| an on-axis orbit never meets the midpoint (D ≠ 2); a meeting orbit is off-axis | `onAxis_not_meets_midpoint`, `meets_midpoint_offAxis` |
| off-axis orbit is not inside {½, S} | `orbitLines_not_subset_of_offAxis` |
| orbit on the axes ⇔ Re ρ = ½ (every D) | `onAxes_iff` |
| "no orbit splits off the spin axes" (`NoSplit D`) ⇔ RH (every D) | `noSplit_iff_rh` |
| RungDefinite D ⇔ no orbit meets the midpoint (0 < D ≤ 5) | `rungDefinite_iff_orbitDefinite` |
| OrbitFoldStep ⇔ FoldStep | `orbitFoldStep_iff_foldStep` |
| FoldStep ⇔ NoSplit D for all D in (2, 4] | `foldStep_iff_noSplit` |
| RH ⇔ no rung of (2,4] is in `badRungs = {4β, 4(1−β)}` | `rh_iff_no_badRung`, `badRung_offAxis` |

Reading. The two pairs of lines of an off-axis orbit, (β, 1−β) and (β+S−½, S+½−β), cross exactly at D/4
when D = 4β (or 4(1−β)). So the bad rungs are the points `4β`, `4(1−β)` for β a real part of a zero; the
fold step, orbitwise, says none of them is approached from below with clean ground above; "no orbit splits
off the axes" is the same statement as RH (`NoSplit` is D-independent). Nothing new is proved about
RH itself: the equivalences re-express the open step.

## Test 17 — the three axes (Lean part; the L(Δ, 6+it) receipt is not done)

At rung D the lattice theta has weight k = D/2.

| axis | line | what lives there |
|---|---|---|
| photon line | Re = ½ | ζ's zeros (first copy of `M_D`) |
| spin axis | Re = S = (D−1)/2 | ζ's copy (second copy) |
| matter axis | Re = D/4 = k/2 | critical line of a weight-k cusp form |

Proved for all D: `threeAxes_order` (½ < D/4 < S for D > 2), `threeAxes_equidistant`
(S − D/4 = D/4 − ½), `threeAxes_merge_iff` / `threeAxes_distinct` (all three coincide iff D = 2),
`cuspReflection_eq_rungRefl` (the cusp functional equation `s ↦ k − s` IS `σ_{2k}`), `rungRefl_fixed_iff`
(σ fixes a line iff it is D/4), `onAxis_moved` (σ swaps ½ ↔ S, so the Eisenstein zero lines are swapped,
not fixed).

Mathlib DOES have L-functions of modular forms (`Mathlib/NumberTheory/ModularForms/LFunction.lean`:
`ModularForm.Λ`, `ModularForm.L`, the abstract `WeakFEPair` machinery), but not the level-one functional
equation in closed form; it is proved here from `WeakFEPair.functional_equation`:
* `levelOne_funcEq`: for `f : CuspForm 𝒮ℒ k`, `Λ(k − s) = i^k Λ(s)`.
* `levelOne_Λ_zero_iff`, `levelOne_L_zero_iff` (0 < Re s), `levelOne_L_zero_symm`: zeros of `L(f,·)` in
  0 < Re s < k are σ_{2k}-symmetric.
* `discriminant_funcEq`: Δ (`CuspForm.discriminant`, weight 12 = D/2, D = 24): `Λ(12 − s) = Λ(s)`;
  `discriminant_axes`: σ_24 = 12 − s, midpoint 6, S = 23/2.
* `LambdaGRH` (named Prop, open): all zeros of `Λ(f,·)` on Re = k/2. `lambdaGRH_fixed`: then each zero is
  σ-fixed as to its line. Not claimed for non-eigenforms (false in general).

Eisenstein side: Mathlib has no `L(E_k, s) = ζ(s)ζ(s−k+1)`. Proved here: `eis_dirichlet`
(`Σ σ_m(n) n^{-w} = ζ(w) ζ(w − m)`, Re w > m+1) and `rungM_eq_LSeries_sigma`
(`M_{2k}(w) = Σ σ_{k−1}(n) n^{-w}`, Re w > k): the rung function IS the Dirichlet series of the weight-k
Eisenstein coefficients. Not formalised: that these are the q-expansion coefficients of Mathlib's `E_k`
(only the q-series identity `tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow` exists), nor the completed
Eisenstein functional equation.

## Not done
* The receipt of test 17 (L(Δ, 6 + it) zeros on the midpoint at D = 24 in our normalisation): numerics,
  not Lean.
* Nothing here moves RH: every equivalence is to RH or to FoldStep.
