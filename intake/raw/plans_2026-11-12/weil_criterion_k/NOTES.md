# `WeilCriterionK`: the ℚ(i) route's Weil criterion, reduced to the explicit formula of `L(·, χ₋₄)`

Coordinator task 2026-11-12: prove the hypothesis `RH.QiChain.WeilCriterionK` of the `ℚ(i)` route
(`../../plans_2026-11-11/qi_chain/QiChain.lean`), or as much of its chain as can honestly be done, and say exactly what is
left.

## The answer

- **No GRH for `χ₋₄` is needed.** The thesis's window argument for `ζ` (the sealed `exists_photonFree_window_neg`) runs on
  the zeros of `ξ` and the zeros of `L(·, χ₋₄)` together. The annihilator dressing can kill any finite set of points, so the
  band zeros of `L(·, χ₋₄)` near the height of `ρ₀` are annihilated whatever their real parts. Zeros of `L(·, χ₋₄)` on the
  four-point orbit of `ρ₀` (should `ρ₀` also be one) carry the same `Re Z_G(ρ₀) < 0` as `ρ₀` and only add negative terms.
  The far zeros are bounded by the same resonance-suppressed envelope `farConst a · m_ρ/‖ρ‖²`, which reads only
  `0 < Re ρ < 1`. In the Lean no statement places a zero of `L(·, χ₋₄)` inside the strip.
- **`WeilCriterionK` is proved from one stated hypothesis, `RH.WCK.ExplicitFormulaChi`**: the Weil explicit formula of
  `Λ(s, χ₋₄)` in the thesis normalisation, over its zeros counted by `analyticOrderNatAt`, plus the summability of
  `m_ρ/‖ρ‖²`. It is not in Lean anywhere (Mathlib has `completedLFunction`, its functional equation for primitive characters,
  and nonvanishing on `Re ≥ 1`, but no Hadamard product, zero counting or explicit formula for Dirichlet `L`-functions). It is
  the `L(·, χ₋₄)` twin of the thesis's `Assembly.explicit_formula_windows_weighted` (for `ζ`) and does not constrain where
  the zeros lie in the strip.
- `WeilCriterionK` itself, without `ExplicitFormulaChi`, is **not** proved here.

### The remaining gap, as a Lean statement (`ChiZeroFamily.lean`)

```lean
def LZeros : Type := {u : ℂ // DirichletCharacter.completedLFunction chiC u = 0}
def lDivisor (u : ℂ) : ℕ := analyticOrderNatAt (DirichletCharacter.completedLFunction chiC) u
def ExplicitFormulaChi : Prop :=
  Summable (fun u : LZeros => (lDivisor u.val : ℝ) / ‖u.val‖ ^ 2) ∧
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    Summable (fun u : LZeros => (lDivisor u.val : ℝ) * (zeroTransformK g u.val).re) ∧
    weilFormChi x g = ∑' u : LZeros, (lDivisor u.val : ℝ) * (zeroTransformK g u.val).re
```

with `zeroTransformK g ρ = ∫ A_g(w) e^{(ρ−½)w} dw` (the thesis's `zeroTransform`, `rfl`) and `weilFormChi` from
`RH.Plans.DedekindGaussian` (archimedean kernel `archKernelChi = Re ψ(¾ + iτ/2) + log 4 − log π`, twisted comb, no pole
term). The window argument uses less: any `ChiZeroFamily` (points of `0 < Re < 1` with multiplicities, `m/‖ρ‖²` summable,
`weilFormChi x g = Σ m Re Z_g(ρ)` absolutely) suffices.

Size of the gap, measured on the `ζ` twin in the thesis (`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/`):
`Hadamard` 3144 lines (order-one growth, zero counting, the Hadamard product and `ξ'/ξ` as a sum over zeros),
`GuinandWeil` 933, `ZeroSideSwap` 1330, `RightLineComb` 207, `PoleTerms` 400, `LineShift` 136, `Assembly` 1727. For
`Λ(s, χ₋₄) = Γℝ(s + 1) · 4^{s/2} · L(s, χ₋₄)` (up to Mathlib's normalisation): the growth bound from the Hurwitz-zeta
representation, the same Hadamard/zero-counting chain, the line shift with `Γℝ(s + 1)`, the twisted right-line comb
(Mathlib's `LSeries_twist_vonMangoldt_eq` on `Re > 1`), and no pole terms.

## What it builds on (read in Lean before writing)

- Intake `RH.Plans.DedekindGaussian` (`weilFormChi`, `weilFormK = weilForm + weilFormChi`, `PFLevelK`, `chiC`) and
  `RH.QiChain.WeilCriterionK` (its definition).
- The thesis chain of the sealed `RH.Thesis.PhotonFree.exists_photonFree_window_neg`, read end to end in its sources:
  `Assembly.explicit_formula_windows_weighted` (`weilForm x g = Σ_{ρ : XiZeros} m_ρ Re Z_g(ρ)`),
  `ZoneTwoTaper.weilForm_neg_of_annihilated_near_of_dominated_far`, `exists_window_weilForm_neg_taper(_dressed)`,
  `far_key_bound`, `far_term_le`, `tendsto_farConst`, `eventually_taper_margin`, `AnnihilatorTail.annihilatorPolyBound_sq_le`,
  `AnnihilatorAssembly.rootListR`, `annPoly_rootListR_ne_zero`, `exists_phantom_root`,
  `PhotonFree.poleMoment_annihilatorOp_eq_zero`, and the orbit identities `zeroTransform_re_eq_of_conj`,
  `zeroTransform_re_eq_of_reflect`, `zeroTransform_orbit_partner_re_eq`.
- These helpers are `private` in the sealed `Solutions/S_RH_Thesis_PhotonFree_exists_photonFree_window_neg.lean`, so
  `WeilCriterionK.lean` imports the thesis modules `RiemannHypothesis.*`, `RHWindow.PhotonFree` from the unit-11 Gate-A layout
  committed as `intake/raw/plans_2026-11-12/thesis_unit11_layout/` (the committed thesis copies plus their recorded patches, checked byte for byte there) and compiled at
  the pin by its `build.sh` into `.lake/intake_thesis/` (gitignored), where they are public. The equalities between the two namings are `rfl`
  (`zeroTransformK_eq`, `weilFormK_eq`; windows by their three fields).
- Mathlib (pin): `DirichletCharacter.completedLFunction`, `IsPrimitive.completedLFunction_one_sub`,
  `LFunction_eq_completed_div_gammaFactor`, `LFunction_ne_zero_of_one_le_re`, the conductor API.

## Build

- `build.sh` compiles `ChiZeroFamily.lean` into `.lake/intake_build_wck/ChiZeroFamily.olean` (gitignored).
- `test.sh <File>` compiles a file of this folder at the pin with `LEAN_PATH` `+ .lake/intake_build` (the intake modules) `+
  .lake/intake_build_wck` `+ .lake/intake_thesis` (the thesis modules, `intake/raw/plans_2026-11-12/thesis_unit11_layout/build.sh`), writing `<File>.out`. On the map: rows `ChiZeroFamily`,
  `WeilCriterionKBody`, `WeilCriterionK` (search `thesis`) of `scripts/intake_modules.tsv`.
- **Import clash.** `QiChain`'s imports carry `Vendor/Nov08/Lvl3WeilForm`, which declares the thesis names
  `RiemannHypothesis.primeComb`, … of `RiemannHypothesis.WeilForm`; the two cannot be imported together (`import
  Vendor.Nov08.Lvl3WeilForm failed, environment already contains 'RiemannHypothesis.primeComb'`). So `WeilCriterionK.lean`
  states the body of `WeilCriterionK` verbatim and proves the door itself; `WeilCriterionKBody.lean` (imports `QiChain`, not
  the thesis) proves `RH.QiChain.WeilCriterionK ↔ <that body>` by `Iff.rfl`. A file applying both needs the thesis helpers
  under other names (as the pipeline's generated Solutions do: namespaces renamed, helpers `private`).

## What the files prove

All compiled at the pin; every axiom line is `[propext, Classical.choice, Quot.sound]`.

`ChiZeroFamily.lean` (`ChiZeroFamily.out`: no errors, no warnings, 7 axiom lines). Namespace `RH.WCK`.

| statement | what it says |
|---|---|
| `zeroTransformK` | `Z_g(ρ) = ∫ A_g(w) e^{(ρ−½)w} dw` |
| `ChiZeroFamily` | a zero family for `weilFormChi` (strip, multiplicities, `Σ m/‖ρ‖² < ∞`, `weilFormChi = Σ m Re Z_g`) |
| `LZeros`, `lDivisor`, **`ExplicitFormulaChi`** | the zeros of `Λ(·, χ₋₄)`, their multiplicities, the explicit formula (the gap) |
| `chiC_ne_one`, `dirichletCharacter_two_eq_one`, **`chiC_isPrimitive`** | `χ₋₄ ≠ 1`; every character mod 2 is trivial; `χ₋₄` is primitive (conductor 4) |
| `completedLFunction_ne_zero_of_one_le_re` | `Λ(s, χ) ≠ 0` for `Re s ≥ 1`, `χ ≠ 1` mod 4 |
| **`lZero_re_lt_one`**, **`lZero_re_pos`** | every zero of `Λ(·, χ₋₄)` has `0 < Re ρ < 1` (functional equation; root number `≠ 0` read off the equation at `s = −1`) |
| `chiZeroFamily_of_explicitFormulaChi` | `ExplicitFormulaChi` gives a `ChiZeroFamily` |

`WeilCriterionK.lean` (`WeilCriterionK.out`: no errors; three `push_neg` deprecation warnings; 14 axiom lines). Namespace
`RH.WCK`.

| statement | what it says |
|---|---|
| `zeroTransformK_eq`, `isWindow_of_thesis`, `thesis_of_isWindow`, `weilFormK_eq` | the sealed and thesis namings agree |
| `shift_sq_lt_quarter_of_strip`, `abs_shift_le_of_strip`, `norm_sq_le_of_strip`, `norm_sq_pos_of_strip`, `norm_add_one_sq_le_of_strip` | elementary bounds on `0 < Re ρ < 1` |
| `annihilatorPolyBound_sq_le_of_strip`, **`far_key_bound_of_strip`**, **`far_term_le_of_strip`** | the thesis's far bound at any point of the open strip: `|m Re Z_G(ρ)| ≤ farConst a · m/‖ρ‖²` |
| `orbit4`, `zeroTransform_re_eq_of_mem_orbit4`, `shift_sq_sub_ne_zero`, `shift_sq_sub_conj_ne_zero` | `Re Z_G` is constant on `{ρ₀, 1 − ρ₀, ρ̄₀, 1 − ρ̄₀}`; off it neither quartic factor vanishes at `ρ₀` |
| `finite_nearZ`, `nearSetChi`, `rootListChi`, `mem_rootListChi`, `annPoly_rootListChi_ne_zero`, `annPoly_append` | the band zeros of a family (positive multiplicity, outside the orbit) are finitely many; their root list keeps the dressing nonzero at `ρ₀` |
| **`weilFormK_neg_of_annihilated_near_of_dominated_far`** | the sign argument over both zero sets |
| `far_of_not_near` | off the band, the detuned frequency stays `≥ 7/8` away |
| **`exists_window_weilFormK_neg_taper_dressed`** | the dressed taper window makes `weilForm + weilFormChi < 0` |
| **`exists_photonFree_windowK_neg`** | for any `ChiZeroFamily`: an off-line zero of `ξ` gives a window with `poleMoment = 0` and `weilForm + weilFormChi < 0` |
| **`weilCriterionK_of_chiZeroFamily`**, **`weilCriterionK_of_explicitFormulaChi`** | the body of `WeilCriterionK`, from a family and from `ExplicitFormulaChi` |
| **`riemannHypothesis_of_pfLevelK_of_explicitFormulaChi`** | `ExplicitFormulaChi` and `PFLevelK x` for every `x > 1` give Mathlib's `RiemannHypothesis` |

`WeilCriterionKBody.lean` (`WeilCriterionKBody.out`: no errors, no warnings, 1 axiom line): `weilCriterionK_iff`
(`RH.QiChain.WeilCriterionK ↔` the conclusion of `weilCriterionK_of_explicitFormulaChi`, `Iff.rfl`).

## The route's inputs after this folder

1. **`ExplicitFormulaChi`** (replaces `WeilCriterionK`): the explicit formula of `L(·, χ₋₄)` with `Σ m/‖ρ‖² < ∞`. Classical,
   GRH-free, unbuilt; the large piece is the Hadamard/zero-counting chain for `Λ(·, χ₋₄)`.
2. **`PFLevelK n`** for the levels not yet certified (unchanged by this folder).

Not frozen.
