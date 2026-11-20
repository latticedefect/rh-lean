# family_upper — the family door from above, with no real-zero hypothesis (2026-11-20)

Tom: "close it.. just commit" (no sealing). `FamilyUpper.lean` (`RH.FamilyUpper`) imports the two intake files
`real_zeros/UpperLandau.lean` and `family_door/FamilyDoor.lean` as modules built into `.lake/intake_build_nov20/` by
`test.sh` (the convention of `plans_2026-11-17/ym_gap_newer/test.sh`): `sh intake/raw/plans_2026-11-20/family_upper/test.sh deps`.
No errors, no warnings; `axioms.out`: every theorem on `[propext, Classical.choice, Quot.sound]`.

* `ne_zero_of_coeff_upper`: the Riesz-type door for an entire `Z` and bounded real coefficients, bound from above, asking
  `Z(t) ≠ 0` only at real `t ≥ 1`.
* `riemannHypothesis_of_Gm_upper`: `Gm(x) ≤ C x^{1/2+ε}` for every `ε` gives RH and every `L(χᵢ)` of nonzero weight
  zero-free on `Re s > 1/2`. No hypothesis on real zeros: the outside tree's `ChebyshevGrowthImpliesZeroFree`, ours.
* `riemannHypothesis_of_one_char_upper`: one character, `Gz + 2 Re gChi(ψ) ≤ C x^{1/2+ε}`.
* `everyCharacter_of_char_upper`, `widen_core_ge_three_of_char_upper`: that bound for every nontrivial character gives
  `RH.AlpoClose.EveryCharacter` and, through the sealed `AlpoClose` door, the live path's open statement at every `n ≥ 3`.

Open input, the only one left on this route: for every nontrivial Dirichlet character `χ` and every `ε > 0`,
`Gz(x) + 2 Re gChi(χ, x) ≤ C x^{1/2+ε}` for all large `x`.
