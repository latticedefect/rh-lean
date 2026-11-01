# riemannroch LEDGER (2026-11-01)

Tom: "the hodge index is right there", "okay solve it, mine what we have and openai and connection".

## Files (this folder; untracked, nothing committed, no branch switched)

**`RiemannRoch.lean`**
- 525 lines, namespace `RH.RiemannRochAttack`. No holes, 0 errors, 0 warnings.
- Compile with `lake env lean intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean`.
- Imports: `Mathlib`; the sealed `Theorems.Thm_RH_Hub_{leaf_iff_photonFree, leaf_iff_mathlibRH, leaf_iff_stability}`,
  `Theorems.Thm_RH_Stitch_B2_photonFree_le_two` and `Theorems.Thm_RH_ConnectWeil_weilForm_combo_all`; and the vendored
  `Vendor.Nov01.Polya` (`psi`, `psi_S_transform`) and `Vendor.Nov01.ConnectWeil` (`isWindow_combo`, `poleMoment_combo'`).
- §0 copies `WeilRR`, `isWindow_neg`, `poleMoment_neg`, `physical_of_weilRR` and `rh_of_weilRR` verbatim from
  `paths/WeilRiemannRoch.lean` @ 97f3f2dd (intake files are not modules).

**`RR_NOTES.md`**: the structural check, the repaired statement, OpenAI's mechanism and the dictionary, the natural
classes and the obstruction, Riemann–Roch on `Spec ℤ`, the exact remaining statement, and the verdict.

**`LEDGER.md`**: this file.

## Sources read (read-only)
- `new-physics/openai-math/lean/OAI/AlgebraicGeometry/Seshadri/Intersection/`: `PositiveSquareEffectivity`,
  `SurfacePositiveSquare`, `GeneralSurfaceEuler`, `QuadraticSequence` and `EffectiveDegree` (statement).
- `Cohomology/GeneralSurfaceH2` (`power_H2_linear_bound`).
- rh-lean: `paths/WeilRiemannRoch.lean`, `hodge/Hodge.lean`, `hodge/HODGE_NOTES.md`,
  `Definitions/Def_RH_Thesis_WeilForm.lean`, `Def_RH_ConnectWeil.lean`, `Def_RH_Thesis_PhotonFree.lean`,
  `Vendor/Nov01/Polya.lean` (theta part), `Vendor/Nov01/ConnectWeil.lean` (`combo` lemmas), and the
  `ruelle/` and `counting/` notes.

Nothing was copied from OpenAI. `eventually_h0_pos` re-proves the shape of their integer argument.

## Axioms (scratch `#print axioms` on a temporary copy, as printed; all 32 identical)
`'RH.RiemannRochAttack.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]` for:

`rr_vacuous_of_rh`, `weilRR_of_rh_any`, `rr_bot_iff`, `rr_any_eff_iff_rh`, `exists_weilRR_iff_rh`,
`physical_of_weilRRQ`, `rh_of_weilRRQ`, `posCone_subset_eff`, `nonempty_weilRRQ_iff_pfAt`, `weilRRQ_le_two`,
`weilRRQ_iff_rh`, `euler_effectivity`, `eventually_h0_pos`, `serre_duality_window`, `chiW_eq`, `weilForm_smul`,
`chiW_smul`, `weilRRQ_of_h1_nonneg`, `h1_nonneg_iff_rh`, `eff_pole_nonneg`, `poleMoment_autocorr`,
`poleMoment_autocorr_even`, `eff_pole_auto`, `not_rr_of_witness`, `not_rr_nonneg_of_witness`, `photon_mem_posCone`,
`photon_eff`, `not_rr_nonneg_of_photon_signChange`, `thetaR_S`, `arakelov_rr`, `h0Ar_nonneg`, `deg_le_h0Ar`.

On an earlier pass, `weilRRQ_of_pfAt` and `WeilRRQ.toWeilRR` printed the same three axioms.

## Process
- No `lake build`. Every compile was a single `lake env lean`, one at a time, about 4 s each.
- Free memory stayed above 6.5 GB.
- The forbidden-pattern words (`sorry`, `axiom`, `native_decide`, `#eval`, `unsafe`, `extern`, `implemented_by`,
  `partial def`) do not occur in `RiemannRoch.lean`.
- **Deviation:** the `#print axioms` checks ran on a temporary copy, `RRcheck.lean`, in the session scratchpad (outside
  the repo). It was deleted afterwards.

## Verdict in one line
**No unconditional progress toward RH. The Riemann–Roch effectivity for windows is RH again, and the file proves it.**
- As stated (`B = −W`), it is vacuous under RH, for any `Eff`.
- In the Hodge-correct form (`B = −Q`) it is equivalent, support by support, to photon-free positivity. That is proved
  for `x ≤ 2` and open beyond.
- OpenAI's mechanism transfers verbatim, except for `h¹ ≥ 0`. For windows that step is Weil positivity, which is RH.
- Natural closed effective classes cannot satisfy `rr` at all.
