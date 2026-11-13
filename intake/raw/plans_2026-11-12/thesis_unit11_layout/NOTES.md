# The thesis modules as unit 11 laid them out (a library for intake files)

Tom 2026-11-12: "fixt this: eft off the map for now: weil_criterion_k (it depends on an uncommitted build directory)", "so commit it".

`plans_2026-11-12/weil_criterion_k/WeilCriterionK.lean` imports `RHWindow.PhotonFree` and opens `RiemannHypothesis.*` namespaces:
the thesis's window argument (`exists_photonFree_window_neg` and its helpers) under its own names, with its helpers public. The
sealed copies (`RH.Thesis.*`, `Solutions/S_RH_Thesis_PhotonFree_exists_photonFree_window_neg.lean`) make those helpers `private`,
so the intake file cannot use them. Until now these modules existed only in `.lake/unit11/w2/src` (gitignored), the layout unit 11
compiled at Gate A. This folder is that layout, committed: `RiemannHypothesis/` (50 files), `RHWindow/` (3 files), `order.txt` (the
dependency order). `build.sh` compiles them at the pin into `.lake/intake_thesis/` (gitignored); 53 of 53 compile, about one minute.

## What each file is (checked by replaying the records, byte for byte)

* 35 files are byte copies of `intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/<M>.lean`.
* 15 files are those copies with the source patches recorded per module in `scripts/pipeline/units/unit11.json` (`source_patches`):
  `Xi` (3), `ArchKernel` (4), `ArchIntegrability` (6), `ExplicitFormulaWindows` (9), `Annihilator` (2), `Hadamard` (12),
  `ExplicitFormula` (4), `GuinandWeil` (3), `ZeroSideSwap` (6), `PoleTerms` (1), `Assembly` (1), `KnifeT2` (1), `KnifeT34` (1): drift
  repairs at the pin, proof only; `ZoneTwoTaper` (1): the added theorem `exists_window_weilForm_neg_taper_dressed` (Tom 2026-10-31,
  the photon-free batch); `AnnihilatorAssembly` (1).
* `RHWindow/Attempt.lean`, `RHWindow/Krein.lean`: lines 4–41 and 6–71 of `intake/raw/plans_2026-10-30/window_doors/Attempt.lean`,
  `Krein.lean`, after the recorded preamble (`namespace RH.Window`), with the recorded patches.
* `RHWindow/PhotonFree.lean`: lines 129–218 of `intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean` after the
  recorded preamble.

46 of the 53 files are also byte copies in `intake/raw/scratch_2026-11-05/work_swing/src/`, an earlier layout of the same closure;
there `Xi`, `Hadamard`, `ZoneTwoTaper` and `AnnihilatorAssembly` differ from these, and the three `RHWindow` modules are not laid
out.

## What is in it that is not proved

The thesis tree as committed carries one project axiom and one `sorry`, and the layout keeps both:
* `RiemannHypothesis.weil_criterion_windows` (`WeilForm.lean`), an `axiom`: the thesis's citation of Weil's criterion on windows.
* `RiemannHypothesis.explicit_formula_windows_weighted` (`ExplicitFormula.lean`), proved by `sorry`: a stale copy of the theorem
  `Assembly` proves.

Neither reaches `weil_criterion_k`: every theorem of `ChiZeroFamily`, `WeilCriterionK` and `WeilCriterionKBody` prints
`[propext, Classical.choice, Quot.sound]`. These modules are not rows of `scripts/intake_modules.tsv`, so they are not on the map
(their statements are on it already, sealed, as `RH.Thesis.*`); the rows that import them are marked `thesis` there, which puts
`.lake/intake_thesis/` on their search path.
