# ym_gap_wick: BisectorWick and GoldenDescent, saved with their closure (2026-12-14)

Tom, 14 Dec 2026, asked to save them ("we do a ton of sstuff in scratch but I worried that its been left out", "what about the
last few days", "Yes, save them").

## Why these files

`BisectorWick.lean` and `GoldenDescent.lean` are Tom's ym_gap work of 24 Nov 2026:
- "its the mass gap between the 111 and the wick";
- "yeah but the angle is the same and you can prove it bringing it down".

On 13 Dec 2026 the phase-independence session copied them into its session scratchpad
(`/private/tmp/claude-501/s/461165486733/scratchpad/ymgap/`, byte-identical to `YMGap/` in this folder). Nothing of them
was in rh-lean then. The tree's version of
the golden Wick pair is `Vendor/Whole/Dec13/PhaseIndependence/GoldenWick.lean`.

## Source

- **Repository:** `latticedefect/ym_gap` (public), commit `8fa511155136e1e2cd129017b471cc118f84acd0` (master on
  14 Dec 2026). Fetched raw through the GitHub API; the files are unchanged.
- **Scratch copies:** both scratchpad copies are byte-identical to the files at this commit. So the work was never
  only in scratch; it is committed in ym_gap.
- **The folder:** `YMGap/` holds the two files and their whole `YMGap` import closure at that commit: 306 files,
  6.8 MB. It includes `DiagonalBisector`, `WickAngle`, `GoldenArithmetic` and `IcosianTower`. Older copies of the
  last two are in `plans_2026-11-17/ym_gap_newer` and `plans_2026-11-21/icosian_tower`.
- **Not the same as `intake/raw/yangmills_ym`:** that is OpenAI's Yang–Mills submission, a different project. It
  shares none of these files.

## State

- **Toolchain:** ym_gap is on Lean v4.32.0 and Mathlib `81a5d257c8e4`. The tree is on v4.33.1 and `0df444a`.
  Nothing here is built at the tree's pin yet.
- **Not ready to move as is:** 15 files of the closure contain `sorry` (BlockRoute.lean ClassClock.lean CubeGap.lean FoldTerminal.lean IcosianTower.lean IcosianBaseChange.lean MassGap.lean OpeningTraceWilson.lean MixedToSelected.lean OddFromEven.lean ReferenceLevel.lean SpinWilson.lean ThreeMirrors.lean TimeDefectRoute.lean TwoComponent.lean ). Before any of it moves into the
  tree, the closure of the four files actually wanted (BisectorWick, GoldenDescent, DiagonalBisector, WickAngle)
  has to be checked file by file: it must be free of `sorry` and compile at the pin.
