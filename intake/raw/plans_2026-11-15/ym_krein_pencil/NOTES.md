# ym_krein_pencil — five Lean files copied from new-physics ym_gap (2026-11-15)

- **Sources.** `~/Developer/new-physics/ym_gap/YMGap/{KreinPencil,ReplicaArea,WilsonPencil,TraceDoubling,TraceConcentration}.lean`,
  uncommitted in new-physics (ym_gap's pin: Lean 4.32.0 / Mathlib `81a5d257`). Copied with `cp`.
- **Compile here.** `WilsonPencil.lean`, `TraceDoubling.lean`, `TraceConcentration.lean` (Mathlib only) compile at this
  repository's pin (Lean 4.33.1 / Mathlib `0df444a`), one file at a time with `lake env lean` (`test.sh <Module>`; compile
  `TraceDoubling` before `TraceConcentration`): no errors, no warnings (`<Module>.out`); their theorems use only
  `propext`, `Classical.choice`, `Quot.sound` (`AxiomsCheck.out`).
- **The one change.** `TraceConcentration.lean` line 1: `import YMGap.TraceDoubling` became `import TraceDoubling`
  (`TraceConcentration.pin.diff`). The other four files are byte-identical to their sources.
- **Copies only.** `KreinPencil.lean` and `ReplicaArea.lean` import ym_gap's library (`YMGap.BlockContraction`,
  `YMGap.SmearedVectors`, OpenAI's Yang–Mills construction), which is not in this repository; they do not compile here
  (`unknown module prefix 'YMGap'`).
- **Against the sealed pencil.** `T_ℓ 𝟙 = (ℓ + 1) 𝟙` while `E_ℓ Ω = Ω`, so the sealed `ramanujan` bound `2√ℓ` is ym_gap's
  `ContractsAt` off the photon at rate `2√ℓ/(ℓ + 1)` (`WilsonPencil`: the same at any `q`). `PFLevel` (the Weil form) has
  no transfer operator and is not an instance of `ContractsAt`; the open input on either side does not map to the other.

Not frozen; not in the DAG.
