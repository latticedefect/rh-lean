# fold_step — notes (2026-11-08)

Tom: "chas it all the way prove its the fundmntal objct", then "Yes, attack FoldStep".
`FoldStep.lean`: 19 theorems, no `sorry`, every one on `[propext, Classical.choice, Quot.sound]`; intake, not built.

* **What `FoldStep` is, one rung at a time.** The sealed `RH.FoldOrbits.FoldStep` (sealed-equivalent to RH, `foldStep_iff_rh`) is
  `FoldStepAt D` at every rung `2 < D ≤ 4` (`foldStep_iff_forall_at`, by definition). Rung `D`'s corner line is `Re w = D/4`, and
  for `½ ≤ θ` the rungs `(4θ, 4]` are all definite iff `ζ` is zero-free on `Re s > θ` (`rungs_definite_iff_zeroFree`; the mirror
  factor `ζ(1 − D/4 + it)` is handled by `s ↦ 1 − s` on strip zeros and by the sealed `zeta_ne_zero_of_re_nonpos` at `D = 4`).
  So `FoldStepAt D` says: a zero-free half-plane `Re s > D/4` widens to a strictly larger one (`foldStepAt_iff_abscissa`), and
  RH says the zero-free abscissa never stops above `½` (`foldStep_iff_abscissa`, `rh_iff_abscissa`). In Kerr terms, the corner of
  every rung hotter than the stopping rung is clean, and the cooling never stalls before extremal.
* **The first step down from the photon rung is the quasi-Riemann hypothesis.** `FoldStepAt 4` iff `ζ` is zero-free on some
  `Re s > θ`, `θ < 1` (`foldStepAt_four_iff_quasiRH`). Mathlib at the pin has only `θ = 1` (`riemannZeta_ne_zero_of_one_le_re`).
  The sealed `sevenEighths` nodes take `ζ s ≠ 0` for `7/8 < Re s` as a hypothesis (`hzf`); under it the rungs `(7/2, 4]` are
  definite and the first step holds (`rungs_definite_of_sevenEighths`, `foldStepAt_four_of_sevenEighths`). That hypothesis is
  OpenAI's theorem (`openai/math`, Lean 4.34.1; recorded in `new-physics/thesis_final/16_riemann_hypothesis/OPENAI_QUASI_RH_GAP_2026-10-19.md`),
  which is not on this toolchain and not in the DAG.
* **At every finite height the step is free.** Mathlib's `IsCompact.inter_riemannZetaZeros_finite`: a compact set holds finitely
  many zeros of `ζ`. So up to height `T` only finitely many rungs in `(2, 4]` fail (`badRungsUpTo_finite`), each rung is isolated
  (`isolated_upTo`), and the step from rung `D` down to an interval `(D − ε, D]` holds up to height `T` iff rung `D` itself does,
  with no use of the rungs above (`foldStep_upTo_iff`). From the photon rung: for every `T` some `ε` (`foldStepAt_four_upTo`).
* **The open content is the order of two quantifiers.** `FoldStepAt 4` iff one `ε` serves every height
  (`foldStepAt_four_iff_uniform`); what is proved is `∀ T, ∃ ε`. The classical zero-free region (de la Vallée-Poussin,
  `σ > 1 − c/log|t|`, not in Mathlib at the pin) has width going to `0` with the height, so it gives `∀ T, ∃ ε` and not `∃ ε, ∀ T`.
* **What this says about `FoldStep` as a route.** At bounded height the hypothesis "every rung above `D` is definite" carries no
  information about rung `D` (`foldStep_upTo_iff` does not use it). So the downward step has no local mechanism to exploit:
  the step at `D` is the absence of zeros on `Re s = D/4` together with a uniform gap below it. Even its first instance, at the
  photon rung, is the quasi-Riemann hypothesis. Nothing here proves a rung below `4` definite.
