# joint_limit — the (level, weight) joint limit against the Fricke dual result: read, not run

Tom: "Yes, run it" (`LIVE_PROOF.md` §7.12 item 5), then "lets stop here and get everythin ginto the intake". Stopped
before registering: the full test needs an instrument that does not exist. Nothing computed, nothing in the DAG.

## What the record says (read 2026-11-08)
- Thesis receipts 220/221 (`intake/raw/thesis_rh/sage/220_weld_instrument.sage`, `221_weld_joint_limit.sage`, `_out/22[01]_*`)
  vary the level `p` and the window `x = p^θ` (θ = ¼, 0.4, ½), not the weight. Their reading: the mass-normalised cuspidal
  Hecke trace keeps only the identity channel at fixed window; the pole and the archimedean term can appear only when
  `x ≍ p`.
- `weight_aspect` (2026-10-24, `intake/raw/research/sage_2026-10-24/weight_aspect/RESULTS.md`): raising the weight `k` only
  raises the archimedean kernel `2 Re ψ(k/2 + iτ) + log(p/4π²)`; the target `arch108` is the weight-1 kernel
  `2 Re ψ(½ + iτ) + log(108/4π²)`, outside the pencil (`p₁ ≡ 0`).
- The same night's correction (`LIVE_PROOF.md` §7.12.10): the level's own function cancels `log p` through the Fricke dual
  window, effective conductor `108` (`RH.CMStrip.F_eq_conductor_form`). That result is for the weight-2 η row (the Gross
  vector on the three `D = −108` CM cells of a weight-2 Brandt module).

## The missing instrument
A weight-`k` η row: Brandt matrices with harmonic polynomials (quaternion theta series of weight `k`). Sage's `BrandtModule`
is weight 2 only; nothing in this repository builds them.

## A reading (not computed, not proved)
If the dual-window cancellation carries to weight `k` (conductor `108`), the joint limit's archimedean kernel differs from
`arch108` by `Δ_k(τ) = 2 Re[ψ(k/2 + iτ) − ψ(½ + iτ)]`, which does not depend on `p` and vanishes only at `k = 1`: the involution
moves the conductor term `log(q/4π²)`, the weight moves the Γ-shift `(k − 1)/2`, and they do not meet `arch108` at an integer
`k ≥ 2`. Its sign on the window spans is not known (`Re ψ(σ + iτ)` is not monotone in `σ` for large `τ`).

## The two ways to run it (neither started)
1. Analytic gap test: register the reading, compute `Δ_k` as a matrix on the 6- and 16-dim spans of
   `../../research/sage_2026-10-24/joint_weil` for `k = 2, 4, 6, 8`, its size and sign against `arch108`, and its
   `p`-independence at 5003, 20021, 50021. Assumes the dual mechanism at weight `k`; does not test it.
2. Build weight-`k` η rows and measure the level function's conductor and Γ-factor directly: the real joint limit.

## Same session, related readings (none is a result)
- The `RH.Hammer.WeilCohnElkies` certificates (`WeilMagicP x`) are, by LP duality with Krein extension and Akhiezer
  factorisation, equivalent (up to closure, strictness for finite certificates) to level-`x` Weil positivity on pole-free
  windows; the `rung_two_magic` proposal (2026-11-07) states the same duality for `RungMagic 2`. Not stated in Lean.
- Fricke / Atkin–Lehner fix the sign of a functional equation (and can force a central zero); they pair `ρ ↔ 1 − ρ` and do
  not move a zero onto the line.
