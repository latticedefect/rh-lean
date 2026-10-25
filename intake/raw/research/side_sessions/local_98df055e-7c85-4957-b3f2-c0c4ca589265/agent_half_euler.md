# Agent: the ½ chain's Euler leaves (2026-10-24)

Scope: the seven Euler leaves of `OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive`. Files:
`lean/scripts/half_euler_patches.py`, `lean/OAI/Bridge/HalfEuler.lean` (true facts, imported by the copy
`HalfChain/PrincipalSignalComparison`), `lean/OAI/Bridge/HalfEulerWalls.lean` (refutations; not imported by the chain).
Nothing committed.

## Removed
- `principalSlot_differentiableAt_half`. Now proved from `HalfEuler.principalSlot_differentiableAt_strict`
  (`Re s > ½`, `Q ≥ 480`: denominators `1 − V`, `1 − D`, `1 − R` nonzero with `‖R‖ ≤ Q^{3 − 6 Re s} < 1`;
  `unramifiedClosed = residualClosed/(1 − R)` with `‖residualClosed − 1‖ ≤ 20/Q`). The statement became strict
  (`1/2 < s.re`). Its one consumer `slotRatio_continuous_line_half` now takes `½ < a`, and
  `slotResidue_bound_of_reciprocal_bound_half` passes `ha` (it had `ha : ½ < a` and passed `ha.le`).

## The other six are false as stated (Lean refutations, standard axioms)
`HalfEulerWalls.*_false`. Each is `¬ (leaf's statement)`, and an `example : False := X_false (leaf)` checks that the
refuted statement is exactly the leaf's. All the points have `Re x = ½`, `z = 1/6`, `w = 1`, so `R = A`.
- `unramifiedClosed_second_region_bound_half`, `unramifiedClosed_open_region_bound_half`: at `Q = 10⁴`, `A = −1`
  (`R = −1`), `η = 0`: `U − 1 = −q² − (1 − q)²(1 + q)/2`, so `‖U − 1‖ ≥ 1/4`, against `≤ 240 Q^{−1.7} ≤ 0.024`.
- `open_region_denominators_half`: `A = 1`, `Q = 4`: `R = 1`.
- `marked_bound_half`: `Q = 4`, `A = 19/20`, `η = 0`: `regionMarked = 95/4 > 16`.
- `principal_marked_error_bounds_half`, `region_marked_error_bounds_half`: `Q = 484`, `A = −1`, `η = 1`, `s = ½`
  (region at `w = 1`, `z = 1/6`): `‖B‖·‖P + D‖ ≥ 22·0.248`, against `28/22`.

## Why (the two walls)
1. **The slot replacement (`B·R`), independent of the Euler factor.** `HalfEulerWalls.principalSlot_add_one_eq`
   (proved, `Re s > ½`): `(slot + 1)·((1 + q) − D(1 − q) − Kq − Rq(1 + q)) = B·(R(1 − q²) − Kq) +
   (1 − q)(q − Rq(1 + q) − Kq − D(1 − q))`, with `B = η̄ Q^s`, `R = A Q^{3 − 6s}`. The `(1 − R)` cancels, but `B·R`
   is left with no extra `q` or `W`: `|slot + 1| ≈ Q^{3 − 5 Re s}`. (The task brief said the residual's `B·R` terms
   carry an extra `Q^{−1}`; for the residual that is right, but the slot's numerator has `B·R(1 − q²)`. Checked
   symbolically too.) So OpenAI's principal slot ratio → 1 only for `Re s > 3/5`, and the region slot (left z-line
   `33/200`) only for `Re s > 301/500`. The ½ chain uses these on the lines `a = β + e`, `β ∈ (½, 0.625]`.
   The slot sum's `B·R` part is `Σ_p w_p ψ(p) N(p)^{3 − 5s}` with `ψ = conj(angular)⁶ η⁵` (a Hecke character of
   infinity type 6). For `β < 3/5` making it small needs GRH-strength cancellation for `L(ψ)`. So for the descent,
   OpenAI's slot design stops at `θ ≈ 301/500`. Step B (`30001/48000`, rate `23/200 ≤ 5θ_B − 3.01`) is just above it.
2. **The global correction (motive factor).** The per-prime factor is `residualClosed/(1 − R)`, and
   `Π(1 − R)⁻¹` converges absolutely only for `Re(x + z) > 5/6`. On the ½ chain's lines (`Re x ≤ 0.626`) OpenAI's
   `globalClosedCorrection` (a `tprod`) is junk, not the Euler product. The route is step B's
   (`Bridge.DescentBGlobalCont`: `motiveL · Π residualClosed`, polynomial bounds), but at ½ the residual product
   itself needs `Re(x + z) > 2/3`, i.e. `Re x > 38/75` on `Re z ≥ 4/25`. The lines give only `> ½ + e`, and the band
   `51/100 ≤ β` is no longer in the chain (the lines agent replaced it by `betaLine`).

## True forms, proved (`HalfEuler`)
`residualClosed_bound_of_exponents` (generic: ten monomials with exponent ≤ −τ ⟹ defect ≤ 20 Q^{−τ}),
`principal_residual_bound`, `principal_correction_ne_zero_strict`, `principalSlot_differentiableAt_strict`;
on `Re x ≥ 51/100`: `coordR_band_lt_one`, `open_region_denominators_band`, `residualClosed_band_bound`
(`20 Q^{−51/50}`), `marked_bound_band` (`Q ≥ 2^20`).

## Not touched
`ramifiedSelected_bound_half` and `unramifiedSelected_bound_half` are now on the trace (exposed by the lines agent's
free-row rewiring). They are Euler-type and the lines agent has `HalfLinesSelected.lean`, so I left them alone.

## Trace after the final build (generator plus `lake build OAI.Bridge.HalfChainMotive`, 2026-10-24)
`riemannHypothesis_half_motive` has 23 sorry leaves plus the open hypothesis `NoCommonZeroAt (1/2)`
(`wiring_report.sh`, and a direct Lean trace). Six of them are mine: the ½-chain Euler leaves above, all refuted.
`principalSlot_differentiableAt_half` is gone. `lean_verify`: propext, sorryAx, Classical.choice, Quot.sound.
Because the chain depends on six statements that Lean refutes, its high side at ½ proves nothing as wired. The two
walls above are the content.
