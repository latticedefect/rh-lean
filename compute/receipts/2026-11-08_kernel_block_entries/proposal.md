# kernel_block_entries — proposal (registered 2026-11-08, before any computation)

Tom: "Start the build" (the kernel check of the level-3 block, `intake/raw/plans_2026-11-08/level_three/kernel_block/NOTES.md`).
The block `hK` (`band_port/Scalars.lean`, `pfLevel_three_of_block`) is the pencil `lam‖p‖² ≤ Q(p)` on even polynomials of degree
`< 140` on `[−a, a]`, `a = log(7/2)/2`, `T = 70`. The kernel cannot run the arb quadrature. This run checks the replacement design before
any Lean is written for it: the block rebuilt from exact moments of a piecewise-polynomial minorant `ℓ ≤ m − μ` (built only from the
sealed series `hasSum_termK`, `tail_enclosure`, geometric expansions and a cos Taylor bound), in the scaled Legendre basis, and a
rounded `LDLᵀ` + Gershgorin certificate for it. Script: `compute/sage/kernel_block/entries.py` (read end to end; mpmath at 160 digits).

## Disclosure
Nothing of this run has been computed. Seen before: the receipt `2026-11-08_thesis_band_rerun` (`lam_min_block_float = 8.825797621736294e−11`,
`μ = 0.16178332727125222…`, the thesis's form with exact `m − μ` and exact `μ`, `lam = 0`). Parameters fixed in the script:
`NHEAD = 2000`, pieces with `w/|z₀| ≤ 3/10` and breakpoints on the `1/64` grid, piece degree `30`, prime Taylor degree `2·130`,
`140` Taylor terms of `Ĉ_i`, `lam = 10⁻¹²`, `μ_lo = 0.161783327270`, assumed entry radius `10⁻²⁰`, `200`-bit factors.

## QUESTION
(1) Is `ℓ` a minorant of `m − μ` on a 4000-point grid of `(0, 70]` plus the breakpoints, with defect at most `10⁻¹¹`? (2) Is
`λ_min(Ĝ^{−1/2} B Ĝ^{−1/2}) + lam + (μ − μ_lo)` within `[−(defect_max + 10⁻¹³), +10⁻¹³]` of the receipt's `8.825797621736294e−11`?
(3) Does the rounded `LDLᵀ` + Gershgorin certificate close (all `D̃ ≥ 0`, every row's slack `≥ 0`)?

## HYPOTHESIS
H: all three yes, with `λ_min(B̂) ≈ 8.6·10⁻¹¹`.

## WHAT WOULD REFUTE IT
(1) a negative defect anywhere (the construction is not a minorant) or a defect above `10⁻¹¹`; (2) a reconstruction outside the window
(the moment route does not compute the receipt's block); (3) a failing certificate.

## Verdict rule
positive: H. negative: any refutation. inconclusive: the run does not finish, or `G'` from the Legendre coefficients is not
`diag(2/(4i+1))` (a coefficient bug, not a verdict on the design).

## Scope (what a positive does not give)
Floating (mpmath) arithmetic, not the kernel: a positive says the design closes numerically with these parameters, not that any of it is
proved. The defect is sampled, not bounded. The kernel's own enclosures (fixed-point intervals, `a` from a series, the remainders) are
not built here.

## NODES
RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff (context only; no statement edited).
