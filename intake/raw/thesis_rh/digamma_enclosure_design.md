# The digamma enclosure design — qmin ladder into the kernel (PROPOSED)

Date: 2026-07-02 (late). Status: PROPOSALS; nothing applied. Source:
propose-only agent over Mathlib + the package's certified-numerics pattern;
full report in the session task output. This is D11's one R&D item, designed.

## Inventory verdict (first-hand greps)

Mathlib's Complex.digamma: 63 lines — definition, values at 0/1/½, the
recurrence, meromorphicity; the file's own TODO flags the missing integral
representation. No polygamma, no asymptotics, no Binet (zero real hits), no
Robbins/Stirling correction terms (Mathlib's own docstring says "not yet
formalised"). USABLE assets: the recurrence (the shift lemma is a 5-line
induction), Complex.integral_cpow_mul_exp_neg_mul_Ioi (the term-by-term
Gamma integral — exactly what the truncation needs), riemannZeta_two_mul_nat
(|B_2k|/(2k)! = 2ζ(2k)/(2π)^{2k} — the majorant bridge), the LogBounds
remainder-truncation recipe as a template.

## The route (Route B — majorant, recommended)

ψ(z) = log z − 1/(2z) − ∫₀^∞ h(t)e^{−zt}dt with the Binet kernel
h(t) = ½ − 1/t + 1/(e^t − 1); truncate h's Bernoulli series at N; the
remainder R_N(z) = ∫ h_N(t)e^{−zt}dt is bounded via the UNIFORM coefficient
majorant |B_2k|/(2k)! ≤ (π²/3)/(2π)^{2k} (from ζ(2k) ≤ ζ(2), a one-line tsum
comparison) ⟹ |h_N(t)| ≤ (4π²/9)(t/2π)^{2N+1} on (0, π], finite triangle
bound beyond. **The resulting |R_N(z)| depends ONLY on Re z, not arg z** —
decisive for our arguments z = 1/4 + iτ/2 (arg → π/2 at high modes): the
recurrence shift n is τ-INDEPENDENT. (Route A — the sharp
first-omitted-term bound — needs periodized-Bernoulli sign machinery Mathlib
entirely lacks and an arg z ≤ π/4 wedge; ≥2× cost; rejected.)

Work complex-first, take Re last (the hard estimate is a real-variable fact
about h, proved once; Re-bookkeeping at the end) — do NOT build a bespoke
real integral representation.

## The lemma set (statements drafted in full in the agent report)

(a) digamma_add_nat — the n-fold shift (wraps Mathlib's recurrence;
trivial). (b0) abs_binetKernel_sub_trunc_le (small-t majorant; +the large-t
finite bound). (b1) digamma_eq_sum_add_remainder (Binet representation,
differentiate-under-integral) + norm_remainder_le. (c)
re_truncSum_sandwich — rational evaluation at rational-coordinate points
(the ExpBounds/PiBounds norm_num pattern; ~15-30 min per mode frequency once
built). (d) digamma_re_enclosure — the final combinator (bookkeeping).

## Honest costs

Total ≈ 6–9 focused days; ~30-35% genuinely new analysis, rest
Mathlib-assembly; then cheap per-point instantiation for the ladder's mode
frequencies. **The single riskiest step, precisely named:** identifying
binetKernel with its Bernoulli series AS AN ANALYTIC FUNCTION on (0, 2π) —
Mathlib's bernoulli'PowerSeries_mul_exp_sub_one is a FORMAL PowerSeries
identity with no bridge to HasFPowerSeriesAt found; either build the bridge
or prove the convergent identity directly from the partial fractions of
1/(e^t − 1) (note: our RamanujanAnnihilator.csch_partial_fractions is the
sibling identity — the same cot/coth machinery may supply exactly this).

## Position in the program

Unblocks: the certified qmin ladder as kernel facts (D11's estimate:
first window ~1-3k lines incl. this shared infra, each next ~150-400).
Not scheduled; awaits Tom's go after the wiring waves settle.
