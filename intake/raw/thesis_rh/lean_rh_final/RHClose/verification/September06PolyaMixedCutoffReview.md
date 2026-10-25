# Independent review of `PolyaMixedCutoff.lean`

Date: 2026-09-06

Reviewed source SHA-256:
`6912f9b51847e2eaa4c3fbe3f4f763113c0c7e3746423d44c1974a79d3cfcbd2`.
This was a read-only mathematical and API audit. No Lean, MCP, or build was
run, and no Lean source was edited by this review.

## Result

No mathematical, coefficient, real/complex-norm, cutoff-level, or companion-API
defect was found. The file proves an unconditional fixed-test-window result:
the mixed Pólya cutoff remainder tends to zero. It does not assume RH, Weil
positivity, or a spectral gap.

## Cutoff geometry and common level

The parameter choices agree exactly with the actual taper API in
`RiemannHypothesis/TaperWindow.lean`. For

```text
L_n = 2n + 2 taperδ,
```

`taper_eq_one` gives a flat core
`|w| <= L_n/2 - taperδ = n`, while `taper_support` gives vanishing outside
`|w| <= L_n/2 = n + taperδ`. Consequently

```text
cutoffLevel n = exp(L_n)
log(cutoffLevel n)/2 = n + taperδ,
```

which is the support radius required by `IsWindow`. There is no factor-of-two
or boundary error. `cutoff_eventually_one` is also correct: choosing a natural
`N >= |w|` puts each fixed `w` in the flat core for all `n >= N`.

The final bridge uses `max x (cutoffLevel n)`. The fixed window is promoted
from level `x` through `le_max_left`, and `cutoffPhi n` is promoted from
`cutoffLevel n` through `le_max_right`. The private `window_mono` lemma applies
monotonicity of `Real.log` with a positive original level in both cases. Thus
both functions satisfy `IsWindow` at the same level required by the actual
signature of
`RHClose.MixedWeilBridge.weilFormBilinear_eq_zeroBilinear`.

## Real and complex norms

For a zero `rho` and real `w`, the norm of the complex Mellin integrand is

```text
|cutoffPhi n w| * exp((rho.re - 1/2) * w).
```

The strip information extracted from `xi_zero_iff` is `0 < rho.re < 1`.
For `w >= 0`, the exponential is at most `exp(w/2)`; for `w < 0`, it is at
most `exp(-w/2)`. The chosen envelope

```text
|Phi w| * (exp(-w/2) + exp(w/2))
```

therefore dominates both cases. The estimate
`|cutoffPhi n w| <= |Phi w|` follows from the actual taper bounds
`0 <= taper <= 1` and requires no sign assumption on `Phi`.

The endpoint integrability proof is correctly typed. Taking norms of
`polyaMellinIntegrable_holds 0` and `polyaMellinIntegrable_holds 1` produces
the two real functions `|Phi w| exp(-w/2)` and
`|Phi w| exp(w/2)`. Their sum is exactly the envelope. There is no missing
complex conjugation: the project definition of `zeroBilinear` is the real
part of the product of the two Mellin roots, exactly as used here.

## The two dominated-convergence arguments

The first argument is measure-theoretic dominated convergence for each fixed
`rho : XiZeros`. Each cutoff integrand is continuous, hence almost everywhere
strongly measurable; `cutoff_eventually_one` supplies pointwise eventual
agreement with the Pólya integrand; and the integrable envelope is independent
of `n`. The limiting integral is `mellinWindow Phi rho.val`, which is zero by
the unconditional theorem `polya_isNullOnZeros`. No assertion about the real
part of a zero is used beyond the proved critical-strip bounds needed for the
envelope.

The second argument is dominated convergence for the series over `XiZeros`
(`tendsto_tsum_of_dominated_convergence`, i.e. Tannery's theorem). Termwise
convergence follows from the first result, multiplication by the fixed complex
number `mellinWindow h rho.val`, continuity of `Complex.re`, and the fixed real
divisor weight. The estimate

```text
|Re(M_cut * M_h)| <= ||M_cut|| * ||M_h||
```

is valid, and the uniform bound on `||M_cut||` gives the majorant

```text
C * xiDivisor(rho) * ||mellinWindow h rho||,
C = integral envelope.
```

Here `C >= 0` follows from nonnegativity of the envelope, while summability of
the remaining zero sequence is precisely
`RHClose.MixedMellinControl.summable_divisor_mul_norm_mellinWindow` for the
fixed compact window `h`. The majorant is independent of `n`; no moving-window
summability hypothesis is hidden in the proof.

## Companion definitions and logical scope

The source uses the project definitions as written:

- `mellinWindow g rho` is the integral of
  `g(w) * exp((rho - 1/2)w)`;
- `zeroBilinear g1 g2` is the `xiDivisor`-weighted sum of
  `Re(mellinWindow g1 rho * mellinWindow g2 rho)`;
- `PairGram.weilFormBilinear` is the polarization of `weilForm`;
- `MixedWeilBridge.weilFormBilinear_eq_zeroBilinear` identifies those two
  bilinear forms for two compact windows at one common level.

The result meaningfully advances the cutoff route by proving that the exact
mixed remainder in the finite weighted identity disappears when paired with
one fixed compact window. Its scope is narrower than an all-scale closing
estimate. It does not cover a companion `h` that varies with `n`, prove
convergence of the weighted prime or Levy energies, justify an infinite-window
identity, or establish a positive spectral gap. None of those claims is
smuggled into the hypotheses.

## Public-symbol manifest at the reviewed hash

Nine public declarations were present in namespace
`RHClose.PolyaMixedCutoff`:

1. `cutoff`
2. `cutoffPhi`
3. `cutoffLevel`
4. `cutoff_eventually_one`
5. `one_lt_cutoffLevel`
6. `cutoffPhi_isWindow`
7. `cutoff_mellin_tendsto_zero`
8. `zeroBilinear_cutoff_tendsto_zero`
9. `weilFormBilinear_cutoff_tendsto_zero`

The helper declarations `cutoff_continuous`, `envelope`,
`envelope_integrable`, `exp_strip_le`, `cutoff_integrand_bound`,
`cutoff_mellin_uniform_bound`, and `window_mono` are private. A compiler and
axiom audit must cover the nine public names against the final source hash;
this mathematical review does not substitute for that check.

## Root compiler addendum

The reviewed proof subsequently required two elaboration annotations only:
`open scoped Topology` and the explicit `(𝓕 := atTop)` argument to Tannery's
theorem. The mathematical statements and proofs were otherwise unchanged.
Final source SHA-256:
`16ca64817c8f8d86eaac2e5fab7f567a8c3e91dad567f51288e3c9a05a7ac20c`.
Selected-file compilation is warning-free (attempt 3), and the complete public
axiom audit reports the standard three axioms for all nine declarations.
