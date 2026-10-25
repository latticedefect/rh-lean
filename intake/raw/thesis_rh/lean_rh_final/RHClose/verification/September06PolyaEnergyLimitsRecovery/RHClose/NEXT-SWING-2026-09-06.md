# Next swing: support correlations and a Pólya-weighted entropy gap

**Continuation:** The pole limit, actual infinite weighted-energy identity, and compact quotient domain have since passed selected Lean and complete axiom checks. See [POLYA-ENERGY-LIMIT-2026-09-06.md](POLYA-ENERGY-LIMIT-2026-09-06.md) for current verification status and the exact remaining gap. Earlier next-step lists below retain their historical scope.

**Later continuation:** The compact weighted identity and actual Pólya mixed-cutoff limit have now been proved and verified. Five modules, 31 public declarations, and 13 guarded MCP responses are accepted. The infinite weighted-energy identification and sharp gap remain open. See [`WEIGHTED-SWING-2026-09-06.md`](WEIGHTED-SWING-2026-09-06.md) for the current checkpoint; the candidate discussion below records the earlier stage.

RH remains unproved. This checkpoint separates the new Lean results from the
proposed infinite-dimensional construction and its numerical diagnostics.

## Constructive support estimate

`SupportOverlapBound.lean` proves, for continuous `g` supported in `[-h,h]`
and `0 <= h <= u`,

```
2 * |autocorr g u| <= integral g^2.
```

It includes signed functions and the endpoint `u=h`. The proof partitions
the two overlapping pieces between the negative and nonnegative half-lines,
uses `2|ab| <= a^2+b^2`, and handles the exceptional point by Lebesgue
nullity. It specializes to genuine windows and proves the finite tail bound

```
2 * |tailPrimeComb x g| <= mass(g) * tailPrimeWeight x,
```

where the tail starts at `log n >= (log x)/2`. The selected CLI check and all
seven public axiom reports passed at 4096 MiB. Root independently reviewed
the proof and manifest. Guarded MCP returned complete diagnostics and
verified both the general support theorem and the tail-comb theorem with
only the standard three axioms and no warnings. Accepted source SHA-256:
`d3a2caa8b173129c1b8dc09ec4e38e78a12475480bcf7b0997f7d54a7cbb3a38`.

This improves the previous bound on these terms by a factor of two. It does
not prove the all-scale prime-versus-archimedean inequality: bounding the
head and tail separately still retains a growing arithmetic weight. The next
estimate must use their relationship to the pole and archimedean energy.

The broader research direction is the numerical radius of a compressed
translation: after enough positive shifts it is zero on the support interval.
The classical nilpotent-operator bound gives the cosine factors associated
with finite path lengths. The new Lean proof handles the two-step case
directly; the general operator theorem has not been formalized here.
Source: [Haagerup and de la Harpe, 1992](https://archive-ouverte.unige.ch/unige:12076).

## Fourier and chemical-potential transfer audit

The Fourier-sampled `finiteZeroSide` and `bornWitness` remain positive
quadratic forms. The current `scaffold_born_tower_transfer` is an axiom
containing the missing RH-strength transfer. Its tower is chosen after the
window, so it does not by itself identify a common polarized form.

Replacing `g(log n)` by `autocorr g (log n)` directly inside the old
trace-square `Q5` would make the result quartic in `g`. The target Weil form
is quadratic. A linear functional of autocorrelation, or Fourier squares,
preserves the required degree. This is a paper scaling audit, not a newly
verified Lean theorem.

There is also a concrete normalization defect in the existing
`ClassicalRH.KestenMcKay.SerreWeakConvergence`: the empirical side averages
over the dimension, but the displayed limiting density omits the probability
normalization factor. `KestenMcKayNormalizationObstruction.lean` tests this
using the constant function. Its accepted proof avoids evaluating the exact
total mass: at `q=2`, the scaled density is at least one on `[-1,1]`, so its
mass is at least two; the empirical constant mass is always zero or one.
Selected CLI compilation, all seven public axiom reports, and root's
independent source/manifest audit passed at 4096 MiB. Guarded MCP returned
complete diagnostics and verified the mass lower bound and the final
impossibility theorem, using only the standard three axioms and no warnings.
Accepted source SHA-256:
`512742c9a31261bbdeaf08c3e6b9fd7e6545f628b8d250358b84cc518dc7efe4`.

Both modules' actual MCP responses are in
`verification/September06NextSwing.safe-mcp.json`. The compact acceptance
inventory is `verification/September06NextSwing.accepted-manifest.json`.

The existing definition is preserved for comparison. Neither the intended
probability normalization nor Kesten--McKay convergence supplies the missing
map to the zeta zero divisor. The unnormalized Born sum also needs a growth
and normalization audit before it can represent a growing arithmetic tower.
See `verification/September06NextSwingFourierAudit.md` for exact source lines
and the scope of these statements.

## A more specific entropy target: retain the pole correction

Here is the finite algebra motivating a new attempt. Let `J_ij=J_ji>=0`,
`L_J v(i)=sum_j J_ij(v(i)-v(j))`, and

```
H = L_J + V + 2 b b^T.
```

Assume a positive vector `phi` satisfies `H phi=0`, with `b_i>0`. Put
`S=sum_i b_i phi_i`, `nu_i=b_i phi_i/S`, and

```
D_phi(f) = (1/2) sum_ij J_ij phi_i phi_j (f_i-f_j)^2.
```

Expansion and the null-vector equation give the exact finite identity

```
<phi*f, H(phi*f)> = D_phi(f) - 2 S^2 Var_nu(f).
```

In particular, a positive null vector does not make the right side positive:
one must prove a weighted Poincare inequality with constant `2S^2`. The
rates `r_ij=J_ij phi_i phi_j/nu_i` satisfy detailed balance and have
Dirichlet form `D_phi`. This connects the question to a quantitative entropy
estimate, rather than to dissipation alone.

The finite calculation was independently reviewed and checked on exact
rational examples, including nonconstant `phi`. For two sites with jump
weight one, `b=phi=(1,1)`, and `V=-4I`, the positive null vector coexists
with the negative value `Q(1,-1)=-4`. Weight two attains the required gap;
weight three exceeds it. These examples are external algebra checks, not
Lean results or models of the zeta operator. Evidence:
`verification/September06GroundStateVarianceSanity.py` and `.json`.

The general ground-state substitution for nonlocal energies has an established
analytic framework, including explicit regularization assumptions and weighted
graph versions. It does not establish the pole correction or the zeta
identification used in this proposed application. See Section 2 of
[Frank and Seiringer, 2008](https://arxiv.org/html/0803.0503).

## Proposed Pólya specialization — still conditional

The project proves `mellinWindow Phi s = xi(s)/2`, evenness, and sufficient
decay of `Phi`. Together with `xi(1)=1/2`, this gives on paper

```
b(w) = cosh(w/2),
S = integral b(w) Phi(w) dw = 1/4,
d nu(w) = 4 cosh(w/2) Phi(w) dw.
```

The candidate weighted jump form is

```
D_Phi(f) = integral_{t>0} exp(-t/2)/(1-exp(-2t))
              * integral_w Phi(w) Phi(w+t) (f(w)-f(w+t))^2 dw dt
  + sum_{n>=2} Lambda(n)/sqrt(n)
              * integral_w Phi(w) Phi(w+log n) (f(w)-f(w+log n))^2 dw.
```

If the appropriate renormalized ground-state identity can be established,
the desired comparison is

```
W(Phi*f) = D_Phi(f) - (1/8) Var_nu(f),
D_Phi(f) >= (1/8) Var_nu(f)       for the required even form domain.
```

The `1/8` is derived from the pole normalization, not fitted to numerical
data. Both the infinite form identity and this lower bound remain unproved.
The actual explicit-formula theorem currently used is for compactly
supported windows, while `Phi` is noncompact. Its nullity on the zeta zeros
does not by itself prove an operator equation `H Phi=0`. The raw prime jump
mass diverges before the ground-state subtraction; cancellation must occur
before passing to the infinite limit. Separately, the weighted jump sum,
domain of `g/Phi`, and the limiting bilinear identity need justification.

The immediate constructive follow-up is to establish convergence of this
weighted form for `f=g/Phi` with `g` a compact smooth even window, then prove
the renormalized identity by a controlled cutoff argument. Only after that
would a Poincare or quantitative entropy estimate supply the closing bound.

## Numerical probe and its limits

`verification/September06PolyaGapProbe.py` uses the actual Pólya series,
continuous archimedean kernel, and prime-power weights through 64. It tests
three even polynomial modes and, separately, `f=Phi''/Phi`. It uses ordinary
floating-point quadrature on `[-2,2]`; no error or tail bounds are certified.

The normalization is numerically `S=0.25`. On 401, 801, and 1601 point grids,
the Rayleigh quotient of `Phi''/Phi` is respectively
`0.1249947583`, `0.1249986896`, and `0.1249996724`, approaching `1/8` from
below. Its mean is numerically `1/4`, as formal integration by parts predicts.
The small below-threshold differences are consistent with quadrature error;
they are not proved errors and are not evidence of an RH counterexample.

No finite-dimensional test supplies a global lower spectral bound. The probe
is a check on normalization and a guide for further analysis, not evidence
that the full inequality has been proved. Raw values and limitations are in
`verification/September06PolyaGapProbe.json`.
These test functions also make `g=Phi*f` noncompact; passage from the window
domain to these directions, or back by cutoffs, requires separate control.

An independent Sol review found no factor, derivative, covariance-transform,
or finite-algebra defect. It confirmed the same displayed values under modest
radius and prime-cutoff changes at fixed mesh. It also recorded the finite
evaluator's tiny derivative mismatch at zero and the replacement of the
ratio `Phi''/Phi` by zero below a floating underflow threshold. Neither is a
certified truncation bound. The review and exact input hashes are in
`verification/September06PolyaGapProbe.review.md`.
