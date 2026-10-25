# Primon-paper assessment against the current Lean target

Source: De Clerck, Hartnoll and Yang,
[arXiv:2507.08788v1](https://arxiv.org/html/2507.08788v1), especially §§5.2, 5.5, 6.
Already held in `thesis_final/Refs/papers/clerck2025.md` and discussed in
`notes/Turok Correspondance/4_writeup_for_turok.md` around lines 1127 and 1560.

This is a research assessment; no Lean theorem was added or changed.

## Independent positivity check

Take the local paired-oscillator Euler factor at angular mode zero. Write
`r=exp(-beta*E)`, with `E>0`, `beta>0`. Its real-phase specialization is

```
Z_theta(beta) = 1 / (1 - 2*cos(theta)*r + r^2).
```

At the allowed parameter value `theta=pi`, direct differentiation gives

```
Z_pi(beta) = (1+r)^(-2) > 0,
log Z_pi(beta) = -2*log(1+r),
d_beta^2 log Z_pi(beta) = -2*E^2*r/(1+r)^2 < 0.
```

Consequently, positivity of the scalar partition-function value does not
supply the variance identity of a positive Gibbs state. A phase-twisted
trace cannot be inserted into an ordinary entropy proof without proving the
needed positivity separately. This is a generic local-parameter obstruction,
not a claim that a particular automorphic form realizes `theta=pi`, and not a
counterexample to RH. It is an algebra/calculus observation, not a new Lean
certificate. A finite-difference sanity check at `E=beta=1` gave
`-0.3932238535`, against the formula `-0.3932238665`.

## Consequence for our next proof step

The accepted Pólya cutoff theorem still supplies the vanishing mixed Weil
remainder. The next tasks remain the pole normalization, identification of the
weighted-energy limit, and the sharp `1/8` Poincaré bound. To import a gas-based
entropy estimate, first construct a positive measure and reversible generator
and prove that its Dirichlet form is exactly our `D_Phi`, including all prime
weights and the archimedean contribution. Matching prime labels or a limiting
Hecke distribution is insufficient for that equality.

The normalized Kesten–McKay formula provides an independent comparison for
the earlier normalization defect; see the accompanying
`verification/September06PrimonPaperKMAudit.md`. The existing incorrect
normalization remains available for comparison, as previously requested.
