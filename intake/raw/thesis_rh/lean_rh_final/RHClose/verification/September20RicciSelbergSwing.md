# Ricci-Hodge comparison and the Selberg constant

20 September 2026. A quantitative continuation of Tom Blackburn's proposed
elliptic-family / modular-Hodge-circle route. This is a candidate geometric
supplier, not a proof of RH. The original theta/Ward remainder inspection
did not produce a new square identity; the useful new calculation is below.

## A precise constant, with a one-sided comparison

Use a torsion-free congruence modular curve whose compactification carries a
semistable elliptic modular surface of Kodaira dimension one. A fine-level
cover of the prime-level problem is the intended setting, not an unqualified
universal family on the coarse X_0(P). The surface construction and singular
fibers must be checked for the chosen cover; see
[Shioda, Section 4](https://www.jstage.jst.go.jp/article/jmath1948/24/1/24_1_20/_pdf).

Write tau=x+iy and omega_h=dx dy/y^2. The Hodge norm squared of dz is y
([Hain, Section 5.5](https://sites.math.duke.edu/~hain/teaching/mth790/hain_final_rev_2021.pdf)).
In the convention omega_WP=-i partial barpartial log(h), this gives

    omega_WP = (1/2) omega_h.

For the Ricci limit write omega_infinity=a omega_h, u=log a. The regular-base
equation in [Song-Tian, Theorem 1.1 and Section 3.1](https://arxiv.org/abs/math/0602150)
then yields, by direct subtraction,

    Delta_Euclidean u = 2 (exp(u)-3/2) / y^2.

At a local maximum of u, Delta u<=0 forces a<=3/2. To globalize, cusp
control is essential: Song-Tian Lemma 3.4 and Proposition 3.1 give
omega_infinity=O(|log|q||)|dq|^2 at a semistable cusp, whereas
omega_h is comparable to |dq|^2/(|q|^2 log^2|q|). Thus a tends to zero.
For a compactification with only these cusps, a extends continuously by
zero, so its positive maximum occurs in the regular part. This is the
candidate maximum-principle derivation of the one-sided bound

    omega_infinity <= (3/2) omega_h.

This argument does NOT identify the two metrics by equality. It also does
not discard the singular-fiber conditions or claim they hold for every
unspecified elliptic surface. The global geometric instantiation is not
formalized in the Lean file below.

## How the geometric gap would follow

For scalar functions in the common finite-energy domain, unnormalized
Dirichlet energy in real dimension two is conformally invariant. Centered
dispersion is an infimum over constants, so the area-measure bound implies

    inf_c integral (F-c)^2 omega_infinity
        <= (3/2) inf_c integral (F-c)^2 omega_h.

Selberg's bound for a congruence surface is 3/16; a source is
[Bourgain-Gamburd-Sarnak, Introduction](https://web.math.princeton.edu/sarnak/ArchimZ.pdf).
Consequently, under the stated geometric setup and domain comparison,

    E_infinity(F) >= (1/8) inf_c integral (F-c)^2 omega_infinity.

The coefficient is (3/16)/(3/2)=1/8. This is a scalar modular-base estimate,
not yet the Pólya inequality. In particular, scalar Selberg bounds cannot
silently be applied to weight-two holomorphic Hodge sections.

## What is actually kernel-checked

`September20RicciSelbergComparison.lean` proves:

- variance_nu(f) <= C variance_mu(f) for probability measures nu<=C mu;
- the exact 3/16-to-1/8 consequence with the total-area ratio m retained
  in BOTH normalized measure and normalized energy;
- the local Hodge log-curvature calculation;
- the one-dimensional and two-dimensional second-derivative inequalities
  at a local maximum;
- the bound a<=3/2 at a regular local maximum satisfying the displayed
  conformal Ricci equation.

The file passed a serialized direct `lean -j2 -M6144` source check with
exit code 0, no warnings, and every printed dependency contained in
`[propext, Classical.choice, Quot.sound]`. It introduces no axioms and no
conditional RH theorem. Selberg's theorem and the geometric flow theorem
remain sourced mathematical inputs, not Lean declarations proved here.

## Exact next connection to investigate

Construct the SAME linear window map into the scalar modular-base form
domain and compute its two quadratic quantities: normalized Dirichlet
energy and centered dispersion. They must supply the established complete
Pólya energy and Pólya variance, or suitable one-sided comparisons. The
existing theta/Casimir and automorphic-lift APIs are candidates to inspect,
but their weight, domain, and boundary normalizations must match this
scalar estimate. No such matching identity has been established by this
calculation. The numerical coincidence of constants is not an RH proof.
