# V118: the sphere estimate and a positive-mixture candidate

The full next sphere estimate is now proved in Lean on the project's actual
objects. There is an absolute C>0 such that for every complete norm-n shell,
n>=1, every pair with distinct clock profiles, and every epsilon>0,

    mu{y in S7 : ||Forth_kl(y)||<=epsilon}
      <= C*(n^8*epsilon)^(1/3840).

`SphereSublevel.lean:actual_sphere_small_gradient` has no unproved chart or
measure premise. It uses V117's correctly scaled polynomial cross-gradient,
actual sphere and probability measure. This formalizes the next step of the
existing route; it is not yet a pair-overlap decay or signed arithmetic bound.

The missing geometric inputs were supplied explicitly. A proved linear
reconstruction transfers the coefficient gap into both chart numerators. The
sphere-measure comparison is derived directly from the existing radial-cone
definition, using a smooth compact-map Lipschitz bound and product-coordinate
volume. This avoids needing an exact Jacobian formula. V116's box estimate
then applies with the original n^(-8) separation and exponent1/3840.

Discovery ran alongside formalization. Testing prime-power compatibility in
the recorded degree32 block rejected the uncorrected scalar recurrence. The
two companion channels instead admit fixed positive mixtures of three cubic
channels. The mixture's recurrence defect is exactly minus a weighted variance.
The explicit interpolation, interval positivity and variance formulas have
Lean proofs at their stated finite-algebra scope. Exact integer/Fraction
computations check the recorded block independently. The actual-shell/all-n
correspondence still requires formal proof, and a fixed degree32 carrier does
not cover the height clock's growing angular degrees. This is a candidate
structural reduction, not a signed estimate or an RH conclusion.

All five current Lean modules are included in `sh check-all.sh`, which builds
in a fresh directory and reports the transitive axioms for every public named
declaration. Prior validated sources and evidence are checked unchanged.
See `VALIDATION.json`, `PROOF_STATUS.md`, the three independent reviews and
`discovery/COMPANION_COMPRESSION.md`.

Next formalization: the logarithmic phase differential, cutoff extension and
integration by parts for the actual pair overlap. Next discovery: intended-
object/growing-degree mixture structure and an independent signed-readout
estimate. The saved coordinator state retains these as separate obligations
and also retains the exact RH implication as open.
