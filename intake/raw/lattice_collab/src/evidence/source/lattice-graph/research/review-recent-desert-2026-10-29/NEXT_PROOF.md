# Next desert proof after the three-hour duplicate audit

This is a proof target and reuse map, not a new theorem or a claim that
the target has been proved. No new mathematical proof work was started
during this audit.

## Immediate target: the actual sphere small-gradient estimate

Use the actual positive-norm complete shell and probability sphere already
formalized in V115. For n≥1 and k,l in that shell with distinct clock
profiles, let q_k,q_l be their normalized field-norm profiles in the
orthonormal real coordinates. Define the tangent cross-gradient

    F_{k,l}(y) = q_l(y) ∇q_k(y) - q_k(y) ∇q_l(y).

The next complete intended statement is: there is an absolute finite
constant C>0, independent of n,k,l, such that for every 0<ε≤1,

    μ{y∈S7 : ||F_{k,l}(y)||≤ε} ≤ C (n^8 ε)^(1/3840).

This particular displayed statement is still a target. Its existing
paper route is V113 `readout/UNIFORM_RETURN.md:68–105`. It is not a new
discovery to be reconstructed from sampled shell data.

The exact remaining connections are:

1. Transport the degree15 cross-derivative covector from the original
   weighted coordinates into the actual orthonormal coordinates, with
   uniform bounds. The existing Euler identity is radial annihilation
   of a covector; the metric identification must be explicit.
2. Carry the proved arithmetic coefficient gap through that fixed
   change of coordinates and to two stereographic hemispheres. Prove
   the numerator has degree at most30 and a coefficient at least c n^−8,
   with c>0 independent of the shell and pair. Odd homogeneity supplies
   both hemispheres in the existing paper argument.
3. Identify the actual sphere measure in those charts and bound its
   density. Apply the already proved seven-variable box theorem.

Do not reprove the following inputs:

- `V116/CrossGradientRigidity.lean:161`,
  `clock_noncollision_coefficient_separation`: the actual original-coordinate
  cross-gradient has a coefficient ≥(12^16 n^8)^−1 in absolute value for
  every noncolliding complete-shell pair.
- `V116/PolynomialSublevelInduction.lean:236`,
  `seven_variable_degree_thirty_sublevel`: the ordinary Lebesgue-box
  sublevel estimate for every real degree≤30 polynomial, with exponent
  1/3840 and an explicit degree/dimension-only constant.
- V115's complete shell, physical scaling, rotations, sphere probability
  measure, null sets and same-height return identities.

The older paper's exponent1/210 is stronger than the present Lean input.
Do not cite it as the formal rate. A fixed positive power suffices for
the polylogarithmic application once all remaining bounds are proved;
optimizing the exponent is not the next obligation.

## Main milestone: uniform decay of the actual pair overlaps

After the sphere estimate, formalize V113 `UNIFORM_RETURN.md:107–148`:
the logarithmic phase derivative, a cutoff away from the profile zero
sets, and integration by parts on the actual closed sphere. The intended
conclusion has constants C,M,η>0 independent of n and the noncolliding pair:

    ||pairOverlap n t k l|| ≤ C n^M |t|^(−η),  |t|≥1.

The actual `pairOverlap` is already defined in
`V116/OscillatoryPairs.lean:11`. Its integrability and exact role in the
complete amplitude expansion are proved. Lines101–104 and135–138 still
take the per-pair bound as an explicit premise; this is the precise
missing premise to discharge.

Then reuse the proved bound

    |A_n(t)-L_n| ≤ 25^8 n^4 E

from `OscillatoryPairs.lean:135`, and V115 `ActualGate.lean:65` with the
unchanged Mangoldt weights and every prime power. This should produce
the unconditional same-height uniform approximation H_X(t)-G_X(t)→0
for 2≤X≤(log|t|)^a and each fixed a>0. The approximation is not yet a
completed Lean theorem; it is already an existing paper result to formalize.

## Separate discovery obligation: the signed desert bound

Even the completed uniform approximation will leave the bound

    H_X(t) ≤ (1/2) log(t/(2π)) + C_a

at each sufficiently large height and every cutoff X≤(log t)^a.
The recent files do not establish it in Lean, Python, or a complete paper
argument. In V114 the positive covariance identity explicitly retains
the unestimated scalar G_X(t)^2. More positive energy, commutator
nonvanishing, or shell-count tables alone do not discharge this input.

The same-height connection is already proved and must remain in the
work. Concluding RH from the growing-height signed gate also requires a
valid theorem with those exact quantifiers; the older actual-RH interfaces
have their own explicit hypotheses. This audit does not replace any of
those remaining obligations with statistics.
