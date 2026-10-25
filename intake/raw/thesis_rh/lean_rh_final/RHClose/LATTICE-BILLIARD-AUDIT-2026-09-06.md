# Lattice, Kerr packing, and cosmological billiards: follow-up audit

Date: 2026-09-06. Additive research note following the asset inventory.
No Lean source or chapter text was changed, and no new Lean verification is
claimed in this pass.
Root checked the primary papers and selected local sources; the existing
GPT-5.6-Sol checker independently audited the newer correspondence notebooks.

The lattice-to-billiard connection has more concrete mathematical content
than the short asset inventory conveyed. The current sources do not yet
derive Kerr-cell packing dynamics or identify a packing/billiard quadratic
form with the accepted Pólya gap form.

## What was found

The published division-algebra construction relates integral lattices and
hyperbolic reflection groups. Its quaternionic cases include the icosian
realization of the even Weyl group of A4++; it also gives an E8 realization
using a modified inner product and an octavian/E10 construction. These are
specific algebraic connections, not just shared dimension counts.
[Feingold–Kleinschmidt–Nicolai, revised version, §§5.8–6](https://arxiv.org/html/0805.3018v2).

The DCHY paper's worked billiards use Gaussian or Eisenstein integers and
hyperbolic H3. Its billiard variables describe gravitational scale-factor
evolution near a singularity. The spherical wall in that construction is a
wall in configuration space, not a derived array of Kerr horizons.
[DCHY, §§1.2–2](https://arxiv.org/html/2507.08788v1#S2).

In the local corpus, the most useful exact locations are:

| Source, relative to thesis_final | Actual content and evidence |
| --- | --- |
| `notes/Turok Correspondance/4_writeup_for_turok.md:1560–1594` | The icosian/quaternionic rung is already discussed explicitly, including the mismatch with the level-167 definite Brandt object. This deserves its own inventory entry. |
| `notes/Turok Correspondance/notebooks/84_seam_numerics.sage:81–145` and its saved JSON | Explicit quaternionic simple roots over Q(sqrt(5)), reflection generation of 240 vectors, modified norm 2, quaternion norms 1 and phi² with 120 vectors each. Source and receipt were inspected; the experiment was not rerun here. |
| `notes/Turok Correspondance/notebooks/90_quantum_rung_H5_scope.sage` and its saved JSON | Exact finite icosian unit calculations, 20 A4 roots and a Cartan check, plus arithmetic splitting data. These are concrete finite inputs, not a construction of the full WDW spectral theory. |
| `notes/Turok Correspondance/notebooks/102_dewitt_supermetric_is_the_billiard_metric.sage` and its saved JSON | Symbolic pullback of the three-variable DeWitt form to `exp(2T)*(-dT²+(dx²+dy²)/y²)`; reflection checks are recorded. This directly explains the H2 metric in scale-factor space. |
| `16_riemann_hypothesis/lean_rh_final/RHClose/PolyaCasimir.lean:99–127` | Actual Lean declarations relating the rank-one theta kernel and Phi by `K''−K/4=4 Phi`. Current source inspected here; this is a kernel identity, not an arbitrary-window packing stability identity. |
| `16_riemann_hypothesis/lean_rh_final/RHClose/HomShellArithmetic167.lean:146–206` | Earlier accepted finite quaternion-shell cardinalities and exact Brandt conductance/energy formulas. The lattice counting is already formalized at this finite level. |

The newer notes therefore contain genuine intermediate objects that should
be used. The conclusion “we have only a numerical coincidence between a
lattice and a billiard” would be too weak. The conclusion “these objects
already prove Kerr vacuum stability or RH” would be too strong.

## Two precision issues in the local evidence

Notebook 84's field named `fkn_cartan_is_E8` compares a characteristic
polynomial and diagonal entries. Those tests alone are not a general proof
of equivalence of Gram matrices. The explicit published construction and
the finite generated-root checks are separate evidence; a formal port
should prove the required matrix relation directly.
Notebook 90's Cartan-up-to-relabelling Boolean uses the same limited test.

Its Galois-involution membership test is against the finite set of 240
roots. The writeup's phrase “out of the lattice” exceeds that test.
Nonpreservation of the selected root shell is not nonpreservation of the
whole icosian lattice or ring. This note records the distinction without
editing the chapter or correspondence.

Notebook 102's last step prints an analogy between the hyperbolic
Laplacian and `(q+1)I−A` on a regular tree. It does not construct an
intertwining map, prove spectral equivalence, or identify the Pólya energy.
The exact metric pullback is useful independently of that unproved step.

## Correcting the earlier entropy-route wording

The requirement “first construct a positive reversible process” was too
restrictive as a statement about all possible RH approaches. It is one
possible analytic route. The existing Pólya energy already consists of
nonnegative weighted squared differences; mere positivity of another
energy does not improve the sharp estimate.

A different sufficient route would start with an independently defined
packing energy, prove that its second variation H is nonnegative on the
relevant admissible perturbations, and construct a map U such that

```
H(U f, U f) = c * (D_Phi(f) - (1/8)*V_Phi(f)),    c > 0,
```

for every even smooth compactly supported test window in the accepted
domain. If those statements were proved, the accepted
`polyaGap_iff_rh` theorem would apply. This displayed equation is a research
target, not a definition, existing theorem, or assumption to insert in Lean.

The same principle allows a rigorously proved operator comparison instead
of exact equality, if its direction and constants imply the sharp bound.
No positive interpretation of the twisted primon trace is required by this
Hessian route.

The concrete unresolved items are the packing functional and its stability,
the map from all test windows to admissible perturbations, and the identity
or comparison preserving the prime-power terms, archimedean terms, pole
correction, normalization, and boundary/domain conditions. A lattice name,
a real billiard spectrum, or equality of local Euler factors does not
establish these.

There is an additional arithmetic distinction already stated in the newer
writeup: the icosian construction is over Q(sqrt(5)), while the B167 data
come from a definite quaternion algebra over Q ramified at 167 and infinity.
A passage between these objects needs its own construction. They are not
interchangeable merely because both use quaternions.
Likewise, the E8 realization and the A4++ billiard sharing an icosian
description does not by itself map the 240 packing roots to the six billiard
walls. The examined sources supply no such map from packing or Kerr cells.
The separate E8 summand of the Lorentzian II9,1 lattice, discussed at
`notes/Turok Correspondance/4_writeup_for_turok.md:1612–1624`, is a useful
lattice relation; it also does not identify the corresponding dynamical forms.

## What to inspect next

The concrete next candidate is an explicit lattice or billiard perturbation
form with a known positivity mechanism, retaining its actual domain and
weights. Compare its coefficients and transform with the already accepted
Pólya form before doing proof filling. The direct packing-Hessian route
need not pass through the finite fifteen-state Brandt model.

The existing successful finite-shell and Pólya receipts remain authoritative
for those modules. This follow-up supplies source recovery and mathematical
scope, not additional kernel-checked theorems.
