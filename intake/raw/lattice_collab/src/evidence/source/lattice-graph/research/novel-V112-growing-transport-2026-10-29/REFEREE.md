# V112 validation and independent mathematical review

2026-10-29. This record separates exact computation, Lean certificates and
analytic paper proofs. Passing one category does not silently certify the
others. Original research inputs were read, not edited.

## Exact computations rerun by the root agent

All four scripts finished successfully:

- `spectrum/phase_certificates.py`: rational differential identities,
  center quadratic form, tubular flux, charge normalization, fractional
  moment-bound factors and explicit conservative cutoff constants.
- `readout/frame_constants.py`: bounded small-degree kernel checks and
  every rational constant in the all-prime Gram bound and reader cost.
- `operators/unit_triality.py`: the original Lean multiplication table,
  all240 unit lattice actions, orthogonality and inverses, all240
  reflection-sandwich identities,1,920 Moufang matrix checks, exact
  rank7 middle nucleus, and an explicit word with triality signs(I,−I,−I).
- `readout/unit_orbit_certificate.py`: exact unit-root inner-product counts
  and the conservative invariant-reader normalization bound. Root review
  corrected a rounded kernel majorant from5310 to5311 before the final run;
  the claimed error remains below10^−6.

The finite checks do not replace the universal kernel, word, group or
analytic arguments. No group enumeration, random sample, height sweep or
fit is used. The source nonvanishing reuses the previously independently
reproduced V111 complete histogram and its prime5 valuation30; the large
enumeration was not unnecessarily repeated in V112.

## Lean scope

`GeometryCertificates.lean` and its identical standalone bundle contain14
theorems. The local Lean4.28 image accepts them. The saved `lean_check.log`
has14 axiom reports and no error, warning or sorry. All dependencies are
subsets of the usual propext, Classical.choice and Quot.sound; the generic
twisted-product and twisted-commutator theorems need no axioms.

The certified identities cover phase-gradient coordinates, coordinate
Laplacian and gradient magnitude, flow composition and cubic/quarter
scaling, charge balance, twisted algebra and exact frame/reader constants.
No new axioms or raised resource limits were introduced. Spectral
convergence, distribution theory, finite-group representation theory and
the full arithmetic frame construction are not claimed formalized.

Reproduce the Lean check with the saved local image:

    docker run --rm --platform linux/arm64 \
      -v /Volumes/data/Projects/motu/lattice-graph/research/novel-V112-growing-transport-2026-10-29:/work:ro \
      --entrypoint sh motu-lean-audit:lean4.28.0-arm64 \
      -c 'cd /opt/lean-audit/snapshot/source && lake env lean /work/certificate_bundle.lean'

## Independent paper reviews

The spectrum agent reviewed the readout construction independently in
`spectrum/REVIEW-readout.md`: exact Gegenbauer normalization, arithmetic
separation, high-band subtraction, all-phase Gram bounds, antipodal factor
sqrt2, minimal reader norm and the distinction from the actual clock.

The readout agent reviewed the group and operator proof independently in
`readout/REVIEW-operators.md`: both projective companion maps, the central
obstruction, root-reflection group identification, genuine pullback
representation, sector transport, central square and uniform projector.
It also checked phase flow and tubular Green normalization in
`readout/REVIEW-phase-charges.md`.

The group agent reviewed the angular limit and source independently in
`operators/REVIEW-spectrum-source.md`: cutoff moment tightness and uniform
integrability, boundary removal, endpoint constants, distribution adjoints,
the arithmetic derivative witness, low angular annihilation and the
surviving non-H1 singularity.

The root independently checked these same core points and the joint
sector/angular limit in `spectrum/INVARIANT_SPECTRUM.md`. In particular the
character average is only a calculation of moments of positive spectral
measures; it does not assume its individual summands positive. For the
cutoff state the surviving coefficient is exactly
dim(V_χ)dim(V_χ^H)/[Gbar:H]. Weighted cross terms vanish by absolute
continuity and Riemann–Lebesgue. A common group-invariant cutoff permits
uniform L2 removal despite the uncut clock's infinite Dirichlet energy.

## Interpretive limits retained in every report

- Flow parameter u is not height t. Its exact dilation does not describe
  the physical time evolution of the prime phases.
- The angular limit has no asserted finite-height rate. High quantiles
  and large height are separate limits.
- The phase-source measure is signed. Its first nonzero degree is not
  asserted to equal32; only the strict low-degree annihilation is known.
- Finite symmetry does not bound growing multiplicity-space operators.
  Surviving invariant clock mass does not prove a nonzero commutator on
  that component.
- The frame gives a vector estimate for every phase, and therefore
  cannot alone distinguish the special height line. Its canonical scalar
  extraction cost is recorded, not discarded. The constructed state and
  the natural field clock are not identified.
- No inequality for the ordinary desert magnetization, and no RH proof,
  follows from the results established in this run.

The new usable ingredients are the signed source, the complete angular
law, the finite-sector product law and the explicit invariant all-prime
carrier. Their bridge to the ordinary scalar clocks remains the next
precise proof obligation.
