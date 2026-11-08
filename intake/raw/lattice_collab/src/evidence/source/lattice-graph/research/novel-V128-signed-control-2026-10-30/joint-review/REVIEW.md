# Independent review of the V128 retained joint state

2026-10-30. Reviewer: `/root/v128_joint_review`, not the discovery author.
**PASS at the stated exact-external finite scope.** No arithmetic discrepancy
was found. This is not a Lean theorem, full-support certificate, integer-return
calibration, or signed RH estimate.

The single bounded replay used the unchanged frozen script. After loading it
without invoking `main`, the wrapper changed only its output-directory global;
the original source paths and `__file__` were preserved. The replay JSON is
byte-identical to the frozen output, SHA256
`7e7914d004fb1e223b1e59c29820679dc91ab8cd8a91dc49f4a11f740dd9ca33`.
All frozen manifest files and inputs matched before and after execution.
[VALIDATION.json](VALIDATION.json) records the command, environment, hashes and
checks; [replay.log](replay.log) records the frozen script's output.

## Arithmetic and provenance

I inspected the literal `starZ`, `fieldZ`, `octB` and `fieldNormPoly` sources,
the replay implementation, and the earlier inserted-preimage script.

- Each of the 576 distinct `(order,i2,i3)` histories retains its factors and
  sign: order 0 is `+` with inner x/outer z; order 1 is `−` with inner z/outer x.
  There are 288 of each. The shell indices inherit the frozen V124 certificate;
  this review does not repeat shell enumeration.
- Exact triangular reconstruction establishes membership in the physical
  `octB/12` lattice. Raw norms are `144*2` and `144*3`. The source computes the
  literal ordered maps `M=L_outer L_inner` and `N=L_outer L_i L_inner` on all
  eight basis vectors. Every M matches the saved V124 matrix certificate.
- Both matrices satisfy `MᵀDM=NᵀDN=144²*6*D`, where
  `D=diag(1,2,3,6,1,2,3,6)`. Thus their normalized maps divide by `144*sqrt(6)`.
  The input `Y/sqrt(6)` has norm one, so its raw output divides by 864.
  `Q=fieldNormPoly` has degree eight: the denominator is correctly `864^8`.
  Its explicit polynomial agrees with literal field multiplication through
  the three coordinate conjugations, for every evaluated output.
- The original source mass `1/(2160*6720)` is retained; there is no
  renormalization by 576. The complete shell cardinalities retain the existing
  external provenance documented by the history report.

An independent recount from the replay records/catalogue matched all ten
histograms, signs, labels, ratios, witness and cross moment. All Q pairs are
strictly positive. There are 132 independently projectivized joint matrix
classes: 60 with `(4+,0−)`, 60 with `(0+,4−)`, and 12 with `(4+,4−)`.
The original marginal has zero signed coefficients; the inserted marginal
does not. The exact raw cross moment is `−30724096/14348907`; with original
probability normalization it is `−30004/203395756725`.

## Both signs and the earlier compensation

Both history signs coexist in the retained indexed population. Each signed
history itself has **both** original and inserted observables `(O_h,J_h)`.
Those two observables are not the two history signs, and the positive Q
values are not positive history labels. The data retain the two positive
counting measures and their provenance before taking any signed difference.
The reported moment is one explicitly chosen readout, not a premise that
opposite histories may be erased in later operations.

The exact identity `L_(J b) L_i L_a=L_i L_b L_a` was checked in all columns,
with `J(b)=−(i⋆b)⋆i`, unchanged norm, lattice membership and involution.
Its reindexing leaves the saved support for **24 negative and zero positive**
histories. The earlier history screen transports each original survivor to
its *inserted preimage* `(a,J(b))`; this screen inserts into the *same*
history `(a,b)`. They are different restricted populations. Complete-shell
compensation therefore does not require the present inserted marginal to
vanish. No new complete joint-return support is established.

## Exact missing connection

Independent antipodes are sufficient for the separately even endpoint
observations tested here. The report correctly does not assert their
sufficiency for every future interior insertion or arithmetic weighting.
Pointwise Q pairs/ratios do not classify full profiles; unequal matrices
need not have unequal Q profiles. Retained factors must remain available.

There already are proved connections between sign families and integers:
`HalfFamily.halfEuler_mul_opposite` (line 223), `RootFibers.residueFiber_iff`
(77), the exact cut/reindexing laws (133,163), and
`ResidueAlgebra.residueKernel_complement`, `residueKernel_mul`,
`residueKernel_refinement` (13,31,64). Their integer kernels, complementary
branches and carries must be preserved. They do not identify O/J branches
with opposite sign-family members or octavian order signs.

What remains absent **for this joint state** is a complete-source law taking
both signed ordered histories, their allowed continuations and exact profile
matching to the original integer-indexed arithmetic return. It must specify
the resulting per-integer coefficients, prove support completeness and any
quotient's continuation compatibility, and retain original Mangoldt weights,
every prime power, taper, exact cuts and actual height. Existing integer
fiber laws alone do not supply that identification. After calibration, an
independent quantitative signed bound still remains; transfer and the exact
RH implication remain separate obligations.

No new experiment beyond the one replay, proof, agent or canonical edit was
made. No job remains live. The next input is the missing actual
history-to-integer-return/continuation law, not an assumed cancellation or
another marginal summary.
