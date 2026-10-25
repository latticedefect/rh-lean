# Existing RH mathematics: connections before new work

RH is the target. SpherePacking and the other libraries are available inputs.
This map follows current theorem statements and checks; `proof.md` is the
historical journey. It supplements the older inventories and does not claim
that the entire corpus has been mathematically audited. RH remains unproved.

## One purported missing connection already fits

The existing finite certificate route already transfers its sign conclusion
to the Pólya gap:

```
MatrixBlock.headCertificate_of_matrix
  -> StabilityBand.HeadCertificate x T
  -> StabilityBand.stability_band_of_certificate'
  -> weilForm y (Phi * f) >= 0
       using PolyaWeightedEnergyLimit.polya_mul_isWindow
  -> polyaWeightedEnergy f >= polyaVarianceCorrection f / 8
       using PolyaWeightedIdentity.weilForm_polya_mul_nonneg_iff_gap
```

This needs no new weighted certificate engine or unitary comparison for the
sign conclusion. The old finite block, Taylor, tail and Schur hypotheses
remain required. Transporting intermediate numerical constants to a different
normed space is a separate question.

The existing unconditional small-width stability region transfers the same
way. The verification-only file
[September06RHReuseComposition.lean](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06RHReuseComposition.lean>)
checks these compositions. All three statements passed a selected Lean check
with only `propext`, `Classical.choice`, and `Quot.sound`. These are consequences
of existing results, not new mathematical estimates. No production wrapper
or Gate entry was added.

## Other existing chains to use directly

| Existing pieces | What their composition supplies now | Boundary of that conclusion |
| --- | --- | --- |
| `HeckeLOperator` + [FrobeniusTrace](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean:134>) + `ClassicalRH.Confluence.DirichletCancel` | Exact Hecke recurrences, local Euler pencils, companion-matrix power traces, photon power sums `1+p^k`, and uniqueness of von Mangoldt coefficients from the convolution identity. The trace and photon theorems passed fresh MCP axiom checks. | The Hecke tower laws are explicit inputs; a concrete all-index tower and the analytic form transfer must be supplied. Finite class-number tables alone do not supply those inputs. |
| `SpectralCalculus` + [SquareWaveConvergence](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/SquareWaveConvergence.lean:412>) + `SignResolvent` + `RicciClip` | Polynomial-in-operator calculus, the completed Chebyshev sign-series limit, an exact signed-trace resolvent integral, and finite flow convergence/rates toward the kernel projector. The sign-series operator theorem passed a fresh MCP axiom check. | The sign series requires a nonzero spectrum bounded by its radius. The resolvent identity requires nonzero eigenvalues; flow rates require the stated gap/step bounds. These finite facts do not assert the missing continuum identity. The old square-wave axiom is unnecessary when using the RHClose theorem. |
| `PairCorrelationFinite` + `PairCorrelationKey` + [PairCorrelationBessel](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/PairCorrelationBessel.lean:1051>) | The finite kernel/Gram construction and tensor-Bessel inequality already discharge the finite `KeyProposition`. That theorem passed a fresh MCP axiom check. | The theorem accepts a finite conjugation-invariant cloud. The actual zeta-zero truncation and the required asymptotic, mirror and boundary estimates remain separate inputs. Do not rebuild the finite Bessel argument. |
| `WindowRadial`, `QuaternaryTheta`, `RankOneThetaViaLattice` + SpherePacking Gaussian Fourier, lattice Poisson, contour and differentiated-series APIs | Existing conversion and transform machinery for radial Schwartz profiles, lattice theta functions, Mellin kernels and complex contour expressions. | Each use retains its lattice, decay, integrability and convergence hypotheses. These tools can feed theta–Mellin or Connes constructions as well as Pólya work. Availability of Poisson summation does not identify prime logarithms with a lattice. |
| `ThetaEngine`, `LeechThetaE4Cubed` + SpherePacking weight-12 theta modularity and two-coefficient rigidity | An existing exact kernel-identification method: once an object has the required modular type, two coefficients can determine it in this specialized setting. | The modular type and transformation laws must first be established. Matching coefficients without that hypothesis is insufficient. This is not a general Sturm theorem or an automatic RH kernel identity. |
| `SpectralBridge`, `Interlacing`, `HeckeBridge` + `FiniteCertificate`, `MatrixBlock`, `WidthInduction` | Courant–Fischer comparison, compression interlacing, finite block inequalities with remainder control, and the engine that propagates a proved width step. | The comparison needs its all-vector inequalities. The global width step requires flank and cross-term bounds; the existence of the propagation engine does not discharge them. The finite certificate's sign already connects to Pólya as shown above. |

These are parallel sources of useful mathematics. They should not all be
forced through a new Pólya interface.

## Reuse correction: theta, dilation, and Ward transfers already exist

After the user objected to calling the theta/flow transfer a new next step,
the following existing statements were traced directly and three were freshly
verified through guarded Lean MCP (`September06ExistingTransfer.safe-mcp.json`,
exit 0, 4096 MiB, standard three axioms, no verification warnings):

- `ClassicalRH.Confluence.E_map_dilation`: the E-map exactly transfers positive
  dilations. `InvarianceProposition.E_dilation_eq` already packages this as an
  equality of functions; its range and closed-invariance consequences also
  exist with their stated continuity hypotheses.
- `ZetaThetaSelfDuality.theta_transform_imaginary_axis`: the exact Jacobi
  reflection law for every positive parameter. `ZetaThetaBridge` already
  connects this transform family with the completed zeta functional equation.
- `DirichletCancel.vonMangoldt_unique`: the Ward divisor-sum convolution
  uniquely determines the prime coefficients. `WardSigmaWeld` connects actual
  Brandt row sums to sigma, and `PackingDictionary.sigma_line_weld` connects
  that same arithmetic function to the packing Eisenstein expansion.

The E-map, imaginary-axis theta law, and uniqueness theorem were the three
fresh MCP checks. The adjacent compositions above were source-inspected,
not all freshly checked in this pass. `FrickeDressing` additionally already
has the lattice theta dilation/Fricke transform and the fifteen exact Gram
self-similitude witnesses. `RicciClip` already supplies finite flow-to-photon
convergence under its step-window hypothesis.

The actual theta-to-Pólya-to-Xi chain also exists: `RHClose/PolyaCasimir.lean`
contains `two_polya_eq_casimir_theta`, `RHClose/ThetaKernelTransform.lean`
provides the theta Mellin calculation, and
`RiemannHypothesis/PolyaTransform.lean:703` proves `polyaTransform_holds`
globally. These are existing source results, not additional fresh MCP checks
in this pass. The parent Chapter 15 `YMClay/ThetaShellWitness.lean` also
already implements finite theta-shell/Brandt and Ward identities at q=2,3;
its literal arithmetic uses `native_decide`, so that implementation must not
be reported as meeting the standard-three-axiom verification tier used here.

Do not reassign these as missing transforms or repeat the scalar golden/Lucas
identities as a new route. A claim about an additional transfer must specify
its exact domain and form. For example, the existing Born branch explicitly
assumes `FiniteBornPositivity.scaffold_born_tower_transfer`, convergence of
its particular Born witness to `weilForm` on every deep window; the operator
branch explicitly takes `Transport.TransportHypothesis`. Those exact inputs
must be traced to a supplier, rather than labeling all theta/flow machinery
unfinished. This observation is scoped to those consumers and is not an
exhaustive claim about every route in the corpus.

For the existing positive-form width route at the top of this map, even the
sign transfer is already complete: `existing_base_gives_gap_region` in
`September06RHReuseComposition.lean` gives the unconditional small-width
Pólya gap. Its existing clean selected check remains the receipt. To extend
that route globally, the specific input is `TheClose.StepClosure c` for a
`c > 1`; `stability_of_step_closure` already supplies the induction. This is
the next estimate to investigate on that route, not another transform map.

## Other RH constructions retain their own targets

- **de Bruijn:** the finite polynomial budget, product-limit and transform-limit
  modules already exist. The applicable uniform strip, factorization and limit
  hypotheses must be supplied; the remaining original `DeBruijnBudget` targets
  still contain `sorry`.
- **Lee–Yang:** use the corrected weighted/centered doors and their finite
  zero-location theorems. The task is to construct the required Xi approximants.
- **Connes/Hurwitz:** the zeros-of-limits endpoint is already proved. The actual
  minimizer-to-comparison-transform estimate remains the substantive input.
- **Hankel:** positivity and moment growth remain useful. The current
  `HankelConvergenceObstruction.no_hankel_convergence` excludes scalar-normalized
  raw characteristic polynomials; it does not exclude all changed constructions.
- **Arithmetic form dictionaries:** preserve the Hecke, class-number and trace
  identities. The current point-sampling obstruction is a theorem about that
  coefficient map, and the old 094 ledger records a failed sampler. Neither
  discards every possible arithmetic representation.

Current statements, exact hypotheses, and historical receipts for these
chains are separated in the
[RH research audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06RHResearchBricks.md>).
The [packing/API audit](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06BroadPackingBricks.md>)
records eleven exact input/output interfaces. The
[legacy comparison](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06BroadLegacyBricks.md>)
distinguishes older-only material from identical active copies. In particular,
the inspected Chebyshev–Ihara and several Confluence files are already identical
to their active versions: they need no port or RHClose reexport.

## Coverage and evidence

The no-ignore source census covers Chapter 16, Chapter 14, and the Chapter 14
experiment directory, including vendored source stored there. It indexes
10,088 file paths and 3,295 Lean file copies, with 1,681 distinct byte contents
and 910 duplicate groups. These are navigation counts, not proof totals or
claims that every body was read. `.lake` package checkouts, build/cache files,
and verification directories were excluded from this mechanical census;
selected existing verification receipts were read separately. The targeted
audit also used the existing library and SpherePacking indexes.

- [File locations and Lean source hashes](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06RHBricks.files.tsv>)
- [Mechanical declaration locations](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06RHBricks.declarations.tsv>)
- [Exact duplicate groups](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06RHBricks.duplicates.json>)
- [Census method and limits](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06RHBricks.census.json>)

Four existing declarations passed the actual guarded Lean MCP axiom checks at
4096 MiB. The earlier diagnostic attempt completed on `FrobeniusTrace` but
reported two existing tactic-style linter warnings; the strict guard stopped
that session before the theorem checks. That record is retained separately,
and is not called a warning-free file audit. The subsequent isolated theorem
checks all returned the standard three axioms and no verification warnings.

The three reuse compositions passed the serialized selected CLI check at the
existing 6144 MiB analytic-import allowance. There was no CLI/MCP overlap, at
most two MCP file workers, and no dependency or full-project build. All three
Sol agents performed source/receipt audits only. Original proof sources and
Chapter 4 were not edited.

## Rule for the next proof assignment

Name the existing consumer theorem, its exact input, the closest current
supplier, and the specific mismatch to resolve. Check other namespaces and
byte-identical copies first. If the types already fit, compose the existing
results. If they do not, isolate the missing estimate without replacing it
with a new assumption. Counts of wrappers or audited declarations are not
counts of new mathematics.
