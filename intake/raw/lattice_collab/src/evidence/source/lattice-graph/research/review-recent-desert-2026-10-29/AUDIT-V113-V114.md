# V113/V114 audit before the next desert proof

Audit only, 2026-10-29. Fixed inventory window: **14:49:12–17:49:12 PDT** (21:49:12–00:49:12 UTC). No new proof, discovery run, web search, or edit to a prior research artifact was performed.

**The next uniform-return analytic step already has a detailed paper derivation. It needs formalization, not a fresh search for stereographic coordinates, gradient numerators, cutoffs, or an integration-by-parts mechanism.** That derivation does not provide the separate signed upper bound required by the desert gate.

## Coverage and evidence

`COVERAGE-V113-V114.json` assesses every assigned entry in the fixed `INVENTORY.json`: **96/96 files**, comprising 50 in V113 and 46 in V114. There are 32 Markdown documents, 17 Python sources, 19 JSON outputs/manifests, 17 logs, seven Lean files including duplicate bundles, three CPython caches, and one NumPy archive. Total inventory size is 3,147,265 bytes.

Text inspection addressed definitions, actual hypotheses, proof arguments, executable assertions, output assignments, provenance, and scope limits. Binary inspection addressed all array headers, archive CRC integrity, hashes, and linkage to readable source. It did not treat bytecode or a data archive as a proof. Every file has a separate assessment, limitations, hash, and source citations in the coverage JSON.

All **46 V113** and **45 V114** recorded manifest hashes still match. The original `Generations/Octavians24.lean` hash remains `65db7bd884837aad5b502ec7e060af4d9cf5611cdc8e2d19edbe66cb329e8458`. V113's certificate bundle is byte-identical to its scoped Lean source. V114's bundle contains the four corresponding source modules. The saved final logs contain 12 and 42 standard-axiom reports respectively, with no errors or `sorryAx`. The three V114 `attempts/` logs contain failed intermediate compilations and are explicitly excluded from successful proof evidence. This audit inspected saved compilation evidence; it did not freshly compile or rerun the research programs.

Older dependency context checked includes the original multiplication/norm/lattice declarations (`research/lean-generations-2026-10-26/Generations/Octavians24.lean:36,46,58,75,84,106`), the original-table parser and shell-validation checks (`research/novel-V110-desert-2026-10-29/dimensions/angular_independent.py:18–36,93–103`), and the previously reviewed V115/V116 actual-object/formalization interfaces. The cached-shell path is the older `vision-V105-hecke-commutator/shells.npz`; its completeness remains a stated input to the external finite computations, not a theorem inferred from a search plateau.

In the citations below, `V113/` abbreviates `research/novel-V113-natural-readout-2026-10-29/`, and `V114/` abbreviates `research/novel-V114-signed-return-2026-10-29/`.

## The analytic route already exists, in detail

The controlling source is **`V113/readout/UNIFORM_RETURN.md`**. It gives a paper proof, with unevaluated absolute constants, of a power-decay estimate for distinct same-shell phase overlaps and then for the full return amplitude. Its successive steps are:

1. **Polynomial sublevel volume** (`:19–48`). The one-variable argument chooses separated points in the small-value set and applies Lagrange interpolation. Dimension induction selects a coefficient polynomial and balances the exceptional fibers. The paper obtains exponent `1/(nd)`. This is a universal paper argument, not an empirical fit or an invocation of sampled polynomial values.
2. **Arithmetic profile separation** (`:50–78`). In original coordinates, the normalized degree-eight profile has denominator `12^8 n^4`. The cross-gradient numerator has degree 15 and denominator `12^16 n^8`. If it vanished identically, the profiles would be proportional; their equal sphere maximum one forces equality. A fixed metric change and finite-dimensional norm equivalence then turn the integer coefficient separation into a sphere supremum lower bound. Irrational orthonormal coordinates are not asserted to retain integral coefficients.
3. **Two stereographic charts** (`:80–105`). After moving the differential to orthonormal coordinates, Euler's identity gives a tangential vector field. The chosen degree-15 component is odd, so its absolute maximum is represented on both closed hemispheres. On each unit-ball stereographic chart it is

   \[
   F_j(y(w))=P(w)/(1+|w|^2)^{15},\qquad \deg P\le30.
   \]

   A large hemisphere supremum forces a large numerator coefficient. The chart density and denominator are bounded on the unit ball, and the enclosing seven-dimensional cube supplies the sublevel estimate. Both hemispheres are covered; no generic-chart assumption is used.
4. **Cutoff and integration by parts** (`:107–140`). On the common positive-profile locus the logarithmic phase has gradient `−F/(8 Q_x Q_z)`. With a fixed smooth cutoff of `|F|²/ε²`, the field `V=−8 Q_x Q_z F/|F|²` satisfies `V·∇h=1`. Its cutoff divergence costs `O(ε^−2)`. Because each profile is nonnegative, its gradient vanishes at every real zero; hence either profile zero forces `F=0`. The cutoff therefore vanishes in a neighborhood of every clock singularity, permitting a smooth zero extension and ordinary integration by parts on the closed sphere. The uncut clock is **not** assumed to lie in `H¹`.
5. **Optimization and complete-shell sum** (`:142–175`). The paper's `1/210` sublevel exponent yields overlap error `C(n^16/|t|)^(1/421)`. The `1/r_n` amplitude normalization leaves a cost of `r_n`, not `r_n²`. The paper uses cubic shell growth and obtains the displayed exponent 1279. This gives uniform decay over every fixed polylogarithmic range, without a numerical threshold.

The same details are independently discussed in `V113/clock/REVIEW-uniform-return.md:8–48` and `V113/invariant/REVIEW-source-return.md:62–107`. Those reviews are additional scrutiny of a paper argument; they are not additional kernel proofs.

**What must not be repeated as a new discovery:** the degree 15 → stereographic degree 30 observation, the two-hemisphere argument, the denominator `12^16 n^8`, the special cutoff that avoids all profile divisors, the `ε^−2` integration-by-parts loss, and the same-height uniform-return construction. They are already explicitly present here.

**What must not be copied as already formalized:** the paper's exact `1/421` rate and cubic shell exponent. V116 has a proved but weaker box exponent `1/3840` in seven variables and degree 30, and the currently available elementary formal shell bound is quartic. A Lean completion may use these sufficient weaker inputs and obtain different powers. It must derive those powers from its actual proved inputs rather than importing the old displayed rate as a constant.

## Complete shells, individual heights, and original weights are already retained

`V113/readout/NATURAL_READOUT.md:135–180` defines the full two-step eighth-root return using **all** ordered shell pairs and proves on paper

\[
R_n(t)=n^{-it}A_n(t),\qquad A_n(t)=\|B_n g_t\|^2.
\]

The prefactor is `1/r_n` for `r_n²` paths. The radial phase is at the original height `t`; no independent torus phase or substituted height is introduced. Its all-height strict positivity uses a separate beta/Gamma constant-mode argument (`:154–172`). The exact return identity has subsequently been formalized for the canonical shells in V115; the V113 Gamma strict-positivity proof must not be conflated with that later formal identity.

`V113/readout/GATE_TRANSFER.md:9–50` explicitly extends the construction and paper amplitude bound to **every integer shell `n≥2`**, including prime powers. It uses inverse closure and norm homogeneity directly, not unproved multiplicativity of nonassociative shell operators. Lines 54–102 retain

\[
w_n(X)=\Lambda(n)n^{-1/2}(1-\log n/\log X),
\quad 2\le n\le\lfloor X\rfloor,
\]

and the same individual height in the clock and `cos(t log n)`. The fixed normalization `L_n` is arithmetic, independent of height. The paper's comparison is uniform over all `2≤X≤(log|t|)^a` for each fixed `a>0`; it is not an average in height and does not substitute a collection of nonuniform fixed-shell limits.

`V114/DeterministicTransfer.lean:60–92` genuinely uses these Mangoldt weights and prime powers. Its amplitude-error hypothesis is explicit. Lines 104–130 prove transfer of eventual upper bounds **assuming** a uniform comparison error tending to zero. They do not prove that analytic comparison or a signed upper bound. `V114/PROOF_STATUS.md:8–25` records this correctly.

Therefore there is no need to rediscover the height connection. There remains a need to finish its uniform analytic formalization and then supply a separate signed estimate. The paper itself says the latter is still open (`V113/readout/GATE_TRANSFER.md:122–131`).

## Other existing objects that should not be rediscovered

| Existing result or object | Actual evidence and limits |
|---|---|
| Four binary planes preserving the full clock, and their lattice norm forms | `V113/readout/NATURAL_READOUT.md:34–106`; exact symbolic original-table block classification in `left_clock_stabilizer.py:28–91`, with bounded shell checks at `:94–108`. The analytic one-step limit is a paper argument. Primes excluded by that one-step response are retained by the full two-step return. |
| Signed two-plane covariance kernel and fifteen balanced plane powers | `V113/SOURCE_KERNEL.md:12–128`; analytic Gaussian/Laguerre derivation plus exact symbolic angle checks. Positive norm energy does not make the source measure positive and does not upper-bound the signed gate. |
| Binary-family overlap square at every height | `V113/clock/TWO_BLOCK.md:7–93`; exact original-table two-block matrix plus analytic independence/Hopf/addition arguments. Finite beta checks verify normalization; scalar zeros of the pair factor remain possible. |
| Nonzero full prime commutator at every nonzero height | `V113/clock/MONODROMY.md:9–168`; paper complex-divisor continuation plus earlier nonzero source input. This is spatial `L²` nonvanishing, not nonvanishing at every spatial evaluation. The constants program checks denominator arithmetic only. |
| Commuting five-dimensional invariant degree-32 block and its 3+2 splitting | `V113/invariant/INVARIANT_BLOCK.md:18–158`; exact rational matrices from null-cone evaluation, plus explicitly stated E8 invariant-ring and harmonic-theta inputs. Modular extensions at degrees 34,36,38,40 (`:160–176`) do not prove rational vanishing there. |
| Actual source's first nonzero tensor at degree 32 | `V114/source/SOURCE_DEGREE32.md:23–164`; paper Jacobi/harmonic reduction plus two complete modular path replays. The small Lean file does not verify the shell sums or analytic projection. The finite-group sector conclusion concerns `H_fin`, not `H_all` (`:207–225`). |
| Four rational lines per nonidentity collision class; uniform bounds on `L_n` | `V114/collisions/COLLISIONS.md:58–164`; paper descent plus four exact 64×8 kernel systems. The full shell classifications are only for `n=1,2,3,5` (`:166–196`). No all-prime norm-squareclass theorem is inferred. |
| Nontracial limiting state, ordered words, and return covariance | `V114/returns/WORD_STATE.md:9–169`; paper state/coset argument with separate Lean rational witnesses. Positive covariance is not free independence and does not license cyclic reordering. |

The ordered-word extension of the uniform method is also already derived: `V114/returns/WORD_STATE.md:171–218` retains the word order and tracks denominator `12^(8k)N^4`. Its growing-word range is a paper consequence of the same sublevel/IBP proof, not a new independent estimate. The signed second-moment identity (`:220–259`) retains the original coefficients and height, but its base-coset contribution is **`G_X(t)^2` itself**. The positive remainder supplies no upper bound for that component. Reusing this identity as if positivity proved cancellation would be circular.

## What the programs and Lean files actually certify

The per-file JSON records all programs and outputs. The important boundaries are:

- `uniform_constants.py:15–38` parses original table/basis data, checks an explicitly written degree-eight polynomial has integer coefficients, and verifies rational optimization/summation exponents. The degree-15/degree-30 and all-integer-extension output fields (`:45–55`) are descriptions of the paper argument. No stereographic map, cutoff derivative, divergence integral, or universal height bound is executed there.
- `source_kernel.py:35–83` checks exact symbolic rotation and principal-angle identities, including the two-parameter family, and four initial kernel coefficients. **Small wording discrepancy:** `V113/REFEREE.md:9–12` says this script also checks the phase mean/variance constants, but `source_kernel.py:95–96` only emits them as strings. Their analytic justification is separate. No old file was changed to repair that wording.
- `invariant_exact.py:72–108` performs arbitrary-precision Gaussian-integer/rational evaluation and records a rational zero commutator. The dimension and action-preservation arguments needed to interpret the matrix are stated separately in the paper. `second_prime_action.py:44–101` validates the stored matrices at fresh points and another modulus. Neither finite modular checks nor stored rational matrices are a Lean proof of the full invariant-theory reduction.
- `exact_collisions.py:36–96` compares every integer coefficient in each 108-entry key. The archive contains 19,588 full fingerprints, the four multiplicity rows, and class indices for all four cached shells. All ZIP members passed integrity checking. This is not probabilistic hash equality, but shell completeness and the criterion still require their stated proof provenance.
- `degree32_source.py:49–90` and `degree32_source_independent.py:40–93` retain all 14,515,200 paths per ordering, with different exact modular algorithms. Their residues are 23013 modulo 65537 and 462719 modulo 1000033. They are decisive finite nonzero evidence under the paper reduction, not a numerical height scan. Under the user's full-Lean requirement, the shell enumeration/projection chain remains pending.
- `SourceJacobi.lean:97–209` proves polynomial identities and rational data. Its named derivative expressions are explicit polynomials; the file does not prove the analytic derivative or spherical-integral identification. Lines 197–203 verify arithmetic of supplied residues, and lines 205–209 assume the residue relation. These do not verify the provenance of the two shell checksums. `source_norm_certificate.py:11–41` likewise checks CRT and rational constants conditional on those external residues and the paper reproducing-kernel argument.
- `NaturalReadoutCertificates.lean:7–69` proves scoped algebraic implications and constants, not monodromy or oscillatory estimates. `NontracialWitness.lean:52–135` and `CollisionWitness.lean:47–84` prove universal rational-coordinate algebra about their local definitions. These are useful exact witnesses; they do not by themselves formalize the state limit, full lattice membership, Galois descent, or the original-model cast bridges later addressed in V115.

No finite or average calculation in these directories establishes the missing signed upper estimate. The clean compilation logs do not enlarge the theorem statements beyond their actual hypotheses and definitions.

## The next theorem, without duplicate discovery

The next useful formal endpoint is the **uniform spherical small-cross-gradient estimate for the actual normalized profiles**, using V116's already-proved noncollision coefficient separation and box theorem. Its intended quantifiers must cover every `n≥1`, every `k,l` in the canonical complete shell `shell n`, every noncollision, and every positive tolerance, with a constant independent of those choices. This requires formalizing the fixed metric change/norm comparison and the already-derived two stereographic hemispheres. The polynomial differential must be transported as a covector before identifying its associated weighted/Euclidean gradient vector.

After that, formalize the existing smooth-cutoff divergence/IBP argument to bound the actual `pairOverlap` uniformly at each `|t|≥1`. Then V116's exact off-collision pair decomposition and quartic shell bound supply the return-amplitude error. V115's actual return identity and original-weight observable, followed by V114's deterministic transfer, connect that estimate to the same-height desert comparison. This is a clear formalization dependency chain; it does not require another Python discovery run.

The separate **fresh mathematical obligation** remains a noncircular signed upper bound for the fixed-normalization natural-return observable, retaining the original Mangoldt taper and every sufficiently large individual height throughout each fixed polylogarithmic range. Neither bounded positive amplitude, every-height commutator nonvanishing, a finite invariant block, nor the positive covariance identity supplies it. Any further RH conclusion must also meet the precise actual-ζ interface audited separately; an exact height connection alone is not that interface.

This audit identifies existing work to reuse and the exact remaining proof steps. It adds no new mathematical result and leaves every prior artifact intact.
