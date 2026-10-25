# The Riemann Hypothesis — the proof path, latest (updated 2026-09-13)

*This supersedes the route maps of 2026-09-03 and earlier for direction.
`PROOF_ROUTE_2026-09-11.md` is the same night's audit trail (what was tried and
closed); this file is where we go. The 2026-09-12 checkpoint immediately below
supersedes the older proposed Steps 1–4 where they conflict. Receipts are
`16_riemann_hypothesis/sage/NNN_*.sage` with `_out/` unless a chapter path is
given. Tiers: [T] theorem-grade · [C] computation-grade · [I] identification.*

---

## Global reset after the finite-pressure detour (2026-09-12)

Do **not** promote the finite pseudoinverse/Bessel construction in Section G
to the proof's main spine.  It is a possible local realization of a
tooth-resolved lift after the global arithmetic data have been chosen.  It
does not construct the golden tower, prove that the relevant levels are
cofinal, or prove the graph-to-Pólya transport limit.  In particular, the new
`CanonicalPressureLift.lean` is an optional finite solver, currently outside
the production `RHClose.lean` import surface; its exact finite estimates do
not advance any of these three global obligations by themselves.

The live argument is the complete cross-level chain, read in this order:

```text
every level in a cofinal prime-level tower P
  -> the full Hecke wave T_Q(P), for every prime Q <= P
  -> every von-Mangoldt tooth Q^e <= P by the Hecke/Frobenius recursion
  -> the ramified Brandt endpoint T_P(P) = epsilon_P = -w_P
  -> photon + every golden copy present at P + complementary-cusp transport
  -> the level-aligned Pólya residual
  -> the exact golden orbit coefficient 1/8
  -> GoldenFamilyGap
  -> RH.
```

Lean already verifies the conditional composition of that chain in
`InvoluteQToP.lean` and `ToothResolvedCarrier.lean`: finite nonnegativity, the
literal arithmetic partial-sum limit, the golden `1/8` rewrite, and the
RH consumer are not the missing step.  What must not be hidden in a generic
finite map is the global input:

1. a genuine prime-level `GoldenPrimeWaveFamily` and a cofinal enumeration of
   its levels;
2. the full finite transport identity at each such level, with the photon,
   every golden copy, and the complementary cusp carrying the correct window
   coefficients; and
3. the resulting cross-`P` transport limit to `goldenPolyaLevelResidual` (or
   the equivalent two energy/norm limits).

There are two different sets called “golden primes” in the receipts, and the
global proof cannot conflate them.  The inert set `(5/P) = -1` is an arithmetic
prime family, but receipt 334 found an actual golden Hecke factor at only nine
of forty inert primes below 400.  Conversely, the resonance-family condition
`T^2+T-1 | charpoly(B_2(P))` is exactly what supplies the orbit trace `-1` and
hence `1/8`.  This distinction does **not** force a cofinal resonance-family
theorem: `GoldenOrbitFamily.Orbit P` may be empty at levels with no golden
factor, and `goldenFamilyGap_iff_rh` needs only one chosen nonempty orbit
`p_0,i_0`.  Thus the cofinal tower may run over all prime levels (or a proved
cofinal arithmetic subfamily), retaining every actual golden copy where it
occurs, while one known golden orbit anchors the coefficient.  The structure
name should not be read as a nonemptiness assertion at every level.

There is a more serious composition gap.  The present theorem
`rh_of_golden_prime_wave_dirichletMatch` uses `G.levelPrime`, `G.tower`, the
cofinality data, finite energy nonnegativity, and the one golden `1/8` rewrite.
It does **not** use `G.waveA`, `G.waveB`, `G.complementTrace`,
`G.cusp_trace_split`, or `finite_golden_prime_wave_decomposition`.
`GoldenPrimeWaveDirichletMatch` assumes the energy-to-Pólya residual limit
directly, so the receipt-336 photon/golden/complement trace wave has not yet
been wired into the RH-closing transport.  The next global construction must
make that dependency explicit: derive the finite window energy or discrepancy
from the complete trace-wave decomposition and then prove its cross-`P` limit.
An arbitrary finite solver for vectors cannot substitute for this derivation.

This is the present global audit boundary.  Receipt 335 proves the local
endpoint and receipt 336 checks the full `Q -> P` wave at nine levels; neither
proves the cross-level transport.  Until a theorem derives that transport from
the complete wave and proves its limit, further finite adapter, spectral-floor,
or Bessel lemmas are subordinate rather than closing work.

### First repaired global edge: positive trace deficit = summed Dirac energy

`RHClose/GlobalWaveTraceEnergy.lean` now connects the two global objects that
were merely adjacent in `InvoluteQToP.lean`.  If `M` is the reciprocal Eichler
metric, the vectors

```text
e_i^E = sqrt(M.weight i) e_i
```

are its canonical orthonormal coordinate basis.  Lean proves, for every
arithmetic tooth through the level,

```text
sum_i waveLaplacianQuadratic(T_n, e_i^E)
  = height(P) * wavePhotonEigenvalue(P,n) - trace(T_n).
```

It follows without Deligne that the literal all-prime-power trace deficit

```text
sum_{1<=n<=P} Lambda(n)/sqrt(n)
  * (height(P)*wavePhotonEigenvalue(P,n) - trace(T_n))
```

is the sum over `i` of `primePowerWaveEnergy(e_i^E)` and is therefore
nonnegative.  This includes every `Q^e<=P`, not only the base primes.  At every
base prime `Q<=P`, the existing receipt-336 decomposition now rewrites the
same positive quantity exactly as

```text
(height(P)-1)*photon(P,Q)
  - goldenWaveTrace(P,Q)
  - complementTrace(P,Q).
```

`finite_positive_prime_wave_decomposition` and
`finite_positive_prime_wave_sector_nonneg` sum this identity over the complete
moving prime wave.  All ten checked declarations have only `propext`,
`Classical.choice`, and `Quot.sound`; the module and aggregate `RHClose.lean`
compile serialized at 6144 MiB.

This repairs a real wiring omission: the positive Hecke--Dirac carrier now
depends on the global trace wave.  It does **not** prove RH.  The remaining
global theorem is no longer “find some finite vector”: starting from this
specific trace-deficit functional with the window's fixed coefficients, prove
the cross-`P` normalization/transport that produces the Pólya energy and its
variance leg.  The all-prime-power identity currently has the total cuspidal
trace; the golden/copy split is typed only on the base-prime wave, so any claim
that the golden sector itself is resolved at every `Q^e` must additionally use
the simultaneous Hecke/Frobenius recursion rather than infer it from the base
prime statement.

### Second global audit: the first trace moment is not the transport

The level-aspect trace theorem changes the interpretation of the preceding
identity.  Serre's simultaneous trace statement for fixed Hecke index `n`
gives, after the weight-two/prime-level normalization used here,

```text
trace(T_n(P)) / height(P)  ->  1_square(n).
```

This is the theorem behind receipt 313's exact slopes: `1/12` at squares and
zero at nonsquares before division by the Brandt height.  Therefore the
normalized coordinate-basis sum from `GlobalWaveTraceEnergy` tends

```text
sigma_1(n) - 1_square(n),
```

not the unit coefficient multiplying the `n`-th Pólya jump.  The mismatch is
already decisive at the first two prime teeth:

```text
n=2: sigma_1(2)-1_square(2) = 3,
n=3: sigma_1(3)-1_square(3) = 4.
```

No single scalar normalization makes both coefficients equal to one.
`RHClose/GlobalTraceMomentObstruction.lean` now proves the general fixed-finite-
window convergence consequence of a square-moment hypothesis and proves this
two-tooth no-scalar obstruction.  Its five checked declarations have only
`propext`, `Classical.choice`, and `Quot.sound`.  The classical input itself is
not introduced as a Lean axiom.  The primary source is Serre,
[Repartition asymptotique des valeurs propres de l'operateur de Hecke T_p](https://www.college-de-france.fr/media/jean-pierre-serre/UPL942235006964043982_Serre_Re__partition_asymptotique_....pdf),
especially the simultaneous fixed-index trace statement following Proposition
3; the in-project finite check is
`sage/313_squares_only_comb_slope_test.sage:1-95`.

This does not invalidate the positive trace-deficit theorem; it fixes its role.
It is a global diagnostic and a sector-accounting identity, not by itself the
all-window lift.  Taking the trace after summing the complete Eichler basis has
discarded the window-dependent vector/covariance data.  The live object must
therefore be quadratic before the level average: a window-built Hecke
combination `Z_P(f)` and its `Z_P(f)^2`/height Gram (or an exactly equivalent
translated-window coefficient map).  In that quadratic Hecke-algebra product,
the square indicator is the identity coefficient and can match the BRS
square-only channel.  The old point-sampled `BrandtTowerWitness.cCoef` cannot
be reused: `PointSampleTransferObstruction.lean` proves it misses windows whose
autocorrelation is nonzero.  The coefficient map must be built from
`weightedJump Phi f (log n)` or its translated-square integrand, which is the
actual Pólya prime datum already formalized in `WeightedJumpIdentity.lean`.

Consequently the next global theorem is not another finite inverse or an
average-trace limit.  It is the all-level quadratic Hecke-algebra identity that
keeps the window data, removes the photon by Ward/Dirichlet cancellation,
identifies the square-only identity coefficient, and exposes the golden
`q=2` involution block before taking `P -> infinity`.  Its remaining sign or
limit must then be checked for whether it is genuinely new or simply another
form of the RH-equivalent `1/8` Pólya gap.

### Third global audit: the Born square really does regenerate the photon

The proof path already contained the correct quadratic mechanism in receipts
338 and 339, but the finite-pressure detour did not use it.  At every good
prime of every `HeckeTower`, the `k=0` Hecke recursion gives

```text
T_q^2 = T_(q^2) + q I.
```

Thus, on a nonzero simultaneous eigenpacket,

```text
a_q^2 = a_(q^2) + q.
```

The scalar identity channel is created by the square itself.  This is the
local algebraic source of the zeta factor in the Rankin--Selberg identity for
the normalized squared Hecke amplitudes.  Independently, if `psi` is
Fricke-odd then its componentwise Born square is Fricke-even, and its diagonal
Eichler photon load is identically its weighted norm square:

```text
<1, psi .* psi>_G = ||psi||_G^2.
```

These statements are now kernel-checked, level-generic declarations in
`RHClose/GlobalBornSquareChannel.lean`: `pointwiseSquare_invariant_of_odd`,
`weightedPhotonLoad_eq_weightedNormSquare`, `hecke_prime_square`,
`hecke_prime_square_apply`, and `hecke_eigenvalue_square_eq`.  All five print
only `propext`, `Classical.choice`, and `Quot.sound`.  Receipt 338 supplies the
corresponding exact local Rankin--Selberg factor checks at levels 23, 67 and
167; receipt 339 supplies the finite golden-mode support, odd-to-even square,
bright-channel exit and photon-load checks.

This is the global correction to the linear trace route: the photon is not to
be recovered from a normalized first trace moment.  It is regenerated by the
quadratic self-pairing of the cuspidal/golden packet before the level limit.
The nonseparable mixed-place data in the older receipt 093 are therefore part
of the joint square, not an error term that may be scalar-averaged away.

The endpoint involution now acts on that **complete** quadratic wave in Lean,
not only on one moving endpoint term.  The new module
`RHClose/InvolutedBornWave.lean` defines

```text
Psi_(P,s) = sum_(n in s) c_n T_n psi
```

and proves, from `T_P T_n=T_n T_P` and `T_P psi=-psi`, that

```text
T_P Psi_(P,s) = -Psi_(P,s),
<Psi_(P,s), T_P Psi_(P,s)>_G = -||Psi_(P,s)||_G^2.
```

Thus every cross-prime term remains inside a single exact negative norm.  If
`T_P` is read as its cell permutation, the pointwise Born square is even and
its photon load is exactly that same full norm.  The through-level corollary
uses the literal range `1<=n<=P`, so a von-Mangoldt coefficient keeps every
`Q^e<=P` tooth.  The theorem
`goldenOrbitPhase_photonLoad_eq_neg_eighth_endpointInterference` then invokes
the existing golden-root phase theorem, rather than inserting a coefficient,
and proves

```text
orbitTraceCosSq(a+b,2) * photonLoad(Psi^2)
  = -(1/8) * <Psi, T_P Psi>_G.
```

The unequal-embedding completion-of-squares from
`GOLDEN_CROSS_PRIME_INTERFERENCE_2026-09-12.md` is also formalized, with its
positive remainder coefficient proved nonnegative.  More importantly, the
module now defines the cell-by-window wave

```text
boldPsi_(P,s)(i,t) = sum_(n in s) (T_n psi_P)(i) * v_n(t).
```

Every tooth retains its own translated window vector.  The fibered endpoint
theorem is odd for arbitrary `v_n`; its negative norm therefore retains all
`<v_m,v_n>` cross terms and does not collapse the window space to one scalar
per level.  The fibered golden-phase theorem gives the same exact `1/8`
photon/interference identity for this actual vector-valued carrier.  Fourteen
checked declarations compile with only `propext`, `Classical.choice`, and
`Quot.sound`.

This is the exact finite version of the proposed mechanism: **the involution
organizes the cross-prime interference in the complete squared wave, produces
the photon contribution with the golden `1/8` normalization, and leaves the
embedding remainder nonnegative.**  It does not yet identify that finite
photon load with `variance f polyaMeasure`.  The cofinal strict-golden family
with its actual endpoint sign retained, concrete all-index Brandt tower, fixed window map, photon-load/variance
limit, energy limit, and control of the even non-photon/archimedean remainder
remain the analytic/arithmetic work that can close RH.

The analytic tooth coordinates are now fixed by the same symmetry rather than
by an arbitrary placement. For even `Phi` and `f`, the midpoint jump

```text
D_u f(t) = sqrt(Phi(t-u/2) Phi(t+u/2))
             * (f(t+u/2)-f(t-u/2))
```

is odd under the single reflection `R : t |-> -t` for every displacement
`u`. The arithmetic and analytic involutions act on separate factors: the
complete wave is `(-,-)` under `(W_P,R)` and hence is fixed by the diagonal
product `W_P tensor R`. No identification or assumed intertwiner between the
two reflections is needed. This is formalized by nine additional declarations
in `RHClose/InvolutedBornWave.lean`, including the exact half-ratio/
half-product four-endpoint identity and the combined finite decomposition

```text
two-embedding square
  = -(1/8) * <Z,W_P Z>
    + (7/8)||Z||^2
    + [4 w_+ w_-/(w_+ + w_-)^2] ||rY||^2.
```

The last two terms are proved nonnegative for positive embedding weights. The
selected module compiles serialized at 6144 MiB; all nine declarations have
no `sorryAx`.

The first literal all-prime-power probe of this exact midpoint wave is now
`sage/golden_complete_centered_wave_2026_09_12.sage`. It includes all 52 teeth
`Q^e<=167` and forms the two-embedding amplitude before squaring. It confirms
the exact `||X||^2+5||Y||^2` split numerically to `1.1e-19`, but falsifies the
shortcut in which the single level-167 packet or its rational trace part is
already the variance: on the two smooth deficit windows the complete
off-diagonal interference supplies only about `9.18%` and `14.48%` of the
missing archimedean amount. The live mechanism is therefore the cross-level/
full-sector square over the golden levels, with all complementary even
channels retained—not a rescaled 167 packet.

Receipt `sage/344_golden_tower_born_frame.sage` prevents two wrong turns.  A
lower frame bound on the entire independent tooth-coordinate space is too
strong: the strict equal-counting Gram through tooth 13 has two negative
directions after the `1/8` diagonal shift.  And the attractive level-167
coincidence `T_2T_3=-I` is not uniform across the measured strict rungs.  The
uniform algebraic source of the negative norm is the endpoint action on the
whole wave above, not a fixed pair of small primes.  The exact receipt passes;
its optional Petersson-weighted all-level run was deliberately left
unclaimed after the level-167 modular-symbol computation proved too costly.

The boundary remains exact.  A Rankin--Selberg zeta *factor* does not prove the
location of zeta's zeros, and positivity of the squared Dirichlet coefficients
does not imply Weil positivity.  What is still absent is the windowed global
identity showing that this quadratic Hecke packet, with every `Q^e<=P`, Ward
photon cancellation and the archimedean component included, converges as a
form to the translated Pólya Dirac energy while its regenerated photon load
converges to the variance leg.  That is the place where the golden `1/8` must
act.  It cannot be replaced by the local Rankin--Selberg factorization alone.

### Fourth global audit: Petersson transports the vector-valued prime energy, not the `1/8` gap

There is a classical, genuinely quadratic replacement for the failed first
trace.  For a Petersson-normalized cusp basis at level `P`, write

```text
G_P(m,n) = sum_psi omega_psi * lambda_psi(m) * lambda_psi(n).
```

The Petersson trace formula gives

```text
G_P(m,n) = delta_(m,n) + E_P(m,n),
```

where `E_P(m,n)` is the explicit Kloosterman--Bessel term.  In particular, for
every *fixed finite* set of teeth, `E_P(m,n) -> 0` in the level aspect.  A
convenient primary-source statement is Proposition 2.1, equation (2.17), in
[Barrett et al., *One-level density for holomorphic cusp forms of arbitrary
level*](https://arxiv.org/pdf/1604.03224), which states the exact delta plus
Kloosterman--Bessel formula for an orthogonal basis.

This formula keeps the window rather than flattening it.  Put the actual
Hilbert-valued tooth vectors

```text
v_n(f) = sqrt(Lambda(n)/sqrt(n)) * d_(log n) f.
```

Then finite bilinearity gives the exact identity

```text
sum_psi omega_psi * ||sum_n lambda_psi(n) v_n(f)||^2
  = sum_(m,n) G_P(m,n) * <v_m(f),v_n(f)>.
```

`RHClose/GlobalPeterssonLift.lean` now proves nonnegativity for nonnegative
harmonic weights, this vector-valued contraction, its exact-delta consequence

```text
G_P = I  ->  harmonic synthesis energy = sum_n ||v_n(f)||^2,
```

the exact delta-plus-error decomposition, and the concrete majorant

```text
|error contraction|
  <= sum_(m,n) |E_P(m,n)| * ||v_m(f)|| * ||v_n(f)||.
```

Its five checked declarations have only `propext`, `Classical.choice`, and
`Quot.sound`.  This is the correct global quadratic carrier for the Pólya
**prime-energy leg**.  It uses one coefficient for every form and every tooth,
so it is not the obstructed one-scalar-per-level lift and does not enforce a
flat profile.

The existing physics dictionary lands on this same quadratic structure.  The
vector `sum_n lambda_psi(n) v_n(f)` is an amplitude assembled before its norm
square, so its cross-tooth inner products are the literal interference terms.
On the finite Brandt triple, `D_B^2=d^*d=3I-B_2` and the same quadratic form is
the leading entropy-dissipation Hessian after the reciprocal-Eichler change of
variables.  The exact finite normalization is recorded in
`RICCI_THERMO_THETA_CONNECTION_2026-09-12.md:24-57`.  This is a real
energy/fluctuation connection, but interpreting the harmonic family as a
physical ensemble adds no missing analytic lower bound.

The proof boundary is equally important:

1. Petersson orthogonality is over the full cusp basis (with harmonic weights),
   not over the sparse golden orbit alone.
2. Fixed-`m,n` level convergence does not automatically justify the moving
   triangular support `m,n <= P`.  One must first prove a uniform error/tail
   estimate compatible with the already-summable Pólya tooth vectors, or take
   a controlled two-stage limit.
3. Even after that estimate, the identity recovers the already-positive prime
   Dirac energy.  It does **not** imply

   ```text
   D_Phi(f) >= (1/8) * variance_nu(f).
   ```

4. The golden polynomial/orbit trace still supplies exactly the scalar
   coefficient `1/8`; it does not by itself supply an all-window lower bound.
   To close RH from this lane one needs a root-number/Fricke-projected
   cross-level frame whose golden part has a uniform lower frame bound on the
   centered Pólya window space, with the complementary cusp and archimedean
   sectors controlled, or an equivalent global Poisson identity.  Proving that
   lower-frame statement is the actual coercivity step; assuming it would just
   rename `SharpGap`.

Thus the library correction is useful but not a proof: **Petersson supplies the
global non-flat representation of the prime leg; the missing theorem is the
golden/Fricke coercive lower bound that pays the variance leg.**

There is a second global constraint on the endpoint.  The already-proved
summability of `fullWeightedPrimeTerm f` implies that, on every cofinal level
sequence `P_k`,

```text
fullWeightedPrimeTerm f P_k -> 0.
```

This is now the theorem
`moving_level_endpoint_polya_term_tendsto_zero` in
`GlobalTraceMomentObstruction.lean`.  Hence the Brandt endpoint
`T_P(P)=epsilon_P=-w_P` is a real boundary
and commutation law, but the single moving endpoint cannot supply a nonzero
limiting Pólya payment.  The involution must constrain the complete
`Q^e<=P` quadratic wave (or appear with a separately justified compensating
normalization); an argument that points only to the endpoint has lost the
global sum.

---

## 0. Survival checkpoint — the two `1/8` reductions are already in Lean (2026-09-12)

Do **not** compact the phrase “the `1/8` reduction” into “the `1/8` theorem is
missing.” There are two exact, clean, but differently typed `1/8` results in
the current Lean tree.

### A. The de Bruijn `1/8` threshold

`RHClose/DeBruijnStrip.lean:902-908` proves

```lean
theorem realRootedApprox_H_eighth : RealRootedApprox (H (1 / 8))
```

and `RHClose/DeBruijnStrip.lean:910-919` proves

```lean
theorem lambda_le_eighth : Lambda ≤ 1 / 8
```

This is unconditional de Bruijn large-time control. It is the reduction/floor
used by receipts 323–326; it is not the desired `Lambda ≤ 0` conclusion.

### B. The Pólya form `1/8` reduction

The exact infinite identity is already proved in
`RHClose/PolyaWeightedIdentity.lean:52-60`, and the correction is proved to be
the variance of the normalized Pólya probability measure in
`RHClose/PolyaProbability.lean:190-200`. They are now composed in production
Lean at `RHClose/PolyaSpectralGap.lean:25-31`:

```lean
weilForm x (fun w => Phi w * f w)
  = polyaWeightedEnergy f - (1 / 8) * variance f polyaMeasure
```

The same file defines the exact sharp form proposition at lines 33–36 and
proves

```lean
theorem sharpGap_iff_rh : SharpGap ↔ RiemannHypothesis
```

at `RHClose/PolyaSpectralGap.lean:38-52`. This is the global `1/8` **reduction**:
RH has already been reduced, without Deligne or a Satake-circle hypothesis, to
the explicit spectral/Poincaré inequality for the Pólya–Weil Dirac form.

Moreover, the actual `1/8` inequality is already proved locally, not merely
guessed. `RHClose/verification/September06RHReuseComposition.lean:30-35`
gives an unconditional `X₀ > 1` such that every window with `1 < x < X₀`
satisfies

```lean
(1 / 8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f
```

and lines 18–28 give the direct transfers from `StabilityAt` and from a finite
head certificate. `RiemannHypothesis/TheClose.lean:117-133` then states the
precise globalization interface: `StepClosure c`, for one `c > 1`, propagates
the unconditional base to all widths.

### C. The golden-prime `1/8` normalization

This is a third exact brick. The primary identity is not merely the reciprocal
Ramanujan-edge scale; it is the Chapter 5 **golden orbit-trace Hashimoto
phase**. Keep the two prime variables separate:

- `p` is the **level prime** running up the golden/Brandt tower;
- `q` is the **Hecke prime** used at each level.

Every two-dimensional golden block has characteristic polynomial

```text
T^2 + T - 1,
```

so the sum of its two roots, hence its rational orbit trace, is `-1`. Chapter
5 defines the aggregate phase by

```text
cos^2(theta_q) = Tr(a_q)^2/(4q).
```

At the Hecke prime `q=2` this gives the exact identity

```text
cos^2(theta_2) = (-1)^2/(4*2) = 1/8.
```

This is a statement over the **whole resonance family**, not just the
`p=167` block. Here “golden level prime” means the original receipts
129–131 condition

```text
T^2 + T - 1 divides charpoly(B_2(p)).
```

Those receipts found 28 such levels through `p=3600`, with multiplicities:
`p=251` and `2777` have two orbit copies, while `1319` and `2039` have three.
The census is finite computation, but the implication “each copy of this
quadratic factor has trace `-1`, hence phase `1/8` at fixed Hecke `q=2`” is
algebraic and level-independent. Later receipts 327/334 also use “golden
prime” for the different inertness condition `(5/p)=-1`; that broader set
must not replace the resonance-family definition in this `1/8` statement.

The source is `05_brandt_hamiltonian/chapter.md:1465-1475`; its connection to
the electron anchor and its level independence for every two-dimensional
golden block are at `chapter.md:1599-1621`. Receipt
`05_brandt_hamiltonian/sage/29_electron_anchor_is_the_hashimoto_phase.sage`
computes the orbit block and phase at lines 34-57, checks the golden-level
census at lines 83-103, and records the crucial distinction at lines 105-152:
this is the phase of the **orbit trace**, not either individual Satake
eigenangle.

This exact arithmetic is now typed in `RHClose/GoldenEighth.lean:52-107`.
`goldenOrbitTraceCosSq_eq_eighth` derives it directly from the two roots of
`T^2+T-1`, using `ClassicalRH.WickFunctionalEquation.orbit_a_vieta`; it has no
Ramanujan/Deligne or critical-circle hypothesis. `GoldenOrbitFamily` carries
both indices explicitly—level `p` and orbit copy `i`—and
`GoldenOrbitFamily.orbitTraceCosSq_eq_eighth` proves the same `1/8` at every
indexed level and every copy, including the higher-multiplicity levels.
This family statement is only the fixed-`q=2` anchor repeated across level
primes. It is not the moving Hecke wave `q -> p` and must not be substituted for
receipt 335's level-prime involution.

Receipt 321 independently proves arithmetically that the golden window

```text
q^2 - 3q + 1 < 0   ⟺   φ^(-2) < q < φ^2
```

contains the unique prime `q = 2`
(`sage/321_p_q_phi_the_golden_window.sage:26-31,144-173`). At that prime the
three exact squared scales are

```text
Ramanujan edge: 4q = 8
photon:          (q+1)^2 = 9
golden trace:    5q = 10
```

(`sage/321_p_q_phi_the_golden_window.sage:175-183`). Hence the Pólya
coefficient is exactly the reciprocal edge-square scale:

```text
1/8 = 1/(4q),  q = 2.
```

The same Lean file also types the independent window route. Theorem
`prime_eq_two_of_inGoldenWindow` proves the prime selection;
`inverseEdgeSquare_eq_eighth_of_golden_prime` proves the edge coefficient;
`edge_photon_golden_squares_of_golden_prime` packages the exact `8,9,10`
triple. The new `goldenPhase_eq_inverseEdgeSquare` snaps the two normalizations
together:

```text
orbitTraceCosSq(-1,2) = inverseEdgeSquare(2) = 1/8.
```

`GoldenOrbitGap a b` now puts the trace of the golden roots directly into the
all-window Pólya inequality. Given the two polynomial equations and `a ≠ b`,
`goldenOrbitGap_iff_sharpGap` and `goldenOrbitGap_iff_rh` make the direct
connection at `RHClose/GoldenEighth.lean:167-184`. More strongly,
`GoldenFamilyGap F` quantifies that inequality over every level prime and
every orbit copy in an indexed golden family;
`goldenFamilyGap_iff_sharpGap` and `goldenFamilyGap_iff_rh` prove that this
whole-family statement is exactly the same sharp gap/RH proposition, provided
the family contains an orbit (`GoldenEighth.lean:186-212`). Finally
`goldenPhaseGap_iff_goldenEdgeGap`, `goldenPhaseGap_iff_sharpGap`, and
`goldenPhaseGap_iff_rh` show that the fixed trace and edge presentations lose
no logical content. All declarations print only Lean's standard axiom trio.

These modules are not isolated receipts: `RHClose.lean:59-60` imports both
`PolyaSpectralGap` and `GoldenEighth` into the production `RHClose` surface.

The September 11 coordinate audit must remain attached to this brick. Receipt
324's apparent improvement `Lambda' ≤ (log 2)^2/8 < 1/8` was retracted: after
the forced change from the graph coordinate to the zeta coordinate the strip is
exactly `1/2`, so the bound is exactly `1/8` and the gain is zero
(`sage/326_pencil_strip_coordinate_check.sage:14-27,102-145`). The golden-window
selection of `q = 2` was explicitly unaffected (lines 141-145).

What survives is important: the golden polynomial supplies trace `-1`, the
orbit-trace phase supplies `1/8`, and the independent golden-window arithmetic
selects the same `q=2` and hence the same inverse edge-square. The
golden-level Frobenius/Fricke involution supplies the commuting symmetry. None
of these statements uses a new Deligne or Satake-circle premise.

The finite `q=2` spectral anchor and the constant are therefore both present.
The live chase also uses the rest of the Hecke wave, ending at `q=p`; it is not
legitimate to freeze that transport at `q=2`. The remaining global question is
whether the moving finite quadratic forms (or their tower limit) identify with
the log-scale Pólya energy for every window. Receipt 343 explicitly stops short
of that isometry at `sage/343_spectral_triple_reentry.sage:40-46`; so an adapter
must be a theorem elsewhere, not inferred merely from equality of constants or
from the local pencil circle.

### D. The September 11 moving pencil: `q -> p -> W_p`

Receipt 335 contains two related but distinct constructions
(`sage/335_involute_q_to_p.sage:4-34`). First, at a fixed level prime `p`, the
good-prime wave `B_2(p), B_3(p), ...` terminates at the level-prime operator

```text
B_p(p) = W_p.
```

At this endpoint the good-prime quadratic recursion is replaced by the
degree-one local factor `1/(1-eps*p^(-s))`; the receipt checks
`a_p(f)=eps=Brandt W_p` and `a_(p^2)=a_p^2` at its tested golden factors
(`sage/335_involute_q_to_p.sage:81-128`). Second, its Born-rule double copy
retains the spectrum of `B_2(p)` but changes the pencil norm from `2` to the
level `p`:

```text
Z_p(u) = det(I - u B_2(p) + p u^2 I).
```

The root condition `lambda^2 <= 4p` puts each quadratic factor on
`|u|=1/sqrt(p)`. Nontrivial `B_2` modes enter from `lambda^2<=8<=4p`; the photon
`lambda=3` is separate and enters directly from `9<=4p` for `p>=3`. Under
`u=p^(-s)`, the latter roots have `Re s=1/2`. Receipt 335's computation and its
category warning are at lines 130-198: these are local-factor roots (poles of a
finite reciprocal product), not zeros of the global zeta function.

This exact mechanism is now typed in
`RHClose/InvoluteQToP.lean`. `InvolutedHeckeTower` is the minimal extension of
the existing good-prime `HeckeTower`: it adds only that the already-indexed
level operator `T p` is involutive and fixes the photon
(`InvoluteQToP.lean:39-72`). Commutation at the endpoint is not a new field;
it follows from `HeckeTower.commute`, which already ranges over all indices.
`BrandtHeckeCompatibility` is the adapter to the older
`TowerSystem.BrandtSystem`, identifying its `B` with `T 2` and its level
operator with `T p` (`InvoluteQToP.lean:74-100`).

The finite positive form was also already much farther along than this route
map recorded, but receipt 343 fixes its exact shape: the carrier for the
von-Mangoldt ledger is the **linear** Hecke Laplacian

```text
sigma_1(n) I - T_n = d_n^* d_n,
```

not the older double-index height Gram. `wave_photon_eigen_through_level` and
`wave_row_sum_through_level` prove the uniform wave law on every integer index
`1<=n<=P`, including every prime power and the ramified endpoint
(`InvoluteQToP.lean:139-166`):

```text
T_n 1 = sigma_1(n) 1     for n<P,
T_P 1 = 1.
```

`HeckeEichlerMetric` records the reciprocal Eichler weights
(`InvoluteQToP.lean:170-179`). `waveLaplacianQuadratic_nonneg_through_level`
then derives positivity directly from nonnegative Hecke entries, those Ward row
sums, and the Eichler relation (`:181-207`); no Ramanujan/Deligne circle bound
is used. Nonnegative von-Mangoldt coefficients give the finite linear energy
`primePowerWaveEnergy>=0` over the literal ledger `1<=n<=P` (`:209-251`).
`PrimeJumpRealization` states the exact tooth-by-tooth isometry to the Pólya
prime jump, and `primePowerWaveEnergy_eq_fullWeightedPrimeEnergyTo` proves the
resulting finite prime-sector equality (`:253-276`). The older height-Gram
lemmas remain in the file as a valid positive construction and historical
example, but they are not the preferred receipt-343 carrier.

The moving wave's index is now stated literally rather than left implicit:
`primeWaveSupport P` is the finite set of **all primes `Q <= P`**
(`InvoluteQToP.lean:278-308`). Thus every golden rung carries

```text
T_2(P), T_3(P), T_5(P), ..., T_P(P),
```

with the ordinary coprime Hecke law below `P` and the involutive ramified law at
`Q=P`. Theorems `exists_prime_base_in_wave_of_isPrimePow_le` and
`exists_prime_base_in_wave_of_vonMangoldt_ne_zero` prove that every nonzero
von Mangoldt tooth `n<=P` is a power `Q^d` of a base prime already in this wave
(`InvoluteQToP.lean:314-329`). Prime powers are therefore not additional
moving-wave points. For every
nonterminal `Q<P`, `frobTrace_photon_at_prime_below_level` and
`frobSeries_eq_at_prime_below_level` invoke the existing first-kind
Dickson/Frobenius recursion and Newton identity: all `Q^d` terms are generated
from `T_Q`, and their series is the logarithmic derivative of the good local
Euler factor (`InvoluteQToP.lean:346-367`; the underlying identities are
`FrobeniusTrace.lean:53-117,170-298`). At `Q=P` the quadratic good-prime
recursion is deliberately replaced by the degree-one involution factor
`1-eps*u`.

The receipt-336 first split is typed at `InvoluteQToP.lean:461-478` (photon plus total
cusp). `GoldenPrimeWaveFamily` then supplies the genuinely global indexing:
every golden level `P`, every golden orbit copy at that level, both conjugate
wave coefficients at every prime `Q<=P`, their `Q=2` roots, their common
endpoint sign, and the remaining cuspidal trace (`:491-507`). From exactly
those fields, `finite_golden_prime_wave_decomposition` proves the uniform
three-sector identity

```text
full trace wave = photon + all golden copies + complementary cusp
```

over the complete prime support at every golden `P` (`:563-584`). No level is
specialized to 167; receipt 343 remains only a finite pilot.

The cross-level statement is now aligned to that literal arithmetic level.
`fullWeightedPrimeEnergyTo P f` is exactly the full-Pólya prime sum over
`1<=n<=P` (`PolyaPrimeEnergyLimit.lean:42-58`), and
`fullWeightedPrimeEnergyTo_tendsto` proves that these partial sums converge to
the full prime energy (`:170-181`). This corrects an indexing mismatch in the
older `goldenPolyaCutoffResidual`: its argument was a Pólya **kernel-cutoff**
index, not an arithmetic bound `n<=P`.

`goldenPolyaLevelResidual` now combines the literal prime partial sum with the
already-proved full archimedean energy and subtracts exactly
`(1/8)*variance`; it converges on every cofinal sequence of golden primes
(`InvoluteQToP.lean:612-651`). `GoldenPrimeWaveDirichletMatch` isolates the
remaining comparison in the correctly shaped limit

```text
primePowerWaveEnergy(P) - goldenPolyaLevelResidual(P) -> 0
```

across every golden `P` (`:653-669`). The clean close is now
`rh_of_golden_prime_wave_dirichletMatch` (`:671-700`). At its decisive line
`:683`, Lean literally rewrites the orbit coefficient with
`F.orbitTraceCosSq_eq_eighth P i`; finite linear-energy positivity and the
level-aligned analytic limit then give `GoldenFamilyGap`, hence RH. This is
where the golden identity shows itself in the proof: it supplies the exact
coefficient, uniformly at every level and every copy. The older height-Gram,
kernel-cutoff, closure, and residual-match declarations remain below this block
for compatibility and proof history, but they are superseded as the preferred
carrier and cutoff.

The stronger operator form of Tom's observation is now typed separately in
`RHClose/GoldenDiagonalPencil.lean`. On every restricted golden block satisfying
`B^2+B=I`, `golden_identity_as_gram` proves
`G=B^T G B+G B` (`:68-78`). The unweighted
`golden_shifted_metric_square` proves

```text
G (L_2 - (1/8) I) = (1/2) (B-(1/2)I)^T G (B-(1/2)I) + (9/4) G > 0
```

without a critical-circle hypothesis (`:101-120`). The actual all-prime carrier,
however, weights the Hecke-2 block by
`beta_2=Lambda(2)/sqrt(2)=log(2)/sqrt(2)`. Keeping that coefficient gives the
identity

```text
beta G L_2 - (1/8)G
  = (beta/2)(B-(1/2)I)^T G(B-(1/2)I) + ((19 beta-1)/8)G.
```

Lean proves this identity (`:122-136`), proves `beta_2 >= 1/4` (`:177-193`),
and specializes the carrier theorem to the literal von-Mangoldt coefficient
(`:195-205`). The weighted Hecke-2 block therefore pays the `1/8` diagonal;
adding every remaining positive-semidefinite block preserves strict positivity
(`:138-175`). Thus the golden polynomial does more than name the
scalar coefficient: it supplies the finite diagonal subtraction inside the
correct von-Mangoldt-weighted carrier.

`GoldenWindowLiftEstimates` states the exact all-window interface. Its metric,
arithmetic scale, unshifted lift, and adapted lift are fixed before the window
is chosen, and both lifts are Lean linear maps. It requires the finite
`adapter_identity` realizing the golden matrix identity in those tower lifts,
followed by two separately auditable limits: independently scaled graph-energy
matching and Eichler-norm-to-variance matching (`:289-364`).
`rh_of_golden_windowLiftEstimates` connects those two limits, across all golden
levels and all `Q<=P` prime-power teeth, to RH (`:366-380`).

The finite `adapter_identity` is now constructed rather than assumed. For the
positive energy matrix `K` and shifted matrix
`D=alpha K-(1/8)N >= 0`, `GoldenEnergyAdapter.adapter` sets

```text
S = (sqrt K)^(-1) sqrt D
```

and `adapter_congruence` proves `S^T K S=D` without requiring `K` and `N` to
commute (`GoldenEnergyAdapter.lean:25-60`). `adaptedLift_energy` turns this into
the required quadratic identity for every fixed linear window map (`:63-96`).
`HeckeEnergyGram` defines `N` and `K` from the actual Eichler weights and the
literal von-Mangoldt Hecke carrier and proves their full and embedded quadratic
representations (`HeckeEnergyGram.lean:25-92`). Finally,
`GoldenWindowAdapter.block_adapter_identity` proves the interface equality on
each positive embedded block (`GoldenWindowAdapter.lean:24-65`), while
`ofEnergyBlocks` constructs `GoldenWindowLiftEstimates` with that field filled
in and retains only the two analytic limits as hypotheses (`:85-117`).
`golden_carrier_admissible` connects the beta-weighted golden positivity to the
two finite square-root admissibility conditions (`:67-83`).

### D.1 The positive-profile test: it reinforces the flat limit

The through-level carrier has a further constraint that must now stay attached
to the lift problem. In reciprocal-Eichler orthonormal coordinates, the hand
proof in `GOLDEN_WINDOW_SCOUT_2026-09-12.md:61-133` gives

```text
A_P = c_P(I-P_0) + R_P,        ||R_P||/c_P = O(P^(-1/2)).
```

Consequently a cuspidal lift with one scalar normalization per level becomes
asymptotically scalar. If both proposed limits held, it would force the full
Pólya energy to equal one constant times Pólya variance on every window. The
disjoint-support polarization argument at
`GOLDEN_WINDOW_SCOUT_2026-09-12.md:135-227` proves that the continuum jump
kernel cannot satisfy that identity.
Thus increasing the number of cuspidal coordinates does not rescue the raw
single-level carrier.

The positive profile transform does not automatically evade this. For
`rho_i=mu_i`, put `Z=sum_i mu_i phi_i` and
`nu_i=mu_i phi_i/Z`. The exact decomposition is

```text
D_{phi,A_P}(F)
  = (c_P Z^2/W) Var_nu(F) + D_{phi,R_P}(F).
```

This is precisely the sense in which the profile **reinforces flatness**: it
transports the scalar carrier into covariance for the profile-induced measure;
all nonconstant energy must survive in the transformed cuspidal remainder.
The finite algebra is now typed in production Lean.
`covarianceNumerator_quadratic` proves the weighted covariance form
(`RHClose/ProfileEdgeVariance.lean:100-123`), `profileEdgeGram_quadratic`
proves the ground-state identity (`:158-181`), and
`profileEdgeGram_scalarCarrier_add_remainder` proves the displayed exact split
(`:193-216`). `profile_coefficient_growth_collapse` also proves the abstract
asymptotic multiplication step

```text
L_P = o(sqrt P),  eps_P = O(P^(-1/2))
    ==> (1+2L_P) eps_P -> 0
```

at `:227-256`. All five selected declarations print only `propext`,
`Classical.choice`, and `Quot.sound`; the module is imported by
`RHClose.lean:64`.

For the explicit golden-mode profiles `phi_P=1+t_P v_P`, even with varying
`|t_P|<1`, the normalized correction tends to zero. More generally the same
holds whenever the sum `L_P` of normalized joint-mode coefficients is
`o(sqrt P)` (`GOLDEN_PROFILE_VARIANCE_TEST_2026-09-12.md:132-188`). The Sage
receipt tests the actual prime-power weights at levels 23, 167, and 383 and
reports 874 exact and interval checks (`:190-234`; source
`sage/golden_profile_variance_2026_09_12.sage:37-125`). This closes those
profiles, not every possible profile: failing the sufficient collapse bound is
not evidence that a larger profile works.

The thesis-profile chase found no already-defined all-level positive Brandt
vertex family whose coefficient growth can presently be evaluated:

- the Kerr-Schild profile is the four-dimensional function
  `phi_KS(r,theta)=2r/(r^2+cos^2 theta)` and is explicitly a metric-decomposition
  profile (`04_substrate/chapter.md:2710-2724`); the chapter states that its
  eight-dimensional equal-spin analogue is not computed there or elsewhere in
  the thesis (`:2819-2822`);
- the concrete face-to-Brandt map is at level 167, has rank six, kills two odd
  directions, and uses even target choices that are a witness rather than a
  unique physical selection (`04_substrate/chapter.md:3173-3227`; exact checks
  `04_substrate/sage/198_golden_chiral_111_bulk_alignment.sage:257-353`);
- the dimension-eight magic-function profile is transported into a six-mode
  continuum window basis, not into Brandt vertices
  (`sage/160_profile_transport.sage:1-7,295-340`), and its registered alignment
  test failed in that construction (`proof.md:301-319`).

Therefore the next admissible profile step is not “choose a nonconstant
profile.” It is to derive a fixed all-level vertex map and its positive
`phi_P`, then compute its natural covariance and prove that the polarized
remainder survives the chosen normalization. In the joint eigenbasis this
requires confronting the `o(sqrt P)` test. Alternatively, the carrier must be
changed explicitly—for example to a genuinely multi-level or non-scalar
normalization—and its two limiting forms reproved.

### D.2 The live replacement: keep every `Q^e` tooth separate

The scalar-collapse theorem applies because the old carrier sums every
prime-power block on one common vector. The tooth-resolved carrier instead uses

```text
u = (u_n)_{1<=n<=P},
E_P^tooth(u) = sum_{n<=P} [Lambda(n)/sqrt(n)] L_{P,n}(u_n).
```

The old carrier is exactly the diagonal subspace `u_n=v`; this identity is now
Lean theorem `toothResolvedPrimeEnergy_const`
(`RHClose/ToothResolvedCarrier.lean:60-66`). Off that subspace, distinct
logarithmic shifts may use distinct golden coordinates, so the degree masses do
not accumulate on the same vector. `toothResolvedPrimeEnergy_nonneg` proves the
whole finite direct-sum energy nonnegative from Ward, Eichler, nonnegative
entries, and von Mangoldt weights, without Deligne (`:47-58`).

The corresponding non-scalar norm is

```text
N_P^tooth(u) = sum_{n<=P} tau_{P,n} ||u_n||_G^2.
```

`weightedNorm_le_toothResolvedPrimeEnergy` proves that toothwise lower bounds
add (`:68-82`). Thus any graph-fixed weights satisfying
`(1/8) tau_{P,n} ||u_n||^2 <= K_{P,n}(u_n)` give the exact global finite
`1/8` inequality. `ToothResolvedPrimeJumpRealization` also retains the exact
match to each Pólya shift `log n`, and
`toothResolvedPrimeEnergy_eq_fullWeightedPrimeEnergyTo` sums it to the literal
analytic partial sum (`:84-107`).

The cofinal consumer is typed rather than left in prose.
`GoldenToothResolvedWindowLiftEstimates` fixes one linear, tooth-dependent map
and one norm-weight rule per level (`:218-248`), while
`rh_of_golden_toothResolvedWindowLiftEstimates` proves that its energy and norm
limits imply RH (`:296-348`). `ToothEnergyBlock`,
`ToothEnergyBlock.shift_posSemidef_of_gap`, and
`GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks` now construct the
adapted map, derive shifted matrix positivity from the all-vector one-eighth
inequality, and prove the exact adapter identity from finite positive Gram data
(`:156-294`); neither shifted matrix positivity nor the adapter identity is an
independent hypothesis. The two limits remain hypotheses. All ten printed
declarations use only the standard axiom trio, and the module plus production
`RHClose.lean` import compile.

The actual finite Brandt test is materially different from the failed profile
tests. `sage/golden_tooth_resolved_compression_2026_09_12.sage:118-251` restricts
every prime-power Hecke operator to the full golden kernel, keeps its positive
spectral support as a separate block, and applies the Fan--Pall compression test
to one combined rank-eleven span of all three saved Pólya window families. At
levels 23, 67, 107, 167, and 383 the positive direct-sum dimensions are 24, 54,
76, 104, and 190, and a raw common scale exists in every case. **924 checks
passed.** The source and full machine receipt are documented in
`GOLDEN_TOOTH_RESOLVED_CARRIER_2026-09-12.md:1-204`.

The `1/8`-shifted numerical gate is not yet a certificate. Saturating every
tooth norm so its least generalized eigenvalue is exactly `1/8` leaves the
compact-bump target feasible at all five levels. The combined target is
unresolved: its uncertified quadrature gives a minimum about `1.1e-5` below
`1/8`, and the saturated norm needs more upper spread at the larger levels.
Reducing selected positive `tau_{P,n}` increases that spread while preserving
the toothwise `1/8` lower bound. What remains is to choose those weights
canonically and prove that the resulting single linear lift has the two
all-window limits; finite feasibility alone does not prove them.

What this does **not** yet supply is a concrete `GoldenPrimeWaveFamily`
inhabitant from the Brandt/newform arithmetic at every golden level, the
required all-level positive block embeddings and admissible fixed scales, a
suitable fixed linear unshifted window map, or proofs of its two limits.
Receipt 336 checks
the all-`Q<=P` data at its nine recorded rungs; it is evidence/examples for the
uniform supplier, not a proof of the infinite cross-`P` limit. The prime sector
now has an exact optional tooth-by-tooth interface (`PrimeJumpRealization`),
while the golden Gram identity supplies the one-eighth diagonal. The live
RH-strength bridge is now exactly the fixed linear, norm-controlled lift: the
finite square-root adapter is supplied automatically once its positive block
and scale are chosen; its independently scaled energy must then converge to the
full aligned energy and its norm must converge to Pólya variance. The scale
cannot be fitted separately to each window. A uniformly bounded-dimensional
golden sector also cannot realize all window variances linearly, so the carrier
dimension must grow with the level, or the construction must provide another
growing carrier. The golden
`1/8`, beta-weighted finite shifted positivity, its noncommutative square-root
adapter, their algebraic connection to the current close, and the analytic
partial-sum convergence are discharged.

Supplier audit (so this is not lost on the next pass):

- `RHClose/HeckeLOperator.lean:43-47` explicitly records that no concrete
  all-index `HeckeTower 15 167`—and hence no global golden-level family—is
  constructed in the corpus.
- `RiemannHypothesis/BrandtTowerWitness.lean:178-195` has a level-generic
  `BrandtLevel.Tm`, but it carries only Hermiticity and a `T_2` Ward vector, not
  the Hecke laws or the all-golden-`P` arithmetic required here. Its only
  all-index source is the 167-specific axiom `scaffold_Tm167` at `:354-375`.
- `RiemannHypothesis/FiniteBornPositivity.lean:272-285` proves finite Born
  positivity but leaves convergence as `scaffold_born_tower_transfer`, again an
  axiom and not a construction over golden `P`.

Those files are useful examples of the desired shape, but none inhabits
`GoldenPrimeWaveFamily` or proves `GoldenPrimeWaveDirichletMatch`; importing their
scaffolds would merely hide the live bridge behind `sorryAx`.

### E. The repaired spectral triple's role

Receipt 343 now realizes the full positive prime-power Hecke–Brandt comb as a
finite Dirac square, with the photon kernel and commuting golden/Fricke sector.
It belongs on the positive-energy side of the Pólya identity; it is neither the
pole/variance term nor the CCM grading. The analytic prime-plus-archimedean
Dirac form already exists in Lean, so no new dictionary identity should be
invented.

The live chase is therefore sharply scoped: construct the all-golden-level
arithmetic supplier and a window lift whose graph energy converges to the
aligned Pólya energy and whose graph-fixed norm converges to Pólya variance.
The current live carrier is the tooth-resolved direct sum, not another profile
on the summed carrier: it assigns a separate golden vector to every `Q^e<=P`
and a separate fixed norm weight `tau_{P,n}` to every tooth.
The exact prime-sector interfaces are `PrimeJumpRealization` for the diagonal
carrier and `ToothResolvedPrimeJumpRealization` for the direct sum. The golden
identity and toothwise gap addition supply the `1/8` diagonal; the finite
square-root construction supplies the adapted lift once the finite block is
chosen; and `rh_of_golden_toothResolvedWindowLiftEstimates` composes the two
new limits into the current RH close. Do not relabel the `1/8` reduction, its
normalization, the local gap, the Pólya identity, or the generic induction as
unfinished.

### E. Lean verification checkpoint

`RHClose/verification/September12SpectralTripleLegoAxioms.lean:19-104` prints
the axiom footprints of the weighted identities, variance identification,
golden orbit-trace phase, golden-window prime selection, their coincident
`1/8` normalizations, the all-`n<=P` photon/Ward law, linear Eichler-Laplacian
positivity, the exact finite prime-sector interface, the attached prime-power
Frobenius traces and Euler series at every `Q<P`, the all-level/all-copy
three-sector trace identity, the literal arithmetic partial-sum limit, the
golden Gram and shifted-square identities, the finite-adapter/two-limit
interface, and the level-aligned linear-match-to-RH theorem,
contraction, moving-prime limit,
dilation/Ward maps, Weil criterion, RH equivalence, unconditional band, and
width-induction consumer. The verification file, changed
`RHClose/InvoluteQToP.lean` module, and production `RHClose.lean` import compile
serialized with two threads. The explicit 4096 MiB cached-module and combined
receipt runs hit Lean's interpreter memory guard; the permitted serialized
6144 MiB retries completed successfully, after which the production import
also passed at 6144 MiB. Every
checked declaration reports exactly the standard `propext`,
`Classical.choice`, and `Quot.sound` axioms.

The separate consolidated receipt
`RHClose/verification/September12GoldenEnergyAdapter/receipt.json` records
successful builds of `GoldenEnergyAdapter`, `HeckeEnergyGram`, and
`GoldenWindowAdapter`, plus the production `RHClose.lean` import. Its ten
selected adapter declarations have exactly the same standard axiom trio and no
`sorryAx`. The recorded source hashes match the current files. The accompanying
exact Sage receipt `sage/_out/golden_energy_adapter_2026_09_12.json` reports 30
passing checks, including a noncommuting `K,N` case and a singular shifted-form
boundary case. This verifies the finite construction, not the remaining
all-level analytic limits.

`RHClose/ProfileEdgeVariance.lean:100-256` adds the exact covariance,
ground-state, scalar-carrier-plus-remainder, and abstract coefficient-growth
theorems. Its five printed declarations likewise report only the standard axiom
trio, and both the module build and the production `RHClose.lean` import pass at
6144 MiB with two threads. The actual Hecke/PNT `O(P^(-1/2))` estimate and the
growth of a thesis-selected geometric profile have not been smuggled into those
Lean hypotheses.

`RHClose/ToothResolvedCarrier.lean:30-348` adds the direct-sum replacement: all
prime-power teeth remain separate, the old carrier is its diagonal subspace,
toothwise lower bounds add for a non-scalar weighted norm, and the exact
toothwise Pólya interface and two-limit RH consumer are typed. The finite
square-root constructor also generates the adapted lift, derives the shifted
matrix condition from its one-eighth inequality, and proves its identity from
a represented positive tooth block. Its ten
printed declarations report only the standard trio. The module build and
production import pass. The new interface still treats the actual all-level
block instances, a fixed weight rule, the linear lift, and its two convergence
limits as inputs.

### F. Degeneracy/theta finite bridge checkpoint (2026-09-12)

`RHClose/GoldenPrimeToothWeight.lean:39-213` defines the
explicit, basis-independent **trial**

\[
\tau_{P,q^e}=16\kappa_{P,q^e}/q.
\]

`eighth_primeToothNormTerm_le` and
`eighth_weightedNorm_le_toothResolvedPrimeEnergy` prove that supported
per-tooth spectral floors imply the exact finite one-eighth gap. The support
premise is essential: the photon is a zero mode, so a positive `kappa` floor on
the whole block would be false. For non-prime-power indices, where the
von-Mangoldt coefficient vanishes, a nontrivial supported image likewise forces
the corresponding floor/weight to vanish. Uniform floors and support of every
coefficient image are still arithmetic inputs; neither uniqueness nor
canonicity of `tau` is claimed.

The selected Anthropic FLT supersingular source was read at pinned commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`. Its adjoint-pair and companion
laws prescribe degeneracy maps with

\[
D_iA_i=(s+1)I,\qquad D_0A_1=D_1A_0=T_s.
\]

`RHClose/ThetaDegeneracyTooth.lean:41-581` now formalizes their finite real
consequence in the current tooth carrier. `eichlerNormSq_massScale` and
`waveLaplacianQuadratic_massScale` prove the width-to-reciprocal-Eichler and
transpose dictionary. `oddDegeneracyLift_normSq` and
`waveLaplacianQuadratic_eq_half_odd_normSq` prove

\[
Q_n(wf)=\frac12\lVert A_0f-A_1f\rVert_{E,w}^{2}.
\]

`thetaCoefficientCarrier` then accepts the still-missing linear
theta/Eichler--Selberg coefficient maps, and the two carrier identities rewrite
the full finite norm and energy in those coordinates.
`eighth_primeWeight_widthNorm_le_oddEnergy` connects the same maps to the trial
one-eighth rule. The optional Atkin--Lehner swap makes the difference branch
odd and the sum branch even. This is a prescribed arithmetic square, so it
adds content beyond `GoldenEnergyAdapter`'s arbitrary finite matrix square
root.

Both new modules compile at the serialized 6144 MiB continuation budget with
two threads. Six printed declarations in `GoldenPrimeToothWeight.lean` and
nineteen in `ThetaDegeneracyTooth.lean` report only `propext`,
`Classical.choice`, and `Quot.sound`; neither module contains `sorry`, `admit`,
or a declared `axiom`.
The detailed source and obligation receipt is
`ANTHROPIC_FLT_THETA_TOOTH_CONNECTION_2026-09-12.md`.

The photon/cuspidal support has now been recovered rather than postulated.
The selected FLT source defines its character lattice as the kernel of degree
and proves every `padj` preserves it. In local real coordinates,
`ThetaDegeneracyTooth.lean:81-233` defines

\[
\deg(x)=\sum_i x_i,
\qquad
\operatorname{phot}_w(v)=\sum_i\frac{v_i}{w_i},
\qquad
C_w=\ker(\operatorname{phot}_w),
\]

and proves exactly

\[
\operatorname{phot}_w(wx)=\deg(x),
\qquad wx\in C_w\Longleftrightarrow\deg(x)=0.
\]

Lines `98-179` also define the explicit rank-one reciprocal-Eichler photon
projection, prove its mass is positive, decompose every vector as photon plus
remainder, and prove the remainder lies in `C_w`. This is purely finite
mass-coordinate algebra and uses no Deligne or circle bound.
`eichlerCuspidalSpectralFloors` installs `C_w` as the explicit support
predicate, and
`eighth_primeWeight_widthNorm_le_oddEnergy_of_degreeZero`
(`ThetaDegeneracyTooth.lean:503-529`) turns a concrete coefficient equation
`sum_i coeff_i=0` into the support premise of the finite `1/8` theorem. It does
**not** prove a positive lower eigenvalue on `C_w`: extra zero modes remain
possible until kernel simplicity or the displayed lower bound is proved.

This joins, rather than duplicates, the older photon resolutions already in
the tree: the all-`n<=P` Ward photon and finite photon/cusp/golden trace splits
in `InvoluteQToP.lean:152-166,441-470,545-584`; the exact zero-eigenspace
projector, photon-plus-remainder decomposition and nonzero-mode support in
`RiemannHypothesis/RicciClip.lean:134-166,258-284`; the fixed-level convergence
to the one-dimensional photon at 167 in `RicciClip.lean:646-670`; the
`sigma_1` photon L-series in `HeckeLOperator`; the exact
`Lambda * sigma_1 = log * id` identity and uniqueness in
`ClassicalRH/Confluence/CombBridge.lean` and `DirichletCancel.lean`; and the
already-proved theta/Pólya/Xi transforms in `PolyaTransform.lean`,
`PolyaCasimir.lean`, and `ThetaKernelTransform.lean`. The fixed 167 kernel
simplicity uses its Deligne certificate; it is evidence and a reusable local
instance, not the non-Deligne all-level result.

The analytic photon subtraction is already literal as well:
`ClassicalRH/Confluence/HurwitzMembership.lean:102-147` subtracts the constant
Eisenstein term from the theta periodization before its Mellin transform, and
its `a=0` specialization is Riemann zeta (`:180-192`). In the Pólya lane,
`PolyaCasimir.thetaKernel` uses `psi=sum_(n>=1)` and
`two_polya_eq_casimir_theta` applies the exact Casimir pole factor
(`PolyaCasimir.lean:5-12,42-43,104-121`). Thus neither finite photon projection
nor analytic constant-mode removal is the missing theorem. The missing weld is
the levelwise coefficient map showing these are the same subtraction with the
carrier's precise normalization.

There is also an exact thermodynamic reading of the same dictionary. With
`Z=sum_i 1/w_i`, `pi_i=1/(Z w_i)` and `v_i=w_i x_i`,
`sum_i pi_i v_i=(sum_i x_i)/Z`: degree-zero coefficients are precisely
probability-preserving tangent vectors. The existing entropy Hessian and
dissipation formulas then normalize the two finite forms as

\[
R_\pi''(1;wx)=\frac{\|x\|_w^2}{Z},
\qquad
\lim_{\epsilon\to0}\frac{I_B(1+\epsilon wx)}{\epsilon^2}
=\frac{\|A_0x-A_1x\|_{E,w}^2}{2Z}.
\]

At level 167, `Z=83/6`. The derivation and its limitations are recorded in
`RICCI_THERMO_THETA_CONNECTION_2026-09-12.md`. It identifies both forms on the
same perturbation but does not preserve the Hecke factorization under an
arbitrary Ricci deformation or supply a uniform spectral gap.

This bridge is finite and conditional on an instance. The selected source's
level-changing prime `s` is distinct from its residue characteristic `q'`, and
its companion theorem is not already the full prime-power/golden-level tower.
The exact remaining construction is one coefficient map together with:

1. the finite comb unfolding, including prime powers, bad/ramified terms and
   the concrete degree-zero equation for each image, followed by the actual
   spectral lower bound on that explicit cuspidal hyperplane;
2. the archimedean local-integral identification and level-uniform dense-core
   bound;
3. composition with the existing photon projector, Ward/Dirichlet cancellation
   and theta/Pólya/Xi transform, proving the pole/Eisenstein residual has the
   required normalization, followed by the norm and energy limits.

Receipt 123 stabilizes compact-support autocorrelation contributions in the
truncated Weil form only. It does not replace
`fullWeightedPrimeEnergyTo_tendsto`: the separate positive full-`Phi`
weighted-jump energy has shifted noncompact tails. The previously selected
grouped automorphic estimate does fix a level, but the stronger theorem beneath
that wrapper,
`exists_forall_sum_setIntegral_norm_sq_rightConv_le_of_orthogonal_of_isCuspidalFn_of_isFundamentalDomain_slab`,
has no level parameter: it fixes the field, slab/domain, central character and
one factorizable kernel, then chooses one constant before an arbitrary finite
eligible orthogonal cuspidal family. It is therefore uniform across golden
levels only if those levels are embedded in that same ambient space with the
same fixed data and each cutoff's combined family is proved eligible and
orthogonal.
`FLT_PHYSICS_BESSEL_SUPPLIERS_2026-09-12.md` records the exact signature and
proof lines. Nothing in this checkpoint claims RH.

### G. Pressure-source inverse-gap checkpoint (2026-09-12)

The pressure construction gives a concrete reason the positive tooth floors
need not stay uniformly away from zero. In finite coordinates, for
`K=D^*D`, take the Moore--Penrose solution `v=K^dagger D^*y`. Then its retained
edge gradient is the orthogonal projection of `y` onto `ran D`, so its tooth
energy is at most `||y||^2`. Combining that contraction with the already
verified golden normalization gives

\[
\frac18N_{P,n}\le E_{P,n}\le \|y_{P,n}\|^2,
\qquad
N_{P,n}+E_{P,n}\le9\|y_{P,n}\|^2.
\]

`RHClose/PressureToothEstimate.lean:44-216` verifies the exact
interface-level consequence. `primeTooth_norm_add_energy_le_nine_mul_source`
proves the local bound; `toothResolved_norm_add_energy_le_nine_mul_sourceSum`
sums it over all teeth; and
`toothResolved_norm_add_energy_le_of_besselBound` turns a uniform summed source
Bessel estimate into the uniform form bound needed for the dense-core
extension. Lines `112-216` then identify the existing odd degeneracy lift as
the concrete source, prove the source-energy estimate with equality, and use
the degree-zero character-lattice equation to discharge photon support. The
module compiles and all seven printed declarations report only `propext`,
`Classical.choice`, and `Quot.sound`.

The pressure solve itself is now constructed rather than assumed.
`RHClose/PressurePseudoinverse.lean:39-271` defines the linear diagonal
inverse-square-root solve, kills the kernel, proves the exact retained-source
projection identity, proves energy contraction, sums over a varying tooth
family, and cancels each possibly shrinking positive floor against the golden
`16*kappa/q` norm weight. Lines `273-373` transport the construction through
the canonical eigenbasis of an actual symmetric operator and prove the same
form estimate there. All sixteen printed declarations report only the standard
trio.

The earlier specialization `thetaOddSourceSq = energyTerm` should not itself be
called a Bessel theorem: it is an exact arithmetic normalization, but bounding
that quantity by assuming a bound on the same quantity would be circular.
`RHClose/PressureBesselSupplier.lean:48-293` now supplies two independent-source
routes. The first uses ambient matrix coefficients

\[
y_{n,j}(h)=\langle R_g e_{n,j},h\rangle,
\]

finite Cauchy--Schwarz turns the FLT-shaped output estimate
`sum ||R_g e_(n,j)||^2 <= A_g` into
`sum |y_(n,j)(h)|^2 <= A_g ||h||^2`. The tower theorem at `:239-266` preserves
the correct quantifier order `one A_g, every cutoff P` while allowing the
dimensions, spectra, weights and eligible family to vary with `P`. Finally
`thetaCoefficientCarrier_form_le_of_hilbertOutputBound` (`:295-340`) composes
that bound with the existing degree-zero photon removal and odd-degeneracy
carrier. Its single new arithmetic premise is deliberately exposed:

\[
\operatorname{thetaOddSourceSq}_{P,n}(f)
=\sum_j|\langle R_g e_{P,n,j},h(f)\rangle|^2.
\]

The second route is cleaner when the opposite matrix-coefficient orientation
matches the arithmetic source. Lines `120-188` prove direct Bessel for one
combined orthonormal family and compose the level-free operator estimate
`||R_g h|| <= C ||h||`, giving `N_P+E_P <= 9 C^2 ||h||^2` without requiring the
square-output theorem. The tower theorem
`pressureFamilyForm_uniform_varying_of_orthonormalOperatorBound` (`:268-293`)
allows a different finite orthonormal family at each `P`; no cross-cutoff
orthogonality is assumed. The exact theta-carrier conclusions are
`thetaCoefficientCarrier_form_le_of_orthonormalSource` (`:342-383`) and
`thetaCoefficientCarrier_form_le_of_orthonormalOperatorBound` (`:385-421`),
conditional on

\[
\operatorname{thetaOddSourceSq}_{P,n}(f)
=\sum_j|\langle e_{P,n,j},R_g h(f)\rangle|^2.
\]

This direct route is preferable if its coefficient orientation is available:
at each `P` it needs one orthonormal family containing all of that cutoff's
tooth/mode vectors and the selected operator norm bound, but not a bound on
`sum ||R_g e_j||^2`. Lines `423-499` then state the same route directly in a
complex Hilbert space: `complexHilbertSourceSq` is the real sum of squared
complex moduli, and
`thetaCoefficientCarrier_form_le_of_complexOrthonormalOperatorBound`
(`:457-499`) feeds it into the real carrier with no informal realification.
The sixteen printed supplier declarations
also report only the standard trio. The aggregate `RHClose.lean` builds with
both new modules imported. This closes the
abstract finite pseudoinverse-and-Bessel chain, not the arithmetic
instantiation.

What remains is now sharper: instantiate the all-level degeneracy data and
positive cuspidal floors; construct the coefficient and window maps; prove the
displayed matrix-coefficient identity in one fixed FLT ambient space with one
fixed kernel; prove eligibility and within-cutoff orthogonality of each golden
family; prove the complex squared-modulus source identity with its exact
von-Mangoldt/width normalization; and prove
`||h(f)||^2 <= C_0 ||f||_*^2`. Either coefficient orientation
above is sufficient; they need not both be established. Even after that
uniform bound, the same maps must still satisfy both limits: the energy must recover the full
prime jump form (including any discarded `ker D^*` component) and the weighted
inverse spectrum must converge to variance. The exact calculations are
recorded in `PRESSURE_TOOTH_ESTIMATE_2026-09-12.md` and
`FLT_PHYSICS_BESSEL_SUPPLIERS_2026-09-12.md`.

### G.1 Latest FLT search: two more arrows toward `hmatch` (2026-09-12)

This is the current restart point and postdates the pressure/Bessel checkpoint
above. `FLT_HMATCH_SEARCH_2026-09-12.md` records a targeted read of the pinned
FLT theorem and proof indexes. Four additional theorem modules were retained
in the local source bundle; they were source-read and hash-verified, not ported
or compiled in the Lean 4.28 RHClose project.

Two of the new statements directly narrow the arithmetic weld:

1. `CerednikDrinfeld.exists_equiv_classSet_ssPlaces_degeneracy_hecke_comm`
   constructs the class-set/supersingular vertex and edge equivalences rather
   than accepting them as inputs. The outputs preserve the first degeneracy
   map, edge widths, every prime edge-Hecke action, and the class-set
   shift/Atkin--Lehner permutation. This supplies part of the concrete finite
   correspondence needed to instantiate `ThetaDegeneracyToothData` with its
   actual metrics.
2. `AutomorphicForm.peterssonIntegral_rightConv_eq_integral_mul_peterssonIntegral_translate`
   proves the exact Fubini rewrite

   ```text
   P_w(R_g phi,Y) = integral_x g(x) P_w(phi(·x),Y),
   ```

   together with the conjugated second-slot form, under an explicit product
   integrability hypothesis. This is the correct theorem for turning a
   right-convolution coefficient into the translated Petersson coefficients
   whose squared moduli appear in the complex Bessel supplier. Its convention
   is linear in the first Petersson slot, opposite to Lean's complex Hilbert
   inner-product convention.

The local Lean composition has now removed that convention mismatch and the
previously opaque source normalization. In `PressureBesselSupplier.lean`:

- `complexHilbertSourceSq_eq_firstSlot` proves that the squared-modulus sum is
  invariant under swapping the two complex inner-product slots, using exact
  conjugate symmetry rather than an informal convention change.
- `thetaOddEdgeCoordinate` is the explicit edge coordinate

  ```text
  sqrt(vonMangoldtSqrtCoefficient n * (1/2) * edgeWeight e)
    * oddDegeneracyLift(data n, coeff n f)(e).
  ```

- `thetaOddSourceSq_eq_sum_norm_thetaOddEdgeCoordinate` proves exactly that
  `thetaOddSourceSq` is the sum of the squared complex norms of those
  coordinates. Thus the complete von-Mangoldt, `1/2`, and edge-width
  normalization is no longer an automorphic assumption.
- `thetaCoefficientCarrier_form_le_of_complexOrthonormalEdgeRealization`
  composes that exact finite Parseval identity, the first-slot convention
  bridge, complex Bessel, the operator bound, the degree-zero support theorem,
  and the golden `1/8` tooth estimate.

The new declarations were checked serially with Lean 4.28 at the established
6 GiB ceiling for this heavy module. Every printed declaration reports only
`propext`, `Classical.choice`, and `Quot.sound`; none reports `sorryAx`.

The new ribbon Gram equivalence is not the missing isometry: its domain is
`ker D_0 intersect ker D_1`, which is orthogonal to the odd image
`(A_0-A_1)x`. The new Rankin--Selberg self-pair theorem may later normalize the
Petersson norm/residue, but it chooses test data after a genuine cusp
realization and is not yet a common-kernel all-level statement.

Therefore the next theorem should not be another abstract Bessel, finite
adapter, or sum-level `hmatch` lemma. The current frontier is the pointwise
coefficient realization

```text
P_w(R_g h, e_(n,e))
  = sqrt(vonMangoldtSqrtCoefficient n * edgeWeight e / 2)
      * oddDegeneracyLift(data n, coeff n f)(e),
```

with the left side transported into the local Hilbert model. Once this is
proved for the explicit arithmetic correspondence, the new edge-realization
theorem supplies the old aggregate `hmatch` automatically. The remaining
inputs are the genuine automorphic realization, its product integrability,
eligibility and within-cutoff orthonormality, the window norm bound, and the
two target limits. Nothing in the retained upstream statements yet asserts
that pointwise identity or those analytic inputs.

### G.2 Canonical square-root source closes the finite prime-power mismatch (2026-09-12)

The preceding odd-degeneracy route has a genuine quantifier mismatch with the
currently retained FLT theorem: the latter supplies the adjoint-pair laws at a
prime level `s`, while the RH carrier has a separate tooth for every
`n = Q^e <= P`. It is not legitimate to call the prime-level constructor once
and silently treat it as `ThetaDegeneracyToothData` for every prime power.

The actual Hecke matrices already provide a cleaner all-tooth factorization.
`HeckeEnergyGram.lean` now proves:

- `laplacianGram_isHermitian`: reciprocal Eichler symmetry makes every
  `laplacianGram S M n` Hermitian;
- `laplacianGram_posSemidef`: for `1 <= n <= P`, Ward row sums and nonnegative
  Hecke entries make that Gram matrix positive semidefinite, with no
  Deligne/Ramanujan bound;
- `weightedToothGram_posSemidef`: multiplying by
  `vonMangoldtSqrtCoefficient n` preserves positive semidefiniteness;
- `canonicalToothSource`: the linear source

  ```text
  C_n = sqrt(weightedToothGram S M n);
  ```

- `sum_sq_canonicalToothSource_eq_weighted_energy`: for every through-level
  tooth and every vertex vector `v`, exactly

  ```text
  sum_i (C_n v)_i^2
    = vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n.
  ```

`PressureBesselSupplier.lean` complexifies these coordinates and proves
`weighted_energy_eq_sum_norm_complexCanonicalToothSource`. The theorem
`toothResolved_form_le_of_complexOrthonormalCanonicalSource` then composes:

1. the canonical all-prime-power source identity;
2. the first-slot/second-slot norm bridge;
3. complex Bessel for the complete cutoff family;
4. one ambient operator bound; and
5. the verified golden tooth `1/8` estimate.

The quantifiers have also been tightened to the literal finite index
`cutoffToothCoordinate P H = {1,...,P} x Fin H`; no infinite orthonormal
extension is required. There are two finite-cutoff conclusions:

- `toothResolved_form_le_of_cutoffComplexOrthonormalCanonicalSource` is the
  direct-Bessel/operator-norm variant.
- `toothResolved_form_le_of_cutoffComplexOutputBoundCanonicalSource` is the
  preferred FLT-output variant. Here `analysisVector a = R_g e_a`; it assumes
  the single estimate `sum_a ||R_g e_a||^2 <= A` and uses complex
  Cauchy--Schwarz. The convolved outputs need not be orthogonal. This matches
  exactly the conclusion shape of
  `AutomorphicForm.exists_forall_sum_setIntegral_norm_sq_rightConv_le_of_orthogonal_of_isCuspidalFn_of_isFundamentalDomain_slab`.
- `memLp_two_normSq_toLp_eq_integral_normSq` and its finite-family form prove
  exactly that the square of the restricted-`L^2` norm is the raw integral of
  the pointwise norm square.
- `inner_toLp_eq_integral_mul_conj` proves the slot convention exactly:
  `inner(source, analysis) = integral analysis * conj(source)`.
- Consequently,
  `toothResolved_form_le_of_cutoffComplexIntegralRealizationCanonicalSource`
  consumes the raw coefficient integrals and raw output-square integrals
  directly. With the measure specialized to Haar restricted to the fundamental
  domain and `analysisFn a = R_g e_a`, no informal raw-function/`L^2`-vector
  identification remains in the local finite reduction.

This is now the preferred finite pressure/Bessel route. It uses the actual
Hecke energy at every prime power and requires neither a composite-level
degeneracy datum nor the old aggregate `hmatch`. Its remaining realization is
pointwise:

```text
P_w(R_g e_(n,i), h) = (C_n u_n)_i,
```

At Petersson weight `w=0`, this integral is exactly the first-slot `L^2`
coefficient just formalized; at general `w`, the determinant weight must instead
be incorporated into the Hilbert measure or the vectors and that weighted
normalization must be proved. Thus the old prose-only Petersson/Hilbert
identification has been removed at weight zero, not assumed.

The unconvolved finite family `e_a` must meet FLT's continuity, central type,
cuspidality, `L^2`, orthogonality, and norm hypotheses, so that its theorem
supplies one `A` independent of the family size and top golden level. Those
hypotheses, `MemLp` for the convolved outputs (proved inside the retained FLT
solution via its weighted-adjoint theorem), and the displayed pointwise
identity are not consequences of the matrix square root. The odd-degeneracy
route remains a useful arithmetic realization at prime teeth, but it is no
longer needed to define or factor the prime-power sources.

Both edited modules were checked serially with Lean 4.28 at 6 GiB. All newly
printed declarations report exactly `propext`, `Classical.choice`, and
`Quot.sound`; none reports `sorryAx`.

---

## 1. The statement

In the kernel, RH is one Prop, reached from equivalent sides — all trio, no citation:

| side | statement | where |
|---|---|---|
| Weil | `StabilityHypothesis`: $W_x(g) \ge 0$ for every window $g$, every $x>1$ ⟹ RH | `RiemannHypothesis/CriterionClosed.lean:57` `weil_criterion_windows_proved` |
| de Bruijn–Newman | RH ⟺ $\Lambda'(\Phi) \le 0$; and $\Lambda' \le 1/8$ unconditionally | `RHClose/NewmanGeneral.lean:880, :876`; source threshold also `RHClose/DeBruijnStrip.lean:902-919` |
| Pólya | $\Lambda' \le 0$ ⟺ real-rooted polynomials $\to \Xi$ locally uniformly | `WaveDoor.lean:376` |
| Pólya–Weil spectral form | RH ⟺ $D_\Phi(f)\ge\tfrac18\operatorname{Var}_\nu(f)$ for every compact even window | `RHClose/PolyaSpectralGap.lean:25-52` |
| golden orbit-phase normalization | at every resonance level `p` and every copy of `T²+T−1`, the orbit trace is `−1`; at fixed Hecke `q=2`, $\cos^2\theta=\operatorname{Tr}^2/(4q)=1/8=1/(4q)$, and `goldenFamilyGap_iff_rh` connects that fixed-`q=2` all-level/all-copy normalization directly to the RH-equivalent Pólya gap; this is the anchor, not the moving `q -> p` wave | `RHClose/GoldenEighth.lean:52-250` |
| global golden-prime Kerr-packing wave | at every golden level `P`, the wave contains every prime `Q<=P` and terminates at the involutive ramified operator `T_P`; physically this is the coherent shell walk of the packed Kerr cells, not a coefficient list. Every nonzero von Mangoldt tooth below `P` is a power of a base prime in that wave, and every `Q<P` generates its full prime-power Euler/log series by Frobenius recursion. At `P=167`, the selected packing sector `(photon, x-y, y-z)` is now checked to be invariant under all 39 base-prime and 52 prime-power operators, with endpoint `diag(1,-1,-1)` and 1,223/1,326 off-diagonal tooth pairings nonzero. Lean proves that an all-index packing intertwiner transports the physical coherent sum exactly to the complete Hecke wave, whose endpoint interference is the negative full norm and whose Born photon load receives the golden `1/8`. The cofinal packing/window realization and two analytic limits remain open | `RHClose/InvoluteQToP.lean:139-276,278-367,461-700`; `RHClose/InvolutedBornWave.lean:37-165,167-278`; `RHClose/KerrPackingInterference.lean:38-196`; `sage/golden_kerr_packing_walk_2026_09_12.sage:123-240`; `GOLDEN_KERR_PACKING_INTERFERENCE_2026-09-12.md`; receipt 336 |
| signed-Fricke prime-only boundary | for the full cusp basis, the ordinary and Fricke-signed coherent-wave norms obey `Q+T=2Q⁺>=0` and `|T|<=Q`, and the signed kernel has the exact ramified identity `F_P(m,n)=sqrt(P) G_P(m,Pn)`. But identifying `Q -> D_prime` and `T -> D_arch-Var/8` would force `|D_arch-Var/8|<=D_prime`, which fails rigorously on `f_k=b cos(k·)`: prime energy and variance remain bounded while archimedean energy grows at least as `c log k`. This rules out only a prime-block completion, not the full Kerr-packing carrier | `FRICKE_SIGNED_COMPLETION_TEST_2026-09-12.md:26-84,101-163,196-233` |
| profile-flatness boundary | the positive profile form decomposes exactly into covariance for the profile-induced measure plus a transformed cuspidal remainder; if its normalized coefficient mass is `o(sqrt P)` while the carrier remainder is `O(P^(-1/2))`, the correction collapses. The finite identity and abstract asymptotic multiplication are Lean-clean; the actual Hecke/PNT estimate is a hand proof and no all-level thesis geometric vertex profile has yet supplied the other hypothesis | `RHClose/ProfileEdgeVariance.lean:100-262`; `GOLDEN_PROFILE_VARIANCE_TEST_2026-09-12.md`; `GOLDEN_WINDOW_SCOUT_2026-09-12.md` |
| tooth-resolved golden carrier | keep every `Q^e<=P` golden block as a separate coordinate and allow one graph-fixed norm weight per tooth. Finite positivity uses Ward/Eichler and nonnegative von Mangoldt weights without Deligne; the trial `16*kappa/q` tooth weights make supported `1/8` gaps add; degree zero is exactly reciprocal-Eichler non-photon support; the pressure pseudoinverse constructs a linear independent-source solve and removes the need for a uniform positive floor. The Hilbert supplier formalizes both level-free FLT orientations and two exact source routes. The odd-edge route reduces aggregate `hmatch` to pointwise Petersson coefficients with explicit von-Mangoldt/width normalization. The preferred canonical route square-roots each actual weighted Hecke Laplacian, covers every prime power without degeneracy data, uses the literal finite cutoff index, and consumes the retained FLT theorem's raw restricted-domain output integrals through an exact Lean `L^2` normalization and slot bridge. Exact energy and norm limits would then imply RH. The pointwise realization, the hypotheses needed to apply FLT's output bound to the chosen family, the window embedding and both limits remain open | `RHClose/ToothResolvedCarrier.lean:30-348`; `RHClose/GoldenPrimeToothWeight.lean:39-213`; `RHClose/ThetaDegeneracyTooth.lean:81-581`; `RHClose/PressurePseudoinverse.lean:39-373`; `RHClose/PressureBesselSupplier.lean:48-827`; `GOLDEN_TOOTH_RESOLVED_CARRIER_2026-09-12.md`; `FLT_PHYSICS_BESSEL_SUPPLIERS_2026-09-12.md` |
| separate doubled Hecke pencil | `1-lambda*u+P*u²` has its roots on `|u|=1/sqrt P` when `lambda²<=4P`, including the photon directly for `P>=3`; this is a local-circle theorem, not the cross-level RH closure | `RHClose/InvoluteQToP.lean:850-921`; receipt 335(II) |

with the Weil form exactly

$$W_x(g) = 2M_0(g)^2 + \frac1\pi\int_0^\infty \hat g(\tau)^2 k(\tau)\,d\tau - 2\sum_{n\le x}\frac{\Lambda(n)}{\sqrt n}A_g(\log n),\qquad M_0(g)=\int g(w)e^{-w/2}dw .$$

(`RiemannHypothesis/WeilForm.lean:76–98`.) Certified $\ge 0$ on $x\in(1,4.99]$ in arb (`stability_band_1_to_299.md`).

**The primary path is the Weil/Pólya spectral-form side.** The de Bruijn
`1/8` threshold remains an independent exact control and must not be confused
with the Pólya spectral constant. The repaired Brandt spectral triple is a
finite positive-energy representation supporting the same side.

---

## 2. The mechanism

Two involutions act on the level-$p$ Brandt module $B_2(p)$, the framework's operator:

- **P** — the ramified Brandt endpoint $T_p$.  It acts by the newform root
  number $\varepsilon=a_p=-w_p$, where $w_p$ is the classical modular
  Atkin--Lehner/Fricke sign; this was verified 15/15 across the measured
  golden tower (334).  Several scripts and Lean names call $T_p$ the
  "Brandt Fricke" operator, but the minus sign above is the convention-safe
  dictionary.  The analytic functional equation has fixed line
  $\mathrm{Re}\,s=\tfrac12$ after unitary normalization.
- **Q** — at every base prime $Q\le P$, the local Satake involution
  $u\mapsto1/(Q\bar u)$ travels with the Hecke shell $T_Q(P)$; its fixed set is
  $|u|=1/\sqrt Q$.  The fixed place $Q=2$ supplies the golden `1/8`
  normalization, but it is not the whole moving wave.

### 2.1 Correction locked: $Q\to P$ is the Kerr-packing walk

The physical and arithmetic descriptions are one object.  Chapter 4 defines
the Hecke profile as every $T_Q$ acting at level $P$ and identifies the two axes
as shell/curvature and level/horizon (`04_substrate/chapter.md:10928-10953`).
At $Q=P$ that profile collapses to the Atkin--Lehner involution
(`:10976-10981`, `:11002-11007`).  Independently, the exact face map satisfies
$W_P\mathcal I_P=\mathcal I_PA_P$, sends the uniform packing mode to the photon,
and sends the selected transverse face pair to the golden sector
(`:5247-5261`, `:5287-5307`).  Therefore the intended wave is

$$
\Psi_P(f)=\sum_{Q^e\le P}c_{Q^e}(f)K_{P,Q^e}\xi_P,
\qquad
\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P,
$$

where the $K_{P,n}$ are the shell actions on the packing modes and
$K_{P,P}=A_P$ is the terminal geometric flip.  The sum is formed before
squaring; its $m\ne n$ terms are the interference pattern.

This is no longer merely a proposed reading at the vacuum rung.  Exact receipt
`golden_kerr_packing_walk_2026_09_12` pulls all required operators at $P=167$
back to the selected packing basis $(\mathbf1,x-y,y-z)$.  All 39 base-prime
shells and all 52 prime-power teeth preserve that same sector; the endpoint is
`diag(1,-1,-1)`; one fixed positive pulled-back Eichler metric makes every shell
self-adjoint; all good-prime recurrences survive; and 1,223 of 1,326
off-diagonal tooth pairings are nonzero (`sage/golden_kerr_packing_walk_2026_09_12.sage:123-240`; 116 exact checks).

`RHClose/KerrPackingInterference.lean` now types the global form of precisely
this statement.  `KerrPackingHeckeRealization` is the all-index physical
intertwiner (`:38-54`); `project_packingCompleteWave` proves that projecting the
physical coherent sum gives the complete Hecke wave without discarding cross
terms (`:101-125`); `packingWave_endpoint_interference` gives
$\langle\Psi_P,A_P\Psi_P\rangle=-\|\Psi_P\|^2$ (`:145-161`); and
`goldenPackingPhotonLoad_eq_neg_eighth_interference` attaches the exact golden
`1/8` (`:177-196`).  All eight printed declarations compile with only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

This also identifies why the earlier scalar-profile tests were too narrow.
The internal selected sector is only photon plus a golden pair, but the full
wave must retain the growing spatial packing/window factor.  The correct global
carrier is packing position/shell $\otimes$ internal golden sector, matching the
vector-valued wave already typed in `InvolutedBornWave.lean:167-278`.  Repeating
only one scalar or one bounded two-mode profile throws away the very
cross-packing interference the construction uses.

There is also a separate high-frequency constraint.  A Fricke-signed norm
whose carrier converges only to the prime energy would force
$|\mathcal D_{\rm arch}-\operatorname{Var}/8|\le\mathcal D_{\rm prime}$.
The compact even family $f_k=b\cos(k\cdot)$ disproves this: prime energy and
variance are uniformly bounded, whereas archimedean energy grows at least
logarithmically (`FRICKE_SIGNED_COMPLETION_TEST_2026-09-12.md:101-163`).  Hence
the $Q$-shell packing walk is the discrete block of the mechanism, but the full
Kerr-packing carrier must also include the radial/throat continuum.  This is
exactly the global piece that the prime-only and scalar-profile tests omitted.

Two sectors live on $B_2(p)$:

- **The photon** — the Eisenstein eigenvalue $\lambda = q+1 = 3$, the constant vector, **P-even** at every level (334, 336). Its local factor is $(1-u)(1-qu)$: roots at $\mathrm{Re}\,s \in \{0,1\}$ — the **P-orbit**, never the fixed point — at every $q$ (336). Its global function is $\zeta(s)\zeta(s-1)$: **the photon is ζ**, and its global pole at $s=1$ is its local root gone global.
- **The golden sector** — the $\mathbb{Q}(\sqrt5)$ Hecke locus, eigenvalue $-\varphi$ at 167 (also $-\varphi^2$ at 67, 73, 103, 193 — golden primes only, 4/4; 328, 334). **P-odd at 167**: charpoly$(B_2|_{\text{odd}}) = x^2+x-1$ exactly (330). By Jacquet–Langlands it is Ch5's $f_6$ — $a_2 = \{-\varphi, 1/\varphi\}$, $a_{47}=7=b$, $\varepsilon=-1$, $L(f_6,1)=0$, $L'(f_6,1) = 0.8196 / 1.1167$ (332).

**The Weil form is Fourier mass on zeros.** On a window, $W = \sum_\rho \hat g(\mathrm{Im}\,\rho)^2$ — closed numerically from zero lists alone against the pole/arch/prime computation: ζ to 0.01–0.7%, $f_6$ to $3\times10^{-5}$ (10/10 rows), control 67a to $2\times10^{-4}$ (340–342). So the question is only *where each object's mass sits relative to P*:

| object | mass sits at | what the window sees | measured |
|---|---|---|---|
| golden $f_6$ ($\varepsilon=-1$) | the **P-fixed point** $s=\tfrac12$ — a forced zero | $\hat g(0)^2$, the window's whole mass, lands on it free | central zero = 75–96% of $W^{f_6}$; $W/|\text{arch}| = 1.4\to6.3$ (341–342) |
| photon ζ | the **P-orbit** $\{0,1\}$ — the pole | $2M_0^2 = \hat h(0)+\hat h(1)$; the primes must **transport** it onto the fixed line | $2M_0^2 = 2\,\text{comb}+|E|+W$ to within $W$; $W/2M_0^2 = 3{\times}10^{-3}\to5{\times}10^{-5}$; first ten zeros = 99.5% of $W$ (340, 342) |

**RH is the transport statement:** the primes carry the photon's mass from the involution's orbit onto its fixed line, on every window, with nothing left on the wrong side. That is "the photon comes back." The golden sector is the other sign of the same involution — its mass is *already* on the fixed line, put there by $\varepsilon=-1$.

The finite shadow of all of this is exact on 15 cells (339, reproducing NS §15.4 to the coefficient): the golden mode is linearly trapped, $P_{\rm out}B_2\psi=0$; its Born-rule square exits into the bright channels as $2(u+\lambda^2 v)$; and the photon component of that square is the mode's norm, $\langle\mathbf 1,\psi\odot\psi\rangle_G = \|\psi\|_G^2$. Globally the same square is Rankin–Selberg: $\sum a_n(f_6)^2 n^{-s} = \zeta(s-1)L(\mathrm{Sym}^2 f_6,s)/\zeta(2s-2)$, exact at every good prime, with pole $48\pi\langle f,f\rangle/(N{+}1)$ to 0.1% at eight embeddings (338). **The photon is the self-interference of the golden cell.**

---

## 3. What is established (the bricks)

| # | fact | tier | receipt |
|---|---|---|---|
| 1 | $B_2(p)$ is a ferromagnet: detailed balance to $10^{-16}$, symmetrised $S\ge0$ entrywise, four levels — Lee–Yang / Lieb–Sokal applies | [T] | 315 |
| 2 | Heilmann–Lieb puts every matching root inside $[-2\sqrt2,2\sqrt2]$ at every level; exactly one eigenvalue escapes — the photon, by exactly $(\sqrt q-1)^2 = 3-2\sqrt2$, level-independent | [T] | 316, 321 |
| 3 | golden gaps are golden: $2-\varphi=\varphi^{-2}$ for the path $P_4$ and the pentagon $C_5$; the pentagon's matching roots are $\pm\sqrt{2+\varphi},\pm\sqrt{3-\varphi}$ with ratio exactly φ | [T] | 316, 320 |
| 4 | the golden window: photon below the golden Satake pair iff $q\in(\varphi^{-2},\varphi^2)$; **$q=2$ is the only prime**; a golden pair overshoots Ramanujan by exactly 5/4 at every $q$; at $q=2$ the three traces are $8,9,10$ | [T] | 321 |
| 5 | Deligne cuts the golden ladder at $\varphi^2$: only $\varphi^0,\varphi^1,\varphi^2$ can be Hecke eigenvalues at $q=2$; both nontrivial ones occur, always with a minus sign | [T] | 328 |
| 6 | Brandt endpoint $T_p=a_p=\varepsilon=-w_p$, 15/15; at 167 the golden block is $T_p$-odd/root-number-odd but classical-Fricke-even, with charpoly $x^2+x-1$ | [T] | 330, 332, 334, 335 |
| 7 | Lucas trace: the golden sector contributes $(-1)^dL_d$ (or $L_{2d}$) to $\mathrm{tr}\,B_2^d$; the prime flip-orbit counts split photon + golden + cuspidal exactly; $W_p$ strips the sign | [T] | 331 |
| 8 | the wave function at each golden rung: Hecke at $q\le P$ terminating in $a_P=\varepsilon$; Eichler–Selberg residual 0 at all nine rungs; local RH along every rung | [T] | 336 |
| 9 | φ^p is the Frobenius involution $\varphi\mapsto-1/\varphi$ at golden primes; the norm-one torus at 167 has order $168=|PSL(3,2)|$ and $\varphi^2$ generates it; φ^prime is on the torus only for the prime 2 | [T] | 318 |
| 10 | the Born rule: $a_n(f_6)^2$ carries ζ as a factor; pole = Petersson norm with Rankin's constant, 8/8 | [T]/[C] | 338, 339 |
| 11 | Weil form payment structure and its zero-side closure, three L-functions | [C] $10^{-4}$ | 340, 341, 342 |
| 12 | GRH-on-window for 32 golden L-functions, $T\le20$ | [C] | 334 |
| 13 | quadratic Hecke fields across the tower: $\sqrt5, \sqrt2, \sqrt3$ cover 24 of 27 | [C] | 333 |

---

## 4. What is closed (do not re-walk)

| route | why | receipt |
|---|---|---|
| de Bruijn strip lever at any $c$, negative included | returns exactly 1/8 at every $c$; a strict gain contradicts Rodgers–Tao | 323 |
| any approximating sequence with strip $<\tfrac12$ | by Hurwitz it is a zero-free region; the 1/8 is a floor | 325 |
| Godsil cycle expansion → Ramanujan without Deligne | $(-2)^{|C|}$ leaves real-rootedness; 72-level control | 317 |
| mod-ℓ critical circle | Chebotarev: ≈½ vs 0.93–0.97 archimedean | 318 |
| the cuspidal tower → Ξ | converges to Kesten–McKay, near-Poisson spacing | 337 |
| pencil strip $\tfrac12\log q$ as a gain | coordinate artefact, gain exactly 0 | 326 |
| golden L-zeros knowing Riemann zeros | chance | 336 |
| Rankin–Selberg "padding" $W^{\mathrm{Sym}^2}\gg W^\zeta$ as leverage | it is the conductor $167^2$; grows with level on any window | 341, 342 |
| $2M_0^2$ as a component of a norm equal to $W$ | $W\approx10^{-4}\cdot2M_0^2$; a norm exceeds its components | 340 |
| one scalar per level on the through-level cuspidal Hecke carrier | the normalized carrier becomes scalar, which would force Pólya energy to equal a constant times variance on every window; the continuum jump kernel disproves that | `GOLDEN_WINDOW_SCOUT_2026-09-12.md:61-227` |
| positive golden-mode profiles, including varying bounded amplitude | the exact profile transform is covariance plus cuspidal correction, and the correction tends to zero; more generally this closes profiles satisfying the stated joint-eigenmode expansion with coefficient mass `o(sqrt P)` and the Hecke remainder estimate | `GOLDEN_PROFILE_VARIANCE_TEST_2026-09-12.md:28-188`; `RHClose/ProfileEdgeVariance.lean:100-256` |

---

## 5. The path — where we go, in order

Each step is a receipt with a registered falsifier. They are ordered so each one hands the next its object.

**Step 1 — Write the transport identity at a finite level. (the uniform Lean
identity is typed; the arithmetic family inhabitant remains to be supplied)**
At golden rung $P$, decompose the graph-side functional $\sum_{n\le x} c_n(g)\,\mathrm{tr}\,B_n(P)$, $c_n = n^{-1/2}A_g(\log n)$, into photon + golden + even-cuspidal using 336's exact trace split. Prediction: the photon part is $2M_0^2$'s tower analogue (the σ₁-comb), the golden part is the Lucas comb $(-1)^dL_d$, and the remainder is the cuspidal sum whose Plancherel limit (337) is the squares-only form of BRS §4.4 / receipt 313. Falsifier: the photon part fails to track $2M_0^2$ across $x$ at fixed $P$. *This is the graph-side $Q_k$ the axiom's type asks for, with the photon at the orbit and the golden mode at the fixed point.*

Do not rebuild its positivity. The relevant receipt-343 result is now
`waveLaplacianQuadratic_nonneg_through_level`, and
`primePowerWaveEnergy_nonneg` sums it with the exact nonnegative coefficients
`Lambda(n)/sqrt(n)` over every `1<=n<=P`. This is the linear `d^*d` carrier;
the old height Gram is a separate, still-valid example rather than the target.
On the golden block, `GoldenDiagonalPencil.golden_weighted_carrier_shift_posDef`
now uses `B^2+B=I`, Eichler self-adjointness, and
`vonMangoldtSqrtCoefficient_two_ge_quarter` to prove that the actual
`beta_2=Lambda(2)/sqrt(2)` weighted Hecke-2 block pays the `1/8` diagonal;
adding the remaining positive-semidefinite prime-power blocks preserves strict
positivity.
The remaining Step 1 work is the **identity of coefficients and sector
decomposition** with the receipt-336 trace wave. `finite_trace_wave_decomposition` closes photon plus total cusp.
`GoldenPrimeWaveFamily` states the all-golden-level/all-copy arithmetic data
and `finite_golden_prime_wave_decomposition` proves the next split, total cusp
= all golden copies + complementary cusp, over **every prime `Q<=P`**. The live
work is to construct that family from the arithmetic supplier; no 167-specific
object can discharge this.

**Step 2 — Build the lift $T_P g$ and measure $\|T_P g\|_G^2 - W_x(g)$. (receipt 344)**
$T_Pg$ := the vector on the $H(P)$ Brandt cells at level $P$ (15 only at
$P=167$), with photon component $M_0(g)$ and cuspidal components from the
window's overlap with each eigenmode (via the Hecke wave function of 336).
Every copy of the golden factor must be retained at multiplicity greater than
one. 340 fixes the shape: $T_Pg$ must be a **difference vector** — photon minus
the prime/arch lift — whose norm is the residual $W$. Prediction:
$\|T_Pg\|_G^2 \to W_x(g)$ as $P\to\infty$ over resonance-family golden levels,
at the 205 windows, with the photon's norm $=2M_0^2$ before subtraction.
Falsifier: no convergence, or convergence to something other than $W$.
`primePowerWaveEnergy` and `GoldenPrimeWaveDirichletMatch` now give this step
its literal Lean target: all integers `n<=P` generated by the prime waves at
each rung, all golden `P` cofinally, and vanishing discrepancy from the aligned
analytic residual. `PrimeJumpRealization` identifies the prime sector exactly;
the golden spectral adapter makes the remaining payment concrete. The metric,
scale, unshifted lift `U_P`, and adapted lift are fixed before the window is
chosen; both lifts are linear. The two estimates are: independently scaled
graph energy converges to the aligned Pólya energy, and the Eichler norm of
`U_P f` converges to Pólya variance. Their exact error combination is typed in
`GoldenWindowLiftEstimates`. `GoldenWindowAdapter.ofEnergyBlocks` now constructs
its exact `adapter_identity` from the actual pulled-back Hecke energy and norm
matrices; it is no longer an independent hypothesis. The scale cannot be fitted
per window. Since a
uniformly bounded-dimensional golden sector cannot carry all-window variance
through a linear lift, the construction must have growing carrier dimension or
an alternative growing carrier. The analytic target limit itself is theorem,
not a new hypothesis.

The raw through-level cuspidal carrier is now ruled out for this step with one
scalar per level, and the explicit bounded-amplitude golden profiles do not fix
it. A replacement must retain a nonvanishing
`D_{phi,R_P}` contribution after normalization, prove a different covariance
comparison, or use an explicitly different multi-level/non-scalar carrier.
Merely increasing dimension or inserting a nonconstant positive profile is not
enough. The finite square-root adapter remains available once such an
admissible pair of forms is supplied.

The tooth-resolved carrier is now the concrete version of the last option.
Instead of applying the whole sum to one `U_P f`, it uses a fixed linear map
`U_P f = (u_{P,n}[f])_{n<=P}` and the weighted direct-sum norm
`sum_n tau_{P,n}||u_{P,n}[f]||_G^2`. It already passes the raw finite Fan--Pall
test on the combined rank-eleven window span at all five tested levels. The
trial arithmetic choice is now typed as
`tau_(P,q^e)=16*kappa_(P,q^e)/q`, and its support is concretely the
reciprocal-Eichler orthogonal complement of the photon. The next Step 2
calculation is therefore to instantiate the actual tooth blocks and one linear
coefficient map, prove its degree-zero landing and finite spectral lower
bounds, form the single combined compression rather than separate per-basis
fits, and test the energy and variance discrepancies as `P` grows. The shifted
compact-bump gate passes; the other saved targets are below the numerical
certification floor and cannot yet be called pass or fail.

**Step 3 — The packing involution is the transport. (receipts 336, 345, packing-walk 2026-09-12)**
Run the physical/Hecke shell through the golden level:
`K_{P,2}, K_{P,3}, ... K_{P,P}=A_P`, with
`I_P K_{P,Q}=B_Q(P) I_P` and `B_P(P)=W_P`.
The endpoint identity and its involution/commutation laws are now typed in
`RHClose/InvoluteQToP.lean:39-72`; the full photon wave, including its change
from `Q+1` to `1` at `Q=P`, is typed over every integer through the level at
lines `102-166`. Lines `278-329` type the literal prime support and prove that
every nonzero von Mangoldt tooth below `P` has a base prime in that support.
For every `Q<P`, lines `346-367` then attach the full `Q^d` Frobenius trace and local Euler/log series;
the moving index remains the prime `Q`, not the powers. The all-level/all-copy
trace wave is typed at `:491-584`. Receipt 336 supplies exactly this all-rung
arithmetic pattern;
receipt 335(I) supplies `a_P=eps` and the degree-one level factor.  The new
packing-walk receipt supplies the missing physical reading concretely at
$P=167$: the selected face modes carry every required $B_{Q^e}(167)$, their
endpoint is the face antipode, and their complete square has genuine nonzero
cross-$Q$ interference.  `KerrPackingInterference.lean:38-196` proves the
general algebraic transport and golden normalization.  The previous
$\Theta=W_PB_2$ single-operator intertwinement is therefore not the primary
next step; it sees only a narrow shadow of the coherent packing wave.  The
remaining falsifier is global: failure to construct the same packing
realization cofinally or failure of its complete moving-support quadratic form
to reproduce the radial/throat kernel. The primary target is no longer an
abstract full-carrier involution $J_P$. Such a $J_P$ would only repackage the
answer unless independently derived. The concrete candidate already present
in the arithmetic square is the level-$P$ Petersson Kloosterman--Bessel
covariance with both indices moving through all prime powers $m,n\le P$.

### 3.1 New swing and clean falsifier: the same-level Petersson covariance dies

For delta-normalized Hecke columns, set

$$
q_n(f)=\sqrt{\Lambda(n)/\sqrt n}\,D_{\log n}f,
\qquad S_P=\{n\le P:\Lambda(n)\ne0\}.
$$

The checked `GlobalPeterssonLift` identity gives the nonnegative finite square

$$
\mathcal B_P(f)
=\sum_\psi\omega_\psi\left\|\sum_{n\in S_P}\lambda_\psi(n)q_n(f)\right\|^2
=\mathcal D_{\mathrm{prime},P}(f)+\mathcal C_P(f),
$$

where, if $G_P=\delta+E_P$ is the Petersson trace,

$$
\mathcal C_P(f)=\sum_{m,n\in S_P}E_P(m,n)
\sqrt{\beta_m\beta_n}\,
\langle D_{\log m}f,D_{\log n}f\rangle.
$$

The old fixed-support audit drove $E_P(m,n)$ to zero. That does not decide
this triangular array: the support and both indices grow with the golden
endpoint. Cross terms create displacements $\log(n/m)$, and already
$\{e\log2-f\log3:e,f\ge1\}$ is dense in $\mathbb R$. The continuum support
therefore comes from the complete arithmetic interference pattern itself; it
need not be attached as a separate window space. The arithmetic weights,
however, still have to converge to the right distribution.

The photon target also has an exact, non-fitted square. With
$v(w)=(e^{w/4},e^{-w/4})$,

$$
\mathcal V_f(x,y)=\frac12\sqrt{\Phi(x)\Phi(y)}[f(y)-f(x)]
                  v(x)\otimes v(y)
$$

satisfies

$$
\iint\|\mathcal V_f(x,y)\|^2dxdy
=\frac18\operatorname{Var}_\nu(f).
$$

The two components are exchanged by reflection and are the two critical Weyl
branches. Thus the golden identity fixes the $1/8$ photon projection while
the growing harmonic square retains the complementary channels.

The candidate analytic theorem was

$$
\boxed{\mathcal C_P(f)\longrightarrow
\mathcal D_{\mathrm{arch}}(f)-\tfrac18\operatorname{Var}_\nu(f)}
$$

for every compact smooth even window along cofinal golden $P$, with support
exactly $n\le P$ and one normalization fixed before $f$. Together with the
literal prime diagonal limit, this would make
$\lim_P\mathcal B_P=\mathcal D_\Phi-\operatorname{Var}/8\ge0$ and close RH
through the existing Pólya theorem.

The first hard falsifier closes this literal identification. For a compact
window, the checked Pólya envelope gives
$\|D_{\log n}f\|^2\ll_f n^{9/2}e^{-c_fn^2}$. The Petersson formula, the Weil
Kloosterman bound, and $|J_1(x)|\le x/2$ give the coarse level-prime estimate
$|E_P(m,n)|\ll P^{-3/2}(mn)^{3/4}$. The existing covariance majorant then
proves $|\mathcal C_P(f)|\ll_f P^{-3/2}\to0$, even on the full triangular
support. Thus the ratio set becomes dense but its Pólya mass vanishes. It
cannot converge to the nonzero archimedean deficit. No rescaling that cancels
this decay is allowed, because it would destroy the literal prime diagonal.
The exact Weyl square for $\operatorname{Var}/8$ survives as a useful brick;
the same-level Petersson error is not the throat. Full derivation and bounds:
`GOLDEN_PETERSSON_THROAT_SWING_2026-09-12.md:358-449`.

The Weyl brick has now been sharpened to the exact channel decomposition that
the packing calculation must hit. In midpoint coordinates, with
$B_f(t,u)=\sqrt{\Phi(t-u/2)\Phi(t+u/2)}\Delta_uf(t)$,

$$
\mathscr P_f(t,u)=\frac{B_f(t,u)}{\sqrt2}
  (e^{t/2},e^{-u/4},e^{u/4},e^{-t/2})
$$

satisfies

$$
\|\mathscr P_f(t,u)\|^2
=\Phi_-\Phi_+|\Delta_uf|^2[\cosh t+\cosh(u/2)],
\qquad
\iint_{u>0}\|\mathscr P_f\|^2=\operatorname{Var}_\nu(f)/8.
$$

The four entries are the tensor products of the endpoint Weyl branches. The
same-sign pair is the midpoint/product channel and the opposite-sign pair is
the displacement/ratio channel; reflection exchanges the two entries inside
each pair. Thus the centered shell identity's inseparable half-ratio and
half-product legs have exactly the channel shape of the variance photon. This
is a target-shape identity, not yet the packing coefficient/measure theorem.
`RHClose/GoldenWeylPhotonSpinor.lean` verifies the tensor norm, all four
midpoint exponent reductions, and the normalized hyperbolic norm with no
`sorryAx`.

**Step 4 — Put the tower into the axiom's type. (typed)**
`GoldenPrimeWaveDirichletMatch` has the tower content that bare
`TowerLimitIdentity` lacks: an enumeration visiting every golden level,
`P_k -> infinity`, an Eichler metric and lift vector at every rung, and a
linear `n<=P_k` energy whose difference from `goldenPolyaLevelResidual` tends
to zero. `goldenPolyaLevelResidual_tendsto` already proves that the aligned
analytic residual converges to `energy-(1/8)variance`, while
`primePowerWaveEnergy_nonneg` proves every finite energy nonnegative.
`rh_of_golden_prime_wave_dirichletMatch` then rewrites the orbit phase to
`1/8`, lands in the all-level/all-copy `GoldenFamilyGap`, and obtains RH. The
new theorem `rh_of_golden_windowLiftEstimates` gives the sharper input type:
the two independent window-lift limits imply that discrepancy and therefore
RH. Once the cofinal packing--Hecke realization supplies the all-golden
arithmetic family, growing spatial carrier and fixed coefficient maps, the
unproved fields are exactly those norm-controlled energy and variance limits,
after supplying positive block embeddings and admissible fixed scales. The
golden diagonal, von-Mangoldt
coefficient bound, actual finite energy/norm matrices, finite adapter identity,
analytic partial-sum convergence, and logical consumer are complete.

For the live replacement, `GoldenToothResolvedDirichletMatch` and
`GoldenToothResolvedWindowLiftEstimates` state the same close with a separate
vector and norm weight for every prime-power tooth.
`rh_of_golden_toothResolvedWindowLiftEstimates` proves that its two limits imply
RH. This removes the summed-carrier flatness obstruction from the hypothesis;
it does not prove those limits. Its new `ofEnergyBlocks` constructor generates
the adapted lift and exact finite identity automatically once the represented
positive tooth block and admissible scale are supplied.

The finite block now has a more arithmetic candidate than the generic square
root. `ThetaDegeneracyToothData` packages the FLT degeneracy adjoint and
companion laws, and `waveLaplacianQuadratic_eq_half_odd_normSq` identifies the
tooth energy with the squared odd degeneracy lift. Together with the supported
trial `tau_(P,q^e)=16*kappa_(P,q^e)/q`, this proves the finite one-eighth step
whenever the actual coefficient image and its spectral floor are supplied.
The coefficient-support part is now the concrete degree-zero equation under
the explicit photon projection; no unnamed support space remains. The task has
therefore narrowed to instantiating these data throughout the prime-power
tower, proving that equation and the positive spectral floor, and proving the
coefficient/unfolding limits; it has not disappeared.

**Step 5 — Extend the band with the knife understood. (receipt 346)**
342: the first ten Riemann zeros make 99.5% of $W$; $W/2M_0^2$ tracks $\hat g(\gamma_1)^2/\hat g(0)^2$. The certified band $(1,4.99]$ is therefore the statement "the window's Fourier mass at $\gamma_1$ exceeds the residual after the pole is paid." Use that to design the Legendre bases for $x\in(4.99, 8]$ — concentrate resolution where $\hat g(\gamma_1..\gamma_{10})$ lives — and certify in arb with the prime side, cross-checked against the zero side each step.

**Step 6 — The golden certificate. (receipt 347)**
Certify Weil positivity for $L(f_6,s)$ on the same windows in arb. Its margin is $\hat g(0)^2$ — the forced central zero — so the certificate is cheap and *it is the same machinery as ζ's with the involution's other sign*. A certified golden band beside the certified ζ band is the cleanest exhibit of what $\varepsilon=-1$ buys and what the pole costs.

---

## 6. What closes it

There are now two typed logical closes. `rh_of_golden_prime_wave_dirichletMatch`
uses one vector for the complete wave. The live replacement,
`rh_of_golden_toothResolvedWindowLiftEstimates`, keeps every `Q^d<=P` tooth as
a separate coordinate with a graph-fixed norm weight. Across cofinally
enumerated golden `P`, finite toothwise Eichler-Laplacian positivity, the proved
literal partial-sum limit, and the two lift limits give `GoldenFamilyGap` and
then RH. Both theorems explicitly invoke the golden identity to replace the
orbit phase by `1/8`; `weightedNorm_le_toothResolvedPrimeEnergy` proves that
the separate tooth gaps add to the required finite diagonal inequality.
The finite identities and conditional implications are typed and axiom-clean.
What is not done is the **cofinal packing--Hecke realization**: at every chosen
endpoint-odd golden $P$, construct the growing physical packing sector, the
shell actions $K_{P,Q^e}$, and one fixed projection satisfying
$\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P$ for all $n\le P$.

The attempted concrete replacement by the full same-level Petersson square is
now closed. Its delta term is the literal prime energy and its cross-prime
displacements are dense, but the super-exponential Pólya tooth tail plus the
classical Petersson--Weil--Bessel bound forces the entire covariance correction
to zero. Dense support is not dense mass. The exact two-Weyl-branch feature
$\mathcal V_f$ still realizes $\operatorname{Var}/8$, but it is not produced by
that covariance.

The aggregate and tooth-resolved adapters remain valid conditional consumers,
not the object to chase next. Likewise, the degree-zero equations, spectral
floors, and trial `16*kappa/q` weights remain finite information, but they do
not establish a radial limit. The next viable object must be a genuinely
derived inter-level/horizon radial operator whose mass does not inherit the
$D_{\log n}f$ tail, while the same-level delta diagonal remains the actual
prime energy. This is where the Connes/Dirac throat can re-enter if its
half-integer radial spectrum derives the exact kernel
$k(u)=\sum_{j\ge0}e^{-(2j+1/2)u}$ and if the packing geometry supplies the
inter-level coupling. Neither statement is yet proved. An abstract $J_P$ or a
tooth rescaling would only assume the missing bridge. Nothing on this page
claims that the RH-strength radial identity has been proved.

The next non-brute-force swing is the integrated carré-du-champ form of the
same statement. For the already assembled Dirac incidence operator
$d_{\mathrm W}=d_\infty\oplus d_{\mathbb P}$, let
$L=d_{\mathrm W}^*d_{\mathrm W}$. The complete square

$$
\|Lf\|^2
=\|L_\infty f\|^2
+2\sum_n\langle L_\infty f,L_nf\rangle
+\sum_{m,n}\langle L_mf,L_nf\rangle
$$

contains the prime--throat and every cross-prime interference term. By the
spectral theorem, the sharp Pólya gap is equivalent to

$$
L^2-\tfrac18L\ge0,
$$

or, with the Markov sign, to the integrated curvature inequality
$\int(\Gamma_2-\Gamma/8)d\nu\ge0$. This is not a proof--it is exactly the
RH-strength estimate--but it places the proposed mechanism in the correct
quadratic object. The finite target is a noncircular involution-derived
factorization
$L_P^2-L_P/8=A_P^*A_P+R_P$ with $R_P\ge0$, including the half-integer radial
sector before squaring, followed by one Mosco/strong-resolvent convergence
theorem. Full statement and falsifiers:
`GOLDEN_GAMMA2_COMPLETE_SQUARE_SWING_2026-09-12.md`.

The first local coefficient test is now closed negatively. At a single
basepoint, for two positive conductances $p,q$, choose outgoing edge
differences $\delta_a=q$ and $\delta_b=-p$. The weighted divergence vanishes
while the edge energy equals $pq(p+q)>0$, so for every $c>0$

$$
(p\delta_a+q\delta_b)^2-c(p\delta_a^2+q\delta_b^2)
=-cpq(p+q)<0.
$$

Hence no pointwise one-star matrix can produce the $1/8$ residual. The result
is formalized, including the golden specialization, in
`RHClose/GoldenGamma2LocalObstruction.lean` with no `sorryAx`. This does not
refute the integrated route: translated edge values are not independent, and
$\Gamma_2$ couples them through mixed second differences.

The ordered two-shell $\Gamma_2$ pair has also been expanded exactly. With
$a=r_s(x)$, $b=r_t(x)$, $a_t=r_s(x+t)$, $b_s=r_t(x+s)$ and
$H=\Delta_t\Delta_sf(x)$, its leading term is
$(ba_t+ab_s)H^2/4$; all other terms are explicit rate-transport corrections.
At constant rates the entire block collapses to the positive square
$abH^2/2$. For the actual Pólya rates the coefficient of the term linear in
$H$ is

$$
ba_t-ab_s
=c_sc_t\frac{\Phi(x+s+t)}{4\cosh(x/2)}
\left[
\frac{\Phi(x+t)}{4\cosh((x+t)/2)}-
\frac{\Phi(x+s)}{4\cosh((x+s)/2)}
\right].
$$

Thus the flat cross-prime interference is already a positive parallelogram
square; the remaining obstruction is the discrete curvature of the single
even profile $\Phi/(4\cosh(\cdot/2))$, together with the other displayed
rate-transport terms. `RHClose/GoldenGamma2Parallelogram.lean` verifies the
full expansion, constant-rate square and ground-state factorization without
`sorryAx`.

The rate imbalance has the same algebraic form as the existing golden
two-embedding square.  This is an algebraic comparison, not yet an
identification of the Pólya path weights with the geometric packing weights.
Put $X=ba_t$, $Y=ab_s$, $D=A-B$, and
$\delta=(X-Y)/(X+Y)$. Then, for $X+Y>0$,

$$
\frac{X+Y}{4}H^2+\frac{X-Y}{2}DH+\frac{X+Y}{4}D^2
=\frac{X+Y}{4}(H+\delta D)^2+\frac{XY}{X+Y}D^2.
$$

This is exactly the same imbalance and harmonic-mean remainder as the unequal
golden embeddings. The result is not yet positivity of the full Pólya form;
it identifies the precise payment required from the reflected curvature plus
photon channels: $(X+Y)D^2/4$. The denominator-free identity is also checked
in `GoldenGamma2Parallelogram.lean`.

The payment itself is now identified without a fitted map. Exactly,

$$
\frac{X+Y}{4}H^2+\frac{X-Y}{2}DH+\frac{X+Y}{4}D^2
=\frac14\{X(H+D)^2+Y(H-D)^2\}.
$$

If $f_0,f_s,f_t,f_{st}$ are the four plaquette values, then
$H+D=f_{st}-2f_t+f_0$ and $H-D=f_{st}-2f_s+f_0$. These are the bends of the
two routes between opposite vertices, through the two intermediate shell
states. Exchanging those intermediate states sends $(X,Y,D)$ to $(Y,X,-D)$
and fixes the full square. Applying the existing unequal-embedding theorem
splits this exact two-path Born norm into the golden $1/8$ coherent square plus
the explicit $7/8$ and harmonic-mean nonnegative remainders. For the actual
Pólya rates, multiplication by the invariant density gives
$\rho X=c_sc_t\Phi_0\Phi_{st}q_t$ and
$\rho Y=c_sc_t\Phi_0\Phi_{st}q_s$, where $q=\Phi/w$. Hence the two **analytic
path weights** are the curvature profile at the two intermediate Pólya
states, and their imbalance is $(q_t-q_s)/(q_t+q_s)$ rather than a fitted
coefficient. Identifying these with the geometric packing-embedding weights
would require a separate packing-to-Pólya intertwiner and has not been proved.
Seven additional
declarations in `GoldenGamma2Parallelogram.lean` verify these statements with
no `sorryAx`.

Within the local divergence expansion, the payment sits inside the squares at
the two intermediate vertices. This does not yet determine the sign of the
full structured orbit. For any two conductances,

$$
(u\alpha-v\beta)^2
=uv(\alpha-\beta)^2+(u-v)(u\alpha^2-v\beta^2).
$$

Applied at $x+s$ and $x+t$, the two geometric-mean terms are exactly
$\rho_0X(H+D)^2$ and $\rho_0Y(H-D)^2$, hence four times the paid block above.
The remaining terms are the explicit transport residual

$$
\frac{W-V}{\rho_t}[WB^2-V(A+H)^2]
+\frac{U-Z}{\rho_s}[UA^2-Z(B+H)^2].
$$

Three more Lean declarations verify the one-vertex identity, its
measure-weighted form, and the full two-intermediate-vertex decomposition.
Thus the complete generator square creates the full two-path Born norm without
inserting the $D^2$ payment. The live local problem is only the sign or
cancellation of this transport residual over the reflected signed-shift orbit.

Two tempting local closes are now ruled out exactly. Plaquette endpoint
reversal swaps the two transport summands but leaves their sum fixed, so it
doubles rather than cancels the residual. Adding the two unused endpoint
divergence squares also gives no universal inequality: for unit measures,
$(U,V,W,Z)=(1,1,1,2)$ and $(A,B,H)=(2,-1,0)$, the full four-vertex divergence
norm is $26$ while the two-path norm is $27$. This exact $-1$ counterexample is
Lean-verified. It does not use the Pólya factorization and therefore does not
refute the structured full orbit; it prevents wasting effort on a false
arbitrary-weight four-vertex lemma.

One type boundary is now explicit. The four-channel Weyl spinor has norm
$\operatorname{Var}/8$ and belongs directly to
$\mathcal D_\Phi\ge\operatorname{Var}/8$. The $\Gamma_2$ formulation instead
subtracts $\mathcal D_\Phi/8$ from $\|Lf\|^2$, so its photon is edge-valued.
The two may not be identified through an abstract $L^{1/2}$ or an unnamed
lift. The local two-path square above is the type-correct golden connector for
the $\Gamma_2$ route.

This local calculation is retained as exact algebra, but it is paused: neither
the arbitrary four-vertex model nor the formal identification of its weights
with the packing constructs the required global carrier. The current path
returns to the actual theta-shell operators, their photon row, and the joint
cell-by-throat representation.

## 2026-09-12: the shell photon row determines the comb through the endpoint

The concrete coefficient bridge is now kernel-checked in
`RHClose/GoldenPackingCombOperator.lean`.

At $P=167$, the 225 literal norm-two quaternion-lattice shell certificates
assemble to

$$
|S_{ij}(2)|=2w_jB_2(167)_{ij},
\qquad
\sum_j\frac{|S_{ij}(2)|}{2w_j}=3=\sigma_1(2).
$$

The first identity is `homShell_card_eq_brandt`; the second is
`normTwoShell_photon_row` (`GoldenPackingCombOperator.lean:52-100`). This is a
construction-specific relation, not an abstract adapter.

For any Hecke tower define the photon row profile
$r_{P,n}(i)=\sum_jT_n(P)_{ij}$. Ward gives $r_{P,n}=\sigma_1(n)$ at every good
index. Composing with the already proved
$\Lambda*\sigma_1=\log*\mathrm{id}$ gives

$$
\boxed{
\sum_{ab=n}\Lambda(a)r_{P,b}(i)=((\log)*\mathrm{id})(n).}
$$

`combShellPhotonLedger_eq_logId` proves the good-index statement. The
ramified endpoint is not an exception: at $n=P$ the two factorisations are
$(1,P)$ and $(P,1)$, and the anomalous $T_P$ row is multiplied by
$\Lambda(1)=0$. Therefore
`combShellPhotonLedger_eq_logId_through_prime_level` and
`involutedCombShellPhotonLedger_eq_logId_through_level` prove the identity for
every $0<n\le P$, including every prime power and the endpoint
(`GoldenPackingCombOperator.lean:118-237`). All seven printed declarations in
the module have only `propext`, `Classical.choice`, and `Quot.sound`; none has
`sorryAx`.

This closes the arithmetic coefficient leg:

$$
\text{theta shell counts}\to B_n(P)\to\sigma_1(n)
\xrightarrow{\text{Dirichlet cancellation}}\Lambda(n).
$$

It uses neither Deligne nor the local-circle route. The exact scope remains:
the shell certificate is literal in Lean at $(P,n)=(167,2)$; the all-index
identity is unconditional for a supplied `HeckeTower`, while a concrete
kernel inhabitant for the full tower is not yet constructed.

The finite three-mode receipt is also reclassified correctly. Its constant
mode maps to the photon, but its $K_n$ are defined by pulling $T_n$ back
through the selected basis
(`sage/golden_kerr_packing_walk_2026_09_12.sage:123-149`); it is an exact
algebraic pullback, not an independent Kerr derivation. Its metric is exactly
$\operatorname{diag}(83/6,2,2)$, with photon mass
$83/6=(167-1)/12$. A fixed two-mode transverse ansatz is therefore not the
cofinal carrier.

Nor may the fixed $T_2$ golden eigenspace be declared endpoint-odd at every
golden level: the registered check itself is false at $P=23,67,199$ (among
the listed rungs). The global construction must keep the full diagonal
carrier indexed by $(P,Q^e,x)$, with the actual joint action
$T_{Q^e}(P)\otimes\tau_{\log Q^e}$ on class state and throat coordinate.

What remains is now narrower and type-correct: specialize the existing
fibered wave to the literal midpoint Pólya jump vectors and prove that its
normalized full quadratic form converges simultaneously to the Pólya energy
and variance. The arithmetic weights in that statement are no longer a free
choice; the shell photon row fixes them by the convolution above. Full
derivation and status: `GOLDEN_PACKING_COMB_OPERATOR_BRIDGE_2026-09-12.md`.

## 2026-09-12: the horizon-relative `Q -> P` limit supplies the archimedean leg

The viable global coordinate is the distance of every lower shell from the
moving endpoint,

$$
u_{P,n}=\log(P/n),\qquad 1\le n<P,
$$

not the absolute tooth position `log n`.  Pulling the positive Pólya kernel

$$
k(u)=\frac{e^{-u/2}}{1-e^{-2u}}
$$

back along $n/P=e^{-u}$ gives the exact finite weight

$$
\boxed{
\omega_{P,n}
=\frac{\Lambda(n)}{n}k(\log(P/n))
=\frac{\Lambda(n)}{\sqrt{nP}\,[1-(n/P)^2]}.}
$$

This is not the dead same-level Petersson correction.  There the window tooth
remained at `log n`, so its mass died super-exponentially.  Here shells with
$n/P$ fixed remain at fixed radial distance as $P$ grows.  The moving prime
number theorem therefore converts the same `Q` shells into the continuum
kernel.

`RHClose/GoldenHorizonRelativeKernel.lean:44-98` defines the coordinate, the
literal lower-shell sum, and the finite prime-plus-radial total.  Lines
`:100-162` prove the exact pullback and positivity of the denominator;
`:164-186` prove
$k(u)=\sum_{j\ge0}e^{-(2j+1/2)u}$.  Lines `:188-231` prove nonnegativity of the
radial and total finite forms.  The moving-shell summand identity is proved at
`:233-281`, and `compactHorizonRadialEnergy_log_eq_packing` identifies the
whole moving sum at $w=\log P$ with the finite packing at `:283-297`.

There is an important one-sided correction.  The reusable PNT sum is written
symmetrically around `log P`; a taper satisfying $\chi(u)=0$ for $u\le0$
deletes every shell $n\ge P$.  Lean proves this exact restriction at
`:299-323`.  Thus
`compactLowerHorizonPackingEnergy_tendsto_of_natCofinal` is literally a
$Q<P$ theorem, not a metaphor (`:444-464`).

For a compact `C^1` tapered profile, the existing quantitative PNT theorem now
gives

$$
\mathcal R_{P,\chi}(f)
\longrightarrow
\int\chi(u)k(u)J_f(u)\,du
$$

along every cofinal natural endpoint sequence (`:360-464`).  Adding the
already verified prime diagonal gives

$$
\mathcal T_{P,\chi}(f)
=\mathcal D_{\mathrm{prime},P}(f)+\mathcal R_{P,\chi}(f)
\longrightarrow
\mathcal D_{\mathrm{prime}}(f)+\int\chi kJ_f
$$

at `:466-488`.  Lines `:490-513` apply the same statement directly to
`GoldenPrimeWaveFamily.levelPrime (rung k)` using exactly the cofinality
hypothesis already present in the RH consumer.  This does not construct that
family; it removes a separate analytic-limit guess once the family exists.

Finally, `candidateKernel_eq_tsum` plus Tonelli and the existing summability
theorems prove

$$
\int_0^\infty k(u)J_f(u)\,du
=\mathcal D_{\mathrm{arch}}(f)
$$

exactly (`:515-561`).  Every printed declaration in this module has only
`propext`, `Classical.choice`, and `Quot.sound`; none has `sorryAx`.

This closes a real part of the former global gap: the archimedean continuum is
the scaling limit of the same lower arithmetic shells measured from the
horizon.  It uses neither Deligne nor the local-circle route.  It does **not**
prove RH.  Three payments remain visible:

1. prove the compact one-sided taper regularity for every admissible window
   and exhaust the inner and outer cutoffs;
2. construct the actual cofinal Kerr/Hecke packing with
   $\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P$ for every prime power $n\le P$ and
   derive the radial coefficient geometrically;
3. prove from the complete packing Born square and endpoint involution the
   noncircular decomposition
   $\mathcal T_{P,\chi}=\operatorname{Var}_{P,\chi}/8+\|A_{P,\chi}\cdot\|^2$,
   with the finite variance tending to $\operatorname{Var}_\nu$.

The third item is now the RH-strength theorem.  The radial energy and its
cofinal golden-family limit are no longer the missing guess.  Full derivation,
numeric probe and status boundary:
`GOLDEN_HORIZON_RELATIVE_RADIAL_KERNEL_2026-09-12.md`.

### 2026-09-12 continuation: endpoint reflection fixes the Weyl orientation split

The horizon kernel itself supplies the two unequal embedding weights.  For
$u>0$,

$$
k(-u)=-e^{-u}k(u).
$$

Taking the positive forward/reflected weights
$w_+=k(u)$ and $w_-=-k(-u)$ and normalizing them gives

$$
p_+=\frac1{1+e^{-u}},\qquad
p_-=\frac{e^{-u}}{1+e^{-u}},
$$

so that

$$
p_++p_-=1,\qquad p_+-p_-=\tanh(u/2),
\qquad 4p_+p_-=\operatorname{sech}^2(u/2).
$$

`RHClose/GoldenHorizonMirrorBoost.lean:37-236` proves these statements,
including the exact identification

$$
p_+=\frac{e^{u/2}}{2\cosh(u/2)},\qquad
p_-=\frac{e^{-u/2}}{2\cosh(u/2)}.
$$

Thus their square roots are the already identified Weyl ratio amplitudes
$e^{\pm u/4}$ with the canonical unit normalization.  Lines `:238-267` prove
this in Lean.  This is the non-obvious join between the horizon Pólya kernel
and `GoldenWeylPhotonSpinor`; no scale is fitted.

At the actual shell coordinate, Lean further reduces the shares to

$$
p_+(u_{P,n})=\frac{P}{P+n},\qquad
p_-(u_{P,n})=\frac{n}{P+n}.
$$

Hence the split is literally between endpoint and lower-shell mass, and
$p_+>1/2$ for every $n<P$ (`:263-299`).  This is not the same type as the
bounded vertex-profile eigenmode ansatz ruled out by `ProfileEdgeVariance`;
its relevant test is the complete shell-wave norm below.

For $u_{P,n}=\log(P/n)$, define complete oriented waves

$$
F_{P,\pm}=\sum_{1\le n<P}\sqrt{p_\pm(u_{P,n})}\,c_nT_n\psi.
$$

The module proves toothwise diagonal conservation and then forms the norm
only after these full sums.  Hence all $n\ne m$ cross-prime terms remain.  If
$T_P\psi=-\psi$, all-index Hecke commutation gives
$T_P(F_{P,+}+F_{P,-})=-(F_{P,+}+F_{P,-})$.  Lines `:353-526` prove

$$
\|F_{P,+}\|^2+\|F_{P,-}\|^2
=-\frac18\langle C_P,T_PC_P\rangle
 +\frac38\|C_P\|^2+\frac12\|M_P\|^2,
$$

where $C_P=F_{P,+}+F_{P,-}$ and $M_P=F_{P,+}-F_{P,-}$.  The remainder is
nonnegative for a nonnegative cell metric, and the golden coefficient is the
already verified orbit trace.  Selected axiom prints are the standard trio
only.

This does **not** finish the closure.  The exact remaining equalities are now
sharper:

$$
\|F_{P,+}\|^2+\|F_{P,-}\|^2=\mathcal T_{P,\chi}(f),
\qquad
\|C_P\|^2=\operatorname{Var}_{P,\chi}(f).
$$

The first needs the actual window-valued $c_nT_n\psi$ to reproduce the full
prime-plus-radial quadratic form, including cross terms.  The second needs
the two throat Weyl branches $e^{\pm t/2}$ to join the now-derived ratio
branches $e^{\pm u/4}$ and supply the finite covariance for every window.
The derivation and exact proof boundary are recorded in
`GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md`.

### 2026-09-12 continuation: the known `3-4-5` triple supplies architecture, not fixed energy shares

The Pythagorean brick was already present and must not be introduced as a new
hypothesis. Chapter 4 and two existing Lean modules certify

$$
3^2+4^2=5^2,
$$

with the three-leg identified with out-of-plane FCC modes and the doubled
in-plane count giving the four-leg. The arithmetic identity is theorem-grade;
Chapter 4 still marks the derivation of the microscopic mode count from the
Kerr metric as open (`04_substrate/chapter.md:6822-6851`).

`RHClose/GoldenInvolutionTowerWeyl.lean` now connects this brick to the complete
Weyl photon without freezing the energy ratio. The outer dynamical legs are

$$
A_T(t)=\sqrt{\cosh t},\qquad A_R(u)=\sqrt{\cosh(u/2)},
$$

and Lean proves the pointwise Pythagorean identity

$$
A_T(t)^2+A_R(u)^2=\cosh t+\cosh(u/2).
$$

Inside the two sectors, the throat and endpoint mirrors give normalized
binary shares. Their nested products are exactly the four probabilities

$$
\frac{(e^t,e^{-u/2},e^{u/2},e^{-t})}
{2[\cosh t+\cosh(u/2)]},
$$

whose positive square roots are the already proved Weyl spinor. The module
proves that these four probabilities are nonnegative and sum to one, and that
their amplitude norm is exactly one (`GoldenInvolutionTowerWeyl.lean:277-422`).
Composing with `GoldenWeylPhotonSpinor.normalized_fourChannel_midpoint_cosh`
recovers the full pointwise variance density with no fitted scale.

The fixed normalized triangle shares are $9/25$ and $16/25$. They are not the
pointwise photon shares for arbitrary $(t,u)$. Lean records the exact two
calibration conditions instead:

$$
s_T=\frac{16}{25}\iff9\cosh t=16\cosh(u/2),
\qquad
s_T=\frac9{25}\iff16\cosh t=9\cosh(u/2).
$$

The fixed triangle nevertheless supplies a global reference direction. With

$$
x=\sqrt{s_R},\qquad y=\sqrt{s_T},\qquad
c=\frac{3x+4y}{5},\qquad s=\frac{3y-4x}{5},
$$

Lean proves

$$
c^2+s^2=1,
\qquad
\begin{pmatrix}c&-s\\s&c\end{pmatrix}
\binom{3/5}{4/5}=\binom{x}{y}.
$$

This is an explicit pointwise `SO(2)` transport from the known `(3,4,5)` mode
frame to the dynamic Weyl sector amplitudes
(`GoldenInvolutionTowerWeyl.lean:148-239`). It has no fitted scalar: the target
vector forces the rotation. The three-leg = ratio/out-of-plane and four-leg =
throat/doubled-in-plane ordering remains a geometric convention; the Lean
theorem does not derive that assignment from the Kerr metric.

The rotation is also lifted to arbitrary finite complete waves at
`GoldenInvolutionTowerWeyl.lean:241-275`. For functions `a(i),b(i)` which may
already be the coherent sums over all `Q^e <= P`, the pointwise dynamic Weyl
rotation satisfies

$$
\sum_i w_i\bigl((Ra)_i^2+(Rb)_i^2\bigr)
=\sum_i w_i\bigl(a_i^2+b_i^2\bigr).
$$

This is algebraic for arbitrary real weights, so the transport retains all
cross-prime interference already present in the two assembled waves. It does
not assert that the Kerr packing supplies the required `a,b,t,u`; that remains
the realization problem.

Thus the triple supplies the orthogonal sector/multiplicity architecture; the
Weyl/variance calculation supplies the dynamic sector energies; and the
explicit rotation supplies their exact algebraic connection. Showing that the
actual Kerr packing realizes this rotation is the remaining physical step.

The selected two-thread, 4096 MiB checks of
`GoldenHorizonWeylShares.lean`, the dependency-lightened
`GoldenWeylPhotonSpinor.lean`, and `GoldenInvolutionTowerWeyl.lean` all pass.
Every printed declaration has only `propext`, `Classical.choice`, and
`Quot.sound`; none has `sorryAx`.

This closes the finite four-channel normalization, not RH. The remaining
consumer is still the complete packing form: construct the actual Kerr/Hecke
lift satisfying $\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P$ and prove that its
complete oriented norm is $\mathcal T_{P,\chi}$ while its coherent norm is the
finite variance. In the current Lean tree this must ultimately discharge
`InvoluteQToP.GoldenPrimeWaveResidualMatch`; the existing
`rh_of_golden_prime_wave_residualMatch` then gives RH. The rotation alone does
not supply that level-indexed vector/coefficient family or its vanishing
discrepancy. The older `RiemannHypothesis.FourLegs` name refers to trace-formula
legs, not these four photon channels. Full derivation and exact status:
`GOLDEN_INVOLUTION_TOWER_WEYL_2026-09-12.md`. The complete theorem-by-theorem
ledger from Chapter 4 through the RH consumer is
`GOLDEN_RH_END_TO_END_STITCH_2026-09-12.md`.

### 2026-09-12 continuation: the Weyl square is exactly the oriented Pólya variance eighth

The phrase "recovers the variance density" above is now a checked theorem,
not an informal identification.  For an arbitrary endpoint kernel `phi`, set

$$
\rho_\phi(w)=4\cosh(w/2)\phi(w),\qquad
x=t-u/2,\quad y=t+u/2.
$$

`RHClose/GoldenWeylVarianceDensity.lean:36-66` proves the exact midpoint
identity

$$
2\cosh(x/2)\cosh(y/2)=\cosh t+\cosh(u/2)
$$

and hence

$$
\frac{\rho_\phi(x)\rho_\phi(y)}8
=\phi(x)\phi(y)[\cosh t+\cosh(u/2)].
$$

The literal base

$$
b_{\phi,f}(t,u)=\sqrt{\phi(x)\phi(y)}[f(y)-f(x)]
$$

is defined at `:68-72`; its square is checked at `:74-82`.  Composing it with
the already verified normalized Weyl amplitudes gives

$$
\sum_{\epsilon\in\{t/2,-u/4,u/4,-t/2\}}
\left(\frac{b_{\phi,f}}{\sqrt2}e^\epsilon\right)^2
=\frac18\rho_\phi(x)\rho_\phi(y)[f(y)-f(x)]^2.
$$

This is `midpointVariance_fourChannel_eq_endpointDensity` at `:111-129`.
With `phi=Phi`, `rho_phi` is definitionally the normalized Pólya density, and
the base has the same formula as the existing packing
`InvolutedBornWave.midpointJump` (`InvolutedBornWave.lean:337-339`).

The remaining factor of two is also settled rather than fitted.
`RHClose/GoldenPairVariance.lean:24-105` proves for every real `L²` function
under any probability measure

$$
\iint(f(x)-f(y))^2\,d\mu(x)d\mu(y)=2\operatorname{Var}_\mu(f).
$$

Lines `:107-171` split the symmetric pair space and prove

$$
\int_{x<y}(f(x)-f(y))^2\,d(\mu\times\mu)
=\operatorname{Var}_\mu(f).
$$

No atomlessness hypothesis is used: the diagonal term is identically zero.
Therefore the four Weyl channels over one orientation carry exactly
`Var/8`, with no normalization left to choose.

The previously separate pointwise and measure-theoretic statements are now
composed in `RHClose/GoldenWeylVarianceDensity.lean`.  The endpoint-coordinate
four-channel norm uses

$$
t=(x+y)/2,\qquad u=y-x,
$$

so the midpoint endpoints reduce exactly to `x,y`.  Lean proves that its
Lebesgue integral over `x<y`, including both Pólya endpoint densities, equals

$$
\boxed{\operatorname{Var}_{\mu_\Phi}(f)/8}.
$$

This avoids an assumed change-of-variables step: the channels are written
directly on the oriented endpoint-pair space.  The expanded module and the
aggregate `RHClose.lean` compile; all eleven printed declarations in the
module have only `propext`, `Classical.choice`, and `Quot.sound` and none has
`sorryAx`.

This materially narrows payment (3) above.  The continuum covariance target
and its golden eighth are now fixed pointwise and as one exact integrated
identity.  A literal re-expression as a `dt du` integral would still use the
determinant-one map `(t,u) -> (t-u/2,t+u/2)`, but that coordinate rewrite is no
longer needed for the endpoint-space normalization theorem.  The RH-strength
content is still the finite global realization: the same complete Kerr/Hecke wave must
produce both the already proved prime-plus-radial energy and this oriented
four-channel variance, with a nonnegative leftover and errors tending to
zero.  In Lean that supplier must still inhabit
`InvoluteQToP.GoldenPrimeWaveResidualMatch`; once supplied,
`rh_of_golden_prime_wave_residualMatch` yields RH.

### 2026-09-12 continuation: the signed-height cell has an exact Fricke projection

The Fricke/sheet statement has now been separated into a proved local result
and an unproved global physical reading. Put

$$
p_N(s)=\frac{i}{\sqrt N}\frac{1+s}{1-s},\qquad |s|<1.
$$

RHClose/GoldenFrickeScaleReflection.lean:74-221 proves

$$
v(p_N(s))=s,\qquad
w_N(p_N(s))=p_N(-s),\qquad
q(p_N(s))=s^2,
$$

and also

$$
p_N(\tanh(u/2))=\frac{i}{\sqrt N}e^u.
$$

Thus the exact horizon-mirror imbalance, the local modular branch coordinate,
and the signed cell height are the same scalar coordinate, not three fitted
parameters. Combining this Lean theorem with Chapter 4 receipt 186 gives the
finite-cell commuting square

$$
p_N(\operatorname{reflection}(C_s))
=w_N(p_N(C_s)),
$$

because receipt 186:49-103 proves that reflection in the fixed triangular face sends
the explicit vertex configuration C_s to C_{-s}. The same receipt proves
\(6\mathcal V(s)=-2s\) and that the Gram matrix and radius-like edge data are
even in \(s\). Every printed declaration in the Lean module has only
propext, Classical.choice, and Quot.sound; none has sorryAx.

This is a genuine local geometric-to-modular map for the finite cell. It is
not by itself a sphere eversion or a global gluing of the face cells. Nor does
it discharge GoldenPrimeWaveResidualMatch; the global all-level Hecke wave and
all-window covariance/energy limit remain the RH-strength obligation.

### 2026-09-13 continuation: the octonionic S6 eversion is now Lean-verified

The user-supplied upstream commit
`5b63797f94521b1d61586060455754d9740b109e` resolves the apparent compiler
mismatch: it is the sphere-eversion project's Lean 4.28.0 bump, exactly matching
RHClose. A pinned copy now lives at
`external/sphere_eversion_s6_2026_09_12/`.

`SphereEversion/Global/SphereOfRotation.lean` extracts the dimension-generic
part of upstream's proof. It proves that a smooth ambient rotation family in
dimension $n+1$, acting as the identity at one endpoint and as negation on
the tangent hyperplane at the other, supplies a formal immersion homotopy and
hence an actual eversion by `immersionRel_satisfiesHPrincipleWith`. The new
regression theorem recovers upstream's $S^2$ eversion from its original
three-dimensional rotation.

`OctonionicCrossProduct.lean` defines the seven-dimensional cross product
coordinatewise and proves in Lean

$$
\|x\times y\|^2=\|x\|^2\|y\|^2-\langle x,y\rangle^2.
$$

`OctonionicSphereEversion.lean` then constructs

$$
R_{t,x}=P_x+\cos(\pi t)P_{x^\perp}
       +\sin(\pi t)(x\times-),
$$

whose tangent restriction is
$\Phi_{t,x}=\cos(\pi t)I+\sin(\pi t)J_x$. Lean proves smoothness,
the endpoint laws, and isometry. The final theorem
`OctonionicSphereEversion.sphere6_eversion` gives a jointly smooth family
$f_t:S^6\to\mathbb R^7$, with $f_0(x)=x$, $f_1(x)=-x$, and every $f_t$
an immersion. Twenty-nine printed declarations have only `propext`,
`Classical.choice`, and `Quot.sound`; none has `sorryAx`. Full receipt:
`S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`.

This closes geometric existence, not the geometric-arithmetic intertwiner.
The next module repairs one precise version of that intertwiner.

### 2026-09-13 continuation: Fricke equivariance on the actual labelled path

`SphereEversion/Global/FrickeParameterizedEversion.lean` now defines the
interior-time involution $t\mapsto1-t$, the signed coordinate $s=2t-1$, and
the Cayley parameter

$$
p_N(t)=\frac{i}{\sqrt N}\frac{1+s(t)}{1-s(t)}.
$$

Lean proves $s(1-t)=-s(t)$,
$p_N(1-t)=w_N(p_N(t))$, and that the midpoint is fixed at the self-dual
Fricke scale. More importantly, `PathConfiguration f` is not just time: it is
the certified pair $(t,f_t)$ containing the actual immersion from
`sphere6_eversion`. The configuration involution
$(t,f_t)\mapsto(1-t,f_{1-t})$ is proved involutive, and
`configurationProjection_equivariant` proves the commuting square. The final
`exists_frickeEversion` theorem packages the smooth $S^6$ regular homotopy,
immersion at every time, configuration reflection, and exact Fricke law for
every positive level $N$.

Twenty-three additional declarations have only `propext`, `Classical.choice`,
and `Quot.sound`; none has `sorryAx`. The combined eversion and Fricke audit is
52 declarations.

This closes the labelled-path version of the geometric-arithmetic
intertwiner. It does not prove that $p_N$ descends after forgetting the time
label. `ProjectionDescends` exposes the exact missing condition
$f_t=f_u\Rightarrow p_N(t)=p_N(u)$, and Lean proves time-injectivity of the
path would suffice; the h-principle output currently has no such theorem.
Most importantly, this geometric result still does not supply the cofinal
all-level `GoldenPrimeWaveResidualMatch` or either all-window analytic limit,
so the RH boundary remains unchanged.

### 2026-09-13 continuation: complex time is the Ricci-fiber coordinate

The missing descent has a sharper formulation. The new
`SphereEversion/Global/ComplexTimeRicciFiber.lean` takes

\[
\rho(z)=e^z\in\mathbb C^\times,
\qquad
\tau_N(z)=\frac{i}{\sqrt N}\rho(z).
\]

Lean proves $\|\rho(z)\|=e^{\operatorname{Re}z}$, so real complex-time depth
is logarithmic Ricci scale and imaginary complex time is fiber phase. The
involution $z\mapsto-z$ gives $\rho\mapsto\rho^{-1}$ and exactly

\[
\tau_N(-z)=w_N(\tau_N(z)).
\]

The projection is constant whenever $e^z=e^w$, including the $2\pi i$
periodicity. Hence it descends unconditionally to the nonzero complex fiber
state, not merely to a chosen complex-time representative.

For the stronger descent to the bare immersed map, `RicciFiberClock` packages
the remaining geometric datum: a fiber-scale observable of the immersion that
is strictly collapsing along the eversion. Lean proves such a clock makes the
eversion path time-injective and discharges `ProjectionDescends`. The theorem
is now formal; constructing that clock for the h-principle-produced
`sphere6_eversion` remains the exact geometric input. The new 21-declaration
axiom audit raises the combined clean count to 73.

*Receipts 315–342, `PROOF_ROUTE_2026-09-11.md`, and this file are uncommitted at the time of writing.*

### 2026-09-13 continuation: Banach and complex-time Ricci closure

`lean_rh_final/RHClose/BanachResidualClosure.lean` now applies Banach directly
to the exact complete-wave discrepancy

\[
d_k=\operatorname{primeWaveGram}(P_k)-
    \operatorname{goldenPolyaCutoffResidual}(P_k).
\]

Lean proves three nested sufficient criteria. A uniform
`|d_(k+1)| <= kappa |d_k|` with `0 <= kappa < 1` gives the required residual
limit and hence RH. A literal strict contraction `T : R -> R`, with `T 0 = 0`
and `d_(k+1)=T(d_k)`, supplies that estimate. Finally, a complex-time Ricci
scaling law

\[
d_{k+1}=e^{-\Delta_k}d_k,
\qquad \Delta_k\ge\delta>0,
\]

supplies the uniform factor `exp(-delta) < 1` and therefore RH.

This identifies the correct use of the Ricci fiber: not merely contraction of
its geometric radius, but covariance of the **whole** Hecke-Gram minus Pólya
residual. The existing `PolyaContraction.lean` acts instead on window amplitude
`f -> eta o f`; it cannot compare consecutive golden levels and therefore does
not discharge the new criterion.

Eleven selected declarations compile with only `propext`, `Classical.choice`,
and `Quot.sound`. The exact remaining theorem is the global covariance law and
a uniform positive lower bound on the complex-time step. Full receipt:
`GOLDEN_BANACH_RICCI_CLOSURE_2026-09-13.md`.

### 2026-09-13 continuation: the existing RHFinal bricks now meet on the literal all-tooth wave

The finite carrier no longer needs a separately postulated inner product.
`HeckeEichlerMetric.toHeckeInnerProduct` in
`lean_rh_final/RHClose/InvoluteQToP.lean` turns the already-recorded reciprocal
Eichler weights into the exact `DeBruijnBudget.HeckeInnerProduct` consumed by
the height-Gram interface. Positivity follows from positive Eichler weights,
and every `T_n` is self-adjoint by the existing detailed-balance identity.

The complete-square algebra is also now exported rather than hidden inside a
nonnegativity proof. `completeHeckeWave_ip_self_eq_heightGram` in
`lean_rh_final/RHClose/InvolutedBornWave.lean` proves, for an arbitrary finite
support,

\[
 \left\langle\sum_m c_mT_m\psi,\sum_n c_nT_n\psi\right\rangle
 =\sum_{m,n}c_mc_n\langle T_m\psi,T_n\psi\rangle.
\]

Specializing this theorem in
`lean_rh_final/RHClose/GoldenPackingLogShift.lean` to the literal support
`Finset.Icc 1 p` and coefficient

\[
c_n(t)=\sqrt{\frac{\Lambda(n)}{\sqrt n}}\,
 \sqrt{\Phi(t-\tfrac12\log n)\Phi(t+\tfrac12\log n)}
 \bigl(f(t-\tfrac12\log n)-f(t+\tfrac12\log n)\bigr)
\]

gives `packingLogShiftWave_ip_self_eq_heightGram` and its integrated form.
These identities retain every prime power `n <= p` and every `m,n` cross term;
non-prime-powers vanish through `Lambda(n)`. The older `primeWaveGram` is a
different compression: its two outer sums run only over base primes `Q <= p`.
Frobenius recursion proves that each prime power is generated locally from its
base prime, but it does not by itself identify that base-prime scalar Gram with
the literal, independently shifted `log(q^e)` teeth. The all-tooth packing
wave is therefore the safer live carrier for the interference argument.

The endpoint involution now acts on exactly that live carrier.
`packingLogShiftWave_endpointInterference_eq_neg_heightGram` proves pointwise
in throat time, for a Fricke-odd seed,

\[
 \left\langle\Psi_p(t),W_p\Psi_p(t)\right\rangle_{\rm Eichler}
 =-\sum_{m,n\le p}c_m(t)c_n(t)
   \left\langle T_m\psi,T_n\psi\right\rangle_{\rm Eichler},
\]

and `integral_packingLogShiftWave_endpointInterference_eq_neg_heightGram`
integrates the same exact equality. This is the formal version of the claim
that the ramified involution organizes the cross-prime interference only
after the complete wave has been assembled.

Independently, `lean_rh_final/RHClose/GoldenWeylVarianceDensity.lean` now
closes the continuum normalization. `oriented_endpointFourChannelNorm_eq_eighth_variance`
proves that the four Weyl channels, integrated directly over ordered endpoint
pairs `x < y`, have norm exactly

\[
\frac18\operatorname{Var}_{\mu_{\rm Polya}}(f).
\]

This uses the existing probability-density theorem and oriented pair-variance
identity, so it has no fitted constant and needs no separate midpoint
Jacobian. Together the verified bricks now give both sides of the proposed
stitch: the finite involuted all-prime-power interference is an exact negative
complete Gram, and the continuum four-channel target is exactly
`variance / 8`.

The remaining RH-strength statement is narrower but still real: construct the
finite cell-to-four-channel realization (or prove its cofinal norm identity)
so that the actual complete packing Gram converges to the four-channel Pólya
variance sector while the diagonal log-shift squares and the established Levy
piece reproduce the full Pólya energy. The present equalities do not prove
that realization or RH. The newly printed declarations compile with only
`propext`, `Classical.choice`, and `Quot.sound`; none uses `sorryAx`.

### 2026-09-13 continuation: the complete Gram is a Heegner-packet height candidate

The Turok letter restores the arithmetic meaning that was already signposted
in `DeBruijnBudget.lean` but had been lost in the recent carrier work.
`8_letter_to_send.md:328-335` records that the golden newform's abelian surface
has real multiplication by `Z[varphi]`, self-adjoint for the height pairing.
Its Section 9 (`:2964-3093`) then records the Gross--Zagier and
Gross--Kohnen--Zagier side: Heegner divisors form a modular generating series,
and at each real place

\[
 \widehat h_\sigma(y_D)\ \propto\
 \sqrt{|D|}\,L'(f^\sigma,1)L(f^\sigma\otimes\chi_D,1).
\]

This is exactly the intended semantics of
`RHClose/DeBruijnBudget.lean:40-44`, which says that on cusp lines the height
Gram has the spectral shape

\[
 G_{m,n}=\sum_f w_f\lambda_f(m)\lambda_f(n),\qquad
 w_f=\frac{L'(f,1)L(f\otimes\chi_D,1)}{\langle f,f\rangle}\ge0.
\]

For the literal log-shift coefficients `c_n(t) = polyaLogShiftTooth f n t`,
define the formal Heegner packet

\[
 Y_{p,f,D}(t)=\sum_{n\le p}c_n(t)T_n y_D.
\]

Bilinearity and Rosati self-adjointness then give

\[
 \widehat h\bigl(Y_{p,f,D}(t)\bigr)
 =\sum_{m,n\le p}c_m(t)c_n(t)
   \langle T_m y_D,T_n y_D\rangle_{\rm NT}.
\]

This has precisely the same double-index shape as
`packingLogShiftWave_ip_self_eq_heightGram`; it includes every prime power and
all cross-prime interference. On one Hecke eigenline it becomes the square

\[
 \widehat h_\sigma(y_D)
 \left(\sum_{n\le p}c_n(t)\lambda_f^\sigma(n)\right)^2,
\]

and summing the two real embeddings gives the positive two-place trace form
from the letter. The existing `golden_identity_as_gram`
(`GoldenDiagonalPencil.lean:68-78`) is the finite algebraic shadow of the same
fact: a self-adjoint golden operator satisfying `B^2+B=I` forces its successive
Gram entries rather than leaving them independent.

The eigenline reduction is now itself Lean-verified as
`DeBruijnBudget.heightGram_eigen_sq` (`DeBruijnBudget.lean:610-650`). It
generalizes the older photon-only square to an arbitrary simultaneous Hecke
eigenvector and reports only `propext`, `Classical.choice`, and `Quot.sound`.
The theorem deliberately does not call its positive scalar a Neron--Tate
height until the arithmetic realization below has been supplied.

This does **not** yet identify the two pairings. The Lean
`HeckeEichlerMetric.toHeckeInnerProduct` is the reciprocal Brandt/monodromy
pairing on the supersingular module. The Neron--Tate pairing is a global height
on the Jacobian or its newform quotient. Jacquet--Langlands matches the Hecke
eigenpacket, and both forms are Hecke-self-adjoint, but a scalar-normalized
Hecke-equivariant height realization has not been constructed in RHFinal.
At level 167 the letter supplies the two-place height calculations and ratios;
it does not supply a compatible realization uniformly over every golden level.

The next live theorem should therefore not be another arbitrary window
adapter. It is a cofinal **Heegner height-kernel transport**:

1. choose at each golden level a root-number-compatible Heegner divisor and
   its golden newform projection;
2. transport its Neron--Tate/Rosati height pairing to the golden Brandt block,
   with the scalar normalization explicit at both real places;
3. apply that pairing to the literal all-tooth log-shift packet above; and
4. prove that the geometric/arithmetic theta or relative-trace side converges
   to the Polya energy minus its four-Weyl `variance / 8` sector.

Steps 1--3 give a canonical arithmetic candidate for the finite realization.
Step 4 remains RH-strength: Gross--Zagier concerns derivatives of modular
`L`-functions and does not by itself identify this cofinal height kernel with
the Riemann-xi Polya form for every window. No BSD assumption is needed for the
formal Gram identity or for height positivity; BSD enters only if the numerical
level-167 period/regulator agreement is used to identify generators or absolute
normalization.

### 2026-09-13 continuation: the quadratic height channel and the all-sign endpoint

The older height route in `proof.md:30664-30682` failed for a precise reason:
it tried to use the Neron--Tate height linearly on the cuspidal `H^1` sector,
whereas the Riemann zeta factor is assigned to the photon `H^0 + H^2` sector.
Manin--Drinfeld prevents a nontrivial photon height from appearing on the
cuspidal-divisor line.  Receipts 176 and 179 do not repair this: 176 concludes
that its positive democratic Heegner sum has no implication for zeta zeros,
and 179 does not compute the claimed optimal-embedding allocation of the 15
Brandt classes.

The current route is not that linear construction.  It first forms the
complete coherent cusp wave and then applies the Born square.  Two previously
adjacent Lean identities have now been composed explicitly in
`RHClose/InvolutedBornWave.lean`:

```text
completeWave_photonLoad_eq_heightGram
  photonLoad((sum_n c_n T_n psi)^2)
    = sum_(m,n) c_m c_n <T_m psi,T_n psi>_Eichler,

completeWave_photonLoad_eigen_sq
  photonLoad((sum_n c_n T_n psi)^2)
    = (sum_n c_n lambda(n))^2 <psi,psi>_Eichler.
```

This is the exact finite cusp-square-to-photon stitch.  Geometrically it has
the same type as the standard quadratic passage from a cusp class and its
conjugate to the top-degree/Petersson class; arithmetically receipt 338 sees
the same passage as the Rankin--Selberg zeta factor, and receipt 339 sees it as
the finite Brandt photon projection.  It therefore avoids the *linear*
Manin--Drinfeld obstruction.  It does not yet prove that the Eichler scalar is
a Neron--Tate height, nor that the resulting photon functional is the Weil or
Polya functional.  Those are still the height-realization and cofinal-window
statements listed above.

There was also an overrestriction in the odd-only wording.  The exact rerun of
`sage/344_golden_tower_born_frame.sage` finds both Brandt endpoint/root-number
signs among the six
strict `1/8` packets: `+1` at levels 23, 67 and 313, and `-1` at levels 107,
167 and 383.  Hence a proof over the golden family cannot assume a cofinal
odd-only subsequence.  `InvolutedBornWave.lean` now retains a sign
`epsilon_P`, proves on the complete scalar and cell-by-window waves

```text
<Psi_P,W_P Psi_P> = epsilon_P ||Psi_P||^2,
epsilon_P^2 = 1,
(1/8) photonLoad(Psi_P^2)
  = (epsilon_P/8) <Psi_P,W_P Psi_P>,
```

and prints only `propext`, `Classical.choice`, and `Quot.sound` for every new
declaration.  The sign correction uses both endpoint branches; it does not
manufacture positivity from a selected sign.

The same exact receipt is also a useful falsifier.  The equal-counting strict
tower fails the unconstrained coefficient-space `1/8` frame test at every
displayed cutoff (`13`, `23`, `47`), and the full square-root-five family also
fails.  This does not contradict the sign-aware endpoint identity, which is an
identity on each complete wave rather than a lower frame bound for arbitrary
tooth coefficients.  It rules out using these finitely many packets as an
unqualified linear frame supplier.

Finally, the retained FLT corpus contains a typed Rankin--Selberg self-pair
theorem with Petersson integral and Euler-product factors
(`external/anthropic_flt_selected_2026_09_12/Theorems/Thm_AutomorphicForm_RankinSelberg_exists_testData_analyticOnNhd_sub_one_half_mul_peterssonIntegral_and_hasProd_rsEulerPoly_self.lean`).
Its factor named `zeta_i` is existentially supplied with a specified partial
Euler product; it is not yet identified with the completed Riemann zeta used
by RHClose.  It can support the automorphic self-pairing layer after a concrete
golden realization is built, but importing it alone would not close the
Riemann-zeta bridge.

The sharpened live target is therefore:

1. construct the golden Heegner/Gross vector at each selected level and prove
   its Eichler-to-Neron--Tate scalar normalization;
2. use the all-sign endpoint formula, not an odd-only restriction;
3. realize the literal `Q^e <= P` window vectors in that height packet; and
4. prove the cofinal quadratic photon-load limit equals the four-Weyl
   `variance / 8` feature while the remaining terms converge to the established
   Polya energy.

Only item 4 has RH-strength.  The finite quadratic stitch and the endpoint-sign
repair are now theorem-grade Lean algebra; neither is itself a proof of RH.

### 2026-09-13 continuation: the signed Gross supplier was already in the thesis

The next grep exposed both an old false supplier and the existing replacement.
`sage/125_theta_bridge_bench.sage:67-103` constructs the Brandt theta family
from `B.right_ideals()` but then takes `I.right_order()` for every class.  Those
right orders are the same fixed order: an exact Sage check gives only one
distinct right order at levels 23 and 167, whereas the corresponding left
orders give 3 and 15 distinct classes.  Thus its proposed 15-row theta span is
not a valid class-varying Gross packet and must not be used in this route.

The corrected diagnostic is
`sage/345_gross_vector_golden_tower.sage`.  It uses the varying left orders,
their trace-zero ternary forms on `Z + 2O`, the reciprocal-Eichler orthogonal
projector, and the actual strict golden factor

\[
 T_2^2-\operatorname{Tr}(T_2|_{\rm gold})T_2-I.
\]

The exact run passes every structural and selection check on the six measured
strict levels.  The unsigned left-order theta vectors have nonzero golden
projection exactly in the positive Brandt-endpoint blocks:

| level | `Tr(a_2)` | endpoint `epsilon` | nonzero admissible `D <= 2P` |
|---:|---:|---:|---:|
| 23 | -1 | +1 | 13 |
| 67 | -1 | +1 | 35 |
| 107 | -1 | -1 | 0 |
| 167 | -1 | -1 | 0 |
| 313 | +1 | +1 | 136 |
| 383 | -1 | -1 | 0 |

This is not a failure of the Gross--Kohnen--Zagier idea.  It is the exact sign
selection rule for the *unsigned* ternary-order theta map.  The thesis already
contains the signed replacement at the anchor level:
`11_qm_brandt_arithmetic/sage/110f_kohnen_eigenform_by_hecke_matrices.gp`
constructs the golden weight-`3/2` Kohnen eigenform at level `4*167` from the
actual plus-space Hecke matrices; receipt 110 checks its Hecke relations and
its signed coefficients, and receipt 111 checks the Kohnen--Zagier square law
against twisted central values.  In particular, the first nonzero coefficient
is at `D=-15`, while the inert cell discriminants `-3,-4,-7,-8,-11,-12`
vanish.  This is precisely the signed packet needed in the negative endpoint
block at 167, not the unsigned vector that receipt 345 correctly annihilates.

The finite Lean composition is now explicit as
`InvolutedBornWave.completeWave_photonLoad_of_kohnen_height`.  Given the one
arithmetic normalization

\[
 \langle\psi_D,\psi_D\rangle_{\rm Eichler}
   =h_0\,c(D)^2,
\]

it proves

\[
 \operatorname{PhotonLoad}\!\left(
   \sum_{n\le P}g_nT_n\psi_D\right)
 =h_0\left(c(D)\sum_{n\le P}g_n\lambda(n)\right)^2.
\]

Thus every cross-prime term, the Kohnen coefficient square, and the positive
height scale are now in one theorem.  The declaration compiles with only
`propext`, `Classical.choice`, and `Quot.sound`.

The physical packing carrier has also been brought into the same all-sign
form.  `KerrPackingInterference.lean` now proves that an arbitrary endpoint
eigenvalue is preserved by every packing shell, by the complete coherent
packing wave, and by the projection to the Brandt wave.  Its signed endpoint
interference then yields the positive golden `1/8` photon load for
`epsilon^2=1`.  All five new declarations report only the standard three
axioms.

What this closes and what remains are now sharply separated:

1. at level 167 the signed Kohnen coefficients, two-place Gross--Zagier
   heights, complete Born square, and all-sign endpoint algebra are present;
2. the unsigned Gross construction supplies the positive endpoint branch at
   23, 67, and 313 and proves why it cannot supply the negative branch;
3. signed Kohnen packets still have to be constructed uniformly at the other
   negative levels and then over a cofinal family; and
4. even after that arithmetic family exists, the cofinal equality with the
   Pólya four-channel `variance/8` functional remains the RH-strength step.

The earlier shifted-convolution experiments in `proof.md:24358-24536` are an
important guardrail: raw, Petersson-weighted, flip-weighted, and combined
per-shift assemblies all become sign-indefinite.  Therefore the new height
packet must be used inside the *complete test-function-weighted quadratic
wave*.  It cannot revive a per-shift positivity shortcut that the thesis has
already falsified.

### 2026-09-13 continuation: the spherical-octant identity and the full `15+1` assembly

The three-axis picture has an exact geometric normalization that had not been
named in this path.  Three mutually orthogonal great-circle planes cut the
unit sphere into eight congruent spherical triangles.  Every chamber has
three right angles, so Gauss--Bonnet gives

\[
 A_\triangle=\frac\pi2+\frac\pi2+\frac\pi2-\pi=\frac\pi2,
 \qquad
 \frac{A_\triangle}{A_{S^2}}=\frac{\pi/2}{4\pi}=\frac18.
\]

The same cellulation is the octahedron, with
`(V,E,F)=(6,12,8)` and `V-E+F=2`.  This is not a new fitted constant: one
orthogonal sign chamber is literally one eighth of the sphere.

Chapter 4 already contains the finite map needed to make this observation
non-numerological.  Its eight triangular-face normals are the cube vertices
`(±1,±1,±1)` (`04_substrate/chapter.md:5295-5301`), exactly the sign labels of
the eight spherical octants.  Receipt 188 decomposes their antipode-odd
functions as

\[
 \operatorname{span}\{x,y,z,xyz\}
 =\operatorname{span}\{x-y,y-z\}
  \oplus\operatorname{span}\{x+y+z\}
  \oplus\operatorname{span}\{xyz\}.
\]

After the `[111]` axis is selected, the map kills the longitudinal and
pseudoscalar lines, sends `x-y,y-z` isomorphically to the golden Brandt block,
and sends the constant face function to the Ward photon
(`04_substrate/chapter.md:5303-5326`).  On the surviving pair the actual
`B_2(167)` action is

\[
 M_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
 \qquad \det(zI-M_g)=z^2+z-1
\]

(`04_substrate/chapter.md:5336-5345`).  Thus the `1/8` measure, the photon
constant mode, the two transverse modes, and the golden polynomial occur on
one already-computed finite quotient.  The exact complete-square identity

\[
 |a-b|^2+|b-c|^2+|c-a|^2
 =3(|a|^2+|b|^2+|c|^2)-|a+b+c|^2
\]

is the corresponding removal of the common `[111]` mode.

`RHClose/OctantGoldenBridge.lean` now formalizes this normalization.  It
proves that there are eight sign chambers, computes the three-right-angle
spherical excess and the `1/8` area fraction, identifies that scalar exactly
with both `orbitTraceCosSq (-1) 2` and `inverseEdgeSquare 2`, and proves the
real and complex three-axis complete-square identities.  It also composes the
octant scalar with the already-proved continuum result in
`GoldenWeylVarianceDensity`: the integrated four-channel endpoint norm is
literally

\[
 \frac{A_\triangle}{A_{S^2}}\operatorname{Var}_\nu(f)
 =\frac18\operatorname{Var}_\nu(f)
 =\operatorname{orbitTraceCosSq}(-1,2)\operatorname{Var}_\nu(f).
\]

All declarations compile with only `propext`, `Classical.choice`, and
`Quot.sound`.  This removes an unexplained normalization coincidence.  It
does **not** yet prove that the arithmetic packing energy dominates or equals
that continuum norm.  The missing RH-strength statement is now very concrete:
construct a cofinal, norm-controlled realization of the uniform octant/face
quotient in the complete `Q^e <= P` wave and show that its remaining
non-photon contribution is nonnegative or converges to the established Polya
energy.

`RHClose/OctantCompleteWaveStitch.lean` sharpens that target further.  It
composes the octant fraction with the complete Born square and proves, without
any golden-root hypotheses,

\[
 \frac{A_\triangle}{A_{S^2}}\,
 \operatorname{PhotonLoad}(\Psi_P^2)
 =\frac18\sum_{m,n\le P}c_mc_n
   \langle T_m\psi,T_n\psi\rangle_{\rm Eichler},
\]

together with the eigenline square and the all-sign endpoint-interference
forms.  Most usefully, it proves the exact equivalence

\[
 \frac{A_\triangle}{A_{S^2}}\operatorname{PhotonLoad}(\Psi_P^2)
   =\|\mathcal W_f\|^2_{\rm four\ channel}
 \quad\Longleftrightarrow\quad
 \operatorname{PhotonLoad}(\Psi_P^2)=\operatorname{Var}_\nu(f).
\]

So neither `1/8`, the golden polynomial, nor an endpoint sign remains in the
finite-to-continuum norm question.  The missing statement is a pure isometry:
the unscaled complete-wave photon load must realize the full Polya variance.
All four declarations compile with the standard three axioms only.

`RHClose/OctantUniformQuotient.lean` computes the source metric of that
isometry rather than leaving it implicit.  For the selected face wave

\[
 \Psi_{c,a,b}(\omega)=c+a(x-y)(\omega)+b(y-z)(\omega)
\]

and the uniform octant pairing `(1/8) sum_omega`, it proves

\[
 \langle(c,a,b),(d,r,s)\rangle
 =cd+2ar-as-br+2bs,
\]

so the quotient Gram is exactly
`1 direct-sum [[2,-1],[-1,2]]`.  The norm is the manifest square

\[
 c^2+a^2+b^2+(a-b)^2\ge0.
\]

This exposed a finite metric issue hidden by the earlier rank/intertwining
calculation.  At `P=167`, the receipt-188 target vectors `e_4-e_6` and
`e_7-e_8` have reciprocal-Eichler Gram `2I`, while the target photon has norm
`83/6`.  Therefore the raw witness is not isometric to the uniform octant
quotient.  A photon rescaling by `sqrt(6/83)` and the golden basis change

\[
 L=\begin{pmatrix}1&-1/2\\0&\sqrt3/2\end{pmatrix},
 \qquad 2L^{\mathsf T}L=
 \begin{pmatrix}2&-1\\-1&2\end{pmatrix}
\]

repair the finite Gram.  But this basis change must transport the dynamics as
well: the raw golden matrix is symmetric for `2I` but is not self-adjoint for
the source `A_2` Gram.  The correct source operator is the conjugate
`L^{-1}M_gL`; it retains `A^2+A-I=0` and is `A_2`-self-adjoint.

That finite test is now complete.  Receipt
`sage/347_metric_covariant_octant_golden_167.sage` performs 224 exact checks
over all 39 primes and all 52 prime-power teeth `Q^e <= 167`.  One fixed
normalized `15 x 3` map is an isometry from `diag(1,A_2)` to the reciprocal
Eichler metric, intertwines every actual `T_{Q^e}(167)`, makes every pulled-back
golden action `A_2`-self-adjoint, preserves pairwise commutativity, and sends
the endpoint to `diag(1,-1,-1)`.  Every golden restriction is of the form
`a_n I+b_n M_g`, so the same covariant frame works for the complete finite
shell rather than only for `T_2`.

`RHClose/MetricCovariantGolden.lean` formalizes the reusable algebra: it proves
`2 L^T L=A_2`, the inverse-free intertwining `LA=M_gL`, the golden polynomial,
`A_2`-self-adjointness, the failure of the raw matrix, and the corresponding
self-adjointness, commutation, and intertwining for every affine shell
`aI+bA`.  Its eight audited declarations compile with only `propext`,
`Classical.choice`, and `Quot.sound`.  The Sage receipt supplies the separate
arithmetic fact that all 52 actual restrictions have this affine form.

Thus the selected `P=167` pullback realization no longer has a finite metric
or all-shell covariance gap.  What remains is not another basis repair: it is
to derive these shell actions from the Kerr packing, construct the same
norm-controlled realization cofinally over the golden levels, and prove the
two Polya convergence limits.  The unscaled receipt-188 map still cannot be
silently used as an isometry.

The complete unprofiled shell does **not** enforce flatness by itself.  Receipt
`sage/348_all_tooth_golden_flatness_test.sage` substitutes all 52 actual affine
restrictions `T_n|_g=a_nI+b_nM_g` into the literal weight
`beta_n=Lambda(n)/sqrt(n)`.  Directed 256-bit interval arithmetic certifies

\[
 \sum_{n\le167}\beta_n b_n
 =12.5608581017104\ldots>12,
 \qquad
 |\lambda_+-\lambda_-|
 =\sqrt5\left|\sum_n\beta_n b_n\right|
 =28.0869325711534\ldots>28.
\]

All eight checks pass, and the aggregate golden operator has an off-diagonal
interval excluding zero.  Thus summing every prime-power tooth does not turn
the selected golden plane into a scalar multiple of its metric.  This is a
finite `P=167` falsifier, not a cofinal no-go theorem: profile weights or the
growing tooth-resolved carrier may still repair the energy/variance match, but
flatness cannot be attributed to the bare complete sum.

The metric frame itself is not peculiar to the negative-trace 167 branch.
`RHClose/SignedMetricCovariantGolden.lean` proves that for either sign
`t^2=1`, the signed generator `-tA` satisfies

\[
 X^2-tX-I=0,
\]

remains `A_2`-self-adjoint, and is intertwined by the same triangular frame
`L`.  Every affine shell in that generator is self-adjoint, any two commute,
and the two conjugate scalar eigenvalue waves uniquely recover its affine
coefficients.  A level-indexed interface propagates these facts uniformly.
All twelve audited declarations have only the standard three axioms.

Receipt `sage/348_metric_covariant_measured_golden_tower.sage` then rebuilds
the normalized embedding spectrally in exact real-algebraic arithmetic at the
affordable measured rungs `P=23,67,107,167`.  Across their respective
`13,28,38,52` prime-power teeth, all 723 exact checks pass: every tooth is
invariant, affine in the one signed generator, `A_2`-self-adjoint, isometric,
and intertwined with the actual Brandt operator.  The endpoint signs are
`+1,+1,-1,-1`.  The optional larger `313,383` census was not rerun to
completion and is not claimed here.

This separates the obstruction sharply.  The basis and sign algebra extend
across the measured strict-golden tower; no source in the corpus proves an
infinite/cofinal strict-golden family or supplies the level-indexed normalized
Brandt/window embedding.  Metric covariance is therefore no longer the live
cofinal gap, but it also does not imply the photon-load/Pólya-variance limit.

The adjacent spherical package is also exact, but must be kept distinct from
that operator result.  Receipt `sage/347_spherical_octant_icosa_package.sage`
passes 35 exact checks and gives

\[
  A_{\rm octant}=\frac\pi2,\qquad
  A_{\rm icosa\ antipodal\ pair}=2\frac\pi5,
  \qquad
  \frac{A_{\rm octant}}{A_{\rm pair}}
   =\frac{10}{8}=\frac54.
\]

The regular icosahedron has 20 spherical triangular faces and hence 10
antipodal face pairs, while the octahedron has eight faces.  The same `5/4`
appears in the jitterbug contact-degree change `5/4` and, at `q=2`, in the
comparison package

\[
 (4q,(q+1)^2,5q)=(8,9,10).
\]

This concordance is not allowed to conflate two different golden quantities.
The `5q=10` term is the squared trace of the hypothetical off-circle pair
`{sqrt(q) phi,sqrt(q)/phi}`; it is **not** the actual `B_2(167)` golden-orbit
trace square.  The actual trace is `-1`, whose phase is separately
`(-1)^2/(4*2)=1/8`.  The repeated `5/4` is an exact geometric/arithmetic
alignment, but a common operator or measure identification has not been
proved.

Receipt `sage/348_jitterbug_matching_operator.sage` resolves what survives at
operator level.  The uniform eight octant normals and twenty oriented
icosahedral face normals both have second-moment operator `I/3`, so their
degree-one sample maps are probability-normalized tight frames.  Consistent
orientation counting, however, gives

\[
 \frac{20\ \text{oriented icosa faces}}{8\ \text{oriented octants}}
 =\frac{10\ \text{antipodal icosa pairs}}{4\ \text{antipodal octant pairs}}
 =\frac52,
\]

not `5/4`.  The earlier `10/8=5/4` compares unoriented icosahedral pairs with
oriented octants.  It remains a valid area/count concordance, but it is not a
spherical-frame normalization.  The linear-mode adjacency eigenvalues also
rule out that shortcut: they are `2` and `sqrt(5)` on the cuboctahedral and
icosahedral vertex shells, and `1` and `sqrt(5)` on their face-normal graphs.

There is nevertheless a genuine finite operator identity on the same twelve
labelled jitterbug vertices.  If `P` is the fixed-point-free permutation
involution made from the six newly appearing icosahedral edges, then

\[
 A_{\rm ico}=A_{\rm cubo}+P,\qquad
 L_{\rm ico}=L_{\rm cubo}+(I-P),
\]

and hence

\[
 f^{\mathsf T}L_{\rm ico}f
 =f^{\mathsf T}L_{\rm cubo}f
  +\sum_{\{i,j\}\in\text{matching}}(f_i-f_j)^2
 \ge f^{\mathsf T}L_{\rm cubo}f.
\]

The initial operator layer of the extended 45-check receipt establishes this
additive positive matching correction,
not a scalar `5/4` rescaling: `P` does not commute with the cuboctahedral
adjacency, and both Laplacians kill the constant Ward mode.  No existing
Brandt/Eichler/Pólya map currently consumes this twelve-vertex Dirichlet
identity, so it is a concrete candidate Lego rather than an RH bridge.

The cube-incidence pullback does, however, connect that Lego to the octant
quotient exactly.  Let `H` be the unsigned incidence matrix from the eight
cube vertices/octants to the twelve cube edges/jitterbug vertices, and let `C`
be cube adjacency.  The extended receipt now passes 45 exact checks and proves

\[
 H^{\mathsf T}H=2I+A_{\rm cubo},\qquad
 HH^{\mathsf T}=3I+C,\qquad
 H(I-P)H^{\mathsf T}=\frac{9I-C^2}{2}.
\]

The last operator kills the photon and cubic `xyz` modes and acts by `4` on
the six intermediate cube harmonics.  In particular, for the selected wave
`g=c+a(x-y)+b(y-z)`, it gives

\[
 \frac1{32}g^{\mathsf T}H(I-P)H^{\mathsf T}g
 =2a^2-2ab+2b^2,
\]

which is exactly the `A_2` norm computed by `OctantUniformQuotient` and
transported isometrically into the `P=167` golden Brandt sector by receipt
347.  `RHClose/OctantMatchingEnergy.lean` proves this normalized identity,
pure-photon Ward cancellation, and nonnegativity; all four declarations have
only the standard three axioms.  `RHClose/OctantGoldenMetricStitch.lean` then
composes the two Lean sides explicitly:

\[
 \|v\|_{A_2}^2=2\|Lv\|_2^2,qquad
 \frac1{32}E_{\rm matching}(v)=2\|Lv\|_2^2,qquad
 E_{\rm matching}(v)=64\|Lv\|_2^2.
\]

Its three audited declarations also have only the standard axiom trio.  This
closes a genuine finite chain

```text
jitterbug matching energy -> cube-incidence pullback -> octant A2 metric
  -> metric-covariant golden Brandt sector at P=167.
```

What is still absent is the derivation selecting this matching from the Kerr
dynamics and the cofinal/window map identifying its integrated energy with the
Pólya form.  The finite operator connection is exact; that analytic transport
is not.

The radial prime-measure part of that transport is now discharged separately.
`RHClose/GoldenHorizonVarianceQuadrature.lean` uses the compensated profile

\[
 G(u)=e^{u/2}F(u)
\]

in the existing moving-prime theorem.  At `w=log P` its two square-root shell
factors cancel exactly:

\[
 e^{-\log P/2}e^{-\log n/2}
 G(\log P-\log n)\Lambda(n)
 =\frac{\Lambda(n)}n F\!\left(\log\frac Pn\right).
\]

The module proves that the resulting compact horizon sum is definitionally
the existing radial energy, that its pole moment is the ordinary Lebesgue
integral `int F(u) du`, and that both the full shell and literal lower-shell
`n<P` sums converge to this integral along every cofinal natural endpoint
sequence.  Its six audited declarations compile with only the standard three
axioms.  Thus prime equidistribution and the conversion from the moving PNT
measure `e^{-u/2}du` to `du` are not a remaining variance premise.

The live analytic Lego is narrower: construct one fixed linear
cell-times-throat coefficient map whose complete Hecke/Kohnen height Gram is
the `Lambda(n)/n` quadrature of the four-Weyl radial profile, including taper
exhaustion.  Equivalently, one needs the cross-packet tight-frame/Plancherel
limit, not another scalar height formula.  The `P=167` odd cell space has
dimension two, so the four Weyl channels cannot live in that cell factor
alone; their natural finite carrier is the existing two-dimensional golden
cell factor tensored with the two-dimensional throat/orientation factor.  The
Turok correspondence supplies individual Gross--Kohnen--Zagier packet heights
and coefficient series (`notes/Turok Correspondance/8_letter_to_send.md:
2964-3028`), but not the required orthogonality/completeness law across
packets.

The user's level-167 alpha observation supplies a second assemble-before-split
identity.  Chapter 6 gives

\[
 (\beta-122-\delta)P(\beta)=\beta P'(\beta),
 \qquad P=\operatorname{charpoly}(B_2(167)),\quad \deg P=15,
\]

whose cleared polynomial has degree `16=15+1`
(`06_alpha/chapter.md:1717-1733`).  `RHClose/AlphaFullSpectrumAssembly.lean`
now proves generically that

\[
 \frac{P'(\beta)}{P(\beta)}
   =\sum_{j=1}^{15}\frac1{\beta-\lambda_j},
 \qquad
 \beta-c=\sum_{j=1}^{15}\frac{\beta}{\beta-\lambda_j},
\]

and that clearing this complete resolvent raises a monic degree-`n`
polynomial to degree `n+1`, hence degree 15 to degree 16.  The six checked
declarations have only the standard three axioms.  This validates the full
`scalar + all Brandt modes` algebra, but it does not by itself cancel the
transport residual or establish an RH inequality.

Finally, the exact signed Kohnen computation in
`sage/346_signed_kohnen_golden_supplier.sage` has completed the finite checks
at the two affordable negative-endpoint levels tested so far.  At `P=107` and
`P=167`, the Kohnen plus spaces contain an exact two-dimensional supplier and
the restricted `T(9),T(25),T(49)` polynomials match the golden Brandt
`T_3,T_5,T_7` polynomials; the plus-space support checks pass.  The `P=383`
matrix construction was stopped after producing no output at disproportionate
cost, so no result at 383 is claimed.  These finite suppliers still do not
provide the Neron--Tate normalization or the cofinal Polya limit.

### 2026-09-13 continuation: the complete-wave Gram is already the trace square

The previous endpoint described a cross-packet tight-frame/Plancherel law as
though it were an additional finite arithmetic supplier.  That was too
narrow.  The complete reciprocal-Eichler coordinate basis already supplies
the finite Parseval assembly, and it joins two routes that had been kept under
different names.

For

\[
 A_P(c)=\sum_{n\in S_P}c_nT_n(P),
\]

`RHClose/CompleteWaveTraceStitch.lean` proves

\[
 \sum_i\left\|\sum_{n\in S_P}c_nT_n(P)e_i^{\rm Eich}\right\|_{\rm Eich}^2
 =\sum_{m,n\in S_P}c_mc_n\operatorname{tr}(T_m(P)T_n(P))
 =\operatorname{tr}(A_P(c)^2).
\]

Here `e_i^Eich=sqrt(weight_i)e_i` is exactly the coordinate family already
defined by `GlobalWaveTraceEnergy`.  On each coordinate, the complete norm is
the complete Born photon load and the full Hecke height Gram by
`InvolutedBornWave`.  Thus no independent finite orthogonality of Heegner
packets is needed to retain all cross-tooth interference: it is ordinary
Parseval on the full Brandt carrier.  Moreover, when `m` and `n` are coprime,
the existing tower multiplicativity gives the exact reduction

\[
 \operatorname{tr}(T_mT_n)=\operatorname{tr}(T_{mn}).
\]

All twelve audited declarations in the new module compile with only
`propext`, `Classical.choice`, and `Quot.sound`.  The joined presentation also
proves directly that `trace(A_P(c)^2) >= 0`, because it is the sum of the
actual reciprocal-Eichler column norms.  At every good prime it recovers the
Born identity channel exactly:

\[
 \operatorname{tr}(T_q^2)
 =\operatorname{tr}(T_{q^2})+qH.
\]

This exposes the actual remaining distinction.  Finite cross-packet
completeness is closed, but `trace(A_P(c)^2)` still has to be put into the
same cofinal normalization as the four-Weyl/Polya variance.  The next assembly
should therefore use the Hecke product law (including shared-prime-power and
ramified-endpoint cases) to rewrite the trace square in the already-positive
trace/Dirac coordinates of `GlobalWaveTraceEnergy`, rather than ask for a new
packet frame.  The continuum step remains a theorem obligation; RH is not yet
proved.

### 2026-09-13 continuation: horizon involution + full trace square

The mirror and trace-square routes also join without another adapter.  Put

\[
 c_n^{\rm coh}(P)=c_n\bigl(a_+(\log(P/n))+a_-(\log(P/n))\bigr),
 \qquad
 A_P^{\rm coh}=\sum_{1\le n<P}c_n^{\rm coh}(P)T_n(P),
\]

where `a_+` and `a_-` are the already-normalized forward and reflected
horizon amplitudes.  `RHClose/CompleteWaveTraceStitch.lean` now proves, over
the complete reciprocal-Eichler coordinate basis,

\[
 \sum_i\bigl(\|W_{+,i}\|^2+\|W_{-,i}\|^2\bigr)
 =\frac18\operatorname{tr}\!\left((A_P^{\rm coh})^2\right)
   +\sum_i R_i,
 \qquad R_i\ge0.
\]

The proof composes the existing full-wave horizon mirror identity with the
new finite Parseval/trace-square theorem.  Both orientations contain the
whole `Q^e<P` sum before squaring, so every cross-prime and shared-prime-power
term is retained.  The `1/8` is the exact golden-orbit value, not a fitted
level scalar.  The resulting inequality

\[
 \frac18\operatorname{tr}\!\left((A_P^{\rm coh})^2\right)
 \le \sum_i\bigl(\|W_{+,i}\|^2+\|W_{-,i}\|^2\bigr)
\]

is therefore unconditional at every finite involuted Hecke level.  The three
new audited declarations
`forward_add_reflected_eq_coherentWave`,
`sum_horizonOrientations_eq_eighth_trace_add_remainder`, and
`eighth_trace_le_sum_horizonOrientations` compile with only `propext`,
`Classical.choice`, and `Quot.sound`.

This removes the previously separate finite premises “the involution keeps
the full interference”, “the golden channel has coefficient `1/8`”, and “the
Born sum is a trace square”.  The remaining analytic statement is now
precise: for the window-dependent horizon coefficients, prove the cofinal
second-moment limits

\[
 \operatorname{tr}\!\left((A_P^{\rm coh})^2\right)
   \longrightarrow \operatorname{Var}_{\mu_\Phi}(f),
 \qquad
 \sum_i(\|W_{+,i}\|^2+\|W_{-,i}\|^2)
   \longrightarrow \mathcal E_\Phi(f).
\]

The existing moving-PNT/horizon quadrature proves the scalar radial-measure
part of these limits, and `Lambda*sigma_1=log*id` proves the photon-row comb
identity through the ramified endpoint.  Neither theorem by itself evaluates
the required **second** Hecke trace moment.  That Petersson/Eichler--Selberg
second-moment limit, with the displayed horizon coefficients and uniform
taper removal, is the single live arithmetic-analytic weld.  It must not be
replaced by the old first-trace average: `GlobalTraceMomentObstruction` proves
that route has the wrong multipliers already at `2` and `3`.

The trace-product algebra now also covers the first non-coprime reduction.
For every good prime `q`, `CompleteWaveTraceStitch` proves directly from the
existing Hecke recursion that

\[
 T_qT_{q^{k+1}}=T_{q^{k+2}}+qT_{q^k},
 \qquad
 \operatorname{tr}(T_qT_{q^{k+1}})
 =\operatorname{tr}(T_{q^{k+2}})+q\operatorname{tr}(T_{q^k}).
\]

Together with the coprime product theorem, this gives the recursive local
reduction needed for the shared-prime-power terms in the complete square.
The new declarations `realHeckeMatrix_prime_mul_primePow` and
`waveTraceProduct_prime_mul_primePow` compile with the standard axiom trio.

### 2026-09-13 assembly: the complete wave now reaches the RH consumer

`RHClose/GoldenHorizonTraceClose.lean` now places the current route in one
Lean dependency chain.  It defines compact public names for the complete
two-orientation energy, the coherent full trace square, and the explicit
nonnegative mirror remainder.  Its finite theorem is

\[
 E_P^{\mathrm{orient}}(f)
 =\frac18\operatorname{tr}\!\left((A_P^{\mathrm{coh}}(f))^2\right)
  +R_P(f),\qquad R_P(f)\ge 0,
\]

and hence

\[
 \frac18\operatorname{tr}\!\left((A_P^{\mathrm{coh}}(f))^2\right)
 \le E_P^{\mathrm{orient}}(f)
\]

at every finite rung.  The structure
`GoldenHorizonSecondMomentLimits` exposes exactly the two remaining
continuum statements:

\[
 \operatorname{tr}\!\left((A_P^{\mathrm{coh}}(f))^2\right)
 \longrightarrow \operatorname{Var}_{\mu_\Phi}(f),
 \qquad
 E_P^{\mathrm{orient}}(f)\longrightarrow \mathcal E_\Phi(f).
\]

It also records that the chosen golden level primes are cofinal.  From an
inhabitant of this structure, Lean now proves

\[
 \frac18\operatorname{Var}_{\mu_\Phi}(f)\le\mathcal E_\Phi(f)
 \quad\text{for every Pólya window},
\]

then applies the existing theorem `PolyaSpectralGap.sharpGap_iff_rh` to obtain
`RiemannHypothesis.RiemannHypothesis`.  The declarations
`horizonOrientationEnergy_eq_eighth_trace_add_remainder`,
`eighth_coherentHorizonTraceSquare_le_orientationEnergy`,
`sharpGap_of_goldenHorizonSecondMomentLimits`, and
`riemannHypothesis_of_goldenHorizonSecondMomentLimits` all compile with only
`propext`, `Classical.choice`, and `Quot.sound`.

This is an exact conditional close, not yet an unconditional proof of RH.
The two named second-moment limits are not aliases for old first-moment
averages: they are now the explicit final supplier boundary.

### 2026-09-13 route-agnostic close audit: the knife is closed; positivity is the boundary

The search was widened beyond the golden-horizon carrier.  A direct serialized
Lean check of the newer taper/annihilator path gives:

```text
AnnihilatorAssembly.exists_window_weilForm_neg_annihilator
  [propext, Classical.choice, Quot.sound]
AnnihilatorAssembly.domination_annihilator
  [propext, Classical.choice, Quot.sound]
weil_criterion_windows_proved
  [propext, Classical.choice, Quot.sound]
Closed.riemann_hypothesis_closed_ours
  [propext, Classical.choice, Quot.sound,
   Closed.tower_limit_identity_2026]
```

The executable receipt is
`RHClose/verification/September13AnnihilatorCloseAxioms.lean`.  Thus the
August `ZoneTwoTaper` construction really did retire the zero-side/Weil
criterion citation: every off-line zero produces a compactly supported
window with negative Weil form, with no project axiom and no `sorryAx`.
The remaining input in `riemann_hypothesis_closed_ours` is exactly the
positive tower-limit identity.  The knife and the positive carrier are
logically distinct halves.

The alternative routes were then checked against that same boundary.

* The local Ward/Γ₂ route cannot provide the missing coercivity by a
  one-plaquette estimate.  `GoldenGamma2Parallelogram` contains an exact
  positive-conductance counterexample in which the four-vertex divergence
  norm is `26` while the extracted two-path norm is `27`.  Endpoint reversal
  also fixes, rather than cancels, the transport residual.
* The Banach/Ricci route proves convergence once the **complete**
  graph-to-Pólya discrepancy is an iterate of a strict contraction fixing
  zero.  Constructing that covariance is the same missing global transport
  content; fiber contraction alone is insufficient.
* The pressure/pseudoinverse route removes the small spectral-floor problem
  and proves a finite upper Bessel estimate, but an upper frame bound cannot
  supply the lower `1/8` Poincaré inequality.  Its remaining pointwise
  automorphic realization and two limits are another presentation of the
  same finite-to-continuum weld.
* The zero-side taper witness occurs at
  `x = windowLevelAt (1/a) = exp(2/a+1)`.  It therefore cannot be contradicted
  by the unconditional bathtub band near `x=1`; moving it into that band is
  precisely the already-isolated width-propagation problem.
* The compensated horizon quadrature does remove the scalar PNT measure
  problem: `Λ(n)/n` converges to ordinary radial `du`.  It does **not**
  evaluate the operator second moment
  `tr((Σ_n c_{P,n}T_n)^2)`.  Choosing scalar coefficients to force only the
  trace target cannot simultaneously force the orientation-energy target,
  because the finite `1/8` inequality would then already imply the desired
  Pólya gap.

Consequently the shortest honest supplier is still the typed object already
formalized as `GoldenHorizonSecondMomentLimits`, now understood in its
stronger fibered form: construct a cofinal all-golden family and one
cell×throat window map for which the complete Hecke trace-product kernel
converges to Pólya variance while the two-orientation complete-wave energy
converges to Pólya energy.  This is not a scalar first-moment limit and not a
local Γ₂ estimate.  Any proposed new route must discharge one of these two
limits (or the equivalent positive tower-limit identity), rather than merely
renaming it.

### 2026-09-13 continuation: finite joint packets and the exact Jacquet--Langlands seam

The finite simultaneous diagonalization is no longer part of the supplier
hypothesis.  `RHClose/JacquetLanglandsAdelicLift.lean` now proves directly from
the existing `HeckeTower.commute` law and reciprocal-Eichler detailed balance
that the canonically normalized real Hecke family is pairwise commuting and
symmetric.  Mathlib's joint-eigenspace theorem then gives

\[
 \bigvee_{\chi:\mathbb N\to\mathbb R}
 \bigcap_n E(T_n,\chi(n))=V
\]

and an internal orthogonal direct sum of those joint spaces.  Membership in a
packet is proved equivalent to the complete all-index eigenlaw
`T_n x = χ(n) x`.  The 27 selected declarations compile with only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

The pinned Anthropic source also supplies two sharper consumers than the
earlier audit recorded.

1. The Langlands--Tunnell cusp solution publicly returns only agreement away
   from a finite set, but its exact proof chooses `withLevel Pi N hN`, copies
   `Pi.a` and `Pi.b` definitionally, and witnesses agreement with the empty
   exceptional set.  All-place coefficients are present in the witness but
   hidden by the public interface.
2. More directly over `ℚ`, the theorem
   `exists_level_isArithGenuineCuspRealizable_of_continuous_cuspidal_heckeEigen_rat`
   turns an explicit nonzero continuous adelic cusp function satisfying the
   automorphic, growth, spherical, Hecke, and central eigenlaws into a genuine
   cusp realization with the exact supplied coefficient functions `a,b`.

Therefore the preferred missing finite arithmetic theorem is now precisely
the classical definite-quaternion Jacquet--Langlands construction: for each
non-photon Brandt joint packet, construct the required adelic cusp function
with its exact place map and central coefficient.  One must then prove that
these functions exhaust the selected cuspidal space with the correct
multiplicities and identify their trace with the Anthropic cut trace.  The
selected Anthropic filename tree contains extensive class-set/Cerednik,
cuspidal-spectrum, and cut-trace libraries, but no theorem joining a class-set
eigenvector to that adelic cusp function; the older thesis Lean files state
only prime-by-prime eigenvalue axioms whose newform witness may vary with the
prime.

This substantially narrows the right-hand second-moment weld, but it does not
finish it.  The packet trace must still be matched to
`compactHorizonPairCovariance`, and the independent orientation-energy and
cofinal compact-cutoff limits remain.  The exact source and line audit is
`lean_rh_final/RHClose/ANTHROPIC_LANGLANDS_TUNNELL_JL_EXACTNESS_2026-09-13.md`;
the updated verification receipt is
`lean_rh_final/RHClose/verification/September13JacquetLanglandsAdelicLift.md`.

## 2026-09-13 RH-only spectral packet and remainder reduction

The finite trace expansion no longer depends on supplying Jacquet--Langlands
or an FLT cut trace.  In
`lean_rh_final/RHClose/CanonicalHeckePacketTrace.lean`, the canonical
reciprocal-Eichler complete operator is proved Hermitian, and the matrix
spectral theorem proves exactly

\[
 \operatorname{Tr}(A_P^2)=\sum_i \lambda_{P,i}^2.
\]

Here `A_P` is assembled from the complete coherent Hecke sum before it is
diagonalized, so every cross-prime and cross-prime-power term and every packet
multiplicity is retained.  Each packet contribution is nonnegative.  This
canonical expansion directly constructs the previously abstract
`CuspidalCutTraceExpansion` and `BrandtCutTraceWeld` objects.  Thus FLT and
classical Jacquet--Langlands remain possible proofs of arithmetic provenance,
but they are not prerequisites for the finite identity consumed by the RH
limit.

The trace side now has one substantive equality: identify the canonical
squared-packet sum with the explicit finite
`compactHorizonPairCovariance`.  Once that is done at each cofinal golden
level, the already-formalized three-moment quadrature proves the compact
continuum covariance limit.

The second-moment side has also been reduced.  The exact finite golden identity
already gives

\[
 E_{\mathrm{orientation},P}
   =\frac18\operatorname{Tr}(A_P^2)+R_{\mathrm{mirror},P}.
\]

Lean now proves that the former orientation-energy limit follows from the
trace limit and the single discrepancy limit

\[
 R_{\mathrm{mirror},P}
   -R_{\mathrm{Polya},P}\longrightarrow 0,
\]

where `R_Polya,P` is the existing `goldenPolyaLevelResidual`, whose cofinal
limit was already proved.  Therefore the shortest current RH path has exactly
two exposed same-coefficient comparisons:

1. canonical squared-packet sum = finite horizon covariance, followed by
   compact-cutoff exhaustion;
2. mirror remainder - level Pólya residual tends to zero.

Nine selected declarations compile in one serialized Lean process with only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.  The receipt is
`lean_rh_final/RHClose/verification/September13CanonicalHeckePacketTrace.md`.
Neither of the two remaining comparisons is proved yet, so RH is not yet
proved.

### Immediate structural audit and three-color correction

The exact finite parallelogram identity forces more than the golden extraction
shows:

\[
 E_{\mathrm{orientation},P}
 =\frac12\lVert W_++W_-\rVert^2
  +\frac12\lVert W_+-W_-\rVert^2
 \geq \frac12\operatorname{Tr}(A_P^2).
\]

This has now been proved in Lean.  Consequently the two limit fields of
`GoldenHorizonSecondMomentLimits` imply the universal inequality

\[
 \frac12\operatorname{Var}_{\mu}(f)\leq \mathcal E(f),
\]

which is four times stronger than the desired `1/8` Pólya gap.  Lean also
proves the conditional no-go theorem: any certified admissible window with
energy below half its variance rules out the complete two-orientation supplier.
The existing exploratory Pólya calculation gives Rayleigh quotients converging
near `0.125`, not `0.5`, but it is neither Lean- nor interval-certified and is
not used as a formal counterexample.

This is a no-go only for the old **one-stage** supplier, because that interface
identified the intermediate coherent trace directly with full Pólya variance.
The three-color/octet geometry supplies a different normalization.  The
correct chain has three independent halves:

\[
 V_0\longmapsto \tfrac12V_0
 \longmapsto \tfrac14V_0
 \longmapsto \tfrac18V_0.
\]

`lean_rh_final/RHClose/ThreeColorHalfClose.lean` formalizes this correction.
It proves that `(1/2)^3 = 1/8` is simultaneously the spherical-octant fraction
and the golden `q=2` orbit phase.  It retains the existing forward/reflected
parallelogram theorem as the third half, but requires the coherent trace at
that stage to converge to one quarter of full variance.  Its conditional
consumer then proves the sharp Pólya gap and RH.

The new exposed obligation is not another scalar normalization: construct the
pre-color and first-color moments on the actual finite Hecke carrier and prove
the first two operator-equivariant half identities.  Uniform octant measure,
the photon-plus-`A2` quotient, and the scalar eighth are already proved.
More strongly, `OctantUniformQuotient.octantPairing_eq_three_halfAverages`
rewrites the finite face-space pairing itself as three nested Boolean
half-averages for arbitrary waves.  The missing step is therefore transport
of these concrete averages through the Brandt/Hecke intertwiner.
Deligne/Ramanujan controls the critical-circle spectrum but does not alone
construct the color quotient.  Thus the correction reopens the complete trace
route without proving RH.  The seven new declarations and the twelve packet
declarations all print only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`.

The base level of that transport is now explicit in
`lean_rh_final/RHClose/FaceBrandtMetric167.lean`.  The module encodes receipt
198's actual golden Brandt columns `delta_4-delta_6` and
`delta_7-delta_8`.  Lean checks both

\[
 B_2(167)S_g=S_gM_g,
 \qquad
 S_g^{\mathsf T}D^{-1}S_g=2I.
\]

The trace transport is now exact and level-uniform over the selected golden
prime family.  `lean_rh_final/RHClose/GoldenMetricTraceTransport.lean` proves

\[
 E^{\mathsf T}DE=G,\quad BE=EA
 \quad\Longrightarrow\quad
 G^{-1}E^{\mathsf T}DBE=A.
\]

The theorem is applied only at the levels indexed by the existing
`GoldenPrimeWaveFamily`: the outer variable is a golden level prime `P`, while
the moving-wave specialization retains all and only the Hecke primes `Q\le P`.
The general finite-support theorem also permits the prime-power teeth.  It
proves the equality after that entire sum is assembled and squared, so the
cross-prime interference is not discarded.  At the concrete golden prime
`P=167`, the metric-compressed `B_2(167)^2` trace is exactly `3`.

In this specialized chase, “golden level prime” is the resonance condition
`X^2+X-1 | charpoly(B_2(P))`, not the broader inert condition `(5/P)=-1`.
The global reset above remains available: one may instead take all prime
levels and let `Orbit P` be empty when the golden factor is absent.  Nothing
in the trace transport forces a false cofinality theorem for the resonance
family.

The global interface also keeps the dependent golden-orbit index at each
`P`.  Distinct copies have separately indexed shell coefficients and
embeddings, pairwise reciprocal-Eichler orthogonality is explicit, and the
trace equality is summed over every copy with multiplicity.  This is necessary
at the higher-multiplicity golden levels; one arbitrarily chosen two-plane per
prime would not represent the full golden trace.

Thus the missing object is no longer a generic trace lemma or a construction
at every prime.  It is the compatible metric-corrected packet embedding over a
cofinal sequence of **golden primes**, plus the identification of the first two
packet/color traces with the two Boolean half-averages.  Those two arithmetic
identities and the continuum moment limits remain open, so this does not yet
prove RH.

After composition with the already-proved triangular `octantToGolden` frame,
the resulting `15 x 2` map pulls the reciprocal Eichler metric back exactly to
the octant `A2` Gram and intertwines the metric-covariant golden generator.
Thus the finite metric mismatch noted in Chapter 4 is repaired, rather than
assumed away, at level 167.  The remaining extension is genuinely global:
construct these compatible maps through every golden level and prove their
cofinal moment limits.  All six selected declarations use only the standard
axiom trio and no `sorryAx`.
