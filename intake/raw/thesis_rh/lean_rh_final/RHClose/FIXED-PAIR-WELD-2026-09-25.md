# Fixed-pair supersingular weld — 25 September 2026

The existing moving V-trace argument assumed `EichlerTraceTower S` at every
outer level. Its `levelHurwitz` uses `H(D)(1 - Jacobi(-D,p))/2` for every
positive discriminant. That omits the case where `p` divides the quadratic
order's conductor. Literal exact-rational evaluation gives `65/3` at level
`p=5`, index `N=19`, while rank one and the Ward law force trace `20`;
level `7`, index `37` gives `121/3` instead of `38`. The source comment in
`BrandtEichlerTrace.lean` now records that counterexample. The source
definition and its conditional downstream proofs were not changed.

The replacement is a checked chain in Lean 4.28:

1. `WardTraceBound.normalized_waveTraceProduct_le` bounds each normalized
   raw trace product using nonnegative Hecke entries, Ward row sums, and a
   bound `12 H(p)/(p-1) ≤ C`.
2. `WardVClassBound.vClassError_bound` expands each V pair into at most four
   raw T pairs and uses the exact diagonal Plancherel mass identity. For
   prime-power teeth `m,n<p`, it gives

   `|vClassError_p(m,n)| ≤ (4C+2) m² n²`.

3. `MovingDoubleSumConvergence.tendsto_moving_double_sum_zero` formalizes
   Tannery's theorem for moving finite double sums with a separable
   summable majorant.
4. `TwistedVFixedPairLimit` applies this to the actual V packet. The
   existing `summable_pow5_primeEdge_norm` supplies the majorant; the Hopf
   phase may vary arbitrarily with the outer level. The full twisted cusp
   trace and both positive cosine/sine synthesis energies tend to the
   Pólya prime energy. The only arithmetic limit hypothesis is
   `vClassError (S k) i j → 0` for each **fixed** valid pair of teeth.
5. `TwistedHorizonFixedPairLimit.finiteResidual_tendsto_cutoff_of_fixedPairs_rank`
   inserts that prime limit into the existing horizon and covariance
   limits. It proves the same fixed-cutoff residual target as the older
   `TwistedHorizonResidual.finiteResidual_tendsto_cutoff`, without assuming
   `EichlerTraceTower`.

Every new theorem above was checked by direct Lean and its `#print axioms`
reports only `propext`, `Classical.choice`, and `Quot.sound`. They are
conditional theorems. The fixed-pair arithmetic limit is not supplied by
the current FLT source. The existing `cutoffResidual_tendsto_weil` can be
composed after this first, fixed-cutoff limit; positivity of the finite
residual or the same-coefficient clipped orientation comparison still
needs proof before RH follows.

`lean_flt_base/FLTBase/SSCarrierRank.lean` derives `C=8` from the concrete
supersingular class-number count. `FLTBase/SSCarrierFixedPairLimit.lean`
instantiates the fixed-pair theorem on `towerSeq`, `metricSeq`, and `lvl`.
Those two Lean 4.33 files are source-prepared but have not completed
elaboration yet; the pinned FLT dependencies are being checked serially.
The isolated `rhclose_port/` has zero unresolved imports but also awaits
its Lean 4.33 check.

He–Zhu, *Intersections of Hecke Correspondences on Modular Curves*, gives
supersingular uniformization and a ramified derived triple-intersection
formula. It does not identify those intersections with the weighted Brandt
product trace required for a fixed V pair; its main theorem excludes the
diagonal self-pairs. The precise possible bridge is a weighted
supersingular fiber-product trace with compatible degeneracy pushforward
and exceptional-fiber corrections.
