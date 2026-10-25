# RHClose session recovery checkpoint — 2026-09-13

This file exists because repeated conversation compaction caused the assistant
to lose the ordering of the RH argument and to mix distinct meanings of
"golden primes." It is a recovery record, not a proof-path proposal and not a
claim that RH is proved.

## Freeze

- Do not add another RH theorem or interface from this checkpoint.
- Do not infer the live route from declaration names or the first matching
  Lean module.
- Re-read `RH_PROOF_PATH_2026-09-11.md` in order before changing the proof
  path. Its opening reset explicitly supersedes older sections where they
  conflict (`:3-8`).
- Treat later continuation sections as chronology, not automatically as the
  current global strategy. The opening reset is the controlling summary
  (`:12-80`).

## What was actually read in this recovery pass

The assistant read all 4,051 lines of
`RH_PROOF_PATH_2026-09-11.md`, in order, using the ranges `1-850`,
`851-1556`, `1557-2436` (with the truncated middle reread as `1700-2175`),
`2437-3175`, and `3176-4051`.

The assistant also read the definitions and result records in:

- `sage/328_golden_hecke_eigenvalues.sage:1-142` and its JSONL output;
- `sage/334_golden_primes_ground_up.sage:1-44,250-290` and its JSONL output;
- `sage/348_metric_covariant_measured_golden_tower.sage:1-18,150-169`
  and its JSON output.

## Terminology that must not be collapsed

The corpus uses several related but different level sets.

1. Receipt 334 defines **golden primes** arithmetically as primes with
   `(5/p) = -1`, equivalently `p = 2 or 3 (mod 5)`
   (`334_golden_primes_ground_up.sage:4-11`). This is the Frobenius-inert
   family.
2. A **golden Hecke sector** at a level means that `charpoly(B_2(p))` contains
   one of four quadratic factors for `+/-phi` or `+/-phi^2`
   (`334_golden_primes_ground_up.sage:13-23`). Not every inert golden prime
   has such a sector.
3. The fixed `1/8` orbit anchor uses the particular factor
   `T^2 + T - 1`, whose orbit trace is `-1`, at the inner Hecke prime `q=2`:
   `(-1)^2/(4*2)=1/8`
   (`RH_PROOF_PATH_2026-09-11.md:522-584`). This is a statement about a
   factor/copy, not a definition of every outer level.
4. The moving wave keeps the prime variables separate: outer level `P`, inner
   Hecke prime `Q`, and all prime-power teeth `Q^e <= P`
   (`RH_PROOF_PATH_2026-09-11.md:522-529,649-658`).

Measured facts below 400, not general theorems:

- Receipt 334 found 40 inert golden primes and only nine with any measured
  golden Hecke sector:
  `23, 67, 73, 103, 107, 167, 193, 313, 383`
  (`sage/_out/334_golden_primes_ground_up.jsonl`, final `summary` row).
- The exceptional `-phi^2` factor occurs at exactly
  `67, 73, 103, 193` in that census and at no split control level
  (`334_golden_primes_ground_up.sage:273-275`; final `summary` row).
- Receipt 328 found the `-phi` factor at
  `23, 67, 107, 167, 191, 199, 251, 383`; only five of those eight are inert.
  Therefore `-phi` occurrence and inertness are not the same set
  (`328_golden_hecke_eigenvalues.sage:75-139`; JSONL `B_crosstab`).
- Receipt 348 is explicitly a finite measured tower. It does not prove
  infinitely many or cofinal strict-golden levels, a Kerr/window lift, a
  Polya limit, or RH
  (`348_metric_covariant_measured_golden_tower.sage:1-14,154-168`).

## Role of 167

`P=167` is a concrete finite anchor, not the global tower:

- it is an inert golden prime;
- it carries the `-phi` factor `x^2+x-1`;
- its measured endpoint sign is `-1`;
- the existing work supplies a concrete 15-dimensional Brandt/Eichler
  realization and a two-dimensional golden block;
- none of those finite facts proves the cofinal outer-level family or the
  finite-to-Polya limit.

## Controlling global distinction from the opening reset

The opening reset says the cofinal outer tower may run over all prime levels
(or a proved cofinal arithmetic subfamily), with the golden orbit index empty
at levels having no relevant factor; one known nonempty orbit can anchor the
coefficient (`RH_PROOF_PATH_2026-09-11.md:51-62`). This conflicts with older
phrasing that asks for a cofinal strict-resonance family. Do not silently
choose the older phrasing. Resolve the Lean type and intended construction
against the opening reset first.

The same reset identifies the substantive gap: the existing RH consumer
assumes the energy-to-Polya residual limit but does not use the stored
photon/golden/complement trace-wave fields. The missing work is a derived
finite window transport and its cross-`P` limit, not another arbitrary finite
solver (`RH_PROOF_PATH_2026-09-11.md:64-80`).

## Files changed by the confused pass

1. `RHClose/FrickeOddGoldenTransport167.lean` was newly created and never
   compiled successfully. Its compile was interrupted. It is speculative and
   must not be imported, cited, or treated as a result.
2. `RHClose/PROOF-PATH.md` has a large existing 2026-09-13 append relative to
   Git. The specific final subsection `Current orientation lock: one
   construction, three scales` was added during the confused pass. Do not
   reset the whole file: the earlier appended material may belong to prior
   work. Remove or rewrite only that identified subsection after comparison.
3. `RHClose/RHCLOSE_FULL_STITCH_AUDIT_2026-09-13.md` is untracked and contains
   a late prioritization of an FLT-to-HeckeTower adapter. That priority was an
   inference, not established by the proof path, and must not control the next
   move.
4. The central `RH_PROOF_PATH_2026-09-11.md` was read in this pass but not
   edited in this pass.

## Safe restart

Before any new mathematics:

1. quarantine or delete the unverified
   `FrickeOddGoldenTransport167.lean`;
2. remove only the confused-pass subsection from `RHClose/PROOF-PATH.md` and
   mark the audit's inferred priority as withdrawn;
3. inspect the actual Lean definitions of `GoldenPrimeWaveFamily`,
   `GoldenOrbitFamily`, and the terminal consumer to determine whether empty
   orbits at non-resonant prime levels are representable exactly as claimed by
   the opening reset;
4. rebuild a source-to-consumer dependency map from those exact types;
5. only then state the live route and the remaining theorem.

## Post-recovery source-coupled repair

The safe restart was carried out later on 2026-09-13.

1. `FrickeOddGoldenTransport167.lean` was repaired rather than treated as a
   result in its broken state.  The audit found a mathematical error in the
   original draft: the row selector was a left inverse on the odd image but
   was not the claimed orthogonal projector.  It is now
   `(1/2) * brandtGoldenBasis167.transpose`, so both the left-inverse identity
   and `S S^+ = (I-W)/2` hold.  The module proves that endpoint commutation
   preserves the complete odd plane, that every restriction commuting with
   `B_2(167)` is affine in the golden generator, and that a compatible
   all-index tower and metric construct the existing level-167 metric packet.
2. `GoldenWaveShellBridge.lean` now reconstructs the intrinsic affine shell
   uniquely from the stored `waveA` and `waveB`.  It proves that the intrinsic
   trace is exactly `waveA + waveB`, and, for a supplied
   `GoldenPrimeMetricTraceFamily`, rewrites the golden term in the existing
   photon/golden/complement decomposition as a sum of metric-compressed
   ambient Hecke packet traces.
3. Both selected modules compile at 6144 MiB with two Lean threads.  Every
   printed declaration reports only `propext`, `Classical.choice`, and
   `Quot.sound`.  The aggregate `RHClose.lean` source check passes on one
   12288 MiB lane.

This closes the finite scalar-wave-to-intrinsic-shell-to-compressed-operator
wiring.  It does not prove RH.  The remaining source object is a concrete
cofinal inhabitant of

```text
GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G)
```

for a genuine prime-level `GoldenPrimeWaveFamily G`, followed by the theorem
that the resulting complete finite window form converges to the existing
Pólya residual.  The level-167 constructor proves one finite instance from a
compatible all-index tower; it does not construct that tower or the cofinal
family.

The complete public `anthropics/fermats-last-theorem` `Definitions/` and
`Theorems/` trees were also pulled into a temporary sparse checkout and
searched at the pinned HEAD
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`.  The full source contains
prime-indexed class-set matrices, their commutation/degeneracy/weighted-adjoint
laws, scalar unramified Whittaker prime-power recursion, and a different
geometric object named `CerednikDrinfeld.HeckeTower`.  It does not contain a
theorem giving the class-set matrices the integer-indexed multiplicativity,
prime-power recursion, and entrywise nonnegativity fields of
`RHClose.HeckeLOperator.HeckeTower`.  Thus the all-index Brandt tower
constructor was not merely omitted from the selected local source bundle.

`PentagonalGoldenShell.lean` now makes the proposed frustration reading an
exact finite operator statement.  A literal five-cycle contains a rational
two-dimensional difference plane with Gram `2 I`; its adjacency restricts to
the same `X^2 + X - 1` companion operator as the level-167 Brandt golden
packet.  The constructed rank-two map intertwines the pentagon adjacency with
the actual `B_2(167)` matrix and kills the uniform pentagon photon.  Eight
selected declarations and the aggregate `RHClose.lean` check pass with only
the standard axiom trio.  This supplies a non-arbitrary local source for the
golden block, but not the Kerr derivation of the five-cycle, a cofinal family
of pentagonal shells, or the Pólya limit.

`ArithmeticOctantPrimeShells.lean` now formalizes the global residue-class
version of the three-color idea.  Away from `2,3,5`, the conductor-eight
`sqrt(2)` cubic/FCC sign, mod-3 Eisenstein/hexagonal sign, and conductor-five
golden sign partition the thirty-two units modulo `120` into eight explicit four-residue
octants.  Using the in-tree prime number theorem in arithmetic progressions,
Lean proves that every octant has asymptotic logarithmic prime mass `1/8`.
All six audited declarations are on the standard axiom trio.

`ThreeColorHalfClose.lean` now also contains the weaker and arithmetically
correct `AsymptoticThreeColorHorizonLimits`: its first two half-laws are
vanishing discrepancies rather than exact identities at each finite cutoff.
Lean proves that this supplier yields coherent trace limit `variance/4`, then
the existing reflection half yields the sharp `variance/8` gap and RH.  This
does not yet prove the two **operator-weighted** character discrepancies or
the orientation-energy limit.  The scalar prime-density theorem alone cannot
replace those moment statements.

The conductor `120` also matches the already-verified geometric organization
of the `E8` roots, but only at the level of exact counts so far: `240` oriented
roots project to two golden-conjugate `120`-root shells, and each `120`-root
shell has `60` antipodal pairs.  No theorem yet identifies the four residue
classes in an arithmetic octant with particular `E8` roots or proves that this
root fold transports the complete Hecke moment.  The useful global target is
to apply the three character projectors to the inner primes `Q` in each
`Q <= P` wave; their nontrivial twisted operator moments must tend to zero.
