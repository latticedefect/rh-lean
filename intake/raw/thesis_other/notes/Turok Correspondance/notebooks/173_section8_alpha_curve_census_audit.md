# Section 8 — alpha, determinant provenance and competing levels

**2026-09-08.** Personal follow-up to the section restoration; no agents used.
Canonical thesis sources only. This pass changes letter sections 8 and 10,
corrects census scripts 30 and 94, adds a reproducible audit, and places a
scoped results note in canonical Chapter 5 section 5.4.5.

## Reproduce

Run from any directory with Sage's Python environment:

~~~sh
sage -python "173_section8_alpha_curve_census_audit.sage"
~~~

The script resolves canonical source and output paths relative to itself.
[Machine-readable output](_out/173_section8_alpha_curve_census_audit.json)
and [text output](_out/173_section8_alpha_curve_census_audit.txt) retain the
new calculations. A Cremona database through conductor 9999 is required.

## Alpha is not the integer 137

The tested law is beta = 137 + delta + beta P'_p(beta)/P_p(beta) - H(p).
The same 137 and digit correction are held fixed while the level varies.
This is a sensitivity control, not a newly proposed cross-level digit law.

| Level | No digit correction | With the specified correction |
|---|---|---|
| 137 | 137.002029809708954344094 | 137.006162786389888461611 |
| 167 | 137.031867026725520448137 | 137.035999083999997850019 |

Only 167 of the 74 primes from 11 through 397 lies within the recorded 2018
CODATA uncertainty 0.000000021 about 137.035999084. The nearest competitor is
199, at 137.036214401485661672. This uses the historical reference; it is not
a current-data comparison, and computed precision is not experimental precision.

Level 137 has dimension 12 and factors of degrees 1,4,7, rather than the
level-167 split 1,2,12. Its closeness in name to the alpha backbone does not
supply the required response.

## The determinants have different origins

- P_p(beta) = det(beta I - B_2(p)) encodes the full spectrum.
- det(I-uB) = u^H P_p(1/u); its negative logarithmic u-derivative is the
  resolvent in the closure. The exact matrix and polynomial expressions were
  checked against each other at beta=137.
- det B_2(167) = -27. It is not the digit determinant.
- A applies g(1), g(-1), g'(1), g'(-1), Re g(i), Im g(i), and the two
  nonzero mod-three coefficient sums to g(z)=sum c_k z^k, k=1,...,8.
  Reconstructing the rows gives det A=-768 and the stated digits.

The homogeneous constraints force divisibility by
(z²-1)²(z²+1)(z²+z+1). This degree-eight polynomial has constant term one.
Because g has degree at most eight and zero constant term, g must vanish.
This gives injectivity separately from the numerical determinant.

The row normalization and basis determine the numerical determinant; its
nonvanishing proves uniqueness for a specified right-hand side. The modular
corner character structure explains the rows, not by itself the prescribed
right-hand values. The order-three rows are not supplied by doubled Satake
phases of E197. The new letter keeps these boundaries explicit.

## Census repair and independent validation

Script 94 previously dropped repeated-root multiplicities in its resolvent.
Its eigenvalue list now includes multiplicity, verifies the dimension, and
requires convergence at a tolerance appropriate to its working precision.
Script 30 already used the correct logarithmic derivative for masses; only
its inertia count omitted multiplicities, which is now corrected.

All 74 matrices were rebuilt in a fresh script-30 run. Every characteristic
polynomial agrees exactly with the cached inputs used by notebook 173.
The corrected script-94 run agrees with the independent logarithmic-derivative
calculation for all 148 particle/level combinations to within 1e-9 in the
reported deviation measured in historical error bars.

| Level | Old positive/negative/zero counts | Corrected |
|---|---|---|
| 113 | 4,5,1 | 5,5,0 |
| 227 | 9,10,1 | 10,10,0 |
| 251 | 10,10,2 | 11,11,0 |
| 307 | 11,13,2 | 12,13,1 |
| 347 | 14,15,1 | 15,15,0 |

The mass-candidate sets do not change. Fixed stiffness: muon 263 alone,
tau twenty candidates. Level-dependent stiffness: muon 263 alone, tau
311 and 349. Notebook 173 repeats both laws with both electron anchors.

The anchors 0.51099895069 and 0.51099895000 MeV explain the muon's approximately
-0.06203-error-bar shift. At 263 the two stiffness laws both equal 3/13.
For the newer law the tau deviations are approximately +0.40576 at 311
and -0.07051 at 349 using the latter anchor.

Historical receipts 30 and 94 are left intact rather than silently overwritten.
The new receipt supplies corrected mass rows; the table records corrected
inertia. The fresh source-script reruns wrote into temporary working directories.

## Curve-condition removal tests

The census contains 1,277 isogeny classes of conductor below 10000 with good
reduction at 2,3,5,7. For the Coxeter test, additionally require good reduction
at all primes entering its four products.

| Omitted small-prime count | Candidates | Eligible for pair test | After pair test |
|---|---:|---:|---:|
| 2 | 6 | 4 | 1 |
| 3 | 4 | 3 | 1 |
| 5 | 3 | 2 | 1 |
| 7 | 7 | 6 | 1 |

Every final survivor is 197a. The four ordered pair products 7,9,-12,16
also select only 197a in this declared census without imposing the four
small-prime counts. This is a second bounded discriminator, not a claim
that the two tests are statistically independent or globally unique.

For the tau, the existing curve gives 339 points at 311 and 370 at 349.
Thus the prescribed target 370 excludes 311 without introducing a new rule.
Why that target is physically required remains distinct from its arithmetic
effectiveness. The full Hasse-interval inverse searches for 156,238,370
were rerun and still return only 167,263,349 respectively.

## What remains open

- Physical selection of the alpha constraint values, not their linear solve.
- Physical selection of the curve targets and Coxeter pairing as coupled-state data.
- Derivation of the base depths, digit inputs and stiffness rule from one model.
- No new global uniqueness theorem, current experimental update, or Lean proof
  is claimed by this audit.
