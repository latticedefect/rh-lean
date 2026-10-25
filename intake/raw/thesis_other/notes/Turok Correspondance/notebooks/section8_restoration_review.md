# Section 8 — rotating cells and conditional level selection

**2026-09-08.** This pass revises only section 8 of the current letter.
The original letter and canonical thesis chapters are unchanged.

## Sources compared

- Current section 8 in full.
- Original letter §§1, 2b, 4d and 5 in full.
- Canonical Chapter 4 §4.1.2, the cell/CFT formulas in §4.1.4d,
  and §4.1.9 in full.
- Canonical Chapter 5 §§5.4.1–5.4.3 and §5.4.5.
- Chapter 5 scripts 04a and 04b; correspondence notebooks 06 and 17.

The rewrite restores the horizon derivation, the precise role of spinning
amplitudes, the near-horizon ratio, the reasons behind the level conditions,
and the constructive curve route. It does not restore the original's
spectral-nesting expectation or its overly strong physical identifications.

## Targeted checks rerun

Sage was run with a temporary DOT_SAGE, without modifying the source notebooks.

1. Eliminating the mass parameter in the equal-spin eight-dimensional horizon
   equation gives the derivative factor
   (r² + a²)²(5r² − a²)/r, and hence r0/a = 1/sqrt(5).
2. The central-charge/angular-momentum ratio 12/(3·5) equals 12/15.
3. The prime-level genus formula leaves exactly 167, 173 and 181 for genus 14.
   Their sixth recurrence traces are respectively 144, 159 and 141.
   The cuspidal root-number odd/even dimensions are (2,12), (4,10), (5,9).
4. The imaginary quadratic class number at discriminant −167 is 11.
   The first common inert prime for discriminants −3, −4, −7, −8, −11, −19
   is 167.
5. E197 has conductor and discriminant 197, c4 = 240, small-prime counts
   5,4,6,11 and tower counts 156,238,370 at 167,263,349.
6. Notebook [17](17_curve_E197_selects_the_tower.sage) was executed in full.
   Its scan examines 1,277 good-reduction isogeny classes of conductor below
   10,000 and returns the sole matching class 197a.
7. Every good-reduction prime allowed by the full Hasse interval was tested
   for each target count: 156 selects only 167; 238 only 263; 370 only 349.

The degree-twelve S12 Galois computation is retained from the chapter,
not claimed as rerun here. Nor was the 74-level mass census rerun.

## Selection scope and corrections

For p > 3, the prime-level genus formula gives
p = 167 + 3e2 + 4e3 when the genus is fourteen, with e2,e3 in {0,2}.
The possible integers are 167,173,175,181; discarding the composite leaves
the stated three primes. Requiring both special CM curves supersingular
sets e2 = e3 = 0 and gives 167 directly. This is not merely uniqueness
below a scan bound.

Consequently the chapter's description of all six conditions as independent
is too strong if read as logical independence. Two conditions already
select the prime. The letter now distinguishes that implication from
the physical choice of the conditions. No thesis-wide edit is made here.

The inverse point-count checks are exhaustive for the three fixed targets,
because Hasse bounds all candidate primes. They do not establish global
uniqueness of the curve from four point counts, or derive the chosen
products from a physical action. The curve census is about isogeny
classes, not globally unique Weierstrass models.

Other boundaries retained:

- Golden extremality singles out eight dimensions within the equal-spin
  even-dimensional branch, not among all dimensions.
- Three rotation planes are not quantum spin three; the 4D and 8D massive
  little groups differ.
- The eight-dimensional horizon is S6.
- Uncharged extremal Myers–Perry is not automatically a BPS attractor.
- Frolov–Thorne temperatures are not Hawking temperatures; the rotational
  Cardy descriptions do not contribute independent additive entropies.
- The 12/15 ratio is not by itself a microscopic central-charge derivation.
- The recurrence trace is not an adjacency-power trace or primitive-cycle count.
- The golden factor is not exclusive to level 167; full spectra do not nest.
- The latest level-dependent stiffness test in Chapter 5 still admits both
  349 and 311 for the tau; no unique tau selection from mass is claimed here.

The explicit genus-shortlist argument and exhaustive Hasse-interval inverse
selection are checked in this editorial pass, but are not newly Lean-attested.
No formal-proof completion is claimed.

## Primary-source checks

- [Arkani-Hamed, Huang and O'Connell](https://arxiv.org/abs/1906.10100):
  classical large-spin exponentiation, the complex Kerr shift and impulse.
- [Lü, Mei and Pope](https://arxiv.org/abs/0811.2225):
  higher-dimensional Kerr/CFT prescription. Applying it to the cell is not
  a construction of a microscopic cell CFT.

These are local checks for the letter, not a complete audit of the thesis.

## Follow-up restoration — 2026-09-08

After a further original/current comparison, restored the material that the
first pass still underexplained:

- Definitions of the four point-count inputs and of each factor in the three
  larger target products. The thirteen is U-even dimension, not the positive
  index of the indefinite metric. The complementary-sector trace is two.
- Coxeter pairing of exponents and the curve's products 7,9,-12,16. The unit
  coefficient a1=1 is modular-form normalization, not a prime Frobenius trace.
- The elementary symmetric combinations 13,-156,-1728, connecting the curve
  back to the vacuum target and Gaussian CM corner.
- The first-ten-prime Euler product and the proposed 72/48 mass/mixing reading,
  with the truncation and physical interpretation explicit.
- Gaussian inert/split pairing of the four levels.
- Actual outcomes of the fixed-input mass census and the later level-dependent
  stiffness census, including the competing tau level 311.

Additional sources read: Chapter 5 curve-route script 04b in full; Chapter 7
script 94 in full and its saved text receipt; the canonical conventions table
and orbit-b coefficient table. The existing original/current comparisons also
confirmed that Hecke frequency tables, 36/48 tower counts and the Selberg/tree
measure connections are retained in other sections rather than absent.

Fresh exact Sage checks pass for the four Coxeter products, all three elementary
symmetric combinations, the truncated Euler product and the mod-four split.
The mass census results are taken from the source chapter and saved receipt,
not described as rerun in this follow-up. Their experimental values and fixed
digit/base inputs are those of the recorded calculations. No current-data claim
or unconditional mass-based level selection is made.

Only section 8 of the letter and this review note change in this follow-up.
The original letter, other sections and thesis chapters remain untouched.

## Subsequent calculation pass — 2026-09-08

[Notebook 173](173_section8_alpha_curve_census_audit.md) now supplies the
alpha level-sensitivity test, determinant provenance, corrected mass-census
reruns, curve-condition removal tests and the 311-versus-349 comparison.
The historical statements above about calculations not rerun apply to the
earlier editorial passes; notebook 173 records the fresh validation.
This subsequent pass updates letter sections 8 and 10, preserving the rest,
and corrects multiplicity handling in Chapter 5 script 30 and Chapter 7 script 94.
A scoped audit note in Chapter 5 section 5.4.5 records the updated results.

## RHS selection investigation — 2026-09-08

[Notebook 174](174_alpha_rhs_selection_audit.md) follows the physical selection
question left by 173. It builds on notebook 101's existing rank-six kernel,
tests all 7,645 balanced integer vectors preserving the six corner values,
and verifies that E8 membership and even the stated norm do not by themselves
select the derivative moments. It also audits the directions of the source
checks, preserves the independent arithmetic compatibility of the two
specified recipes, and corrects the experimental-precision distinction.
This pass updates letter section 10 and the directly relevant Chapter 6
discussion; it does not change the prescribed alpha inputs or their output.
