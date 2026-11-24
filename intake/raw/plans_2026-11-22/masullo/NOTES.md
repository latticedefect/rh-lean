# Masullo's GRH formalization against what we have (2026-11-22)

Tom: "do we have the answer for this guy", "https://github.com/mccorvie/riemann-masullo/tree/main/RiemannMasullo", "or what we
have".

**Source.** `mccorvie/riemann-masullo`: a community Lean 4 formalization (v4.36.0) of A. M. Masullo's unrefereed draft *The Music
of the Primes*, which claims GRH for the Hecke `L`-functions of every number field.
- **Read:** `README.md`, `Statements.lean`, `Challenge.lean`, `Main.lean` and the file tree.
- **Not read:** the library files, `ERRATA.md` (about 660 entries) and the paper. The project's own status is taken from its
  README.
- **Its status, from the README.**
  - The §1.4.3 uniform bound is false as printed, with a counterexample for the trivial rational character.
  - The seven targets rest on one open statement, the exterior-zero cancellation of Theorem 12.5.1.1
    (`traceFormula_exteriorZeros`), which their Lean proves equivalent to the main claim. Of the 28 steps that had no repair,
    16 are settled in their Lean and 12 are open (README and ERRATA, upstream `main` at `692ec579`, 2026-11-24).
  - §12.3 is a heading.
  - Chapter 13 does not state the main theorem.
  - Comparator rejects `Main.lean` (`sorryAx`).

**Its seven targets (`Statements.lean`, Mathlib only), against the record.**

| Target | What we have |
|---|---|
| `riemannHypothesis`, `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine` | Copied verbatim from the Alpöge Comparator challenge. Alpöge's proof gives them; this repository reaches the same statements through `RH.AlpoTopShape.everyCharacter_of_vWin_hyps` (`RH.AlpoClose.EveryCharacter`). |
| `DedekindZetaZerosOnLine` (every number field) | Only the golden field. `RH.Golden…dedekindZeta_eq` (`Vendor/Whole/Nov08/GoldenResidue.lean`): `ζ_{ℚ(√5)}(s) = ζ(s) L(s, χ₅)` for `Re s > 1`. With GRH this puts the strip zeros of `ζ_{ℚ(√5)}` on the line, once the continuation is identified (identity theorem, not written). Every abelian field factors the same way (Kronecker–Weber), but that is not in our Lean. Non-abelian fields (`ℚ(∛2)`, whose `ζ_K = ζ · L(s, ρ)` with `ρ` 2-dimensional) are out of reach of Dirichlet GRH. |
| `HeckeLZerosOnLine` (every number field, every unitary Hecke character) | Only finite-order characters of `ℚ`. In Alpöge's tree, `GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeCorrespondence.lean` (`bijective_toFiniteOrder`) matches the finite-order Hecke characters of `ℚ` with the primitive Dirichlet characters, on his own `HeckeCharacter ℚ`, not Mathlib's `HeckeCharacter (𝓞 K) K`. Nothing for other fields or for infinite-order characters. |

**Masullo's own argument** (adelic θ-functions, idelic zeta functions, the trace formula) does not occur in the record: `Masullo`
has 0 hits. Nothing here bears on the gaps the project lists.

**The golden door, written** (Tom: "yeah more to solve his gaps").
- `GoldenDedekind.lean` (namespace `RH.MasulloGolden`), built by `build_golden.sh`, output `GoldenDedekind.out`. It has no errors
  and no `sorry`, and all 4 theorems are on `[propext, Classical.choice, Quot.sound]`.
- `chi5_isPrimitive`: `χ₅` is primitive (conductor divides `5`, `χ₅ ≠ 1`).
- `analyticAt_zetaL`: `ζ · L(χ₅)` is analytic off `1`.
- `golden_dedekindZeta_zeros_re`: Masullo's `DedekindZetaZerosOnLine` in its own shape at `K = ℚ(√5)`, from `EveryCharacter`.
  - The identity theorem for meromorphic functions on `ℂ ∖ {1}` makes any continuation `f` agree with `ζ · L(χ₅)` near each
    point.
  - A zero of `ζ · L(χ₅)` in the strip is a zero of `ζ` or of `L(χ₅)`.
- `golden_dedekindZeta_zeros_re_of_vWin_hyps`: the same from the outside proof's two inputs.

## His open steps against what we have (upstream `main` at `692ec579`, 2026-11-24)

Tom: "can you look https://github.com/mccorvie/riemann-masullo for the gaps to see if we can close them". This replaces the
22-row reading of 2026-11-22: since then 16 of the 28 no-repair rows have been settled in their Lean, and 12 are open.
- **Read:**
  - `README.md`; `ERRATA.md` "Where no repair is known yet" and "Steps since proved" in full.
  - Issue #7349 (their list of open problems) with its one comment.
  - The Lean of `traceFormula_exteriorZeros` and `traceFormula_exteriorZeros_rat_iff_dirichletGRH`.
  - Both halves of the multiple-zeros step; `spectralStripConvolution_traceCauchy_compact_block_series`; the shifted
    two-logarithm statement and its `_minima` residue; `exists_projectiveKernel_stripTestAction_spectralProjection`.
- **Not read:** the issue threads, the paper's pages, the other `ERRATA.md` tables, `OUTSIDE_REPORTS.md`, and of #7405 and
  #7406 more than the statement lines.
- **Their tree is not built here.** It pins Lean `v4.36.0` (ours `v4.33.1`). It was read from a clone, never built or run, deleted 2026-11-24 (Tom: "Delete the clone").
- **Their rule.** Nothing taken from or derived from a November 2026 formalization of RH is accepted upstream. So the two
  conditional doors below cannot be contributed there.

**From our record alone, none of the 12 closes.** Two of them follow from GRH for Dirichlet `L`, and our record does not have
it:
- Our GRH root `RH.generalized_riemann_hypothesis` is open (`by sorry`).
- `RH.AlpoClose.EveryCharacter` is a hypothesis of every door below.
- Its only door, `everyCharacter_of_vWin_hyps`, takes the outside tree's `VWin` and `Nonempty HypsAlt`, both open here. The
  outside tree proves them; we do not.

**What GRH for Dirichlet `L` would close (conditional on `EveryCharacter`).**
- **The main-line gap at `F = ℚ`.**
  - `traceFormula_exteriorZeros` (issue #5571; all seven of their targets rest on it) is, field by field, GRH for every unitary
    Hecke character trivial on a norm section (their `hasSum_exteriorZeros_iff_isEmpty`,
    `introTrace_exterior_cancellation_iff_all_zeros_in_window`).
  - At `ℚ`, the right side of their `traceFormula_exteriorZeros_rat_iff_dirichletGRH` is the notation `DirichletGRH`. It is
    character for character `RH.AlpoClose.EveryCharacter`.
  - So it is `EveryCharacter` itself, open in our record. The existing `RH.AlpoTopShape.everyCharacter_of_vWin_hyps` reaches
    it only from `VWin` and `Nonempty HypsAlt`, both open here.
  - The join of the two trees is by the identical statement text, not in one Lean build (two pins).
- **The lines half of the multiple-zeros step at `ℚ`, written here as a conditional door.**
  - Their statement: `spectralStripJet_order_and_margin_multiple_zero_lines_finite`, the multiple zeros lie on finitely many
    vertical lines, over all components.
  - `MasulloGaps.lean` (namespace `RH.MasulloGaps`), built by `build_gaps.sh`, output `MasulloGaps.out`: no errors, no
    `sorry`, all 3 theorems on `[propext, Classical.choice, Quot.sound]`.
  - `MultipleZeroLines`: the real parts in `(0, 1)` at which some primitive `L(χ, ·)` has a zero of order at least 2. Over
    `ℚ` the components are the primitive Dirichlet characters, and the completed `L`-function has its zeros in the open strip.
  - `multipleZeroLines_subset_half`, from `EveryCharacter` through `RH.GRHWire.grhChi_of_everyCharacter`: it is contained in
    `{½}`.
  - `multipleZeroLines_finite`: it is finite. `multipleZeroLines_finite_of_vWin_hyps`: the same from the outside proof's two
    inputs.
  - Its open input is `EveryCharacter` (or `VWin` and `Nonempty HypsAlt`), the same as our GRH root's.

**What does not close.**

| Their step | What it asks | Against the record |
|---|---|---|
| #5571 at `F ≠ ℚ` | GRH for every unitary Hecke character of `F`, infinite order included | Not in the record or in Alpöge's tree: the Waterloo page on his proof lists the number-field case as future work. Open. |
| #7220, multiplicity half (`…_multiplicity_bounded`) | One `M` bounding the multiplicity of every zero of every chosen Hecke `L`-function of `F` | Over `ℚ`: a height-independent bound for the multiplicities of the `ζ` zeros, open also on RH. Quick test below: at `ℚ(i)` and `ℚ(√−3)` central orders 3 occur. Open. |
| #7241 (`…_traceCauchy_compact_block_series`; reduced upstream to a Mellin-weighted jet-norm majorant) | Block traces against any fixed compact operator summable over the zeros | Its docstring names clusters of zeros. My reading: a summable majorant needs polynomial control of the biorthogonal vectors at close zeros, so a lower bound for zero spacing, which is not known even with GRH. The record has nothing (0 hits for nuclear, trace class, simple zero, multiplicity). |
| #7336 (`…_other_prime_shift_minima`; degree ≤ 2 settled upstream) | A polynomial inhomogeneous lower bound for the phases of an infinite-order Hecke character at separated record centres, degree ≥ 3 | The phase enters as a product of logarithms, not a linear form with algebraic coefficients, so Baker does not apply. Open; 0 hits for Baker, Liouville, linear form in the record. |
| #7279 (Theorem 7.1.2.3, not stated) | The same arithmetic condition; `ERRATA.md` I210 gives a `ℚ(i)` example | Quick test below, consistent with the condition, decides nothing. Superseded on their thread: a comment there verifies `‖mα − β‖ > 1/(100(1+|m|)²)` for `1 ≤ |m| ≤ 10¹⁰⁰` in exact integer arithmetic. |
| #7404, #7405, #7406 (their isolation files) | A projective kernel for convolution after spectral projection; nuclearity for `0 ≤ s ≤ 1` at positive width; the geometric rectangles Cauchy | Functional analysis on their own spaces; the record has none of it, and a proof would have to be written in their tree. Not attempted. |
| #7351, #7352, #7353 (§12.3, a heading), #7354 | Steps the draft does not state | Nothing to close without a statement from the author. |
| Classical inputs #6742, #7371, #7365 | Selberg-type count (distinct `ζ` zeros on the line not `O(T)`); `log p / log q` not Liouville (Baker–Wüstholz); Meyer's coinvariants | Not in the record. For #6742 the record has only the upper count `RH.Thesis.Xi.xi_zeroCount` (`≤ C R log R`). |

**Quick tests** (`scratch/`, numbers as measured).
- `lmfdb_cm_ranks.sql`, `.out`: the multiplicity half at imaginary quadratic fields.
  - For an elliptic curve with CM by an order of `K`, `L(E, s) = L(s − ½, ψ)` with `ψ` a unitary Hecke character of `K`.
  - In the LMFDB mirror, analytic rank 3 occurs at `K = ℚ(i)` (`430336.d1`, `y² = x³ − 82x`, rank 3) and at `K = ℚ(√−3)`
    (`309123.a1`, `y² + y = x³ − 27`).
  - Analytic rank 2 occurs for 106 curves with CM discriminant −4 and 368 with −3.
  - So `M ≥ 3` there, numerically. With BSD the bound at `ℚ(√−3)` is a uniform bound on the ranks of the curves with CM by its
    orders.
- `shifted_forms.py`, `shifted_forms_check.py` (with `.out`): the condition of `ERRATA.md` I210.
  - The condition: `|1 − ξ e^{−2πi m log 5/log 9}| ≥ c (1 + |m|)^{−d}` with `ξ = ((2+i)/√5)^{−4} = (−7−24i)/25`, i.e.
    `‖mθ − β‖` with `θ = log 5/log 9` and `β = arg ξ / 2π`.
  - Method: record minima for `1 ≤ |m| ≤ 10⁹`, exact in 64-bit fixed point, the smallest rechecked at 50 digits.
  - Closest approach: `m = 172 896 883`, `|1 − ξ e^{…}| = 9.78·10⁻¹¹`, exponent `log(1/‖·‖)/log m = 1.31`.
  - Every other record past `|m| = 10⁴` has exponent at most 1.24 (`m = 46 653`, fixed point).
  - Their issue #7279 already has the rigorous check to `|m| ≤ 10¹⁰⁰` (`c = 1/100`, `d = 2`), so this adds nothing there.
- **Their threads against the two tests** (#7220, #7279, #7336, read 2026-11-24 for these points only).
  - #7220 says unbounded central vanishing over the Hecke characters of one field is not known. It has no mention of elliptic
    curves or ranks.
  - The CM reading is therefore new there: at `ℚ(√−3)` the multiplicity bound caps the central order of `L(E, s)` for every
    curve `y² = x³ + k`; at `ℚ(i)`, for every `y² = x³ − Dx`. With BSD that is a uniform rank bound in each family, which is
    open. It is not a closure.

**Looking harder for something to hand them** (Tom: "yeah look harder try and help the out"; their tree and issue tracker
read 2026-11-24, about 22:00 UTC).
- **Their classical inputs.** Six docstrings begin `Classical input:`.
  - Two of those theorems are proved on their `main`, with no `sorry` in their files or in the vendored proofs they call.
    `#print axioms` is not checked, since their tree is not built here.
    - `primitiveDirichletL_infinite_criticalZeros` (Hardy's theorem for primitive Dirichlet `L`, their #7320, through the
      vendored `HardyCriticalLine`).
    - `spectralHomogeneousTest_real_factorization` (Dixmier–Malliavin on `ℝ`, through the vendored
      `FermatDixmierMalliavin`).
  - `traceClass_blockSums_tails_of_bddAbove`. Their text: in the trace class, a family whose finite sums are bounded in trace
    norm is unconditionally summable; it is cited to Bessaga–Pełczyński with cotype 2.
    - It has a short gliding-hump proof. Bounded subset sums make `Yⱼ x → 0` and `Yⱼ* y → 0` (greedy signs and the
      parallelogram law), so the blocks escape every finite-rank corner. Compressing to orthogonal corners and norming each
      corner gives finite sums of trace norm `≥ Nε/2`.
    - Their PR #7459, opened 21:49 UTC by another contributor, proves it by this argument. Nothing to add.
  - `spectralLineJet_rational_critical_zero_count` (#6742): it feeds the refutation of (10.3.1.18) through close pairs of
    distinct critical-line `ζ` zeros. That is `liminf` of the gaps `= 0`, which needs Selberg's density; Hardy–Littlewood's
    `≫ T` is not enough.
    - Taking a field `F ≠ ℚ` does not help: with `ζ_F` a product of Dirichlet `L`-functions, coincidences between factors are
      not excluded, so the distinct count stays linear.
  - Baker–Wüstholz (#7371) and Meyer (#7365) are long theorems.
- **The stated gaps are worked as we read.**
  - The lines half has its own issue (#7453).
  - #7405 has PRs #7444 and #7446, reducing it to a per-zero Hilbert–Schmidt sum.
  - #7279 has PR #7458. #5571 has PR #7347, from the strip trace identity, itself open.
  - None of these uses anything in our record.
- **What we handed them** (Tom: "fine post it"; posted 2026-11-24 from the account `latticedefect`). Both are comments, not
  closures.
  - #7220, comment 7145754230.
    - Before posting, a comment on #7220 already made the CM reading (Deuring; the lemma at `1/2` would bound the analytic ranks
      of the curves `y² = x³ − n²x`).
    - Ours adds: `M ≥ 2` unconditionally at `ℚ(i)` and `ℚ(√−3)` (Gross–Zagier and Kolyvagin applied to the rank-3 curves
      `430336.d1`, `309123.a1`), and `M ≥ 3` numerically.
    - It also names the Mordell curves `y² = x³ + k` as the family at `ℚ(√−3)`.
  - #7349, comment 7145754635: the two `Classical input:` docstrings on theorems proved on their `main` (`585151b3`).
