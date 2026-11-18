# The sheet swap at 167 in the icosian frame, time along [111] (2026-10-29)

Tom's Yang–Mills thread of 29 October put Euclidean time along [111], periodic in complex time, and asked
whether the shell and sheet-swap involutions supply the reflection. The sheet involution W (Fricke,
B₁₆₇(167)) already gives proved reflection positivity for an interacting SU(3) gauge–scalar model on B₃(167)
(`../../../15_self_energy_synthesis/paper/FRICKE_INTERACTING_GAUGE_RP_2026-09-26.md`). Its §6 states that the
cut "ha[s] not been identified with a continuum [111] time reflection". This receipt tests that
identification.

**Tier:** theorem-grade for the five Lean-checked statements (kernel `decide`, core Lean, no Mathlib);
computation-grade (exact arithmetic in ℚ(√5), Sage) for the rest.

## 1. The dictionary used

The thesis has no map from the 15 cells at 167 to lattice directions: Ch4 §4.6.6 calls the 12-cell Ricci
core "not the cuboctahedral edge graph". The one arithmetic map available is through the j = 0 cell. Its
endomorphism algebra is B = (−3, −167), ramified at 167 and ∞, with u = √−3 (CM by ℤ[ω]) and the Frobenius v,
v² = −167, uv = −vu. At that cell W acts on End(E) by conjugation by v. After base change,
B ⊗ ℚ(√5) ≅ (−1, −1)_{ℚ(√5)} (LIVE_PROOF §7.2 bit 11, receipt 136). Send u to i + j + k, the [111] axis.

## 2. Registered checks and outcome

Registered in the script header before the first run.

| Check | Registered | Result | Verdict |
|---|---|---|---|
| T1 | 6 unit icosians in the plane ⊥ [111] (in Im ℍ), 4 in the plane ⊥ i | 6 and 4 | pass |
| T2 | elements π′ of the icosian ring 𝕀 in the plane ⊥ [111] with reduced norm 167 exist | 12 (8 in the plane ⊥ i, for the j = 1728 cell) | pass |
| T3 | for some π′, the whole maximal order O₀ of B maps into 𝕀 under u ↦ i + j + k, v ↦ π′ | 6 of the 12 | pass |
| T4 | conjugation by π′ does not map 𝕀 to itself and is not in H₄ | both hold, for all 6 | pass |
| T5 | 𝕀 ∩ π′𝕀π′⁻¹ = image of O₀ ⊗ ℤ[φ], of ℤ-index 167² in 𝕀, normalised by π′ | all three, for all 6; index 27,889 | pass |
| T6 | none of H₄'s involutions reversing [111] is a hyperplane reflection | 8 involutions: −I, three π-rotations, four with three −1 eigenvalues; no reflection | pass |

## 3. Results

- **The j = 0 cell sits in the icosian ring with its CM axis along [111].** One of the six embeddings is
  π′ = ((31 − 5√5)/4) i − ((31 + 5√5)/4) j + (5√5/2) k, with π′² = −167 and π′(i + j + k) = −(i + j + k)π′.
- **The two sheets.** 𝕀 ∩ π′𝕀π′⁻¹ is the intersection of two maximal orders, hence an Eichler order. Its
  ℤ-index in 𝕀 is 167² = N(167), so its level is (167), the prime of ℤ[φ] above 167. It equals the image of
  O₀ ⊗ ℤ[φ]. LIVE_PROOF bit 11 lists the level-(167) order in (−1, −1)_{ℚ(√5)} as not built; this gives one
  explicit embedding of it, with no Brandt or Hecke matrices. π′ normalises it and exchanges the two maximal
  orders 𝕀 and π′𝕀π′⁻¹: the Atkin–Lehner involution of this Eichler order. The six embeddings give two
  distinct second sheets.
- **In spacetime.** Conjugation by π′ fixes 1 and π′ and negates i + j + k and (i + j + k)π′: a π-rotation in
  the plane of [111] and one spatial direction, with two −1 eigenvalues. It is not in H₄. It does not map 𝕀 to
  itself, because 167 is inert in ℤ[φ], so π′ never generates a two-sided ideal of 𝕀.

## 4. Reading

The sheet swap lifts to spacetime as the Atkin–Lehner flip between two copies of the icosian lattice. The
copies are rotated into each other and share a sublattice of index 167². W is a symmetry of the pair, not of
either copy. Its eigenvalue type is that of a wedge involution (a π-rotation in a time–space plane), not a
time-slice reflection. So the Fricke reflection positivity on B₃(167) does not become reflection positivity
of a single spacetime lattice under this dictionary.

The structure has the shape of the Fricke cut itself: a shared part, fixed by W, and two parts exchanged by
W. Whether that shape carries reflection positivity is open. That needs an interacting gauge action on the
two-sheet lattice that is reflection positive under W. Even then, a single involution with no time
translations gives no transfer matrix.

## 5. Lean

`SheetSwapIcosian.lean` is generated from `SheetSwapIcosian.lean.in` by the script. Elements of ℤ[φ] are
integer pairs, quaternions are stored by doubled coordinates, and each statement is a closed computation
checked by `decide`:

1. `units_ok`: 120 quaternions of reduced norm 1.
2. `span_ok`: an explicit ℤ-basis of eight elements spans the same ℤ-module as the 120 units, with witnesses
   both ways. That module is 𝕀.
3. `pi_ok`: π′ ∈ 𝕀, π′² = −167, and π′ anticommutes with i + j + k.
4. `o0_ok`: the images of Sage's O₀ basis are the stated combinations of 1, u, π′ and uπ′, and lie in 𝕀.
5. `conj_out`: one basis element w of 𝕀 has π′wπ′⁻¹ outside ½ℤ[φ]⁴, hence outside 𝕀.

`#print axioms` reports no axioms for 1, 2, 3 and 5, and `propext` for 4. As a negative control, a copy with
π′² changed and with the divisibility modulus changed fails the kernel check (`pi_ok` and `conj_out`). The
Eichler intersection, its index and the H₄ comparison (T5, T6) are not in Lean.

**Limits of this Lean file (recorded on Tom's "are you cheating we have lean in the repo").** There is no
sorry and no added axiom, but the file is a shortcut around the repository's Lean:

- It is a standalone file in this receipt folder, built by no project, with its own types for ℤ[φ] and the
  quaternions. It does not import Mathlib.
- It verifies the specific numbers the Sage run produced. It does not prove the general statements: that
  𝕀 ∩ π′𝕀π′⁻¹ is an Eichler order of level (167), or that π′ cannot normalise 𝕀 because 167 is inert in ℤ[φ].
- It defines 𝕀 as the ℤ-span of the 120 units without checking closure under multiplication.
- It connects to no existing Lean in the thesis: neither `thesis_final/lean/Framework/Cascade/E8H4GoldenFold.lean`
  (the icosian facts) nor the Yang–Mills modules.

The repository's Lean projects, as found on 2026-10-29:

| Project | Toolchain | Mathlib built in this checkout |
|---|---|---|
| `brandt_bridge` (BrandtBridge) | v4.34.1 | yes; Mathlib's `Algebra/Quaternion` and `Algebra/QuadraticAlgebra` are available |
| `thesis_final/lean` (Framework, with Physlib) | v4.29.1 | no |
| `15_self_energy_synthesis/lean` (ChFifteen, with FLT) | v4.31.0 | no; another session has unstaged edits there |
| `15_self_energy_synthesis/paper/lean_ym` (YMClay) | v4.31.0 | no |

So the port can be built today only in BrandtBridge, whose LIVE_PROOF bit 11 holds the icosian strand. There it
would use Mathlib's quaternion algebra over ℤ[φ] (`QuadraticAlgebra ℤ 1 1`). A home in Ch15's Yang–Mills
project first needs that project's Mathlib and FLT build (a cache download). Not done; Tom to choose.

## 6. Files and reproduction

`sheet_swap_icosian.sage` (producer; checks registered in its header), `sheet_swap_icosian.json` (receipt),
`SheetSwapIcosian.lean.in` (template), `SheetSwapIcosian.lean` (generated), and the logs `run.log` and
`lean_check.log`.

    sage sheet_swap_icosian.sage
    elan run leanprover/lean4:v4.34.1 lean SheetSwapIcosian.lean

## 7. The Cayley–Dickson lift: W as colour charge conjugation (added 2026-10-30)

Tom: "what about the link to caylee dixon work here". Ch8 has the tower ℝ → ℂ → ℍ → 𝕆 with G₂ = Aut 𝕆, and
SU(3)_C = Stab_{G₂}(e) for the [111] time axis e; the three colours are the three quaternion subalgebras (Fano
lines) through e. The pieces of this receipt sit in that tower:

- **ℂ** is the complex-time line span(1, e). Its lattice points are the sixth roots of unity, ℤ[ω].
- **ℍ** is the j = 0 cell's algebra (−3, −167), generated by u ↦ i + j + k and the Frobenius π′ ⊥ e. All 12
  Frobenius candidates of T2 lie in one quaternion subalgebra through e, so the icosian side sees one colour line.
- **𝕆** is the next doubling, 𝕆 = ℍ ⊕ ℍℓ, which holds the other two colour lines through e.

**The lift.** With (a + bℓ)(c + dℓ) = (ac − d̄b) + (da + bc̄)ℓ, conjugation by p = π′/√167 on ℍ extends to
φ(a + bℓ) = p a p̄ + (q b p̄)ℓ for every unit quaternion q. Checks registered in `cayley_dickson_lift.py`
before running, all passed, for q = p and for a random unit q:

| Check | Registered | Result |
|---|---|---|
| C1 | φ is an automorphism of 𝕆 (an element of G₂) | max error 5.3×10⁻¹⁵ over 200 random pairs |
| C2 | φ(e) = −e | 1.1×10⁻¹⁶ |
| C3 | on the colour space e^⊥ ∩ Im 𝕆, φ anticommutes with J = left multiplication by e | anticommutator 2.2×10⁻¹⁶; commutator 1.6 |

The identity φ(xy) = φ(x)φ(y) also holds exactly: both sides reduce to p(ac − d̄b)p̄ + q(da + bc̄)p̄ ℓ.

**Why this is not a choice of q.** Every g ∈ G₂ with g(e) = −e normalises Stab(e) = SU(3), because
Stab(−e) = Stab(e), and lies in the nontrivial coset of N_{G₂}(SU(3))/SU(3) = ℤ₂. That coset sends J to −J, so it acts
antilinearly on ℂ³ = e^⊥ and exchanges 3 with 3̄. Any lift of W to G₂ is therefore colour charge conjugation.

**Reading.** On ℍ, W is a π-rotation in the plane of [111] and one spatial direction (§3): time reversal with one
spatial reflection. Lifted to 𝕆, it also conjugates colour. Charge conjugation, one spatial reflection and time
reversal, C·P₁·T, is the form of the Bisognano–Wichmann modular conjugation of a Rindler wedge. The group theory
is exact. Calling the Atkin–Lehner sheet swap the wedge CPT is a reading. It agrees with Ch4's "sheet swap = root
number = Turok's CPT sign" and gives that phrase a concrete operator.

**The Dixon algebra.** ℂ ⊗ ℍ ⊗ 𝕆 (Furey; Chester, Marrani and Corradetti, `Refs/notes/cct_papers`) uses the
same three factors. Here they come as ℚ(ω) on the time line, the icosian ℍ carrying the two sheets, and 𝕆 by
doubling. The Dixon algebra is a tensor product and the Cayley–Dickson tower is nested, so matching the two is a
reading, not a result.

Files: `cayley_dickson_lift.py` (checks registered in its header) and `cayley_dickson_lift.json`.

    research_tools/python/bin/python3 -I cayley_dickson_lift.py

## 8. The Kerr involution (added 2026-10-30; rh-lean H34)

Tom: "isn't the the sheet swap kerr involution". rh-lean's H34 records Tom's "Kerr involution" (the archimedean
place, the throat, the Wick function) and notes that it "is not identified anywhere in this repo". Its
`gross_waldspurger` status line found that W, s ↔ 2 − s and η ↔ η̄ are one involution. Ch4 §4.5.6 reads the
Atkin–Lehner W as the black mirror.

**The identification.** With q = p, the lift of §7 is an involution of 𝕆, because p² = −1. Checks registered in
`kerr_involution_check.py` before running, all passed:

| Check | Registered | Result |
|---|---|---|
| I1 | φ² = 1 on 𝕆 | true |
| I2 | the fixed space is a 4-dimensional subalgebra containing 1 (a quaternion subalgebra); the (−1)-space is 4-dimensional | true; 4 and 4 |
| I3 | the [111] axis lies in the (−1)-space | true |

So the sheet swap is a concrete involution of G₂. It fixes one quaternion subalgebra, reverses [111] and conjugates
colour (§7). On the icosian side it is the π-rotation in the plane of [111] and one spatial direction (§3), the wedge
or throat involution. This is a candidate for H34's Kerr involution in explicit form. The physical reading is
Tom's; the algebra above is exact.

**It completes the Fano negative.** `DIPOLE_INVOLUTION_WEDGE_2026-09-11.md` §12 proved that the involution Tom's
picture needs, fixing the [111] centre and swapping the pair on each colour line, is not a collineation of PG(2,2).
The Fano plane does not carry orientation, so that involution needs the orientation double cover. The two sheets
𝕀 and π𝕀π⁻¹ are that double cover, and φ is the orientation flip, as an automorphism of 𝕆 rather than of PG(2,2).

**What it cannot do.** An involution supplies a symmetry and a positivity (reflection, wedge or modular). Two runs of
the same day show that this positivity does not decide the gap:

- ℤ₂ lattice gauge theory (`../../review_checks_2026-10-30/hankel_gap_z2/`) is reflection positive at every coupling,
  and its 0⁺⁺ gap still falls toward the transition at λ_c ≈ 3.04 (5.46 at L = 3 and 3.97 at L = 4, at λ = 3).
- For SU(2), colour conjugation is trivial (3 = 3̄), yet its gap appears to stay open
  (`../../review_checks_2026-10-30/su2_crossover/`).

So the control through the intermediate blocking window (`../../review_checks_2026-10-30/blocking_curvature/`) has to
come from non-abelian dynamics, the asymptotic-freedom flow, not from the involution alone.

Files: `kerr_involution_check.py` (checks registered in its header) and `kerr_involution_check.json`.

    research_tools/python/bin/python3 -I kerr_involution_check.py
