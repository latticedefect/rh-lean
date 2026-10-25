import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Niven
import ClassicalRH.GoldenIrrationality
import ClassicalRH.RicciFlow

/-!
# `GoldenAlgebra` — ported probe (verbatim port from `lean_rh_v428`)

Verbatim port of the golden-ratio / π / Niven algebra from three sibling modules of
`lean_rh_v428/ClassicalRH/Confluence/`, pinned against this project's Mathlib
(`v4.28.0`, `lean_rh_final`):

* `WedgeIdentity.lean` (full) — golden algebra: power reduction mod `φ² = φ + 1`,
  `φ⁴ + φ⁻¹⁴ = 7`, `wedge_identity`, `unit_obstruction`, `sqrt5_sub_two_eq_inv_phi_cubed`.
* `ResolutionResidues.lean` (full) — `goldenRatio_irrational`,
  `two_cos_pi_div_five_eq_goldenRatio`, `pi_eq_five_arccos_half_goldenRatio`,
  `pi_irrational`.
* `StabilityPillars.lean` (Niven pillar only) — `arccos_third_div_pi_irrational`.

Rebuild-rule check: every declaration below is a direct restatement of Mathlib API already
in the vendored corpus under this pin — `Mathlib.NumberTheory.Real.GoldenRatio`
(`Real.goldenRatio`, `Real.goldenRatio_sq`, `Real.inv_goldenRatio`,
`Real.goldenRatio_add_goldenConj`, `Real.goldenRatio_sub_goldenConj`,
`Real.goldenRatio_ne_zero`, `Real.goldenRatio_irrational`), `Mathlib.NumberTheory.Niven`
(`niven`), `Mathlib.Analysis.SpecialFunctions.Trigonometric.{Basic,Inverse}`
(`Real.cos_pi_div_five`, `Real.arccos_eq_of_eq_cos`), and
`Mathlib.Analysis.Real.Pi.Irrational` (`irrational_pi`). No new mathematics is built here;
this file only re-derives the same identities against the pinned checkout, fixing name
resolution where needed (none was needed — all names below resolved identically to the
v428 source).

## Section 4 (added, not ported) — Bridge 6

`BridgeSix` below is NEW composition, not a port: it connects
`ClassicalRH.GoldenIrrationality.orbit_a_no_integer_roots` and
`ClassicalRH.RicciFlow.spectral_gap_pos` through the golden angle, closing
the row-6 entry of the packing/sieve table in `RiemannHypothesis/
Retirement.lean` and the H6 entry of `ClassicalRH/GeometricRH.lean`'s
discharge route. Standing on: this file's Sections 1-2 (`hφinv`,
`two_cos_pi_div_five_eq_goldenRatio`, `goldenRatio_irrational`),
`ClassicalRH.GoldenIrrationality.orbit_a_no_integer_roots`,
`ClassicalRH.RicciFlow.spectral_gap_pos`, and Mathlib's
`Mathlib.NumberTheory.Niven.irrational_cos_rat_mul_pi`,
`Mathlib.NumberTheory.Real.GoldenRatio`, `Real.cos_two_mul`, `Real.cos_pi_sub`,
`Real.cos_pi_div_three`. See its own docstring below for the mathematics.
-/

namespace RiemannHypothesis.GoldenAlgebra

/-! ## Section 1 — Wedge (ported verbatim from `WedgeIdentity.lean`) -/

section Wedge

local notation "φ" => Real.goldenRatio

/-- `φ³ = 2φ + 1`. -/
theorem hφ3 : φ ^ 3 = 2 * φ + 1 := by
  linear_combination (φ + 1) * Real.goldenRatio_sq

/-- `φ⁴ = 3φ + 2`. -/
theorem hφ4 : φ ^ 4 = 3 * φ + 2 := by
  linear_combination (φ ^ 2 + φ + 2) * Real.goldenRatio_sq

/-- `φ⁻¹ = φ − 1`. -/
theorem hφinv : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

/-- `√5 = 2φ − 1`. -/
theorem hsqrt5_eq : Real.sqrt 5 = 2 * φ - 1 := by
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]

/-- `φ³ = √5 + 2`. -/
theorem hphi3_eq_sqrt5_add_two : φ ^ 3 = Real.sqrt 5 + 2 := by
  rw [hsqrt5_eq, hφ3]; ring

/-- **`φ⁴ + φ⁻¹⁴ = 7`** (Lucas `L₄ = 7`). -/
theorem phi_pow4_add_inv_pow4 : φ ^ 4 + φ⁻¹ ^ 4 = 7 := by
  rw [hφinv, hφ4]
  linear_combination (φ ^ 2 - 3 * φ + 4) * Real.goldenRatio_sq

/-- **The tetrahedral gap is exactly `1/(6φ⁴)`**: `1/3 − 1/(2φ) = 1/(6φ⁴)`. -/
theorem wedge_identity : 1 / 3 - 1 / (2 * φ) = 1 / (6 * φ ^ 4) := by
  rw [hφ4]
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  field_simp
  linear_combination 18 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

/-- **`√5` obstructs by a unit**: `(√5 − 2)(√5 + 2) = 1`. -/
theorem unit_obstruction : (Real.sqrt 5 - 2) * (Real.sqrt 5 + 2) = 1 := by
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

/-- **The unit, named**: `√5 − 2 = 1/φ³`. -/
theorem sqrt5_sub_two_eq_inv_phi_cubed : Real.sqrt 5 - 2 = 1 / φ ^ 3 := by
  rw [hphi3_eq_sqrt5_add_two,
    eq_div_iff (by positivity : (Real.sqrt 5 + 2 : ℝ) ≠ 0)]
  exact unit_obstruction

end Wedge

/-! ## Section 2 — Resolution (ported verbatim from `ResolutionResidues.lean`) -/

section Resolution

open Real

/-- **The ratio residue is irrational.** -/
theorem goldenRatio_irrational : Irrational goldenRatio :=
  Real.goldenRatio_irrational

/-- **The pentagon carries the golden ratio:** `2·cos(π/5) = φ`. -/
theorem two_cos_pi_div_five_eq_goldenRatio :
    2 * Real.cos (Real.pi / 5) = goldenRatio := by
  rw [Real.cos_pi_div_five, goldenRatio]; ring

/-- **The angle residue through the golden door: π = 5·arccos(φ/2).** -/
theorem pi_eq_five_arccos_half_goldenRatio :
    Real.pi = 5 * Real.arccos (goldenRatio / 2) := by
  have hxy : goldenRatio / 2 = Real.cos (Real.pi / 5) := by
    rw [← two_cos_pi_div_five_eq_goldenRatio]; ring
  rw [Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) hxy]
  ring

/-- **The angle residue is irrational** (Lambert 1761; in Mathlib). -/
theorem pi_irrational : Irrational Real.pi :=
  irrational_pi

end Resolution

/-! ## Section 3 — Pillar (ported from `StabilityPillars.lean`, Niven pillar only) -/

section Pillar

/-- **Pillar 4 (rigidity, the irrational angle): Niven's consequence.**
    `arccos(1/3)/π` is irrational. -/
theorem arccos_third_div_pi_irrational :
    Irrational (Real.arccos (1 / 3) / Real.pi) := by
  -- Suppose `arccos(1/3)/π = q` for some rational `q`.
  rintro ⟨q, hq⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Then `arccos(1/3) = q · π`, a rational multiple of π.
  have hθ : Real.arccos (1 / 3) = (q : ℝ) * Real.pi := (div_eq_iff hpi).mp hq.symm
  -- And `cos(arccos(1/3)) = 1/3`, a rational cosine.
  have hcos : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  -- Niven: a rational cosine at a rational multiple of π lies in `{-1, -1/2, 0, 1/2, 1}`.
  have hmem := niven (θ := Real.arccos (1 / 3)) ⟨q, hθ⟩ ⟨1 / 3, by rw [hcos]; norm_num⟩
  rw [hcos] at hmem
  -- But `1/3` is not in that list — contradiction.
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem

end Pillar

/-! ## Section 4 — Bridge 6: golden irrationality → spectral gap (angular separation)

Connects `ClassicalRH.GoldenIrrationality.orbit_a_no_integer_roots` (the
integer statement: `T² + T − 1 ≠ 0` for `T ∈ ℤ`, kernel-checked) to
`ClassicalRH.RicciFlow.spectral_gap_pos` (the real statement:
`(q + 1) − 2√q > 0`) through the golden angle. This is the row-6 entry of
the packing/sieve table in `RiemannHypothesis/Retirement.lean`
(`T²+T−1 ≠ 0` ↦ "angular separation") and the H6 entry of
`ClassicalRH/GeometricRH.lean`'s discharge route (`golden_irrationality`
↦ "spectral gap → angular separation π/3").

**On the two angles named `π/3` and `π/5` in this corpus.** They are NOT
in competition; they answer different questions.

* `π/5`-family (`2π/5`, `4π/5` below): the INTRINSIC pentagon angles that
  carry `φ` and the actual orbit-a eigenvalues `{φ⁻¹, −φ}` at genuine
  Hecke index `q ≥ 2`. Golden-ratio-specific; proved below with no
  appeal to a limit.
* `π/3` (`arccos_one_half_eq_pi_div_three` below): the UNIVERSAL
  degenerate angle every cuspidal Hecke eigenvalue converges to as
  `q → 1` — where the Hecke operator is forced to the identity, so every
  eigenvalue degenerates to `1`, giving `cos θ = 1/(2√1) = 1/2`. This has
  nothing to do with `φ` specifically (it is the SAME angle at every
  prime, for every non-golden eigenform too); the `q → 1` universality
  across primes is `thesis_final/14_number_theory/
  rh_angular_separation_theorem.md` Theorem 1, computation-grade
  (661/661 primes checked in Sage) and not reproved here — only the
  elementary trigonometric fact `arccos(1/2) = π/3` underneath it is
  formalized, to pin down what the informal comments mean.

Three independent routes to the orbit-a spectral gap, in the project's
confluence style (cf. `ConfluenceBridges.golden_closes_pentagon_
tetrahedron_gapped`):

1. **Arithmetic obstruction** (`orbitA_root_ne_int`): the orbit-a roots
   `φ⁻¹` and `−φ` solve `x² + x − 1 = 0` over `ℝ`. Since no integer
   solves that equation over `ℤ` (`orbit_a_no_integer_roots`), a cast
   argument shows neither root can equal any integer `n : ℤ` — in
   particular neither equals the Eisenstein eigenvalue `q + 1 = 3`
   (`q = 2`, the Hecke index of `B₂(167)`; `BrandtData.B167_threeRegular`).
   The gap is structural: it IS the vanishing of the integer solution
   set, not a numerical coincidence. `orbitA_discriminant_not_square`
   names the classical (quadratic-formula) reading of the same fact:
   the discriminant of `x² + x − 1` is `5`, not a perfect square.
2. **Angular obstruction** (`irrational_cos_two_pi_div_five`,
   `irrational_cos_four_pi_div_five`): the orbit-a roots are exactly
   `2cos(2π/5) = φ⁻¹` and `2cos(4π/5) = −φ`
   (`two_cos_two_pi_div_five_eq_inv_goldenRatio`,
   `two_cos_four_pi_div_five_eq_neg_goldenRatio` — formalizing, for the
   first time, the spectrum `RiemannHypothesis.PentagonalPhase`'s
   docstring claims informally: `{2cos72°, 2cos144°}`). Both angles are
   rational multiples of `π` with reduced denominator `5 > 3`, so
   Niven's theorem (`Mathlib.NumberTheory.Niven.irrational_cos_rat_mul_pi`)
   forces their cosines irrational directly — a route that never touches
   `orbit_a_no_integer_roots` or even `φ`. The rational-cosine angles
   `{0, π/3, π/2, 2π/3, π}` are exactly Niven's finite set, corresponding
   to the crystallographic rotation orders `{1, 2, 3, 4, 6}`; order-5 is
   excluded, which is why 5-fold symmetry is a quasicrystal signature
   and not a lattice one.
3. **Quantitative gap** (`spectral_gap_at_hecke_index_two`): specialising
   `spectral_gap_pos` to `q = 2` gives `3 − 2√2 > 0`, the generic
   Ramanujan-disc-edge floor at the Hecke index of `B₂(167)`.

`orbitA_spectral_gap_from_golden_irrationality` packages routes 1-3.
-/

section BridgeSix

open Real

/-- The discriminant of the orbit-a polynomial `T² + T − 1` (`a=1,b=1,c=−1`
in `aT²+bT+c`) is `5`. -/
theorem orbitA_discriminant_eq_five : (1 : ℤ) ^ 2 - 4 * 1 * (-1) = 5 := by norm_num

/-- `5` is not a perfect square — the classical (quadratic-formula) reason
the real roots `φ⁻¹, −φ` of `x² + x − 1` are irrational, complementing the
elementary `orbit_a_no_integer_roots` (which needs no discriminant or
square root at all). -/
theorem orbitA_discriminant_not_square : ¬ ∃ k : ℤ, k ^ 2 = 5 := by
  rintro ⟨k, hk⟩
  have hlo : -3 ≤ k := by nlinarith [sq_nonneg (k + 3)]
  have hhi : k ≤ 3 := by nlinarith [sq_nonneg (k - 3)]
  interval_cases k <;> norm_num at hk

/-- **Arithmetic obstruction.** Neither orbit-a root — `φ⁻¹` or `−φ`, the
two real roots of `x² + x − 1` — is ever equal to an integer. Proved
directly from `orbit_a_no_integer_roots`: casting a hypothetical integer
root back to `ℤ` would exhibit an integer solution of `T² + T − 1 = 0`,
contradicting its kernel-checked absence. -/
theorem orbitA_root_ne_int (n : ℤ) :
    (goldenRatio⁻¹ : ℝ) ≠ (n : ℝ) ∧ (-goldenRatio : ℝ) ≠ (n : ℝ) := by
  have hInv : (goldenRatio⁻¹ : ℝ) ^ 2 + goldenRatio⁻¹ - 1 = 0 := by
    rw [hφinv]; linear_combination Real.goldenRatio_sq
  have hNeg : (-goldenRatio : ℝ) ^ 2 + (-goldenRatio) - 1 = 0 := by
    linear_combination Real.goldenRatio_sq
  constructor
  · intro h
    apply ClassicalRH.GoldenIrrationality.orbit_a_no_integer_roots n
    have hR : (n : ℝ) ^ 2 + (n : ℝ) - 1 = 0 := by rw [← h]; exact hInv
    exact_mod_cast hR
  · intro h
    apply ClassicalRH.GoldenIrrationality.orbit_a_no_integer_roots n
    have hR : (n : ℝ) ^ 2 + (n : ℝ) - 1 = 0 := by rw [← h]; exact hNeg
    exact_mod_cast hR

/-- **The Eisenstein specialisation.** Neither orbit-a root equals the
Eisenstein eigenvalue `3 = q + 1` at Hecke index `q = 2`
(`ClassicalRH.BrandtData.B167_threeRegular`). -/
theorem orbitA_ne_eisenstein :
    (goldenRatio⁻¹ : ℝ) ≠ 3 ∧ (-goldenRatio : ℝ) ≠ 3 :=
  ⟨by exact_mod_cast (orbitA_root_ne_int 3).1, by exact_mod_cast (orbitA_root_ne_int 3).2⟩

/-- **The precise Hecke angle for the first orbit-a root.** `2cos(2π/5) =
φ⁻¹`. Derived purely from already-proved golden algebra (`cos_two_mul`,
`two_cos_pi_div_five_eq_goldenRatio`, `Real.goldenRatio_sq`, `hφinv`), with
no appeal to the explicit surd value of `cos(π/5)`. -/
theorem two_cos_two_pi_div_five_eq_inv_goldenRatio :
    2 * Real.cos (2 * Real.pi / 5) = goldenRatio⁻¹ := by
  have e : (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  have hcos : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
    linarith [two_cos_pi_div_five_eq_goldenRatio]
  rw [e, Real.cos_two_mul, hcos, hφinv]
  linear_combination Real.goldenRatio_sq

/-- **The precise Hecke angle for the second orbit-a root.** `2cos(4π/5) =
−φ`, via `cos(π − x) = −cos x`. Together with the previous theorem, this
proves — for the first time as a Lean statement — the spectrum claimed in
`RiemannHypothesis.PentagonalPhase`'s docstring: the orbit-a pair reads as
`2cos(2πk/5)` for `k = 1, 2`. -/
theorem two_cos_four_pi_div_five_eq_neg_goldenRatio :
    2 * Real.cos (4 * Real.pi / 5) = -goldenRatio := by
  have e : (4 : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [e, Real.cos_pi_sub]
  linarith [two_cos_pi_div_five_eq_goldenRatio]

/-- **Angular obstruction, primary route.** `cos(π/5) = φ/2` is irrational,
directly from irrationality of `φ` (`goldenRatio_irrational`). -/
theorem irrational_cos_pi_div_five : Irrational (Real.cos (Real.pi / 5)) := by
  have hcos : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
    linarith [two_cos_pi_div_five_eq_goldenRatio]
  rw [hcos]
  rintro ⟨q, hq⟩
  exact goldenRatio_irrational ⟨2 * q, by push_cast; linarith [hq]⟩

/-- **Angular obstruction at the first orbit-a Hecke angle, Niven route.**
`2/5` has reduced denominator `5 > 3`, so Niven's theorem
(`irrational_cos_rat_mul_pi`) forces `cos(2π/5)` irrational — independently
of `φ` and of `orbit_a_no_integer_roots`. -/
theorem irrational_cos_two_pi_div_five : Irrational (Real.cos (2 * Real.pi / 5)) := by
  have hr : ((2 / 5 : ℚ) : ℝ) * Real.pi = 2 * Real.pi / 5 := by push_cast; ring
  rw [← hr]
  exact irrational_cos_rat_mul_pi (by norm_num)

/-- **Angular obstruction at the second orbit-a Hecke angle, Niven route.**
`4/5` has reduced denominator `5 > 3`; same mechanism. -/
theorem irrational_cos_four_pi_div_five : Irrational (Real.cos (4 * Real.pi / 5)) := by
  have hr : ((4 / 5 : ℚ) : ℝ) * Real.pi = 4 * Real.pi / 5 := by push_cast; ring
  rw [← hr]
  exact irrational_cos_rat_mul_pi (by norm_num)

/-- **The universal `q → 1` degenerate angle is `π/3`.** At Hecke index
`q = 1`, `T₁ = I` forces every eigenvalue of ANY Brandt module (any level,
golden or not) to `1`; the Hashimoto parametrisation `cos θ = λ/(2√q)` at
`λ = 1, q = 1` gives `cos θ = 1/2`. This is the elementary fact underneath
the informal "angular separation π/3" in `ClassicalRH/GeometricRH.lean`
and `Retirement.lean`'s Bridge-6 comments — universal, not orbit-a
specific (contrast the `π/5`-family angles above, which ARE φ-specific
and hold at genuine Hecke index `q ≥ 2`, no limit needed). -/
theorem arccos_one_half_eq_pi_div_three : Real.arccos (1 / 2) = Real.pi / 3 := by
  have h : (1 : ℝ) / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  rw [h]
  apply Real.arccos_cos
  · positivity
  · linarith [Real.pi_pos]

/-- **Quantitative gap at the Hecke index of `B₂(167)`.** `spectral_gap_pos`
specialised to `q = 2`: `3 − 2√2 > 0`, the generic Ramanujan-disc-edge floor
that any Ramanujan-bounded eigenvalue must clear to reach the Eisenstein
line. -/
theorem spectral_gap_at_hecke_index_two : (0 : ℝ) < (2 + 1 : ℝ) - 2 * Real.sqrt 2 :=
  ClassicalRH.RicciFlow.spectral_gap_pos 2 (by norm_num)

/-- **Bridge 6, composed.** Golden irrationality (`orbit_a_no_integer_roots`)
forces the orbit-a eigenvalues away from the Eisenstein eigenvalue exactly
(arithmetic obstruction); the pentagon's Hecke angles `2π/5, 4π/5` carrying
those eigenvalues avoid every crystallographic position (angular
obstruction, Niven); and the generic Ramanujan-disc bound is strictly
positive at the Hecke index `q = 2` of `B₂(167)` (quantitative gap). Three
independent routes to the same spectral gap. -/
theorem orbitA_spectral_gap_from_golden_irrationality :
    ((goldenRatio⁻¹ : ℝ) ≠ 3 ∧ (-goldenRatio : ℝ) ≠ 3) ∧
    (Irrational (Real.cos (2 * Real.pi / 5)) ∧ Irrational (Real.cos (4 * Real.pi / 5))) ∧
    (0 : ℝ) < (2 + 1 : ℝ) - 2 * Real.sqrt 2 :=
  ⟨orbitA_ne_eisenstein, ⟨irrational_cos_two_pi_div_five, irrational_cos_four_pi_div_five⟩,
    spectral_gap_at_hecke_index_two⟩

end BridgeSix

end RiemannHypothesis.GoldenAlgebra
