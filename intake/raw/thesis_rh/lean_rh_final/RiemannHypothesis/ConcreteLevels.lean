/-
# ConcreteLevels — the four certified levels with the Taylor-range hypotheses discharged in Lean

2026-09-02 (`proof.md` 2026-09-02e/f). At `x₁ ∈ {2.99, 3.5, 3.99, 4.99}` with
`(T, J) = (45, 45), (70, 70), (150, 160), (300, 345)` the two range hypotheses of
`headCertificate_of_matrix`, `(T·a)² ≤ (2J+1)(2J+2)/2` and `(a/2)² ≤ …`, `a = log x₁/2`,
follow from `log x ≤ 2(√x − 1)` (`Real.log_sqrt`, `Real.log_le_sub_one_of_pos`) and
`norm_num`. What remains for each level is the block pencil inequality (hM) and the two
comparisons (hδ, hS) whose constants involve `k(T) = Re ψ(¼ + iT/2) − log π` — discharged
outside the kernel by `sage/265_lean_hypotheses_certificate.sage` (arb, 200/256 bits):
2.99, 3.5, 3.99 sealed (ledger 2026-09-02e/f); 4.99 registered.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run.** Mathlib: `Real.log_sqrt`, `Real.log_le_sub_one_of_pos`,
`Real.sqrt_le_iff`, `pow_le_pow_left₀` (used). In-house: `MatrixBlock.lean`
(`stability_band_of_matrix`), `WindowL2.lean` (`halfWidth`). Composition only.
-/
import RiemannHypothesis.MatrixBlock

namespace RiemannHypothesis.ConcreteLevels

open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate RiemannHypothesis.MatrixBlock

/-- `a = log x / 2 = log √x ≤ √x − 1 ≤ b` whenever `x ≤ (b + 1)²`. -/
theorem halfWidth_le {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (hxb : x ≤ (b + 1) ^ 2) :
    halfWidth x ≤ b := by
  unfold halfWidth
  rw [← Real.log_sqrt hx.le]
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.sqrt x ≤ b + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, hxb⟩
  linarith

theorem halfWidth_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ halfWidth x := by
  unfold halfWidth
  have := Real.log_nonneg hx
  linarith

/-- The two Taylor-range hypotheses from a rational bound `a ≤ b`. -/
theorem taylor_range_of_le {x T b : ℝ} {J : ℕ} (hx : 1 ≤ x) (hT : 0 ≤ T)
    (hb : halfWidth x ≤ b) (hJ : (T * b) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (b / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) :
    (T * halfWidth x) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2
      ∧ (halfWidth x / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2 := by
  have ha := halfWidth_nonneg hx
  constructor
  · exact le_trans (pow_le_pow_left₀ (mul_nonneg hT ha) (mul_le_mul_of_nonneg_left hb hT) 2) hJ
  · exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 2) hJh

/-! ## The four levels. Each theorem keeps exactly the three hypotheses arb discharges. -/

/-- `x₁ = 2.99`, `T = 45`, `J = 45`: `a ≤ 0.75` (`2.99 ≤ 1.75²`), `(45·0.75)² = 1139 ≤ 4186`. -/
theorem stability_band_299 {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ c : Fin 45 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth (299 / 100)) 45 j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat (299 / 100) 45 (halfWidth (299 / 100)) 45 j k)
    (hδ : tailLoss (halfWidth (299 / 100)) (299 / 100) 45 45
      ≤ StabilityBand.farFloor (299 / 100) 45)
    (hS : crossConst (halfWidth (299 / 100)) (299 / 100) 45 45 ^ 2
      ≤ lam * (StabilityBand.farFloor (299 / 100) 45
        - tailLoss (halfWidth (299 / 100)) (299 / 100) 45 45)) :
    ∀ y : ℝ, 1 < y → y ≤ 299 / 100 → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g := by
  have hb : halfWidth (299 / 100) ≤ 3 / 4 := halfWidth_le (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hJ, hJh⟩ := taylor_range_of_le (T := 45) (J := 45) (by norm_num) (by norm_num) hb
    (by norm_num) (by norm_num)
  exact stability_band_of_matrix (by norm_num) (by norm_num) 45 hlam hJ hJh hM hδ hS

/-- `x₁ = 3.5`, `T = 70`, `J = 70`: `a ≤ 0.9` (`3.5 ≤ 1.9²`), `(70·0.9)² = 3969 ≤ 10011`. -/
theorem stability_band_35 {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ c : Fin 70 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth (7 / 2)) 70 j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat (7 / 2) 70 (halfWidth (7 / 2)) 70 j k)
    (hδ : tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70 ≤ StabilityBand.farFloor (7 / 2) 70)
    (hS : crossConst (halfWidth (7 / 2)) (7 / 2) 70 70 ^ 2
      ≤ lam * (StabilityBand.farFloor (7 / 2) 70 - tailLoss (halfWidth (7 / 2)) (7 / 2) 70 70)) :
    ∀ y : ℝ, 1 < y → y ≤ 7 / 2 → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g := by
  have hb : halfWidth (7 / 2) ≤ 9 / 10 := halfWidth_le (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hJ, hJh⟩ := taylor_range_of_le (T := 70) (J := 70) (by norm_num) (by norm_num) hb
    (by norm_num) (by norm_num)
  exact stability_band_of_matrix (by norm_num) (by norm_num) 70 hlam hJ hJh hM hδ hS

/-- `x₁ = 3.99`, `T = 150`, `J = 160`: `a ≤ 1` (`3.99 ≤ 2²`), `150² = 22500 ≤ 51681`. -/
theorem stability_band_399 {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ c : Fin 160 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth (399 / 100)) 160 j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat (399 / 100) 150 (halfWidth (399 / 100)) 160 j k)
    (hδ : tailLoss (halfWidth (399 / 100)) (399 / 100) 150 160
      ≤ StabilityBand.farFloor (399 / 100) 150)
    (hS : crossConst (halfWidth (399 / 100)) (399 / 100) 150 160 ^ 2
      ≤ lam * (StabilityBand.farFloor (399 / 100) 150
        - tailLoss (halfWidth (399 / 100)) (399 / 100) 150 160)) :
    ∀ y : ℝ, 1 < y → y ≤ 399 / 100 → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g := by
  have hb : halfWidth (399 / 100) ≤ 1 := halfWidth_le (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hJ, hJh⟩ := taylor_range_of_le (T := 150) (J := 160) (by norm_num) (by norm_num) hb
    (by norm_num) (by norm_num)
  exact stability_band_of_matrix (by norm_num) (by norm_num) 160 hlam hJ hJh hM hδ hS

/-- `x₁ = 4.99`, `T = 300`, `J = 345`: `a ≤ 1.24` (`4.99 ≤ 2.24² = 5.0176`),
`(300·1.24)² = 138384 ≤ 239086`. -/
theorem stability_band_499 {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ c : Fin 345 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth (499 / 100)) 345 j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat (499 / 100) 300 (halfWidth (499 / 100)) 345 j k)
    (hδ : tailLoss (halfWidth (499 / 100)) (499 / 100) 300 345
      ≤ StabilityBand.farFloor (499 / 100) 300)
    (hS : crossConst (halfWidth (499 / 100)) (499 / 100) 300 345 ^ 2
      ≤ lam * (StabilityBand.farFloor (499 / 100) 300
        - tailLoss (halfWidth (499 / 100)) (499 / 100) 300 345)) :
    ∀ y : ℝ, 1 < y → y ≤ 499 / 100 → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g := by
  have hb : halfWidth (499 / 100) ≤ 31 / 25 :=
    halfWidth_le (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hJ, hJh⟩ := taylor_range_of_le (T := 300) (J := 345) (by norm_num) (by norm_num) hb
    (by norm_num) (by norm_num)
  exact stability_band_of_matrix (by norm_num) (by norm_num) 345 hlam hJ hJh hM hδ hS

end RiemannHypothesis.ConcreteLevels
