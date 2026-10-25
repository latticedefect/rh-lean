import RiemannHypothesis.PerPlace
import RiemannHypothesis.MirrorSplit
import RiemannHypothesis.Transport
import RiemannHypothesis.MassTerm
import RiemannHypothesis.GoldenAlgebra
import RiemannHypothesis.Target
import ClassicalRH.Confluence.WedgeIdentity
import ClassicalRH.Confluence.PhotonLine

/-!
# Confluence Bridges probe

Seven theorems composing declarations ALREADY IN-TREE (the connection map's
cheap bridges). Every proof quotes existing lemmas; zero new mathematics.
-/

namespace RiemannHypothesis.ConfluenceBridges

open Real

/-- **B1 — The criticality dictionary.** One theorem chaining the tree's
independent `σ = ½` characterizations: per-place comb equality, the mirror
legs coinciding, the tight-binding spectral gap closing, and the reality of
the BBM eigenvalue `i(2z−1)`. Every conjunct is an existing iff, instantiated. -/
theorem criticality_dictionary (σ : ℝ) (n : ℝ) (hn : 1 < n) :
    (n ^ (-σ) + n ^ (σ - 1) = 2 * n ^ (-(1 : ℝ) / 2) ↔ σ = 1 / 2) ∧
    ((fun w : ℝ => Real.exp (-σ * w)) = (fun w => Real.exp (-(1 - σ) * w)) ↔ σ = 1 / 2) ∧
    (RiemannHypothesis.MassTerm.spectralGap σ = 0 ↔ σ = 1 / 2) ∧
    ((Complex.I * (2 * (σ : ℂ) - 1)).im = 0 ↔ σ = 1 / 2) := by
  refine ⟨RiemannHypothesis.PerPlace.comb_weight_eq_iff n hn σ,
          RiemannHypothesis.MirrorSplit.legs_coincide_iff_half σ,
          RiemannHypothesis.MassTerm.spectralGap_eq_zero_iff σ, ?_⟩
  simp only [RiemannHypothesis.Transport.bbm_real_iff_half, Complex.ofReal_re]

/-- **B2 — Pentagon closes, tetrahedron cannot.** The golden angle tiles the
circle (`5·arccos(φ/2) = π`) while the tetrahedral angle `arccos(1/3)` is an
irrational multiple of `π` (Niven). -/
theorem golden_closes_pentagon_tetrahedron_gapped :
    (5 * Real.arccos (Real.goldenRatio / 2) = Real.pi) ∧
    Irrational (Real.arccos (1 / 3) / Real.pi) :=
  ⟨RiemannHypothesis.GoldenAlgebra.pi_eq_five_arccos_half_goldenRatio.symm,
   RiemannHypothesis.GoldenAlgebra.arccos_third_div_pi_irrational⟩

/-- **B3 — The tetrahedral gap is positive, exactly.** `2π − 5·arccos(1/3) > 0`,
via `arccos(1/3) < 2π/5 = arccos(cos(2π/5))` and `cos(2π/5) = (√5−1)/4 < 1/3`. -/
theorem tetrahedral_gap_pos : 0 < 2 * Real.pi - 5 * Real.arccos (1 / 3) := by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5
  have hsqrt5_lt : Real.sqrt 5 < 7 / 3 := by
    nlinarith [hsqrt5, Real.sqrt_nonneg 5]
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have e : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [e, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination (1 / 8 : ℝ) * hsqrt5
  have harccos : Real.arccos (Real.cos (2 * Real.pi / 5)) = 2 * Real.pi / 5 := by
    apply Real.arccos_cos
    · positivity
    · linarith [Real.pi_pos]
  have hlt : Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * Real.pi / 5)) := by
    rw [hcos2]
    apply Real.arccos_lt_arccos
    · nlinarith [Real.sqrt_nonneg 5]
    · linarith [hsqrt5_lt]
    · norm_num
  rw [harccos] at hlt
  linarith

/-- **B4 — The Casimir is the pole symbol.** `(½+it)(1−(½+it)) = ¼ + t²`:
the `s(1−s)` Casimir on the critical line equals the pole symbol `¼ + t²`. -/
theorem casimir_eq_pole_symbol (t : ℝ) :
    ((1 : ℂ) / 2 + (t : ℂ) * Complex.I) * (1 - ((1 : ℂ) / 2 + (t : ℂ) * Complex.I))
      = 1 / 4 + (t : ℂ) ^ 2 := by
  have h := Complex.I_sq
  linear_combination (-(t : ℂ) ^ 2) * h

/-- **B5 — The φ⁴ weld.** One declaration consuming the ClassicalRH twin
`φ⁴ + φ⁻¹⁴ = 7` (Lucas `L₄`), formally tying the RH and Confluence trees. -/
theorem phi_pow4_weld : Real.goldenRatio ^ 4 + Real.goldenRatio⁻¹ ^ 4 = 7 :=
  ClassicalRH.Confluence.WedgeIdentity.phi_pow4_add_inv_pow4

/-- **B6 — The Ward anchor re-export.** Every row of the crystal's Brandt
literal `B167` sums to `3 = σ₁`, re-exported into the RH namespace. -/
theorem ward_rows_anchor :
    ∀ i : Fin 15, ∑ j : Fin 15, ClassicalRH.BrandtData.B167 i j = 3 :=
  ClassicalRH.Confluence.PhotonLine.ward_row_sums

/-- **B7 — NormIdentity ⟺ Stability.** The pointwise square representation of
the Weil form is equivalent to its nonnegativity: forward by `sq_nonneg`,
backward by `r := √W` with `Real.sq_sqrt`. Collapses the (P) clause onto
Stability formally. -/
theorem normIdentity_iff_stability :
    RiemannHypothesis.NormIdentityExists ↔ RiemannHypothesis.StabilityHypothesis := by
  constructor
  · exact RiemannHypothesis.stability_of_sq_representation
  · intro hstab x hx g hg
    exact ⟨Real.sqrt (RiemannHypothesis.weilForm x g),
      (Real.sq_sqrt (hstab x hx g hg)).symm⟩

end RiemannHypothesis.ConfluenceBridges
