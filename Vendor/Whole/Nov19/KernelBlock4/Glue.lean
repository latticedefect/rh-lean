-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/Glue.lean@1c28f3156 (whole file, sealed as it is; source sha256 23aa5422a550e917c2ffbd2526787c9521872e3863075132778ae231e1a7811b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov08.Lvl3MatrixBlock
import Vendor.Whole.Nov19.KernelBlock4.Defs
import Vendor.Nov08.Lvl3Series
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Glue — the level-4 block from the Legendre-coordinate block `B` (ported from the level-3 `Glue`)

`Block4` at `x = 4`, `T = 130`, `J = 150` (`plans_2026-11-18/band_level_four/BandFour.lean`) asks `lam‖p‖² ≤ Q(p)` on the even
polynomials `p(w) = Σ_{k<150} c_k w^{2k}` on `[−a, a]`, `a = log 2`, with
`Q(p) = 2⟨p, cosh(·/2)⟩² + μ‖p‖² + (1/π)∫_{(0,130]} ⟨p, cos(τ·)⟩² (m − μ)`. Substituting `w = au` and writing
`p(au) = Σ_i d_i q_i(u)` in the even Legendre polynomials (the Legendre matrix is triangular with nonzero diagonal, so every `p`
has coordinates `d`):
`⟨p, cosh(·/2)⟩ = a Σ d_i coshQ_i(a/2)`, `‖p‖² = a dᵀG'd`, `⟨p, cos(τ·)⟩ = a Σ d_i cosQ_i(aτ)`.
Keeping `m − μ` only through a minorant `ℓ ≤ m − μ` on `(0, 130]` and `μ` only through a lower bound `μ_lo` (it multiplies `‖p‖² ≥ 0`)
gives `Q(p) − lam‖p‖² ≥ a · dᵀ B d` with `B = blockB ℓ a μ_lo lam` (`Defs`). So `hK` follows from `0 ≤ dᵀ B d` for all `d`
(`hK_of_block`), the statement the kernel certificate checks.
-/

namespace RH.LevelFour.KernelBlock

open MeasureTheory Finset
open scoped RealInnerProductSpace
open RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
-- the generic lemmas of the level-3 `Series` (`setIntegral_box_eq_scale`, `integral_unit_pow_even`), used as they are
open RH.LevelThree.KernelBlock (setIntegral_box_eq_scale integral_unit_pow_even)

theorem continuous_legQ (i : ℕ) : Continuous (legQ i) := by
  unfold legQ
  fun_prop

theorem legC_eq_zero_of_lt {i j : ℕ} (h : i < j) : legC i j = 0 := by
  unfold legC
  rw [if_neg (by omega)]

theorem legC_self_pos (i : ℕ) : 0 < legC i i := by
  unfold legC
  rw [if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right]
  have : (0 : ℚ) < (Nat.choose (2 * i + 2 * i) (2 * i) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  positivity

/-- **Legendre coordinates exist.** For every `e : Fin 150 → ℝ` there is `d` with `Σ_i d_i legC i k = e_k` for every `k < 150`
(the transposed Legendre matrix is upper triangular with positive diagonal). -/
theorem exists_legendre_coords (e : Fin nJ → ℝ) :
    ∃ d : Fin nJ → ℝ, ∀ k : Fin nJ, ∑ i : Fin nJ, d i * ((legC i k : ℚ) : ℝ) = e k := by
  let M : Matrix (Fin nJ) (Fin nJ) ℝ := fun k i => ((legC i k : ℚ) : ℝ)
  have htri : M.BlockTriangular id := by
    intro k i hik
    simp only [id] at hik
    show ((legC i k : ℚ) : ℝ) = 0
    rw [legC_eq_zero_of_lt (show (i : ℕ) < k from hik)]
    simp
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    show ((legC i i : ℚ) : ℝ) ≠ 0
    exact_mod_cast (legC_self_pos i).ne'
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨M⁻¹.mulVec e, fun k => ?_⟩
  have h1 : M.mulVec (M⁻¹.mulVec e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 k
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct, M]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `Σ_i d_i q_i(u) = Σ_j (Σ_i d_i legC i j) u^{2j}`. -/
theorem sum_legQ (d : Fin nJ → ℝ) (u : ℝ) :
    ∑ i : Fin nJ, d i * legQ i u = ∑ j ∈ range nJ, (∑ i : Fin nJ, d i * ((legC i j : ℚ) : ℝ)) * u ^ (2 * j) := by
  unfold legQ
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Pulling a Legendre combination out of a unit-interval integral. -/
theorem integral_sum_legQ_mul (d : Fin nJ → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u in (-1 : ℝ)..1, (∑ i : Fin nJ, d i * legQ i u) * g u
      = ∑ i : Fin nJ, d i * ∫ u in (-1 : ℝ)..1, legQ i u * g u := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  · intro i _
    exact ((continuous_const.mul (continuous_legQ i)).mul hg).intervalIntegrable _ _

/-- `∫_{−1}^{1} q_i q_k = G'_{ik}`. -/
theorem integral_legQ_mul_legQ (i k : ℕ) :
    ∫ u in (-1 : ℝ)..1, legQ i u * legQ k u = ((gramQ i k : ℚ) : ℝ) := by
  have hexp : (fun u => legQ i u * legQ k u) = fun u =>
      ∑ j ∈ range nJ, ∑ l ∈ range nJ, ((legC i j : ℚ) : ℝ) * ((legC k l : ℚ) : ℝ) * u ^ (2 * (j + l)) := by
    funext u
    unfold legQ
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_add, pow_add]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · unfold gramQ
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_unit_pow_even]
      push_cast
      ring
    · intro l _
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  · intro j _
    exact (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _

theorem continuous_cosQ (i : ℕ) : Continuous (cosQ i) := by
  unfold cosQ
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_legQ i).comp continuous_snd |>.mul
      (Real.continuous_cos.comp (continuous_fst.mul continuous_snd))) _ _


/-- The scaled polynomial in Legendre coordinates: `Σ_k c_k (au)^{2k} = Σ_i d_i q_i(u)` when `Σ_i d_i legC i k = c_k a^{2k}`. -/
theorem poly_scale_eq (c : ℕ → ℝ) (a : ℝ) (d : Fin nJ → ℝ)
    (hd : ∀ k : Fin nJ, ∑ i : Fin nJ, d i * ((legC i k : ℚ) : ℝ) = c k * a ^ (2 * (k : ℕ))) (u : ℝ) :
    ∑ k ∈ range nJ, c k * (a * u) ^ (2 * k) = ∑ i : Fin nJ, d i * legQ i u := by
  rw [sum_legQ, Finset.sum_range (fun k => c k * (a * u) ^ (2 * k)),
    Finset.sum_range (fun j => (∑ i : Fin nJ, d i * ((legC i j : ℚ) : ℝ)) * u ^ (2 * j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hd k, mul_pow]
  ring

/-- An inner product with the even polynomial, in Legendre coordinates. -/
theorem inner_poly_toLp {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ) (d : Fin nJ → ℝ)
    (hd : ∀ k : Fin nJ, ∑ i : Fin nJ, d i * ((legC i k : ℚ) : ℝ) = c k * a ^ (2 * (k : ℕ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 (boxMeasure a)) (hfc : Continuous f) :
    ⟪(memLp_evenPoly a nJ c).toLp (fun w => ∑ k ∈ range nJ, c k * w ^ (2 * k)), hf.toLp f⟫
      = a * ∑ i : Fin nJ, d i * ∫ u in (-1 : ℝ)..1, legQ i u * f (a * u) := by
  rw [inner_toLp]
  have hcont : Continuous fun w => (∑ k ∈ range nJ, c k * w ^ (2 * k)) * f w :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow _)).mul hfc
  rw [setIntegral_box_eq_scale ha hcont]
  congr 1
  simp_rw [poly_scale_eq c a d hd]
  exact integral_sum_legQ_mul d (hfc.comp (continuous_const.mul continuous_id))

/-- The squared norm of the even polynomial, in Legendre coordinates: `a · dᵀ G' d`. -/
theorem norm_poly_toLp_sq {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ) (d : Fin nJ → ℝ)
    (hd : ∀ k : Fin nJ, ∑ i : Fin nJ, d i * ((legC i k : ℚ) : ℝ) = c k * a ^ (2 * (k : ℕ))) :
    ‖(memLp_evenPoly a nJ c).toLp (fun w => ∑ k ∈ range nJ, c k * w ^ (2 * k))‖ ^ 2
      = a * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * ((gramQ i k : ℚ) : ℝ) := by
  rw [norm_toLp_sq]
  have hcont : Continuous fun w => (∑ k ∈ range nJ, c k * w ^ (2 * k)) ^ 2 :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow _)).pow 2
  rw [setIntegral_box_eq_scale ha hcont]
  congr 1
  simp_rw [poly_scale_eq c a d hd, sq]
  have hQ : Continuous fun u => ∑ k : Fin nJ, d k * legQ k u :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_legQ k)
  rw [integral_sum_legQ_mul d hQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap : (fun u => legQ i u * ∑ k : Fin nJ, d k * legQ k u)
      = fun u => (∑ k : Fin nJ, d k * legQ k u) * legQ i u := funext fun u => mul_comm _ _
  rw [hswap, integral_sum_legQ_mul d (continuous_legQ i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (fun u => legQ k u * legQ i u) = fun u => legQ i u * legQ k u := funext fun u => mul_comm _ _
  rw [hc, integral_legQ_mul_legQ]
  ring


theorem halfWidth_four_pos : 0 < halfWidth 4 := by
  unfold halfWidth
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  linarith

theorem continuous_coshQ_comp (i : ℕ) (a : ℝ) : Continuous fun u : ℝ => legQ i u * Real.cosh (a * u / 2) :=
  (continuous_legQ i).mul (Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const 2))

/-- **The level-4 block from the Legendre-coordinate block.** A minorant `ℓ ≤ m − μ` on `(0, 130]` (integrable there), a lower
bound `μ_lo` for the far floor, and `0 ≤ dᵀ B d` for every `d` give `lam‖p‖² ≤ Q(p)` on the even polynomials of degree `< 300`. -/
theorem hK_of_block {ℓ : ℝ → ℝ} {μlo lam : ℝ}
    (hℓ : ∀ τ ∈ Set.Ioc (0 : ℝ) 130,
      ℓ τ ≤ Collapse.collapsedMultiplier 4 τ - StabilityBand.farFloor 4 130)
    (hint : IntegrableOn ℓ (Set.Ioc (0 : ℝ) 130))
    (hμ : μlo ≤ StabilityBand.farFloor 4 130)
    (hB : ∀ d : Fin nJ → ℝ,
      0 ≤ ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockB ℓ (halfWidth 4) μlo lam i k) :
    ∀ p ∈ polySpace (halfWidth 4) 150, lam * ‖p‖ ^ 2 ≤ quadForm 4 130 (halfWidth 4) p := by
  intro p hp
  obtain ⟨c, rfl⟩ := (MatrixBlock.mem_polySpace_iff 150 p).mp hp
  have ha : 0 < halfWidth 4 := halfWidth_four_pos
  set a := halfWidth 4 with ha_def
  set c' : ℕ → ℝ := fun k => if h : k < 150 then c ⟨k, h⟩ else 0 with hc'
  have hp_eq : (∑ k : Fin 150, c k • monoLp a k)
      = (memLp_evenPoly a nJ c').toLp (fun w => ∑ k ∈ range nJ, c' k * w ^ (2 * k)) := by
    rw [toLp_evenPoly_eq_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c', k.isLt]
  rw [hp_eq]
  obtain ⟨d, hd⟩ := exists_legendre_coords (fun k => c' k * a ^ (2 * (k : ℕ)))
  set pL := (memLp_evenPoly a nJ c').toLp (fun w => ∑ k ∈ range nJ, c' k * w ^ (2 * k)) with hpL
  -- the three pieces of `Q` in Legendre coordinates
  have hcosh : ⟪pL, coshLp a⟫ = a * ∑ i : Fin nJ, d i * coshQ i (a / 2) := by
    unfold coshLp
    rw [inner_poly_toLp ha c' d hd (memLp_cosh a) (Real.continuous_cosh.comp (continuous_id.div_const 2))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold coshQ
    congr 1
    exact intervalIntegral.integral_congr fun u _ => by ring_nf
  have hcos : ∀ τ : ℝ, ⟪pL, cosLp a τ⟫ = a * ∑ i : Fin nJ, d i * cosQ i (a * τ) := by
    intro τ
    unfold cosLp
    rw [inner_poly_toLp ha c' d hd (memLp_cos a τ)
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cosQ
    congr 1
    exact intervalIntegral.integral_congr fun u _ => by ring_nf
  have hnorm : ‖pL‖ ^ 2 = a * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * ((gramQ i k : ℚ) : ℝ) :=
    norm_poly_toLp_sq ha c' d hd
  -- the minorant step
  have hcont_cos : ∀ i : ℕ, Continuous fun τ : ℝ => cosQ i (a * τ) :=
    fun i => (continuous_cosQ i).comp (continuous_const.mul continuous_id)
  have hint_ik : ∀ i k : ℕ, IntegrableOn (fun τ => cosQ i (a * τ) * cosQ k (a * τ) * ℓ τ) (Set.Ioc (0 : ℝ) 130) :=
    fun i k => IntegrableOn.continuousOn_mul_of_subset ((hcont_cos i).mul (hcont_cos k)).continuousOn hint
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self
  have hmono : ∫ τ in Set.Ioc (0 : ℝ) 130, ⟪pL, cosLp a τ⟫ ^ 2 * ℓ τ
      ≤ ∫ τ in Set.Ioc (0 : ℝ) 130, ⟪pL, cosLp a τ⟫ ^ 2
          * (Collapse.collapsedMultiplier 4 τ - StabilityBand.farFloor 4 130) := by
    refine setIntegral_mono_on ?_ (integrableOn_quadIntegrand 4 130 a pL) measurableSet_Ioc
      fun τ hτ => mul_le_mul_of_nonneg_left (hℓ τ hτ) (sq_nonneg _)
    exact IntegrableOn.continuousOn_mul_of_subset ((continuous_inner_cosLp pL).pow 2).continuousOn hint
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self
  have hX : ∫ τ in Set.Ioc (0 : ℝ) 130, ⟪pL, cosLp a τ⟫ ^ 2 * ℓ τ
      = a ^ 2 * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockX ℓ a i k := by
    have hpt : ∀ τ, ⟪pL, cosLp a τ⟫ ^ 2 * ℓ τ
        = a ^ 2 * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * (cosQ i (a * τ) * cosQ k (a * τ) * ℓ τ) := by
      intro τ
      rw [hcos τ, mul_pow, sq (∑ i : Fin nJ, d i * cosQ i (a * τ)), Finset.sum_mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => ?_]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        unfold blockX
        rw [intervalIntegral.integral_of_le (by norm_num)]
      · exact (hint_ik i k).const_mul _
    · exact integrable_finsetSum _ fun k _ => (hint_ik i k).const_mul _
  -- assemble
  have hB' := hB d
  have hsplit : ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockB ℓ a μlo lam i k
      = 2 * a * (∑ i : Fin nJ, d i * coshQ i (a / 2)) ^ 2
        + (μlo - lam) * (∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * ((gramQ i k : ℚ) : ℝ))
        + a / Real.pi * (∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockX ℓ a i k) := by
    unfold blockB
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold quadForm
  rw [hcosh]
  have hFl : μlo * ‖pL‖ ^ 2 ≤ StabilityBand.farFloor 4 130 * ‖pL‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_le : (1 / Real.pi) * (a ^ 2 * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockX ℓ a i k)
      ≤ (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) 130, ⟪pL, cosLp a τ⟫ ^ 2
          * (Collapse.collapsedMultiplier 4 τ - StabilityBand.farFloor 4 130) := by
    rw [← hX]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  rw [hnorm] at hFl ⊢
  have key : lam * (a * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * ((gramQ i k : ℚ) : ℝ))
      + a * (∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockB ℓ a μlo lam i k)
      = 2 * (a * ∑ i : Fin nJ, d i * coshQ i (a / 2)) ^ 2
        + μlo * (a * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * ((gramQ i k : ℚ) : ℝ))
        + (1 / Real.pi) * (a ^ 2 * ∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockX ℓ a i k) := by
    rw [hsplit]
    field_simp
    ring
  have hpos : 0 ≤ a * (∑ i : Fin nJ, ∑ k : Fin nJ, d i * d k * blockB ℓ a μlo lam i k) :=
    mul_nonneg ha.le hB'
  linarith

end RH.LevelFour.KernelBlock
