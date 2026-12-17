-- MOVED from intake/raw/plans_2026-11-11/ym_positivity/WeilKernel.lean@b7e95cc6c (whole file, raw).
import Vendor.Whole.Nov11.YangmillsYm.Kolmogorov
import Theorems.Thm_RH_ConnectWeil_weilForm_eq_weilBilin
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all
import Theorems.Thm_RH_ZQSwitch_OneWindow_isWindow_combo
import Theorems.Thm_RH_ZQSwitch_OneWindow_crossAutocorr_comm_of_even
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The Weil kernel as a positive kernel, in the Yang–Mills submission's language

`YM.Analysis.NNKernel K` (OpenAI's Yang–Mills submission, `YM/Analysis/Nonnegative.lean`): every Gram matrix of `K`
is positive semidefinite. Its closure under limits (`NNKernel.closed`), products and `exp` is how that submission gets
reflection positivity at every lattice spacing and keeps it in the limit; `YM.Kernel.host`
(`YM/Hilbert/Kolmogorov.lean`) turns a positive kernel into a Hilbert space.

Here the Weil kernel `weilBilin x` on the windows of level `x`:
* `rh_iff_weilKernel`: RH holds iff at every level `x > 1` the Weil kernel is an `NNKernel`;
* `riemannHypothesis_of_weilKernel_limit`: RH holds if at every level the Weil kernel is the pointwise limit of
  positive kernels (the submission's pattern: positivity at every finite stage, kept in the limit);
* `weilGram_of_rh`, `weilGram_norm`: under RH, Kolmogorov's Hilbert space of windows at each level, with
  `‖v_g‖² = weilForm x g`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.YMPositivity

open Complex Matrix RH.Thesis RH.ConnectWeil
open scoped ComplexOrder

/-- The windows of level `x`. -/
abbrev Win (x : ℝ) : Type := {g : ℝ → ℝ // IsWindow x g}

/-- The Weil kernel at level `x` on windows, `(g, h) ↦ weilBilin x g h`, as a complex kernel. -/
def weilKernel (x : ℝ) (g h : Win x) : ℂ := ((weilBilin x g.1 h.1 : ℝ) : ℂ)

/-- `weilBilin` is symmetric on even functions. Proof path: the Weil kernel is Hermitian. -/
theorem weilBilin_comm {x : ℝ} {g h : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) (hh : ∀ w, h (-w) = h w) :
    weilBilin x g h = weilBilin x h g := by
  have ha : archBilin g h = archBilin h g := by
    unfold archBilin
    congr 1
    funext τ
    ring
  have hp : primeBilin x g h = primeBilin x h g := by
    unfold primeBilin
    simp only [RH.ZQSwitch.OneWindow.crossAutocorr_comm_of_even g h hg hh]
  unfold weilBilin
  rw [ha, hp]
  ring

/-- The Weil form on a real combination of windows is the Gram sum of the Weil kernel. Proof path: positivity of the
form on spans is positivity of the kernel. -/
theorem weilForm_combo_eq_sum {m : ℕ} {x : ℝ} (φ : Fin m → Win x) (a : Fin m → ℝ) :
    weilForm x (combo (fun i => (φ i).1) a) = ∑ i, ∑ j, a i * a j * weilBilin x (φ i).1 (φ j).1 := by
  rw [weilForm_combo_all (fun i => (φ i).2) x a]
  have hW : ∀ i j, weilBilin x (φ i).1 (φ j).1 =
      2 * poleMoment (φ i).1 * poleMoment (φ j).1 + RH.ConnectWeil.gram x (fun i => (φ i).1) i j := by
    intro i j
    simp only [weilBilin, RH.ConnectWeil.gram]
    ring
  simp only [sq, dotProduct, mulVec, poleVec]
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum, hW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Positivity of the Weil kernel at every level gives the stability hypothesis (the Weil form is nonnegative on every
window). Proof path: the `NNKernel` side implies RH. -/
theorem stability_of_nnKernel (h : ∀ x : ℝ, 1 < x → YM.Analysis.NNKernel (weilKernel x)) :
    StabilityHypothesis := by
  intro x hx g hg
  have hp := (h x hx).positivity (I := Unit) (fun _ => ⟨g, hg⟩) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, star_one, one_mul, mul_one, weilKernel,
    Complex.zero_le_real] at hp
  rw [weilForm_eq_weilBilin]
  exact hp

/-- If the Weil form is nonnegative on every window of level `x`, the Weil kernel at level `x` is an `NNKernel`.
Proof path: positivity at one level is positivity of the kernel at that level. -/
theorem nnKernel_of_level {x : ℝ} (h : ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) :
    YM.Analysis.NNKernel (weilKernel x) := by
  apply YM.Analysis.NNKernel.criterion
  · intro g g'
    simp only [weilKernel, Complex.star_def, Complex.conj_ofReal]
    rw [weilBilin_comm g'.2.even g.2.even]
  · intro m φ c
    let k : Fin m → Fin m → ℝ := fun i j => weilBilin x (φ i).1 (φ j).1
    have hsym : ∀ i j, k i j = k j i := fun i j => weilBilin_comm (φ i).2.even (φ j).2.even
    have hterm : ∀ i j, star (c i) * weilKernel x (φ i) (φ j) * c j =
        ((k i j * ((c i).re * (c j).re + (c i).im * (c j).im) : ℝ) : ℂ) +
          ((k i j * ((c i).re * (c j).im - (c i).im * (c j).re) : ℝ) : ℂ) * I := by
      intro i j
      apply Complex.ext <;> simp [weilKernel, k, Complex.mul_re, Complex.mul_im] <;> ring
    have hanti : ∑ i, ∑ j, k i j * ((c i).re * (c j).im - (c i).im * (c j).re) = 0 := by
      have hs : ∑ i, ∑ j, k i j * ((c i).im * (c j).re) = ∑ i, ∑ j, k i j * ((c i).re * (c j).im) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsym]
        ring
      simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]
    have hQ : ∀ v : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * k i j := fun v => by
      rw [← weilForm_combo_eq_sum φ v]
      exact h _ (RH.ZQSwitch.OneWindow.isWindow_combo (fun i => (φ i).2) v)
    have hsum : ∑ i, ∑ j, star (c i) * weilKernel x (φ i) (φ j) * c j =
        ((∑ i, ∑ j, (c i).re * (c j).re * k i j + ∑ i, ∑ j, (c i).im * (c j).im * k i j : ℝ) : ℂ) := by
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hanti, Complex.ofReal_zero,
        zero_mul, add_zero]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum, Complex.zero_le_real]
    exact add_nonneg (hQ fun i => (c i).re) (hQ fun i => (c i).im)

/-- Under the stability hypothesis the Weil kernel at every level is an `NNKernel`. Proof path: RH implies the
`NNKernel` side. -/
theorem nnKernel_of_stability (h : StabilityHypothesis) {x : ℝ} (hx : 1 < x) :
    YM.Analysis.NNKernel (weilKernel x) :=
  nnKernel_of_level (h x hx)

/-- **RH ⇔ the Weil kernel is a positive kernel at every level.** Proof path: Weil's criterion in the language of
the Yang–Mills submission's positivity calculus. -/
theorem rh_iff_weilKernel :
    _root_.RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → YM.Analysis.NNKernel (weilKernel x) := by
  constructor
  · intro hRH x hx
    exact nnKernel_of_stability (TheSwing.stability_iff_rh.mpr (RH.Hub.mathlibRH_imp_thesisRH hRH)) hx
  · intro h
    exact RH.riemann_hypothesis_of_zeta_ne_zero
      (RH.Window.leaf_of_thesisRH (TheSwing.stability_iff_rh.mp (stability_of_nnKernel h)))

/-- **Positive at every finite stage, kept in the limit.** If at every level `x > 1` the Weil kernel is the pointwise
limit of positive kernels, RH holds. Proof path: the Yang–Mills submission's route to reflection positivity
(`NNKernel.closed`), as a door; its open input is the family of positive kernels. -/
theorem riemannHypothesis_of_weilKernel_limit (k : (x : ℝ) → ℕ → Win x → Win x → ℂ)
    (hk : ∀ x : ℝ, 1 < x → ∀ n, YM.Analysis.NNKernel (k x n))
    (hlim : ∀ x : ℝ, 1 < x → ∀ g h : Win x,
      Filter.Tendsto (fun n => k x n g h) Filter.atTop (nhds (weilKernel x g h))) :
    _root_.RiemannHypothesis :=
  rh_iff_weilKernel.mpr fun x hx => YM.Analysis.NNKernel.closed (k x) (hk x hx) (hlim x hx)

/-- Under RH, Kolmogorov's construction gives at every level a Hilbert space of windows realising the Weil kernel.
Proof path: the Hilbert space the Hilbert-space doors ask for, one level at a time. -/
theorem weilGram_of_rh (hRH : _root_.RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    Nonempty (YM.Kernel.Gram (weilKernel x)) :=
  YM.Kernel.host (rh_iff_weilKernel.mp hRH x hx)

/-- In that Hilbert space, `‖v_g‖² = weilForm x g`. Proof path: the realisation of the Weil form as a norm. -/
theorem weilGram_norm {x : ℝ} (S : YM.Kernel.Gram (weilKernel x)) (g : Win x) :
    ‖S.plant g‖ ^ 2 = weilForm x g.1 := by
  rw [weilForm_eq_weilBilin, @norm_sq_eq_re_inner ℂ, S.measure g g]
  simp [weilKernel]

/-! ### The proved levels -/

/-- **The Weil kernel is a positive kernel at every level `1 < x ≤ 7/2`**, unconditionally, from the sealed level-three
theorem `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`. Proof path: the finite stages that are proved,
in the positivity calculus of the Yang–Mills submission. -/
theorem weilKernel_nnKernel_le_seven_halves {x : ℝ} (hx : 1 < x) (hx' : x ≤ 7 / 2) :
    YM.Analysis.NNKernel (weilKernel x) :=
  nnKernel_of_level fun g hg => RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves hx hx' g hg

/-- At every level `1 < x ≤ 7/2` there is a Hilbert space of windows realising the Weil kernel (Kolmogorov),
unconditionally. Proof path: the Hilbert space of the proved levels. -/
theorem weilGram_le_seven_halves {x : ℝ} (hx : 1 < x) (hx' : x ≤ 7 / 2) :
    Nonempty (YM.Kernel.Gram (weilKernel x)) :=
  YM.Kernel.host (weilKernel_nnKernel_le_seven_halves hx hx')

/-- **RH ⇔ the Weil kernel is a positive kernel at every level above `7/2`.** Proof path: the open input in the
positivity calculus, with the proved levels removed. -/
theorem rh_iff_weilKernel_gt_seven_halves :
    _root_.RiemannHypothesis ↔ ∀ x : ℝ, 7 / 2 < x → YM.Analysis.NNKernel (weilKernel x) := by
  constructor
  · intro hRH x hx
    exact rh_iff_weilKernel.mp hRH x (by linarith)
  · intro h
    refine rh_iff_weilKernel.mpr fun x hx => ?_
    by_cases hx' : x ≤ 7 / 2
    · exact weilKernel_nnKernel_le_seven_halves hx hx'
    · exact h x (lt_of_not_ge hx')

/-! ### The bridge -/

/-- The Gram kernel `(x, y) ↦ ⟨v x, v y⟩` of any family of vectors in a complex inner product space is a positive
kernel. Proof path: the positivity of every Hilbert-space realisation (Brandt modules, gauge-field Hilbert spaces) is
automatic. -/
theorem gram_nnKernel {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : X → E) :
    YM.Analysis.NNKernel fun x y => inner ℂ (v x) (v y) := fun _ f =>
  Matrix.posSemidef_gram (𝕜 := ℂ) (v ∘ f)

/-- **The bridge door.** If at every level `x > 7/2` the Gram kernels of a sequence of Hilbert-space realisations
`V x n` of the windows converge pointwise to the Weil kernel, RH holds. Proof path: the positive side (any
realisation, positive by `gram_nnKernel`) joined to the Weil side by the one remaining input, the convergence. -/
theorem rh_of_realisations (E : ℝ → ℕ → Type) [∀ x n, NormedAddCommGroup (E x n)]
    [∀ x n, InnerProductSpace ℂ (E x n)] (V : ∀ (x : ℝ) (n : ℕ), Win x → E x n)
    (hlim : ∀ x : ℝ, 7 / 2 < x → ∀ g h : Win x,
      Filter.Tendsto (fun n => inner ℂ (V x n g) (V x n h)) Filter.atTop (nhds (weilKernel x g h))) :
    _root_.RiemannHypothesis :=
  rh_iff_weilKernel_gt_seven_halves.mpr fun x hx =>
    YM.Analysis.NNKernel.closed (fun n g h => inner ℂ (V x n g) (V x n h)) (fun n => gram_nnKernel (V x n))
      (hlim x hx)

/-- **The Brandt bridge door.** Brandt levels `B n` and maps `V x n` of the windows into their modules whose Eichler
Gram kernels `(B n).ip (V x n g) (V x n h)` converge to the Weil kernel at every level `x > 7/2` give RH. Proof path:
the Brandt side's automatic positivity (the Eichler inner product) on the bridge door. -/
theorem rh_of_brandt_realisations (p : ℕ → ℕ) (B : ∀ n, RH.BrandtTower (p n))
    (V : ∀ (x : ℝ) (n : ℕ), Win x → Fin (B n).H → ℂ)
    (hlim : ∀ x : ℝ, 7 / 2 < x → ∀ g h : Win x,
      Filter.Tendsto (fun n => (B n).ip (V x n g) (V x n h)) Filter.atTop (nhds (weilKernel x g h))) :
    _root_.RiemannHypothesis := by
  refine rh_of_realisations (fun _ n => EuclideanSpace ℂ (Fin (B n).H)) (fun x n g => (B n).toE (V x n g))
    fun x hx g h => ?_
  simpa only [RH.BrandtTower.ip_eq_inner] using hlim x hx g h

/-- **The bridge hypothesis is RH.** RH holds iff at every level `x > 7/2` there is a Hilbert space of windows
realising the Weil kernel (`YM.Kernel.Gram`). Proof path: the convergence the bridge door asks for is exactly as strong
as RH (under RH a constant sequence of realisations satisfies it). -/
theorem rh_iff_gram_gt_seven_halves :
    _root_.RiemannHypothesis ↔ ∀ x : ℝ, 7 / 2 < x → Nonempty (YM.Kernel.Gram (weilKernel x)) := by
  constructor
  · intro hRH x hx
    exact weilGram_of_rh hRH (by linarith)
  · intro h
    refine rh_iff_weilKernel_gt_seven_halves.mpr fun x hx => ?_
    obtain ⟨S⟩ := h x hx
    have hK : weilKernel x = fun g h => inner ℂ (S.plant g) (S.plant h) := by
      funext g h
      exact (S.measure g h).symm
    rw [hK]
    exact gram_nnKernel S.plant

end RH.YMPositivity

#print axioms RH.YMPositivity.weilBilin_comm
#print axioms RH.YMPositivity.weilForm_combo_eq_sum
#print axioms RH.YMPositivity.stability_of_nnKernel
#print axioms RH.YMPositivity.nnKernel_of_level
#print axioms RH.YMPositivity.nnKernel_of_stability
#print axioms RH.YMPositivity.rh_iff_weilKernel
#print axioms RH.YMPositivity.riemannHypothesis_of_weilKernel_limit
#print axioms RH.YMPositivity.weilGram_of_rh
#print axioms RH.YMPositivity.weilGram_norm
#print axioms RH.YMPositivity.weilKernel_nnKernel_le_seven_halves
#print axioms RH.YMPositivity.weilGram_le_seven_halves
#print axioms RH.YMPositivity.rh_iff_weilKernel_gt_seven_halves
#print axioms RH.YMPositivity.gram_nnKernel
#print axioms RH.YMPositivity.rh_of_realisations
#print axioms RH.YMPositivity.rh_of_brandt_realisations
#print axioms RH.YMPositivity.rh_iff_gram_gt_seven_halves
