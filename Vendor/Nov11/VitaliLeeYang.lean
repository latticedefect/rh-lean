-- VENDORED from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang): the module laid out at Gate A as Plans.Nov11.VitaliLeeYang, minus the
-- declarations frozen in ['Def_U63_VitaliLeeYang'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_ConnectLeeYang_rh_of_realRooted_polynomials
import Theorems.Thm_RH_ConnectLeeYang_rh_of_deBruijn_sequence
import Theorems.Thm_RH_ConnectLeeYang_rh_of_leeYang_approximants
import Theorems.Thm_RH_ConnectLeeYang_rh_of_siteProd_approximants
import Theorems.Thm_RH_ConnectLeeYang_siteProd_differentiable
import Theorems.Thm_RH_ConnectLeeYang_leaf_of_leeYang_stages
import Theorems.Thm_RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages
import Theorems.Thm_RH_LeeYangHurwitz_stage_differentiableOn
import Theorems.Thm_RH_ConnectRuelle_rh_of_leeYang_ising_approximants
import Theorems.Thm_RH_ConnectRuelle_rh_of_leeYang_ising_diagonal
import Theorems.Thm_RH_ConnectRuelle_wZ_differentiable
import Theorems.Thm_RH_ConnectRuelle_rh_of_primon_stages
import Theorems.Thm_RH_ConnectRuelle_primonZ_differentiable
import Theorems.Thm_RH_ConnectRuelle_rh_of_xiIsLeeYangLimit
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Definitions.Def_U63_VitaliLeeYang

-- Lines from `-- BEGIN VERBATIM` to `-- END VERBATIM` are lines 3–90 of yang-mills-group/YM @ 55ba9fc36293,
-- `submissions/openai-20261028/submission/YM/EveryPhase/Vitali.lean` (Apache-2.0; copy in
-- `intake/raw/yangmills_ym/`), byte for byte; its two import lines are the first two imports below.
-- Everything after `-- END VERBATIM` is rh-lean's own.
-- BEGIN VERBATIM
/-!
Normal families argument on one-complex-parameter slices. Works for general
convergence filters (e.g. boundary limits as well as character dependence).
-/
set_option autoImplicit false
noncomputable section
namespace YM.EveryPhase
open Function Set Filter Metric
open scoped Topology

variable {α : Type*} {L : Filter α} {F : α → ℂ → ℂ} {U : Set ℂ} {x y : ℂ}




theorem nearby_vendored (h : IsOpen U) (he : ∀ᶠ a in L, DifferentiableOn ℂ (F a) U) (hx : x∈U)
    (hh : boundedHere F L x) : ∃ D : ℝ, 0<D ∧ ∃ T ∈ 𝓝 x, T ⊆ U ∧
    ∀ᶠ a in L, ∀ y ∈ T, dist (F a y) (F a x) ≤ D * dist y x := by
  obtain ⟨r,hr,A,hA⟩ := hh
  obtain ⟨s,hs,hU⟩ := Metric.mem_nhds_iff.mp (h.mem_nhds hx)
  let t := (min r s)/2
  have ht : 0<t := by unfold t; exact div_pos (lt_min hr hs) (by norm_num)
  let C := max 1 (A/t)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp : ball x (t+t) ⊆ ball x r ∩ U := by
    have he : t+t=min r s := by unfold t; ring
    rw [he]; exact subset_inter (ball_subset_ball (min_le_left ..)) ((ball_subset_ball (min_le_right ..)).trans hU)
  have hk : ball x t ⊆ U := (ball_subset_ball (x:=x) (show t≤t+t by linarith)).trans (hp.trans inter_subset_right)
  refine ⟨C,hC,ball x t,ball_mem_nhds x ht,hk,?_⟩
  filter_upwards [he,hA] with a ha hb y hy
  have hw (z : ℂ) (hz : z∈ball x t) : ‖fderiv ℂ (F a) z‖ ≤ C := by
    have hm : closedBall z t ⊆ ball x r ∩ U := by
      intro w hw
      exact hp (mem_ball.mpr (lt_of_le_of_lt (dist_triangle w z x) (add_lt_add_of_le_of_lt hw hz)))
    rw [← norm_deriv_eq_norm_fderiv, ← Complex.cderiv_eq_deriv h ha ht (hm.trans inter_subset_right)]
    exact (Complex.norm_cderiv_le ht fun w hw => hb w (hm (sphere_subset_closedBall hw)).1).trans (le_max_right ..)
  simp only [dist_eq_norm]
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ha.differentiableAt (h.mem_nhds (hk hz))) hw (mem_ball_self ht) hy

lemma equi_on_vendored [L.NeBot] {g : ℂ → ℂ} (h : IsOpen U)
    (he : ∀ᶠ a in L, DifferentiableOn ℂ (F a) U)
    (hb : ∀ x∈U, boundedHere F L x) (hg : ∀ x∈U, Tendsto (fun a => F a x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hp x hx
  obtain ⟨C,hC,T,hT,ht,hh⟩ := nearby_vendored h he hx (hb x hx)
  let r := ε / 4 / C
  have hr : 0<r := by unfold r; positivity
  let S := ball x r ∩ T
  refine ⟨S,nhdsWithin_le_nhds (inter_mem (ball_mem_nhds x hr) hT), ?_⟩
  filter_upwards [hh,Metric.tendsto_nhds.mp (hg x hx) (ε/4) (by positivity)] with a ha hy
  intro y (hq : y∈ball x r∩T)
  have hh' : C*dist y x < ε/4 := by
    rw [mul_comm]; exact (lt_div_iff₀ hC).mp hq.1
  have hv : dist (g y) (g x) ≤ C*dist y x := le_of_tendsto ((hg _ (ht hq.2)).dist (hg x hx))
    (hh.mono fun a ha => ha y hq.2)
  have hw := ha y hq.2
  have h₁ := dist_triangle (g y) (g x) (F a x)
  have h₂ := dist_triangle (g y) (F a x) (F a y)
  rw [dist_comm] at hy hw
  linarith

theorem propagate_limit_vendored {f : ℂ → ℂ} (h : IsOpen U) (hp : IsPreconnected U)
    (he : ∀ᶠ a in L, DifferentiableOn ℂ (F a) U) (hu : DifferentiableOn ℂ f U)
    (hb : ∀ x∈U, boundedHere F L x) (hx : x∈U)
    (hf : ∃ᶠ z in 𝓝[≠] x, z∈U ∧ Tendsto (fun a => F a z) L (𝓝 (f z))) (hy : y∈U) :
    Tendsto (fun a => F a y) L (𝓝 (f y)) := by
  apply (Filter.tendsto_iff_ultrafilter ..).mpr
  intro l hl
  have hm (z : ℂ) (hz : z∈U) : boundedHere F l z := by
    obtain ⟨r,hr,C,hC⟩ := hb z hz
    exact ⟨r,hr,C,hC.filter_mono hl⟩
  choose g hg using (show ∀ z : ℂ, ∃ u : ℂ, z∈U → Tendsto (fun a => F a z) l (𝓝 u) from by
    intro z; by_cases H : z∈U
    · obtain ⟨r,hr,C,hC⟩ := hm z H
      have HH : closedBall (0:ℂ) C ∈ l.map (fun a => F a z) := by
        exact hC.mono (fun a ha => mem_closedBall.mpr (by simpa using ha z (mem_ball_self hr)))
      obtain ⟨w, -, hW⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' _ HH
      exact ⟨w,fun _ => hW⟩
    exact ⟨0,fun h => (H h).elim⟩)
  have hD := he.filter_mono hl
  have hg' : AnalyticOnNhd ℂ g U := ((equi_on_vendored h hD hm hg).differentiableOn hD h).analyticOnNhd h
  have hG := hg'.eqOn_of_preconnected_of_frequently_eq (hu.analyticOnNhd h) hp hx (hf.mono
    (fun z hh => tendsto_nhds_unique (hg z hh.1) (hh.2.mono_left hl)))
  rw [← hG hy]; exact hg y hy
end YM.EveryPhase
-- END VERBATIM

/-!
# Vitali's theorem on the Lee–Yang doors

Every Lee–Yang door asks for locally uniform convergence of its approximants to `Ξ` on `ℂ`, or to an `L` on
`Re s > ½`. Vitali's theorem (`YM.EveryPhase.propagate_limit` with `YM.EveryPhase.equi_on`) splits that hypothesis
into two: a local bound on the approximants at every point of the region, and convergence on one real segment inside
it. Each door below is a sealed Lee–Yang door with its convergence hypothesis replaced by these two.
-/

namespace RH.VitaliLeeYang

open Complex Filter Topology Metric Set
open RH.ConnectLeeYang (xiLine)

/-- Vitali's theorem on an open preconnected `U`: holomorphic approximants, locally bounded at every point of `U`,
converging to a holomorphic `f` on a set accumulating at a point of `U`, converge to `f` locally uniformly on `U`.
Proof path: the general form behind every door below. -/
theorem tendstoLocallyUniformlyOn_of_vitali_vendored {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hpc : IsPreconnected U)
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    (hfreq : ∃ᶠ z in 𝓝[≠] x₀, z ∈ U ∧ Tendsto (fun k => F k z) atTop (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f atTop U :=
  YM.EveryPhase.equi_on_vendored hU (Eventually.of_forall hF) hbd
    (fun _ hy => YM.EveryPhase.propagate_limit_vendored hU hpc (Eventually.of_forall hF) hf hbd hx₀ hfreq hy)

/-- The real points of `(a, b)` accumulate at the midpoint: a property of every real point of the segment holds
frequently near `(a + b)/2`, punctured. Proof path: lets the doors take convergence on a segment of the line. -/
theorem frequently_segment_vendored {a b : ℝ} (hab : a < b) {P : ℂ → Prop} (hP : ∀ t ∈ Ioo a b, P (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (((a + b) / 2 : ℝ) : ℂ), P z := by
  have hδ : 0 < (b - a) / 4 := by linarith
  let u : ℕ → ℝ := fun n => (a + b) / 2 + (b - a) / 4 * (1 / ((n : ℝ) + 1))
  have hpos : ∀ n : ℕ, 0 < (b - a) / 4 * (1 / ((n : ℝ) + 1)) := fun n => mul_pos hδ (by positivity)
  have hle : ∀ n : ℕ, (b - a) / 4 * (1 / ((n : ℝ) + 1)) ≤ (b - a) / 4 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hlim : Tendsto u atTop (𝓝 ((a + b) / 2)) := by
    have h := (tendsto_const_nhds (x := (a + b) / 2)).add
      ((tendsto_const_nhds (x := (b - a) / 4)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [mul_zero, add_zero] at h
    exact h
  have hu : Tendsto (fun n => ((u n : ℝ) : ℂ)) atTop (𝓝[≠] (((a + b) / 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto _).comp hlim, ?_⟩
    refine Eventually.of_forall fun n h => ?_
    have h' : u n = (a + b) / 2 := Complex.ofReal_injective h
    have := hpos n
    simp only [u] at h'
    linarith
  refine hu.frequently (Frequently.of_forall fun n => hP (u n) ⟨?_, ?_⟩)
  · have := hpos n
    simp only [u]
    linarith
  · have := hle n
    simp only [u]
    linarith

/-- Vitali on an open preconnected `U` containing the closed real segment `[a, b]`: local bounds on `U` and
convergence on `(a, b)` give locally uniform convergence on `U`. Proof path: the half-plane doors. -/
theorem tendstoLocallyUniformlyOn_of_segment_vendored {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hpc : IsPreconnected U)
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hf : DifferentiableOn ℂ f U)
    (hbd : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {a b : ℝ} (hab : a < b) (hsegU : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformlyOn F f atTop U :=
  tendstoLocallyUniformlyOn_of_vitali_vendored hU hpc hF hf hbd (hsegU _ ⟨by linarith, by linarith⟩)
    (frequently_segment_vendored hab fun t ht => ⟨hsegU t (Ioo_subset_Icc_self ht), hseg t ht⟩)

/-- Vitali on `ℂ`: entire approximants, locally bounded at every point, converging on a real segment `(a, b)` to an
entire `f`, converge to `f` locally uniformly on `ℂ`. Proof path: the doors whose limit is `Ξ`. -/
theorem tendstoLocallyUniformly_of_segment_vendored {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, Differentiable ℂ (F k)) (hf : Differentiable ℂ f)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformly F f atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  exact tendstoLocallyUniformlyOn_of_segment_vendored isOpen_univ isPreconnected_univ
    (fun k => (hF k).differentiableOn) hf.differentiableOn (fun x _ => hbd x) hab
    (fun _ _ => mem_univ _) hseg

/-- Vitali on `Re s > ½`: approximants holomorphic there, locally bounded at every point of it, converging to a
holomorphic `f` on a real segment `(a, b)` with `½ < a`, converge to `f` locally uniformly on `Re s > ½`.
Proof path: the doors whose limit is an `L` on the half-plane. -/
theorem tendstoLocallyUniformlyOn_halfPlane_of_segment_vendored {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hf : DifferentiableOn ℂ f {s : ℂ | 1 / 2 < s.re})
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re},
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖F k z‖ ≤ C)
    {a b : ℝ} (ha : 1 / 2 < a) (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformlyOn F f atTop {s : ℂ | 1 / 2 < s.re} :=
  tendstoLocallyUniformlyOn_of_segment_vendored (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hF hf hbd hab
    (fun t ht => by show (1 / 2 : ℝ) < (t : ℂ).re; rw [ofReal_re]; linarith [ht.1]) hseg

/-- `Ξ(t) = ξ(½ + i t)` is entire. Proof path: the limit of every whole-plane door is `Ξ` or a multiple of it. -/
theorem xiLine_differentiable : Differentiable ℂ xiLine := by
  unfold xiLine
  exact RH.Thesis.Xi.xi_differentiable.comp (by fun_prop)

/-! ## The whole-plane doors (limit `Ξ`) -/

/-- Polynomials with only real zeros, locally bounded at every point of `ℂ`, converging to `Ξ` on a real segment,
give RH. Proof path: `RH.ConnectLeeYang.rh_of_realRooted_polynomials` with its convergence hypothesis from Vitali. -/
theorem rh_of_realRooted_polynomials_vitali_vendored (p : ℕ → Polynomial ℂ)
    (hroots : ∀ k z, (p k).eval z = 0 → z.im = 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖(p k).eval z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => (p k).eval (t : ℂ)) atTop (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.rh_of_realRooted_polynomials p hroots
    (tendstoLocallyUniformly_of_segment_vendored (F := fun k z => (p k).eval z)
      (fun k => (p k).differentiable) xiLine_differentiable hbd hab hseg)

/-- Entire functions `H (t k)` with only real zeros, locally bounded at every point, converging to `c Ξ` (`c ≠ 0`) on
a real segment, give RH. Proof path: `RH.ConnectLeeYang.rh_of_deBruijn_sequence` with its convergence from Vitali. -/
theorem rh_of_deBruijn_sequence_vitali_vendored (H : ℝ → ℂ → ℂ) (t : ℕ → ℝ) (c : ℂ) (hc : c ≠ 0)
    (hd : ∀ x, Differentiable ℂ (H x)) (hreal : ∀ k z, H (t k) z = 0 → z.im = 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r, ‖H (t k) z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ τ ∈ Ioo a b, Tendsto (fun k => H (t k) τ) atTop (𝓝 (c * xiLine τ))) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.rh_of_deBruijn_sequence H t c hc hd hreal
    (tendstoLocallyUniformly_of_segment_vendored (F := fun k z => H (t k) z) (f := fun z => c * xiLine z)
      (fun k => hd (t k)) (xiLine_differentiable.const_mul c) hbd hab hseg)

/-- Lee–Yang approximants `c k · P k (e^{i σ_k t})` (`P k` zero-free in the open unit disc, zeros closed under
`z ↦ 1/z̄`), locally bounded at every point, converging to `Ξ` on a real segment, give RH.
Proof path: `RH.ConnectLeeYang.rh_of_leeYang_approximants` with its convergence from Vitali. -/
theorem rh_of_leeYang_approximants_vitali_vendored (P : ℕ → ℂ → ℂ) (hPd : ∀ k, Differentiable ℂ (P k))
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hLY : ∀ k z, ‖z‖ < 1 → P k z ≠ 0)
    (hSI : ∀ k z, z ≠ 0 → P k z = 0 → P k ((starRingEnd ℂ z)⁻¹) = 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖c k * P k (Complex.exp (I * (σ k : ℂ) * z))‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => c k * P k (Complex.exp (I * (σ k : ℂ) * t))) atTop
      (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.rh_of_leeYang_approximants P hPd c σ hσ hc hLY hSI
    (tendstoLocallyUniformly_of_segment_vendored (F := fun k t => c k * P k (Complex.exp (I * (σ k : ℂ) * t)))
      (fun k => by have := hPd k; fun_prop) xiLine_differentiable hbd hab hseg)

/-- Site products `C k · ∏_{i ∈ F k} (1 − c_{k,i} z + z²)` at `z = e^{i σ_k t}` (`c_{k,i}² ≤ 4`), locally bounded at
every point, converging to `Ξ` on a real segment, give RH.
Proof path: `RH.ConnectLeeYang.rh_of_siteProd_approximants` with its convergence from Vitali. -/
theorem rh_of_siteProd_approximants_vitali_vendored (F : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ k, ∀ i ∈ F k, c k i ^ 2 ≤ 4) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ)
    (hC : ∀ k, C k ≠ 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖C k * RH.ConnectLeeYang.siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * z))‖ ≤ D)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto
      (fun k => C k * RH.ConnectLeeYang.siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * t))) atTop
      (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.rh_of_siteProd_approximants F c hc σ hσ C hC
    (tendstoLocallyUniformly_of_segment_vendored
      (F := fun k t => C k * RH.ConnectLeeYang.siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * t)))
      (fun k => by have := RH.ConnectLeeYang.siteProd_differentiable (F k) (c k); fun_prop)
      xiLine_differentiable hbd hab hseg)

/-- Normalised ferromagnet partition functions `wZ`, locally bounded at every point, converging to `Ξ` on a real
segment, give `XiIsLeeYangLimit`. Proof path: the Lee–Yang route's open input, with its convergence from Vitali. -/
theorem xiIsLeeYangLimit_of_vitali_vendored
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ)
    (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hω : ∀ k i, 0 < ω k i) (hc : ∀ k, c k ≠ 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (ω k) (c k) z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t)
      atTop (𝓝 (xiLine t))) :
    RH.ConnectRuelle.XiIsLeeYangLimit :=
  ⟨n, J, β, σ, ω, c, hβ, hJnn, hJsymm, hσ, hω, hc,
    tendstoLocallyUniformly_of_segment_vendored (F := fun k t => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t)
      (fun _ => RH.ConnectRuelle.wZ_differentiable _ _ _ _ _ _) xiLine_differentiable hbd hab hseg⟩

/-- The same data give RH. Proof path: `RH.ConnectRuelle.rh_of_leeYang_ising_approximants` with its convergence
from Vitali. -/
theorem rh_of_leeYang_ising_approximants_vitali_vendored
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ)
    (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hω : ∀ k i, 0 < ω k i) (hc : ∀ k, c k ≠ 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (ω k) (c k) z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t)
      atTop (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.ConnectRuelle.rh_of_leeYang_ising_approximants n J β σ ω c hβ hJnn hJsymm hσ hω hc
    (tendstoLocallyUniformly_of_segment_vendored (F := fun k t => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t)
      (fun _ => RH.ConnectRuelle.wZ_differentiable _ _ _ _ _ _) xiLine_differentiable hbd hab hseg)

/-- Diagonal ferromagnets (`ω = 1`), locally bounded at every point, converging to `Ξ` on a real segment, give RH.
Proof path: `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` with its convergence from Vitali. -/
theorem rh_of_leeYang_ising_diagonal_vitali_vendored
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (c : ℕ → ℂ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hbd : ∀ x, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) z‖ ≤ C)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto (fun k => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) t)
      atTop (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.ConnectRuelle.rh_of_leeYang_ising_diagonal n J β σ c hβ hJnn hJsymm hσ hc
    (tendstoLocallyUniformly_of_segment_vendored
      (F := fun k t => RH.ConnectRuelle.wZ (n k) (J k) (β k) (σ k) (fun _ => 1) (c k) t)
      (fun _ => RH.ConnectRuelle.wZ_differentiable _ _ _ _ _ _) xiLine_differentiable hbd hab hseg)

/-! ## The half-plane doors (limit `L` on `Re s > ½`) -/

/-- Lee–Yang stages `∏_{p < N} (heckePoly (a p) p s)⁻¹` (`a p² ≤ 4p`), locally bounded at every point of `Re s > ½`,
converging on a real segment `(u, v)`, `½ < u`, to an analytic `L` with `L 2 ≠ 0` vanishing at the zeros of `ζ`
there, give RH. Proof path: `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages` with its convergence from Vitali. -/
theorem riemannHypothesis_of_leeYang_stages_vitali_vendored (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ N in atTop, ∀ z ∈ ball x r,
      ‖RH.LeeYangHurwitz.stage a N z‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto (fun N => RH.LeeYangHurwitz.stage a N t) atTop (𝓝 (L t))) :
    RiemannHypothesis :=
  RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages a ha L hL hL2 hLζ
    (tendstoLocallyUniformlyOn_halfPlane_of_segment_vendored (RH.LeeYangHurwitz.stage_differentiableOn a ha)
      hL.differentiableOn hbd hu huv hseg)

/-- The same data give the leaf. Proof path: `RH.ConnectLeeYang.leaf_of_leeYang_stages` with its convergence from
Vitali. -/
theorem leaf_of_leeYang_stages_vitali_vendored (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ N in atTop, ∀ z ∈ ball x r,
      ‖RH.LeeYangHurwitz.stage a N z‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto (fun N => RH.LeeYangHurwitz.stage a N t) atTop (𝓝 (L t))) :
    RH.Hub.Leaf :=
  RH.ConnectLeeYang.leaf_of_leeYang_stages a ha L hL hL2 hLζ
    (tendstoLocallyUniformlyOn_halfPlane_of_segment_vendored (RH.LeeYangHurwitz.stage_differentiableOn a ha)
      hL.differentiableOn hbd hu huv hseg)

/-- Primon ferromagnet partition functions (fugacities `p_i^{½ − s}`, `p_i > 1`), locally bounded at every point of
`Re s > ½`, converging on a real segment `(u, v)`, `½ < u`, to an analytic `L` with `L 2 ≠ 0` vanishing at the zeros
of `ζ` there, give RH. Proof path: `RH.ConnectRuelle.rh_of_primon_stages` with its convergence from Vitali. -/
theorem rh_of_primon_stages_vitali_vendored (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (p : ∀ k, Fin (n k) → ℝ)
    (hβ : ∀ k, 0 < β k) (hJnn : ∀ k i j, 0 ≤ J k i j) (hJsymm : ∀ k i j, J k i j = J k j i)
    (hp : ∀ k i, 1 < p k i)
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖RH.Ruelle.PrimonFerromagnet.primonZ (n k) (J k) (β k) (p k) z‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v,
      Tendsto (fun k => RH.Ruelle.PrimonFerromagnet.primonZ (n k) (J k) (β k) (p k) t) atTop (𝓝 (L t))) :
    RiemannHypothesis :=
  RH.ConnectRuelle.rh_of_primon_stages L hL hL2 hLζ n J β p hβ hJnn hJsymm hp
    (tendstoLocallyUniformlyOn_halfPlane_of_segment_vendored
      (F := fun k s => RH.Ruelle.PrimonFerromagnet.primonZ (n k) (J k) (β k) (p k) s)
      (fun k => (RH.ConnectRuelle.primonZ_differentiable _ _ _ _
        fun i => lt_trans zero_lt_one (hp k i)).differentiableOn)
      hL.differentiableOn hbd hu huv hseg)

/-- Zero-free holomorphic `F k` on `Re s > ½`, locally bounded at every point of it, converging on a real segment
`(u, v)`, `½ < u`, to an analytic `L` with `L 2 ≠ 0` vanishing at the zeros of `ζ` there, give RH.
Proof path: `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` with its convergence from Vitali. -/
theorem riemannHypothesis_of_zeroFree_limit_vitali_vendored (L : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ) (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hbd : ∀ x ∈ {s : ℂ | 1 / 2 < s.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x r,
      ‖F k z‖ ≤ C)
    {u v : ℝ} (hu : 1 / 2 < u) (huv : u < v)
    (hseg : ∀ t ∈ Ioo u v, Tendsto (fun k => F k t) atTop (𝓝 (L t))) :
    RiemannHypothesis :=
  RH.Hurwitz.riemannHypothesis_of_zeroFree_limit L hL hL2 hLζ F hF hFne
    (tendstoLocallyUniformlyOn_halfPlane_of_segment_vendored hF hL.differentiableOn hbd hu huv hseg)

end RH.VitaliLeeYang

#print axioms RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_vitali_vendored
#print axioms RH.VitaliLeeYang.frequently_segment_vendored
#print axioms RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment_vendored
#print axioms RH.VitaliLeeYang.tendstoLocallyUniformly_of_segment_vendored
#print axioms RH.VitaliLeeYang.tendstoLocallyUniformlyOn_halfPlane_of_segment_vendored
#print axioms RH.VitaliLeeYang.xiLine_differentiable
#print axioms RH.VitaliLeeYang.rh_of_realRooted_polynomials_vitali_vendored
#print axioms RH.VitaliLeeYang.rh_of_deBruijn_sequence_vitali_vendored
#print axioms RH.VitaliLeeYang.rh_of_leeYang_approximants_vitali_vendored
#print axioms RH.VitaliLeeYang.rh_of_siteProd_approximants_vitali_vendored
#print axioms RH.VitaliLeeYang.xiIsLeeYangLimit_of_vitali_vendored
#print axioms RH.VitaliLeeYang.rh_of_leeYang_ising_approximants_vitali_vendored
#print axioms RH.VitaliLeeYang.rh_of_leeYang_ising_diagonal_vitali_vendored
#print axioms RH.VitaliLeeYang.riemannHypothesis_of_leeYang_stages_vitali_vendored
#print axioms RH.VitaliLeeYang.leaf_of_leeYang_stages_vitali_vendored
#print axioms RH.VitaliLeeYang.rh_of_primon_stages_vitali_vendored
#print axioms RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali_vendored
