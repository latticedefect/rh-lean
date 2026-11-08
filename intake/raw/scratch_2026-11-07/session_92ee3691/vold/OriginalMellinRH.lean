-- VENDORED from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go): the module laid out at Gate A as Plans.Nov01.OriginalMellinRH, minus the
-- declarations frozen in ['Def_RH_DoorsMisc_OriginalMellinRH'], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH

/-
PORTED by copy-and-fix from Seth Schultz's `formal/modern/OriginalMellinRH.lean`
(seth-schultz/lattice-collab, branch seth-gh-2026-10-31, commit b243683b).
Author: Seth Schultz. Original: Lean v4.28, `import Mathlib` only, no placeholders or added axioms.
Port: Lean v4.33.1 / Mathlib 0df444a3. Statements and proofs verbatim except the
v4.28 -> v4.33.1 drift fixes listed in NOTES_MELLIN.md; namespace `Generations`
renamed to `RH.Collab.Mellin`. See NOTES_MELLIN.md beside this file.
-/
/-!
# Mellin continuation: twisted prime sums and the zeros of ζ

The bridge from a bound on prime sums at one height to Mathlib's `RiemannHypothesis`.

* `zetaReg s = (s - 1) ζ(s)` (value `1` at `s = 1`) is entire; `zetaSing = ζ(s) - 1/(s-1)` is entire.
* `deriv_zetaReg_vendored`: on `Re s > 1`, `(zetaReg)' = -zetaReg · (zetaSing + L(Λ - 1))`.
* `eventually_eq_zero_of_deriv_eq_mul_vendored`: an analytic solution of `f' = q f` that vanishes at a point
  vanishes near it.
* `mellinCont g`: `w ↦ w ∫_1^∞ (Σ_{k ≤ x} g k) x^{-(w+1)} dx`. If the partial sums are `O(x^ε)`, it is
  holomorphic on `Re w > ε` and equals `L(g, w)` where that converges (`differentiableOn_mellinCont_vendored`,
  `LSeries_eq_mellinCont_vendored`).
* **`riemannHypothesis_of_twisted_bound_vendored`**: fix `t` and put `s₀ = 1/2 + it`. If for every `ε > 0` the
  sums `Σ_{n ≤ x} (Λ(n) - 1) (n^{-s₀} + n^{-conj s₀})` are `O(x^ε)`, then RH holds.
  The real part is enough: zeros of ζ give poles of `-ζ'/ζ` with negative residues, so the two
  shifted copies cannot cancel.
* **`false_of_twisted_bound_vonMangoldt_vendored`**: for `t ≠ 0`, the uncompensated sums
  `Σ_{n ≤ x} Λ(n) (n^{-s₀} + n^{-conj s₀})` are never `O(x^ε)` with `ε < 1/2`: the pole of ζ at `1`
  forbids it.
-/

open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

namespace RH.Collab.Mellin

/-! ### ζ with its pole removed -/




lemma zetaReg_of_ne_vendored {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

@[simp] lemma zetaReg_one_vendored : zetaReg 1 = 1 := Function.update_self _ _ _

theorem differentiable_zetaReg_vendored : Differentiable ℂ zetaReg := by
  have key : DifferentiableOn ℂ zetaReg Set.univ := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (c := 1) Filter.univ_mem).mp ⟨?_, ?_⟩
    · intro s hs
      have hs1 : s ≠ 1 := hs.2
      have heq : zetaReg =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with z hz using zetaReg_of_ne_vendored hz
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq heq).differentiableWithinAt
    · simpa only [zetaReg, continuousAt_update_same] using riemannZeta_residue_one
  exact fun s => (key s (Set.mem_univ s)).differentiableAt Filter.univ_mem

lemma zetaReg_ne_zero_of_one_le_re_vendored {s : ℂ} (hs : 1 ≤ s.re) : zetaReg s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · simp
  · rw [zetaReg_of_ne_vendored h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)




theorem differentiable_zetaSing_vendored : Differentiable ℂ zetaSing := fun s =>
  ((Complex.differentiableOn_dslope Filter.univ_mem).mpr differentiable_zetaReg_vendored.differentiableOn s
    (Set.mem_univ _)).differentiableAt Filter.univ_mem

lemma zetaSing_of_ne_vendored {s : ℂ} (hs : s ≠ 1) : zetaSing s = riemannZeta s - 1 / (s - 1) := by
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [zetaSing, dslope_of_ne _ hs, slope_def_field, zetaReg_of_ne_vendored hs, zetaReg_one_vendored]
  field_simp




/-- **The log-derivative of `(s-1)ζ(s)` on `Re s > 1`**, through the Dirichlet series of `Λ - 1`. -/
theorem deriv_zetaReg_vendored {u : ℂ} (hu : 1 < u.re) :
    deriv zetaReg u = -zetaReg u * (zetaSing u + (LSeries vonM u - LSeries 1 u)) := by
  have hu1 : u ≠ 1 := by rintro rfl; simp at hu
  have hz : riemannZeta u ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hu
  have h : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have heq : zetaReg =ᶠ[𝓝 u] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hu1] with z hz using zetaReg_of_ne_vendored hz
  have hd : deriv zetaReg u = riemannZeta u + (u - 1) * deriv riemannZeta u := by
    rw [heq.deriv_eq]
    have := ((hasDerivAt_id u).sub_const 1).mul (differentiableAt_riemannZeta hu1).hasDerivAt
    have h' : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta u + (u - 1) * deriv riemannZeta u) u := this
    rw [h'.deriv]; ring
  have hL : LSeries vonM u = -deriv riemannZeta u / riemannZeta u :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hu
  rw [hd, zetaSing_of_ne_vendored hu1, zetaReg_of_ne_vendored hu1, hL, LSeries_one_eq_riemannZeta hu]
  field_simp
  ring

/-! ### Linear ODE: zeros are not isolated -/

/-- If `f` is analytic at `z₀`, satisfies `f' = q f` near `z₀` with `q` continuous at `z₀`, and
`f z₀ = 0`, then `f` vanishes near `z₀`. -/
theorem eventually_eq_zero_of_deriv_eq_mul_vendored {f q : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hq : ContinuousAt q z₀) (hode : ∀ᶠ z in 𝓝 z₀, deriv f z = q z * f z) (h0 : f z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  by_contra hne
  obtain ⟨n, g, hg_an, hg_ne, hfeq⟩ := (hf.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hne
  have hn : n ≠ 0 := by
    rintro rfl
    have := hfeq.self_of_nhds
    simp only [pow_zero, one_smul] at this
    exact hg_ne (this ▸ h0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have hfeq' : f =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ (m + 1) * g z := by
    filter_upwards [hfeq] with z hz; simpa using hz
  -- derivative of the factorization
  have hgd : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g z := hg_an.eventually_analyticAt
  have hdf : ∀ᶠ z in 𝓝 z₀, deriv f z =
      ((m + 1 : ℕ) : ℂ) * (z - z₀) ^ m * g z + (z - z₀) ^ (m + 1) * deriv g z := by
    filter_upwards [hfeq'.eventuallyEq_nhds, hgd] with z hz hgz
    rw [hz.deriv_eq]
    have h1 : HasDerivAt (fun z => (z - z₀) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (z - z₀) ^ m) z := by
      have h0 : HasDerivAt (fun z => (z - z₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - z₀) ^ (m + 1 - 1) * 1) z :=
        ((hasDerivAt_id z).sub_const z₀).pow (m + 1)
      simpa using h0
    exact (h1.mul hgz.differentiableAt.hasDerivAt).deriv
  -- divide by (z - z₀)^m off z₀
  have hkey : ∀ᶠ z in 𝓝[≠] z₀,
      ((m + 1 : ℕ) : ℂ) * g z = (z - z₀) * (q z * g z - deriv g z) := by
    have h := (hode.and (hdf.and hfeq')).filter_mono (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    filter_upwards [h, self_mem_nhdsWithin] with z ⟨hz1, hz2, hz3⟩ hzne
    have hne' : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz2, hz3] at hz1
    have hpow : (z - z₀) ^ m ≠ 0 := pow_ne_zero _ hne'
    apply mul_left_cancel₀ hpow
    linear_combination hz1
  have hlimL : Tendsto (fun z => ((m + 1 : ℕ) : ℂ) * g z) (𝓝[≠] z₀)
      (𝓝 (((m + 1 : ℕ) : ℂ) * g z₀)) :=
    ((continuousAt_const.mul hg_an.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun z => (z - z₀) * (q z * g z - deriv g z)) z₀ :=
    (continuousAt_id.sub continuousAt_const).mul
      ((hq.mul hg_an.continuousAt).sub hg_an.deriv.continuousAt)
  have hlimR : Tendsto (fun z => (z - z₀) * (q z * g z - deriv g z)) (𝓝[≠] z₀) (𝓝 0) := by
    have := hcont.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (hlimL.congr' hkey) hlimR
  exact hg_ne ((mul_eq_zero.mp heq).resolve_left (by exact_mod_cast Nat.succ_ne_zero m))

/-! ### Mellin continuation of an L-series from its partial sums -/







lemma psum_natCast_vendored (g : ℕ → ℂ) (n : ℕ) : psum g n = ∑ k ∈ Finset.Icc 1 n, g k := by
  simp [psum]

lemma measurable_psum_vendored (g : ℕ → ℂ) : Measurable (psum g) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, g k)).comp Nat.measurable_floor

lemma norm_psum_le_vendored (g : ℕ → ℂ) {x R : ℝ} (hx : x ≤ R) :
    ‖psum g x‖ ≤ ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, ‖g k‖ := by
  unfold psum
  refine (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
  exact Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hx)

lemma locallyIntegrable_psum_vendored (g : ℕ → ℂ) : LocallyIntegrable (psum g) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 1 ⌊x + 1⌋₊, ‖g k‖) ?_
    (measurable_psum_vendored g).aestronglyMeasurable ?_
  · rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  · refine ae_restrict_of_forall_mem measurableSet_ball (fun y hy => norm_psum_le_vendored g ?_)
    have := Metric.mem_ball.mp hy
    rw [Real.dist_eq] at this
    linarith [abs_lt.mp this]

lemma mellinCont_eq_vendored (g : ℕ → ℂ) (w : ℂ) :
    mellinCont g w = w * mellin ((Ioi (1 : ℝ)).indicator (psum g)) (-w) := by
  unfold mellinCont mellin
  congr 1
  have : ∀ x : ℝ, (x : ℂ) ^ (-w - 1) • (Ioi (1 : ℝ)).indicator (psum g) x =
      (Ioi (1 : ℝ)).indicator (fun x => psum g x * (x : ℂ) ^ (-(w + 1))) x := by
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_comm,
        show -w - 1 = -(w + 1) by ring]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

/-- **Holomorphy of the Mellin continuation** on `Re w > ε` when the partial sums are `O(x^ε)`. -/
theorem differentiableOn_mellinCont_vendored (g : ℕ → ℂ) {ε : ℝ}
    (hO : psum g =O[atTop] fun x => x ^ ε) :
    DifferentiableOn ℂ (mellinCont g) {w | ε < w.re} := by
  intro w hw
  have hw' : ε < w.re := hw
  have hloc : LocallyIntegrableOn ((Ioi (1 : ℝ)).indicator (psum g)) (Ioi 0) :=
    ((locallyIntegrable_psum_vendored g).indicator measurableSet_Ioi).locallyIntegrableOn _
  have htop : (Ioi (1 : ℝ)).indicator (psum g) =O[atTop] (· ^ (-(-ε))) := by
    simp only [neg_neg_vendored]
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (Set.indicator_of_mem (Set.mem_Ioi.mpr hx) _).symm_vendored
  have hbot : (Ioi (1 : ℝ)).indicator (psum g) =O[𝓝[>] 0] (· ^ (-((-w).re - 1))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (Set.indicator_of_notMem (fun h => by
      have := Set.mem_Ioi.mp h; linarith [hx.2]) _).symm_vendored
  have hm : DifferentiableAt ℂ (mellin ((Ioi (1 : ℝ)).indicator (psum g))) (-w) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp only [neg_re]; linarith) hbot
      (by linarith)
  have hd : DifferentiableAt ℂ
      (fun w => w * mellin ((Ioi (1 : ℝ)).indicator (psum g)) (-w)) w :=
    differentiableAt_id.mul (hm.comp w differentiableAt_id.neg_vendored)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall (fun w => mellinCont_eq_vendored g w)))
    |>.differentiableWithinAt

/-- Where the L-series converges and the partial sums are `O(x^ε)`, it equals the continuation. -/
theorem LSeries_eq_mellinCont_vendored (g : ℕ → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hO : psum g =O[atTop] fun x => x ^ ε) {w : ℂ} (hw : ε < w.re) (hS : LSeriesSummable g w) :
    LSeries g w = mellinCont g w := by
  have hOn : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, g k) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε := by
    have := hO.comp_tendsto tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, psum_natCast_vendored] using this
  rw [LSeries_eq_mul_integral g hε hw hS hOn]
  rfl

/-! ### Twisting by `n^{-s}` -/




lemma term_twist_vendored (a : ℕ → ℂ) (s w : ℂ) :
    LSeries.term (twist a s) w = LSeries.term a (s + w) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twist, cpow_add _ _ hn', cpow_neg,
      ← div_eq_mul_inv, div_div]

lemma LSeries_twist_vendored (a : ℕ → ℂ) (s w : ℂ) : LSeries (twist a s) w = LSeries a (s + w) := by
  simp only [LSeries, term_twist_vendored]

lemma LSeriesSummable_twist_vendored (a : ℕ → ℂ) (s w : ℂ) :
    LSeriesSummable (twist a s) w ↔ LSeriesSummable a (s + w) := by
  simp only [LSeriesSummable, term_twist_vendored]




lemma LSeries_symTwist_vendored {a : ℕ → ℂ} {t : ℝ} {w : ℂ}
    (h1 : LSeriesSummable a (1 / 2 + t * I + w)) (h2 : LSeriesSummable a (1 / 2 - t * I + w)) :
    LSeries (symTwist a t) w = LSeries a (1 / 2 + t * I + w) + LSeries a (1 / 2 - t * I + w) := by
  unfold symTwist
  rw [LSeries_add ((LSeriesSummable_twist_vendored _ _ _).mpr h1) ((LSeriesSummable_twist_vendored _ _ _).mpr h2),
    LSeries_twist_vendored, LSeries_twist_vendored]

lemma LSeriesSummable_symTwist_vendored {a : ℕ → ℂ} {t : ℝ} {w : ℂ}
    (h1 : LSeriesSummable a (1 / 2 + t * I + w)) (h2 : LSeriesSummable a (1 / 2 - t * I + w)) :
    LSeriesSummable (symTwist a t) w :=
  ((LSeriesSummable_twist_vendored _ _ _).mpr h1).add ((LSeriesSummable_twist_vendored _ _ _).mpr h2)

lemma re_shift_gt_vendored {t : ℝ} {w : ℂ} (hw : 1 / 2 < w.re) :
    1 < (1 / 2 + t * I + w).re ∧ 1 < (1 / 2 - t * I + w).re := by
  constructor <;> simp <;> linarith

/-! ### The pair `(s₀ + w, conj s₀ + w)` -/




lemma hasDerivAt_zetaReg_shift_vendored (c w : ℂ) :
    HasDerivAt (fun w => zetaReg (c + w)) (deriv zetaReg (c + w)) w := by
  have h0 : HasDerivAt (fun w => zetaReg (c + w)) (deriv zetaReg (c + w) * 1) w :=
    (differentiable_zetaReg_vendored (c + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add c)
  simpa using h0

theorem differentiable_Ppair_vendored (t : ℝ) : Differentiable ℂ (Ppair t) := fun w =>
  ((hasDerivAt_zetaReg_shift_vendored _ w).mul (hasDerivAt_zetaReg_shift_vendored _ w)).differentiableAt

/-- **The pair ODE on `Re w > 1/2`.** -/
theorem deriv_Ppair_vendored {t : ℝ} {w : ℂ} (hw : 1 / 2 < w.re) :
    deriv (Ppair t) w = -Ppair t w *
      (zetaSing (1 / 2 + t * I + w) + zetaSing (1 / 2 - t * I + w) +
        ((LSeries vonM (1 / 2 + t * I + w) - LSeries 1 (1 / 2 + t * I + w)) +
          (LSeries vonM (1 / 2 - t * I + w) - LSeries 1 (1 / 2 - t * I + w)))) := by
  obtain ⟨h1, h2⟩ := re_shift_gt_vendored (t := t) hw
  have hd : HasDerivAt (Ppair t) (deriv zetaReg (1 / 2 + t * I + w) * zetaReg (1 / 2 - t * I + w) +
      zetaReg (1 / 2 + t * I + w) * deriv zetaReg (1 / 2 - t * I + w)) w :=
    (hasDerivAt_zetaReg_shift_vendored (1 / 2 + t * I) w).mul (hasDerivAt_zetaReg_shift_vendored (1 / 2 - t * I) w)
  rw [hd.deriv, deriv_zetaReg_vendored h1, deriv_zetaReg_vendored h2, Ppair]
  ring

lemma LSeriesSummable_vonM_vendored {u : ℂ} (hu : 1 < u.re) : LSeriesSummable vonM u :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt hu

lemma LSeriesSummable_one'_vendored {u : ℂ} (hu : 1 < u.re) : LSeriesSummable 1 u :=
  LSeriesSummable_one_iff.mpr hu

/-! ### Reflection of off-line zeros -/

lemma exists_zero_re_gt_vendored {ρ : ℂ} (hρ : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1))
    (h1 : ρ ≠ 1) (hre : ρ.re ≠ 1 / 2) :
    ∃ ρ', riemannZeta ρ' = 0 ∧ ρ' ≠ 1 ∧ 1 / 2 < ρ'.re := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hρ; norm_num at hρ
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · refine ⟨1 - ρ, ?_, ?_, by simp; linarith⟩
    · have hG : Gammaℝ ρ ≠ 0 := by
        intro hG
        obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hG
        rcases n with _ | n
        · exact hρ0 (by simpa using hn)
        · exact htriv ⟨n, by rw [hn]; push_cast; ring⟩
      rw [riemannZeta_def_of_ne_zero hρ0, div_eq_zero_iff] at hρ
      have hΛ : completedRiemannZeta ρ = 0 := hρ.resolve_right hG
      have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm_vendored
      rw [riemannZeta_def_of_ne_zero h1ρ, completedRiemannZeta_one_sub, hΛ, zero_div]
    · intro h; exact hρ0 (by linear_combination -h)
  · exact ⟨ρ, hρ, h1, hgt⟩

lemma re_lt_one_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ

/-! ### The two endpoints -/

/-- **Twisted compensated bound ⇒ RH.** Fix a height `t`. If for every `ε > 0` the partial sums
`Σ_{n ≤ x} (Λ(n) - 1) (n^{-(1/2+it)} + n^{-(1/2-it)})` are `O(x^ε)`, then the Riemann hypothesis
holds. -/
theorem riemannHypothesis_of_twisted_bound_vendored (t : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → psum (symTwist (vonM - 1) t) =O[atTop] fun x => x ^ ε) :
    RiemannHypothesis := by
  intro ρ hρ htriv h1
  by_contra hre
  obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt_vendored hρ htriv h1 hre
  have hlt := re_lt_one_of_zero hz'
  set w₀ : ℂ := ρ' - (1 / 2 + t * I) with hw₀def
  have hw₀ : w₀.re = ρ'.re - 1 / 2 := by simp [hw₀def]
  set ε : ℝ := w₀.re / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef, hw₀]; linarith
  have hε2 : ε < 1 / 2 := by rw [hεdef, hw₀]; linarith
  set g := symTwist (vonM - 1) t with hg
  set U : Set ℂ := {w | ε < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt ε).isPreconnected
  have hH : DifferentiableOn ℂ (mellinCont g) U := differentiableOn_mellinCont_vendored g (h ε hε)
  set Q : ℂ → ℂ := fun w =>
    zetaSing (1 / 2 + t * I + w) + zetaSing (1 / 2 - t * I + w) + mellinCont g w with hQ
  have hQd : DifferentiableOn ℂ Q U := by
    refine DifferentiableOn.add (DifferentiableOn.add ?_ ?_) hH
    · exact (differentiable_zetaSing_vendored.comp (differentiable_const _ |>.add differentiable_id))
        |>.differentiableOn
    · exact (differentiable_zetaSing_vendored.comp (differentiable_const _ |>.add differentiable_id))
        |>.differentiableOn
  -- the ODE on `Re w > 1/2`
  have hV : ∀ w : ℂ, 1 / 2 < w.re → deriv (Ppair t) w = -Ppair t w * Q w := by
    intro w hw
    obtain ⟨h1, h2⟩ := re_shift_gt_vendored (t := t) hw
    have hs1 : LSeriesSummable (vonM - 1) (1 / 2 + t * I + w) :=
      (LSeriesSummable_vonM_vendored h1).sub (LSeriesSummable_one'_vendored h1)
    have hs2 : LSeriesSummable (vonM - 1) (1 / 2 - t * I + w) :=
      (LSeriesSummable_vonM_vendored h2).sub (LSeriesSummable_one'_vendored h2)
    have hL : LSeries g w = mellinCont g w :=
      LSeries_eq_mellinCont_vendored g hε.le (h ε hε) (by linarith) (LSeriesSummable_symTwist_vendored hs1 hs2)
    rw [deriv_Ppair_vendored hw, hQ]
    simp only
    rw [← hL, hg, LSeries_symTwist_vendored hs1 hs2,
      LSeries_sub (LSeriesSummable_vonM_vendored h1) (LSeriesSummable_one'_vendored h1),
      LSeries_sub (LSeriesSummable_vonM_vendored h2) (LSeriesSummable_one'_vendored h2)]
  -- extend it to `U` by the identity theorem
  have hext : EqOn (deriv (Ppair t)) (fun w => -Ppair t w * Q w) U := by
    have ha1 : AnalyticOnNhd ℂ (deriv (Ppair t)) U :=
      fun w _ => ((differentiable_Ppair_vendored t).analyticAt w).deriv
    have ha2 : AnalyticOnNhd ℂ (fun w => -Ppair t w * Q w) U :=
      (((differentiable_Ppair_vendored t).differentiableOn.neg_vendored).mul hQd).analyticOnNhd hUo
    have h1U : (1 : ℂ) ∈ U := by simp [hU]; linarith
    refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc h1U ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with w hw using hV w hw
  -- the off-line zero is a zero of the pair
  have hw₀U : w₀ ∈ U := by simp only [hU, Set.mem_ofPred_eq]; rw [hεdef]; linarith
  have hP0 : Ppair t w₀ = 0 := by
    have : 1 / 2 + t * I + w₀ = ρ' := by rw [hw₀def]; ring
    rw [Ppair, this, zetaReg_of_ne_vendored h1', hz', mul_zero, zero_mul]
  have hloc : ∀ᶠ w in 𝓝 w₀, Ppair t w = 0 := by
    refine eventually_eq_zero_of_deriv_eq_mul_vendored (q := fun w => -Q w)
      ((differentiable_Ppair_vendored t).analyticAt w₀)
      ((hQd.differentiableAt (hUo.mem_nhds hw₀U)).continuousAt.neg_vendored) ?_ hP0
    filter_upwards [hUo.mem_nhds hw₀U] with w hw
    rw [hext hw]; ring
  have hzero : EqOn (Ppair t) 0 U :=
    ((differentiable_Ppair_vendored t).differentiableOn.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc hw₀U hloc
  have h2U : (2 : ℂ) ∈ U := by simp [hU]; linarith
  have hP2 := hzero h2U
  simp only [Ppair, Pi.zero_apply] at hP2
  rcases mul_eq_zero.mp hP2 with h | h
  · exact zetaReg_ne_zero_of_one_le_re_vendored (by simp; norm_num) h
  · exact zetaReg_ne_zero_of_one_le_re_vendored (by simp; norm_num) h

/-- **The pole forbids the uncompensated bound.** For `t ≠ 0` and `ε < 1/2`, the partial sums
`Σ_{n ≤ x} Λ(n) (n^{-(1/2+it)} + n^{-(1/2-it)})` are not `O(x^ε)`. -/
theorem false_of_twisted_bound_vonMangoldt_vendored {t : ℝ} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (h : psum (symTwist vonM t) =O[atTop] fun x => x ^ ε) : False := by
  set g := symTwist vonM t with hg
  set U : Set ℂ := {w | ε < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt ε).isPreconnected
  have hH : DifferentiableOn ℂ (mellinCont g) U := differentiableOn_mellinCont_vendored g h
  set w₁ : ℂ := 1 / 2 - t * I with hw₁
  set w₂ : ℂ := 1 / 2 + t * I with hw₂
  have hZd : ∀ c : ℂ, Differentiable ℂ (fun w => zetaSing (c + w)) := fun c =>
    differentiable_zetaSing_vendored.comp (differentiable_const _ |>.add differentiable_id)
  have hRd : ∀ c : ℂ, Differentiable ℂ (fun w => zetaReg (c + w)) := fun c =>
    differentiable_zetaReg_vendored.comp (differentiable_const _ |>.add differentiable_id)
  set Q : ℂ → ℂ := fun w =>
    (w - w₁) * (w - w₂) * (zetaSing (1 / 2 + t * I + w) + zetaSing (1 / 2 - t * I + w) +
      mellinCont g w) - (w - w₂) * zetaReg (1 / 2 + t * I + w) -
      (w - w₁) * zetaReg (1 / 2 - t * I + w) with hQ
  have hQd : DifferentiableOn ℂ Q U := by
    refine DifferentiableOn.sub (DifferentiableOn.sub (DifferentiableOn.mul ?_
      (DifferentiableOn.add (DifferentiableOn.add (hZd _).differentiableOn
        (hZd _).differentiableOn) hH)) ?_) ?_
    · exact ((differentiable_id.sub_const _).mul (differentiable_id.sub_const _)).differentiableOn
    · exact ((differentiable_id.sub_const _).mul (hRd _)).differentiableOn
    · exact ((differentiable_id.sub_const _).mul (hRd _)).differentiableOn
  -- the multiplied ODE on `Re w > 1/2`
  have hV : ∀ w : ℂ, 1 / 2 < w.re →
      (w - w₁) * (w - w₂) * deriv (Ppair t) w = -Ppair t w * Q w := by
    intro w hw
    obtain ⟨h1, h2⟩ := re_shift_gt_vendored (t := t) hw
    have hne1 : 1 / 2 + t * I + w ≠ 1 := by intro h; have := congrArg re h; simp at this; linarith
    have hne2 : 1 / 2 - t * I + w ≠ 1 := by intro h; have := congrArg re h; simp at this; linarith
    have hL : LSeries g w = mellinCont g w :=
      LSeries_eq_mellinCont_vendored g hε.le h (by linarith)
        (LSeriesSummable_symTwist_vendored (LSeriesSummable_vonM_vendored h1) (LSeriesSummable_vonM_vendored h2))
    rw [hg, LSeries_symTwist_vendored (LSeriesSummable_vonM_vendored h1) (LSeriesSummable_vonM_vendored h2)] at hL
    rw [deriv_Ppair_vendored hw, hQ]
    simp only
    rw [← hL, LSeries_one_eq_riemannZeta h1, LSeries_one_eq_riemannZeta h2,
      zetaReg_of_ne_vendored hne1, zetaReg_of_ne_vendored hne2]
    simp only [Ppair, zetaReg_of_ne_vendored hne1, zetaReg_of_ne_vendored hne2]
    rw [hw₁, hw₂]
    ring
  have hext : EqOn (fun w => (w - w₁) * (w - w₂) * deriv (Ppair t) w)
      (fun w => -Ppair t w * Q w) U := by
    have ha1 : AnalyticOnNhd ℂ (fun w => (w - w₁) * (w - w₂) * deriv (Ppair t) w) U := by
      intro w _
      exact (((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)).mul
        ((differentiable_Ppair_vendored t).analyticAt w).deriv)
    have ha2 : AnalyticOnNhd ℂ (fun w => -Ppair t w * Q w) U :=
      (((differentiable_Ppair_vendored t).differentiableOn.neg_vendored).mul hQd).analyticOnNhd hUo
    have h1U : (1 : ℂ) ∈ U := by simp [hU]; linarith
    refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc h1U ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with w hw using hV w hw
  -- evaluate at the pole `w₁` (where `1/2 + it + w₁ = 1`)
  have hw₁U : w₁ ∈ U := by simp [hU, hw₁]; linarith
  have h := hext hw₁U
  simp only [sub_self, zero_mul] at h
  have e1 : 1 / 2 + t * I + w₁ = 1 := by rw [hw₁]; ring
  have e2 : 1 / 2 - t * I + w₁ = 1 - 2 * t * I := by rw [hw₁]; ring
  simp only [hQ, sub_self, zero_mul, zero_sub, e1, e2, zetaReg_one_vendored, Ppair] at h
  have hz2 : zetaReg (1 - 2 * t * I) ≠ 0 := zetaReg_ne_zero_of_one_le_re_vendored (by simp)
  have hdiff : w₁ - w₂ ≠ 0 := by
    rw [hw₁, hw₂]; intro hd
    have := congrArg im hd; simp at this; exact ht (by linarith)
  have : zetaReg (1 - 2 * t * I) * (w₁ - w₂) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h' | h'
  · exact hz2 h'
  · exact hdiff h'

end RH.Collab.Mellin
