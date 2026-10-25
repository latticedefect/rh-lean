/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.WaveDoor
import RHClose.NewmanMonotone

/-!
# RHClose.StripApproxAlgebra — closure properties of the strip class (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

`StripApprox Δ f` (`RHClose/WaveDoor.lean`): `f` is a locally uniform limit of REAL polynomials all of whose complex
roots lie in `|Im| ≤ Δ`. This file proves what de Bruijn 1950 §3 uses without comment (`Refs/papers/debruijn1950.md` §3):
the class is monotone in `Δ`, contains the real constants and every real polynomial with roots in the strip, is closed
under products and under locally uniform limits, and contains `e^{az}` for real `a` (`(1 + az/n)^n`, roots at `−n/a`,
real). With these, a Hadamard product `c·e^{az}·∏(1 − z/ρ)(1 − z/ρ̄)e^{2Re(1/ρ)z}` over zeros in the strip is in the class
— the assembly `RHClose/XiStripApprox.lean` performs on `RiemannHypothesis/Hadamard.lean`'s `xi_eq_exp_mul_xiProduct`.

**Stands on:** `RHClose/WaveDoor.lean` (`StripApprox`), `RHClose/NewmanMonotone.lean` (the diagonal argument in
`realRootedApprox_of_tendstoLocallyUniformly`; `realRootedApprox_of_stripApprox`-type bridges), `RHClose/LaguerrePolya.lean`
(`RealRootedApprox`), Mathlib `Polynomial.roots_mul`, `Polynomial.aeval_mul`, `Polynomial.map`, `Complex.tendsto_one_add_div_pow_exp`
(`Analysis/SpecialFunctions/Complex/LogBounds.lean`), `TendstoLocallyUniformly.mul` (or `TendstoUniformlyOn.mul` on compacts with
local boundedness), `tendstoLocallyUniformly_iff_forall_isCompact`, `Metric.tendstoUniformlyOn_iff`.
Searched (2026-09-05): `Laguerre`, `Pólya class`, `LaguerrePolya`, `real.rooted.*closed`, `strip.*polynomial` — none in Mathlib,
SpherePacking, or the sibling trees beyond our own `LaguerrePolya`/`WaveDoor`/`NewmanMonotone`.
-/

namespace RHClose.StripApproxAlgebra

open Complex Filter Topology Polynomial RHClose.WaveDoor RHClose.LaguerrePolya

noncomputable section

/-- A real polynomial, evaluated via `aeval` in `ℂ`, is an entire function of the complex argument
(mirrors `RHClose.WaveDoor.aeval_poly_differentiable`, private there and so re-derived here). -/
private theorem aeval_poly_differentiable (q : ℝ[X]) : Differentiable ℂ (fun z : ℂ => aeval z q) := by
  have heq : (fun z : ℂ => aeval z q) = fun z => (q.map (algebraMap ℝ ℂ)).eval z := by
    funext z
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (q.map (algebraMap ℝ ℂ)).differentiable

private theorem aeval_poly_continuous (q : ℝ[X]) : Continuous (fun z : ℂ => aeval z q) :=
  (aeval_poly_differentiable q).continuous

/-- A continuous function is, at every point, locally bounded away from `0` in the `dist`-sense
needed by `TendstoLocallyUniformly.mul₀_of_isBoundedUnder`. -/
private theorem isBoundedUnder_dist_zero_of_continuous {f : ℂ → ℂ} (hf : Continuous f) (x : ℂ) :
    (𝓝 x).IsBoundedUnder (· ≤ ·) (fun y => dist (f y) 0) :=
  ((hf.dist continuous_const).tendsto x).isBoundedUnder_le

/-- For any nonnegative constant `C` and threshold `t > 0`, `C / (k+1) < t` eventually. -/
private theorem eventually_div_lt (C t : ℝ) (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, C / ((k : ℝ) + 1) < t := by
  have hC : Tendsto (fun k : ℕ => C * (1 / ((k : ℝ) + 1))) atTop (nhds (C * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  rw [mul_zero] at hC
  have hev := hC.eventually (isOpen_Iio.mem_nhds ht)
  filter_upwards [hev] with k hk
  rwa [div_eq_mul_one_div]

/-- Monotone in the strip width. -/
theorem stripApprox_mono {Δ Δ' : ℝ} (h : Δ ≤ Δ') {f : ℂ → ℂ} (hf : StripApprox Δ f) : StripApprox Δ' f := by
  obtain ⟨p, hroots, hconv⟩ := hf
  exact ⟨p, fun k z hz => (hroots k z hz).trans h, hconv⟩

/-- A real polynomial with roots in the strip is in the class (constant sequence). -/
theorem stripApprox_of_poly (Δ : ℝ) (P : ℝ[X]) (h : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ) :
    StripApprox Δ (fun z => aeval z P) := by
  refine ⟨fun _ => P, fun _ => h, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards with k z _
  simp only [dist_self]
  exact hε

/-- Real constants (any `Δ ≥ 0`). -/
theorem stripApprox_const (Δ : ℝ) (hΔ : 0 ≤ Δ) (c : ℝ) : StripApprox Δ (fun _ => (c : ℂ)) := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨fun k => C (1 / ((k : ℝ) + 1)), ?_, ?_⟩
    · intro k z hz
      exfalso
      rw [aeval_C, Complex.coe_algebraMap] at hz
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact absurd (Complex.ofReal_eq_zero.mp hz) hpos.ne'
    · have hg : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hgC : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds (0 : ℂ)) := by
        have hh := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hg
        rw [Complex.ofReal_zero] at hh
        exact hh
      rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K _
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have heaven : ∀ᶠ k : ℕ in atTop, dist (((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) 0 < ε :=
        hgC.eventually (Metric.ball_mem_nhds 0 hε)
      filter_upwards [heaven] with k hk z _
      rw [aeval_C, Complex.coe_algebraMap, dist_comm]
      exact hk
  · have h : ∀ z : ℂ, aeval z (C c) = 0 → |z.im| ≤ Δ := by
      intro z hz
      exfalso
      rw [aeval_C, Complex.coe_algebraMap] at hz
      exact hc (Complex.ofReal_eq_zero.mp hz)
    have hsa := stripApprox_of_poly Δ (C c) h
    have heq : (fun z : ℂ => aeval z (C c)) = fun _ => (c : ℂ) := by
      funext z; rw [aeval_C, Complex.coe_algebraMap]
    rwa [heq] at hsa

/-- Closed under products: roots of `p·q` are roots of `p` or of `q`; products of locally uniformly convergent
sequences of continuous functions converge locally uniformly (local boundedness on compacts). -/
theorem stripApprox_mul {Δ : ℝ} {f g : ℂ → ℂ} (hf : StripApprox Δ f) (hg : StripApprox Δ g) :
    StripApprox Δ (fun z => f z * g z) := by
  obtain ⟨p, hp, hpc⟩ := hf
  obtain ⟨q, hq, hqc⟩ := hg
  refine ⟨fun k => p k * q k, ?_, ?_⟩
  · intro k z hz
    rw [aeval_mul] at hz
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact hp k z h1
    · exact hq k z h1
  · have hfc : Continuous f :=
      hpc.continuous ((Filter.Eventually.of_forall (fun k => aeval_poly_continuous (p k))).frequently)
    have hgc : Continuous g :=
      hqc.continuous ((Filter.Eventually.of_forall (fun k => aeval_poly_continuous (q k))).frequently)
    have hb1 : ∀ x, (𝓝 x).IsBoundedUnder (· ≤ ·) (fun y => dist (f y) 0) :=
      fun x => isBoundedUnder_dist_zero_of_continuous hfc x
    have hb2 : ∀ x, (𝓝 x).IsBoundedUnder (· ≤ ·) (fun y => dist (g y) 0) :=
      fun x => isBoundedUnder_dist_zero_of_continuous hgc x
    have hmul := hpc.mul₀_of_isBoundedUnder hqc hb1 hb2
    have heq1 : (fun (k : ℕ) (z : ℂ) => aeval z (p k)) * (fun (k : ℕ) (z : ℂ) => aeval z (q k))
        = fun (k : ℕ) (z : ℂ) => aeval z (p k * q k) := by
      funext k z
      simp [aeval_mul]
    rw [heq1] at hmul
    exact hmul

/-- Closed under locally uniform limits (diagonal argument, as `NewmanMonotone.realRootedApprox_of_tendstoLocallyUniformly`). -/
theorem stripApprox_of_tendstoLocallyUniformly {Δ : ℝ} {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hg : ∀ n, StripApprox Δ (g n)) (h : TendstoLocallyUniformly g f atTop) : StripApprox Δ f := by
  choose p hreal hconv using hg
  have hUnif : ∀ n : ℕ, TendstoUniformlyOn (fun k z => aeval z (p n k)) (g n) atTop
      (Metric.closedBall (0 : ℂ) (n + 1)) := fun n =>
    tendstoLocallyUniformly_iff_forall_isCompact.mp (hconv n) _ (isCompact_closedBall _ _)
  have hex : ∀ n : ℕ, ∃ k : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (n + 1),
      dist (g n z) (aeval z (p n k)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hUnif n) (1 / ((n : ℝ) + 1)) hpos)
    exact ⟨N, hN N le_rfl⟩
  choose kf hkf using hex
  refine ⟨fun n => p n (kf n), ?_, ?_⟩
  · intro n z hz
    exact hreal n (kf n) z hz
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hg_unif : TendstoUniformlyOn g f atTop (Metric.closedBall (0 : ℂ) M) :=
      tendstoLocallyUniformly_iff_forall_isCompact.mp h _ (isCompact_closedBall _ _)
    have hev1 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) M, dist (f z) (g n z) < ε / 2 :=
      Metric.tendstoUniformlyOn_iff.mp hg_unif (ε / 2) (half_pos hε)
    have hev2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (isOpen_Iio.mem_nhds (half_pos hε))
    have hev3 : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop M
    filter_upwards [hev1, hev2, hev3] with n h1 h2 h3 z hzK
    have hzM : z ∈ Metric.closedBall (0 : ℂ) M := hM hzK
    have hzn1 : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hzM
    have hkbound := hkf n z hzn1
    have hgbound := h1 z hzM
    calc dist (f z) (aeval z (p n (kf n)))
        ≤ dist (f z) (g n z) + dist (g n z) (aeval z (p n (kf n))) := dist_triangle _ _ _
      _ < ε := by linarith

/-- `(1 + az/n)^n → e^{az}` locally uniformly for real `a`, each approximant a real polynomial with the single real root
`−n/a` (or no root when `a = 0`). Hence `e^{az} ∈ StripApprox 0`. -/
theorem stripApprox_exp_linear (a : ℝ) : StripApprox 0 (fun z => Complex.exp ((a : ℂ) * z)) := by
  by_cases ha : a = 0
  · subst ha
    have heq : (fun z : ℂ => Complex.exp (((0 : ℝ) : ℂ) * z)) = fun _ : ℂ => (1 : ℂ) := by
      funext z; simp
    rw [heq]
    have h1 := stripApprox_const 0 le_rfl 1
    simpa using h1
  · set r : ℕ → ℝ := fun k => a / ((k : ℝ) + 1) with hrdef
    have hrne : ∀ k : ℕ, r k ≠ 0 := fun k => div_ne_zero ha (by positivity)
    refine ⟨fun k => (1 + C (r k) * X) ^ (k + 1), ?_, ?_⟩
    · intro k z hz
      have haeval : aeval z ((1 + C (r k) * X) ^ (k + 1)) = (1 + (r k : ℂ) * z) ^ (k + 1) := by
        simp [map_pow, aeval_add, aeval_mul, aeval_C, aeval_X, aeval_one, Complex.coe_algebraMap]
      rw [haeval] at hz
      have hbase : (1 : ℂ) + (r k : ℂ) * z = 0 := pow_eq_zero_iff (Nat.succ_ne_zero k) |>.mp hz
      have hrkc : (r k : ℂ) ≠ 0 := by exact_mod_cast hrne k
      have hzval : z = ((-(1 / r k) : ℝ) : ℂ) := by
        have hmul : (r k : ℂ) * z = -1 := by linear_combination hbase
        have hz' : z = -1 / (r k : ℂ) := by
          field_simp
          linear_combination hmul
        rw [hz']
        push_cast
        ring
      simp [hzval]
    · rw [tendstoLocallyUniformly_iff_forall_isCompact]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      set R0 : ℝ := max R 0 with hR0def
      have hR0nonneg : 0 ≤ R0 := le_max_right _ _
      have hKR0 : K ⊆ Metric.closedBall (0 : ℂ) R0 :=
        hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
      set M : ℝ := Real.exp (|a| * R0) with hMdef
      have hMpos : 0 < M := Real.exp_pos _
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hc1 : ∀ᶠ k : ℕ in atTop, |a| * R0 / ((k : ℝ) + 1) < 1 / 2 :=
        eventually_div_lt (|a| * R0) (1 / 2) (by norm_num)
      have hc2 : ∀ᶠ k : ℕ in atTop, (|a| ^ 2 * R0 ^ 2) / ((k : ℝ) + 1) < 1 :=
        eventually_div_lt (|a| ^ 2 * R0 ^ 2) 1 (by norm_num)
      have hc3 : ∀ᶠ k : ℕ in atTop, (|a| ^ 2 * R0 ^ 2) / ((k : ℝ) + 1) < ε / (2 * M) :=
        eventually_div_lt (|a| ^ 2 * R0 ^ 2) (ε / (2 * M)) (by positivity)
      filter_upwards [hc1, hc2, hc3] with k hk1 hk2 hk3 z hzK
      have hzR0 : ‖z‖ ≤ R0 := by
        have hzmem := hKR0 hzK
        simpa [Metric.mem_closedBall, dist_eq_norm] using hzmem
      set w : ℂ := (r k : ℂ) * z with hwdef
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hwnorm : ‖w‖ ≤ |a| * R0 / ((k : ℝ) + 1) := by
        have heq : ‖w‖ = |a| / ((k : ℝ) + 1) * ‖z‖ := by
          rw [hwdef, norm_mul, Complex.norm_real, hrdef, Real.norm_eq_abs, abs_div, abs_of_pos hk1pos]
        rw [heq]
        calc |a| / ((k : ℝ) + 1) * ‖z‖ ≤ |a| / ((k : ℝ) + 1) * R0 :=
              mul_le_mul_of_nonneg_left hzR0 (by positivity)
          _ = |a| * R0 / ((k : ℝ) + 1) := by ring
      have hwnormlt : ‖w‖ < 1 / 2 := lt_of_le_of_lt hwnorm hk1
      have hwnormlt1 : ‖w‖ < 1 := lt_trans hwnormlt (by norm_num)
      have hw1ne : (1 + w) ≠ 0 :=
        Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hwnormlt1)
      have hpow_eq : (1 + w) ^ (k + 1) = Complex.exp (((k : ℂ) + 1) * Complex.log (1 + w)) := by
        conv_lhs => rw [← Complex.exp_log hw1ne]
        rw [← Complex.exp_nat_mul]
        push_cast
        ring_nf
      have hkw : ((k : ℂ) + 1) * w = (a : ℂ) * z := by
        have hkne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk1pos.ne'
        rw [hwdef, hrdef]
        push_cast
        field_simp
      set δ : ℂ := ((k : ℂ) + 1) * (Complex.log (1 + w) - w) with hδdef
      have hexp_eq : ((k : ℂ) + 1) * Complex.log (1 + w) = (a : ℂ) * z + δ := by
        rw [hδdef]
        rw [mul_sub, hkw]
        ring
      have hδnorm_le : ‖δ‖ ≤ (|a| ^ 2 * R0 ^ 2) / ((k : ℝ) + 1) := by
        have hlogbound := Complex.norm_log_one_add_sub_self_le hwnormlt1
        have hnormkc : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
          have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk1pos]
        rw [hδdef, norm_mul, hnormkc]
        have hinvbound : (1 - ‖w‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith : (0 : ℝ) < 1 - ‖w‖) (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hstep : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith [sq_nonneg ‖w‖, hinvbound]
        have hwsqbound : ((k : ℝ) + 1) * ‖w‖ ^ 2 ≤ (|a| ^ 2 * R0 ^ 2) / ((k : ℝ) + 1) := by
          have h2 : ‖w‖ ^ 2 ≤ (|a| * R0 / ((k : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hwnorm 2
          calc ((k : ℝ) + 1) * ‖w‖ ^ 2
              ≤ ((k : ℝ) + 1) * (|a| * R0 / ((k : ℝ) + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_left h2 hk1pos.le
            _ = (|a| ^ 2 * R0 ^ 2) / ((k : ℝ) + 1) := by field_simp
        calc ((k : ℝ) + 1) * ‖Complex.log (1 + w) - w‖
            ≤ ((k : ℝ) + 1) * (‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2) :=
              mul_le_mul_of_nonneg_left hlogbound hk1pos.le
          _ ≤ ((k : ℝ) + 1) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hstep hk1pos.le
          _ ≤ (|a| ^ 2 * R0 ^ 2) / ((k : ℝ) + 1) := hwsqbound
      have hδnorm1 : ‖δ‖ ≤ 1 := le_trans hδnorm_le hk2.le
      have hδnormeps : ‖δ‖ < ε / (2 * M) := lt_of_le_of_lt hδnorm_le hk3
      have hexpbound : ‖Complex.exp ((a : ℂ) * z)‖ ≤ M := by
        rw [Complex.norm_exp]
        rw [hMdef]
        apply Real.exp_le_exp.mpr
        calc ((a : ℂ) * z).re ≤ ‖(a : ℂ) * z‖ := Complex.re_le_norm _
          _ = |a| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |a| * R0 := by gcongr
      have hsubbound : ‖Complex.exp δ - 1‖ ≤ 2 * ‖δ‖ := Complex.norm_exp_sub_one_le hδnorm1
      have hfinal : dist (Complex.exp ((a : ℂ) * z)) (aeval z ((1 + C (r k) * X) ^ (k + 1))) < ε := by
        have haeval : aeval z ((1 + C (r k) * X) ^ (k + 1)) = (1 + (r k : ℂ) * z) ^ (k + 1) := by
          simp [map_pow, aeval_add, aeval_mul, aeval_C, aeval_X, aeval_one, Complex.coe_algebraMap]
        rw [haeval, ← hwdef, hpow_eq, hexp_eq, dist_eq_norm]
        have hfactor : Complex.exp ((a : ℂ) * z) - Complex.exp ((a : ℂ) * z + δ)
            = Complex.exp ((a : ℂ) * z) * (1 - Complex.exp δ) := by
          rw [Complex.exp_add]
          ring
        rw [hfactor, norm_mul]
        have hbound2 : ‖(1 : ℂ) - Complex.exp δ‖ ≤ 2 * ‖δ‖ := by
          rw [show (1 : ℂ) - Complex.exp δ = -(Complex.exp δ - 1) by ring, norm_neg]
          exact hsubbound
        calc ‖Complex.exp ((a : ℂ) * z)‖ * ‖(1 : ℂ) - Complex.exp δ‖
            ≤ M * (2 * ‖δ‖) := by
              apply mul_le_mul hexpbound hbound2 (norm_nonneg _) hMpos.le
          _ < M * (2 * (ε / (2 * M))) := by
              apply mul_lt_mul_of_pos_left _ hMpos
              linarith
          _ = ε := by field_simp
      exact hfinal

/-- The elementary real factor of a genus-1 product at a real zero `x ≠ 0`: `(1 − z/x)·e^{z/x}`. -/
theorem stripApprox_real_factor (Δ : ℝ) (hΔ : 0 ≤ Δ) (x : ℝ) (hx : x ≠ 0) :
    StripApprox Δ (fun z => (1 - z / (x : ℂ)) * Complex.exp (z / (x : ℂ))) := by
  set P : ℝ[X] := 1 - C (1 / x) * X with hPdef
  have haeval : ∀ z : ℂ, aeval z P = 1 - ((1 / x : ℝ) : ℂ) * z := by
    intro z
    rw [hPdef]
    simp [aeval_C, aeval_X, Complex.coe_algebraMap]
  have hP : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ := by
    intro z hz
    rw [haeval z] at hz
    have hxne : ((1 / x : ℝ) : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact one_div_ne_zero hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hcast : ((1 / x : ℝ) : ℂ) = 1 / (x : ℂ) := by push_cast; ring
    rw [hcast] at hz
    have hzval : z = (x : ℂ) := by
      have hz' : (1 / (x : ℂ)) * z = 1 := by linear_combination -hz
      rw [div_mul_eq_mul_div, one_mul, div_eq_one_iff_eq hxc] at hz'
      exact hz'
    rw [hzval]
    simpa using hΔ
  have h1 : StripApprox Δ (fun z => aeval z P) := stripApprox_of_poly Δ P hP
  have h2 : StripApprox Δ (fun z => Complex.exp (((1 / x : ℝ) : ℂ) * z)) :=
    stripApprox_mono hΔ (stripApprox_exp_linear (1 / x))
  have h3 := stripApprox_mul h1 h2
  have heq : (fun z : ℂ => aeval z P * Complex.exp (((1 / x : ℝ) : ℂ) * z))
      = fun z => (1 - z / (x : ℂ)) * Complex.exp (z / (x : ℂ)) := by
    funext z
    rw [haeval z]
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have heq1 : ((1 / x : ℝ) : ℂ) * z = z / (x : ℂ) := by
      push_cast
      field_simp
    rw [heq1]
  rw [heq] at h3
  exact h3

/-- The elementary real factor of a genus-1 product at a conjugate pair `ρ, ρ̄` with `|Im ρ| ≤ Δ`:
`(1 − z/ρ)(1 − z/ρ̄)·e^{z(1/ρ + 1/ρ̄)}` — a real quadratic with roots `ρ, ρ̄` times `e^{az}` with `a = 2·Re(1/ρ)` real. -/
theorem stripApprox_pair_factor (Δ : ℝ) (ρ : ℂ) (hρ : ρ ≠ 0) (hΔ : |ρ.im| ≤ Δ) :
    StripApprox Δ (fun z => (1 - z / ρ) * (1 - z / (starRingEnd ℂ) ρ) *
      Complex.exp (z * ((1 / ρ) + 1 / (starRingEnd ℂ) ρ))) := by
  have hns : Complex.normSq ρ ≠ 0 := (Complex.normSq_pos.mpr hρ).ne'
  set P : ℝ[X] := C (1 / Complex.normSq ρ) * (X ^ 2 - C (2 * ρ.re) * X + C (Complex.normSq ρ)) with hPdef
  have haeval : ∀ z : ℂ, aeval z P = (1 - z / ρ) * (1 - z / (starRingEnd ℂ) ρ) := by
    intro z
    have hnsC : (Complex.normSq ρ : ℂ) ≠ 0 := by exact_mod_cast hns
    have hconjne : (starRingEnd ℂ) ρ ≠ 0 := star_ne_zero.mpr hρ
    rw [hPdef]
    simp only [map_mul, map_add, map_sub, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
    push_cast
    field_simp
    linear_combination (norm := (push_cast; ring1))
      (z ^ 2 - z * ρ - z * (starRingEnd ℂ) ρ) * (Complex.mul_conj ρ)
        + (z * ρ * (starRingEnd ℂ) ρ) * (Complex.add_conj ρ)
  have hroots : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ Δ := by
    intro z hz
    rw [haeval z] at hz
    rcases mul_eq_zero.mp hz with h1 | h1
    · have hzρ : z = ρ := by
        have hz' : z / ρ = 1 := by linear_combination -h1
        exact (div_eq_one_iff_eq hρ).mp hz'
      rw [hzρ]; exact hΔ
    · have hzρ : z = (starRingEnd ℂ) ρ := by
        have hz' : z / (starRingEnd ℂ) ρ = 1 := by linear_combination -h1
        exact (div_eq_one_iff_eq (star_ne_zero.mpr hρ)).mp hz'
      rw [hzρ, Complex.conj_im, abs_neg]
      exact hΔ
  have h1 : StripApprox Δ (fun z => aeval z P) := stripApprox_of_poly Δ P hroots
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hΔ
  set a : ℝ := 2 * ρ.re / Complex.normSq ρ with hadef
  have h2 : StripApprox Δ (fun z => Complex.exp ((a : ℂ) * z)) :=
    stripApprox_mono hΔ0 (stripApprox_exp_linear a)
  have h3 := stripApprox_mul h1 h2
  have hnsC : (Complex.normSq ρ : ℂ) ≠ 0 := by exact_mod_cast hns
  have hconjne : (starRingEnd ℂ) ρ ≠ 0 := star_ne_zero.mpr hρ
  have heq : (fun z : ℂ => aeval z P * Complex.exp ((a : ℂ) * z))
      = fun z => (1 - z / ρ) * (1 - z / (starRingEnd ℂ) ρ) *
        Complex.exp (z * ((1 / ρ) + 1 / (starRingEnd ℂ) ρ)) := by
    funext z
    rw [haeval z]
    congr 2
    rw [hadef]
    push_cast
    field_simp
    linear_combination (norm := (push_cast; ring1))
      (2 * ρ.re * z) * (Complex.mul_conj ρ) - (z * (Complex.normSq ρ : ℂ)) * (Complex.add_conj ρ)
  rw [heq] at h3
  exact h3

/-- Finite products over a `Finset` stay in the class. -/
theorem stripApprox_finset_prod {Δ : ℝ} (hΔ : 0 ≤ Δ) {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, StripApprox Δ (F i)) : StripApprox Δ (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stripApprox_const Δ hΔ 1
  | @insert i s hi ih =>
    have hFi : StripApprox Δ (F i) := h i (Finset.mem_insert_self i s)
    have hrest : StripApprox Δ (fun z => ∏ j ∈ s, F j z) :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hmul := stripApprox_mul hFi hrest
    simpa [Finset.prod_insert hi] using hmul

/-- The bridge to the door's class: `StripApprox 0 f → RealRootedApprox f` (map the real polynomials to `ℂ[X]`). -/
theorem realRootedApprox_of_stripApprox_zero {f : ℂ → ℂ} (h : StripApprox 0 f) : RealRootedApprox f := by
  obtain ⟨p, hroots, hconv⟩ := h
  refine ⟨fun k => (p k).map (algebraMap ℝ ℂ), ?_, ?_⟩
  · intro k z hz
    have haeval : aeval z (p k) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hz
    have habs := hroots k z haeval
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  · have heq : (fun (k : ℕ) (z : ℂ) => ((p k).map (algebraMap ℝ ℂ)).eval z) = fun (k : ℕ) (z : ℂ) => aeval z (p k) := by
      funext k z
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [heq]
    exact hconv

end

end RHClose.StripApproxAlgebra
