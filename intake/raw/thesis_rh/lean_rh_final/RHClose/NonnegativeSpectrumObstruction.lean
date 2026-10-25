import RHClose.BoundedSpectrumObstruction

/-!
# Nonnegative spectrum obstruction

This module reuses `RHClose.BoundedSpectrumObstruction.eval_eq_prod_roots` to
compare a monic polynomial on the nonpositive real axis when all roots are
real and nonnegative. It treats arbitrary complex scalar normalizations and
does not assume bounded spectra. The scope is the raw nonnegative spectrum;
no claim is made about shifted or symmetrized spectra.
-/

namespace RHClose.NonnegativeSpectrumObstruction

open Filter Polynomial Topology
open scoped BigOperators

noncomputable section

theorem eval_norm_mono_of_nonnegative_roots
    (p : Polynomial ℂ) (hp : p.Monic)
    (hreal : ∀ r ∈ p.roots, r.im = 0)
    (hnonneg : ∀ r ∈ p.roots, 0 ≤ r.re)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖p.eval (-(s : ℂ))‖ ≤ ‖p.eval (-(t : ℂ))‖ := by
  rw [RHClose.BoundedSpectrumObstruction.eval_eq_prod_roots hp,
    RHClose.BoundedSpectrumObstruction.eval_eq_prod_roots hp]
  have hprod : ∀ (q : Multiset ℂ),
      (∀ r ∈ q, ‖(-(s : ℂ)) - r‖ ≤ ‖(-(t : ℂ)) - r‖) →
      ‖q.map (fun r => -(s : ℂ) - r) |>.prod‖ ≤
        ‖q.map (fun r => -(t : ℂ) - r) |>.prod‖ := by
    intro q
    induction q using Multiset.induction_on with
    | empty => intro _; simp
    | cons r q ih =>
        intro h
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
          Multiset.prod_cons, norm_mul, norm_mul]
        have hr := h r (Multiset.mem_cons_self r q)
        have hq := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
        exact mul_le_mul hr hq (norm_nonneg _) (norm_nonneg _)
  apply hprod p.roots
  intro r hr
  have him : r = (r.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [hreal r hr]
  rw [him]
  have hsimp : -(s : ℂ) - (r.re : ℂ) = (-(s + r.re) : ℝ) := by push_cast; ring
  have tsimp : -(t : ℂ) - (r.re : ℂ) = (-(t + r.re) : ℝ) := by push_cast; ring
  rw [hsimp, tsimp, Complex.norm_real, Complex.norm_real]
  rw [Real.norm_of_nonpos, Real.norm_of_nonpos]
  · linarith
  · linarith [hnonneg r hr]
  · linarith [hnonneg r hr]

theorem no_pointwise_limit_of_nonnegative_root_polynomials
    (p : ℕ → Polynomial ℂ) (hmonic : ∀ n, (p n).Monic)
    (hreal : ∀ n r, r ∈ (p n).roots → r.im = 0)
    (hnonneg : ∀ n r, r ∈ (p n).roots → 0 ≤ r.re)
    (c : ℕ → ℂ) (f : ℂ → ℂ) (hf0 : f 0 ≠ 0)
    (hdecay : Tendsto (fun t : ℝ => f (-(t : ℂ))) atTop (𝓝 0)) :
    ¬ (∀ z : ℂ, Tendsto (fun n => c n * (p n).eval z) atTop (𝓝 (f z))) := by
  intro hconv
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖f 0‖ ≤ ‖f (-(t : ℂ))‖ := by
    intro t ht
    have hseq : ∀ n, ‖c n * (p n).eval 0‖ ≤
        ‖c n * (p n).eval (-(t : ℂ))‖ := by
      intro n
      have hev := eval_norm_mono_of_nonnegative_roots (p n) (hmonic n)
        (hreal n) (hnonneg n) (s := 0) (t := t) (by norm_num) ht
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hev) (norm_nonneg _)
    have hlim0 := (hconv 0).norm
    have hlimt := (hconv (-(t : ℂ))).norm
    have hscale : Tendsto (fun n => ‖c n * (p n).eval 0‖) atTop (𝓝 ‖f 0‖) := by
      simpa using hlim0
    have hscale' : Tendsto (fun n => ‖c n * (p n).eval (-(t : ℂ))‖) atTop
        (𝓝 ‖f (-(t : ℂ))‖) := by simpa using hlimt
    exact le_of_tendsto_of_tendsto hscale hscale' (Eventually.of_forall hseq)
  have hzero : ‖f 0‖ ≤ 0 := by
    apply ge_of_tendsto (by simpa using hdecay.norm)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hnorm t ht
  exact hf0 (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

theorem no_locally_uniform_limit_of_nonnegative_root_polynomials
    (p : ℕ → Polynomial ℂ) (hmonic : ∀ n, (p n).Monic)
    (hreal : ∀ n r, r ∈ (p n).roots → r.im = 0)
    (hnonneg : ∀ n r, r ∈ (p n).roots → 0 ≤ r.re)
    (c : ℕ → ℂ) (f : ℂ → ℂ) (hf0 : f 0 ≠ 0)
    (hdecay : Tendsto (fun t : ℝ => f (-(t : ℂ))) atTop (𝓝 0)) :
    ¬ TendstoLocallyUniformly (fun n z => c n * (p n).eval z) f atTop := by
  intro h
  apply no_pointwise_limit_of_nonnegative_root_polynomials p hmonic hreal hnonneg c f hf0 hdecay
  intro z
  exact ((tendstoLocallyUniformly_iff_forall_isCompact.mp h) {z}
    isCompact_singleton).tendsto_at (Set.mem_singleton z)

end
end RHClose.NonnegativeSpectrumObstruction
