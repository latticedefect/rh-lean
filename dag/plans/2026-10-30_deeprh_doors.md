> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The Deep RH doors (2026-10-30)

Tom: "go deep and do both", "do the pole-free deep RH door in lean", "go for it in lean less pencils". Context:
plan 2026-10-29_closing_shot.md §16 (the plain Euler doors for ζ are vacuous: the pole). Deep RH (Conrad) is
meaningful for pole-free L-functions; this plan holds the pole-free door (§1, compiled) and the pole-corrected ζ door
(§2, in progress).

## 1. Pole-free door for L(s, χ), χ ≠ 1 (compiled 2026-10-30 with lean_run_code at 0df444a; standard axioms)

`LFunction_ne_zero_of_deepRH`: for χ : DirichletCharacter ℂ N, [NeZero N], χ ≠ 1, and s₀ with Re s₀ = 1/2, if
Σ_{p<M} χ(p) p^{−s₀} converges as M → ∞, then L(s, χ) ≠ 0 for every Re s > 1/2. Corollary
`chi5_LFunction_ne_zero_of_deepRH`: the χ₅ half of GoldenRH. Unlike ζ's, this hypothesis is not refuted: the
coefficients χ(p) oscillate and L(s, χ) has no pole. Proof: exact Abel summation (the continuation P = −Σ' g), the k ≥ 2
prime-power part H holomorphic on Re s > 1/2, Mathlib's `LSeries_eulerProduct_exp_log` giving L = exp(H + P) on Re s > 1,
and the identity theorem on the half-plane. `#print axioms` of both: `[propext, Classical.choice, Quot.sound]`.
Not yet frozen as statements (its `noncomputable def`s need a Definitions bundle under the gates). Full source verbatim:

```lean
import Mathlib
import Theorems.Thm_RH_Golden_chi5_ne_one
open Complex Filter Topology

namespace DeepRHProbe
variable {N : ℕ} (χ : DirichletCharacter ℂ N)

noncomputable def b (s : ℂ) (n : ℕ) : ℂ := if n.Prime then χ n * (n:ℂ)^(-s) else 0
noncomputable def A (s₀ : ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range n, b χ s₀ k
noncomputable def g (s₀ s : ℂ) (n : ℕ) : ℂ :=
  A χ s₀ (n+1) * (((n:ℂ)+1)^(-(s-s₀)) - (n:ℂ)^(-(s-s₀)))
noncomputable def P (s₀ s : ℂ) : ℂ := - ∑' n, g χ s₀ s n

lemma abel_identity (c f : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range M, c n * f n =
      (∑ k ∈ Finset.range M, c k) * f M -
        ∑ n ∈ Finset.range M, (∑ k ∈ Finset.range (n+1), c k) * (f (n+1) - f n) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ c M,
      Finset.sum_range_succ (fun n => (∑ k ∈ Finset.range (n+1), c k) * (f (n+1) - f n)) M,
      Finset.sum_range_succ c M]
    ring

lemma b_mul (s₀ s : ℂ) (n : ℕ) : b χ s₀ n * (n:ℂ)^(-(s-s₀)) = b χ s n := by
  unfold b
  split_ifs with h
  · have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne_zero
    rw [mul_assoc, ← cpow_add _ _ hn]; congr 2; ring
  · simp

lemma A_one (s₀ : ℂ) : A χ s₀ 1 = 0 := by simp [A, b, Nat.not_prime_zero]

lemma primesBelow_sum (s : ℂ) (M : ℕ) :
    ∑ p ∈ M.primesBelow, χ p * (p:ℂ)^(-s) = ∑ n ∈ Finset.range M, b χ s n := by
  rw [Nat.primesBelow, Finset.sum_filter]; rfl

lemma norm_cpow_succ_sub_le (n : ℕ) (hn : 1 ≤ n) (w : ℂ) (δ R : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ w.re)
    (hR : ‖w‖ ≤ R) :
    ‖((n:ℂ)+1)^(-w) - (n:ℂ)^(-w)‖ ≤ R * (n:ℝ)^(-δ-1) := by
  have hw : w ≠ 0 := by
    intro h; rw [h] at hδ; simp at hδ; linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => (y:ℂ)^(-w)) (f' := fun y : ℝ => (-w) * (y:ℂ)^(-w-1))
    (s := Set.Icc (n:ℝ) (n+1)) (x := n) (y := n+1) (C := R * (n:ℝ)^(-δ-1)) ?_ ?_ (convex_Icc _ _)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  · simpa using key
  · intro x hx
    have hx0 : x ≠ 0 := (by have := hx.1; linarith : (0:ℝ) < x).ne'
    exact (hasDerivAt_ofReal_cpow_const hx0 (neg_ne_zero.mpr hw)).hasDerivWithinAt
  · intro x hx
    have hxpos : 0 < x := by have := hx.1; linarith
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (-w-1).re = -w.re - 1 := by simp
    rw [hre]
    have h1 : x ^ (-w.re - 1) ≤ (n:ℝ) ^ (-w.re - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by linarith)
    have h2 : (n:ℝ) ^ (-w.re - 1) ≤ (n:ℝ) ^ (-δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    have h3 : 0 ≤ x ^ (-w.re - 1) := by positivity
    calc ‖w‖ * x ^ (-w.re - 1) ≤ R * (n:ℝ)^(-δ-1) := by
          apply mul_le_mul hR (h1.trans h2) h3 ((norm_nonneg _).trans hR)

lemma g_bound (s₀ s : ℂ) (B δ R : ℝ) (hB : ∀ n, ‖A χ s₀ n‖ ≤ B) (hδ0 : 0 < δ)
    (hδ : δ ≤ (s - s₀).re) (hR : ‖s - s₀‖ ≤ R) (n : ℕ) :
    ‖g χ s₀ s n‖ ≤ B * R * (n:ℝ)^(-δ-1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g, A_one]
    rw [Real.zero_rpow (by linarith)]; simp
  · unfold g
    rw [norm_mul, mul_assoc]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    exact mul_le_mul (hB _) (norm_cpow_succ_sub_le n hn _ δ R hδ0 hδ hR) (norm_nonneg _) hB0

lemma summable_bound (C δ : ℝ) (hδ0 : 0 < δ) : Summable (fun n : ℕ => C * (n:ℝ)^(-δ-1)) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left C

lemma partial_eq (s₀ s : ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range M, b χ s n =
      A χ s₀ M * (M:ℂ)^(-(s-s₀)) - ∑ n ∈ Finset.range M, g χ s₀ s n := by
  have := abel_identity (b χ s₀) (fun n => (n:ℂ)^(-(s-s₀))) M
  simp only [b_mul] at this
  rw [this]; unfold g A; push_cast; rfl

lemma tendsto_boundary (s₀ s : ℂ) (B : ℝ) (hB : ∀ n, ‖A χ s₀ n‖ ≤ B) (hw : 0 < (s - s₀).re) :
    Tendsto (fun M : ℕ => A χ s₀ M * (M:ℂ)^(-(s-s₀))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => B * (M:ℝ)^(-(s-s₀).re)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul B
  apply squeeze_zero_norm' _ h1
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hM]
  simp only [neg_re]
  exact mul_le_mul_of_nonneg_right (hB M) (by positivity)

lemma tendsto_P (s₀ s : ℂ) (B : ℝ) (hB : ∀ n, ‖A χ s₀ n‖ ≤ B) (hw : 0 < (s - s₀).re) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, b χ s n) atTop (𝓝 (P χ s₀ s)) := by
  have hs : Summable (g χ s₀ s) :=
    (summable_bound (B * ‖s - s₀‖) _ hw).of_norm_bounded
      (g_bound χ s₀ s B _ _ hB hw le_rfl le_rfl)
  simp_rw [partial_eq χ s₀ s]
  have := (tendsto_boundary χ s₀ s B hB hw).sub hs.hasSum.tendsto_sum_nat
  rw [zero_sub] at this
  exact this

lemma differentiableAt_P (s₀ s : ℂ) (B : ℝ) (hB : ∀ n, ‖A χ s₀ n‖ ≤ B) (hw : 0 < (s - s₀).re) :
    DifferentiableAt ℂ (P χ s₀) s := by
  set δ := (s - s₀).re / 2
  set R := ‖s - s₀‖ + 1
  have hδ : 0 < δ := by positivity
  let U : Set ℂ := {z | δ < (z - s₀).re} ∩ {z | ‖z - s₀‖ < R}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.sub continuous_const))
    · exact isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hsU : s ∈ U := ⟨by show δ < _; simp only [δ]; linarith, by show _ < R; simp only [R]; linarith⟩
  have hD : DifferentiableOn ℂ (fun z => ∑' n, g χ s₀ z n) U := by
    apply differentiableOn_tsum_of_summable_norm (summable_bound (B * R) δ hδ) _ hU
    · intro n z hz
      exact g_bound χ s₀ z B δ R hB hδ hz.1.le hz.2.le n
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : (fun z => g χ s₀ z 0) = fun _ => (0:ℂ) := by funext z; simp [g, A_one]
        rw [this]; exact differentiableOn_const _
      · intro z hz
        apply DifferentiableAt.differentiableWithinAt
        unfold g
        apply DifferentiableAt.const_mul
        apply DifferentiableAt.sub
        · apply DifferentiableAt.const_cpow (by fun_prop)
          left; norm_cast
        · apply DifferentiableAt.const_cpow (by fun_prop)
          left; exact_mod_cast hn.ne'
  have := (hD s hsU).differentiableAt (hU.mem_nhds hsU)
  exact this.neg

noncomputable def z (s : ℂ) (p : Nat.Primes) : ℂ := χ p * ((p:ℕ):ℂ)^(-s)
noncomputable def h (s : ℂ) (p : Nat.Primes) : ℂ := -log (1 - z χ s p) - z χ s p
noncomputable def H (s : ℂ) : ℂ := ∑' p, h χ s p

lemma norm_z_le (s : ℂ) (p : Nat.Primes) : ‖z χ s p‖ ≤ ((p:ℕ):ℝ)^(-s.re) := by
  unfold z
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  have := DirichletCharacter.norm_le_one χ (p : ZMod N)
  calc ‖χ ↑↑p‖ * ((p:ℕ):ℝ) ^ (-s.re) ≤ 1 * ((p:ℕ):ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

lemma norm_z_le' (σ₁ : ℝ) (hσ : 0 < σ₁) (s : ℂ) (hs : σ₁ < s.re) (p : Nat.Primes) :
    ‖z χ s p‖ ≤ ((p:ℕ):ℝ)^(-σ₁) ∧ ((p:ℕ):ℝ)^(-σ₁) ≤ (2:ℝ)^(-σ₁) := by
  have hp1 : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.one_lt.le
  have hp2 : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.two_le
  refine ⟨(norm_z_le χ s p).trans ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)

lemma h_bound (σ₁ : ℝ) (hσ : 0 < σ₁) (s : ℂ) (hs : σ₁ < s.re) (p : Nat.Primes) :
    ‖h χ s p‖ ≤ ((p:ℕ):ℝ)^(-2*σ₁) * (1 - (2:ℝ)^(-σ₁))⁻¹ / 2 := by
  obtain ⟨h1, h2⟩ := norm_z_le' χ σ₁ hσ s hs p
  have hc : (2:ℝ)^(-σ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hzlt : ‖-z χ s p‖ < 1 := by rw [norm_neg]; linarith
  have key := norm_log_one_add_sub_self_le hzlt
  have e : h χ s p = -(log (1 + -z χ s p) - -z χ s p) := by
    unfold h; rw [← sub_eq_add_neg]; ring
  rw [e, norm_neg]
  refine key.trans ?_
  rw [norm_neg]
  have hz0 := norm_nonneg (z χ s p)
  have hsq : ‖z χ s p‖^2 ≤ ((p:ℕ):ℝ)^(-2*σ₁) := by
    have : ((p:ℕ):ℝ)^(-2*σ₁) = (((p:ℕ):ℝ)^(-σ₁))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [this]; exact pow_le_pow_left₀ hz0 h1 2
  have hinv : (1 - ‖z χ s p‖)⁻¹ ≤ (1 - (2:ℝ)^(-σ₁))⁻¹ := by
    apply inv_anti₀ (by linarith) (by linarith)
  have : 0 ≤ (1 - ‖z χ s p‖)⁻¹ := inv_nonneg.mpr (by linarith)
  gcongr

lemma summable_h_bound (σ₁ : ℝ) (hσ : 1/2 < σ₁) :
    Summable (fun p : Nat.Primes => ((p:ℕ):ℝ)^(-2*σ₁) * (1 - (2:ℝ)^(-σ₁))⁻¹ / 2) := by
  have := (Nat.Primes.summable_rpow (r := -2*σ₁)).mpr (by linarith)
  exact (this.mul_right _).div_const _

lemma differentiableOn_h (σ₁ : ℝ) (hσ : 0 < σ₁) (p : Nat.Primes) :
    DifferentiableOn ℂ (fun s => h χ s p) {s | σ₁ < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hc : (2:ℝ)^(-σ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨h1, h2⟩ := norm_z_le' χ σ₁ hσ s hs p
  have hzlt : ‖-z χ s p‖ < 1 := by rw [norm_neg]; linarith
  have hdz : DifferentiableAt ℂ (fun s => z χ s p) s := by
    unfold z
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.const_cpow (by fun_prop)
    left; exact_mod_cast p.prop.ne_zero
  unfold h
  apply DifferentiableAt.sub _ hdz
  apply DifferentiableAt.neg
  apply DifferentiableAt.clog (by fun_prop)
  rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one hzlt

lemma differentiableAt_H (s : ℂ) (hs : 1/2 < s.re) : DifferentiableAt ℂ (H χ) s := by
  set σ₁ := (s.re + 1/2)/2
  have hσ : 1/2 < σ₁ := by simp only [σ₁]; linarith
  have hU : IsOpen {s : ℂ | σ₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ {s : ℂ | σ₁ < s.re} := by show σ₁ < s.re; simp only [σ₁]; linarith
  have hD : DifferentiableOn ℂ (H χ) {s : ℂ | σ₁ < s.re} :=
    differentiableOn_tsum_of_summable_norm (summable_h_bound σ₁ hσ)
      (differentiableOn_h χ σ₁ (by linarith)) hU
      (fun p w hw => h_bound χ σ₁ (by linarith) w hw p)
  exact (hD s hsU).differentiableAt (hU.mem_nhds hsU)

lemma norm_b_le (s : ℂ) (n : ℕ) : ‖b χ s n‖ ≤ (n:ℝ)^(-s.re) := by
  unfold b
  split_ifs with hn
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn.pos, neg_re]
    have := DirichletCharacter.norm_le_one χ (n : ZMod N)
    calc ‖χ n‖ * (n:ℝ) ^ (-s.re) ≤ 1 * (n:ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  · simp only [norm_zero]; positivity

lemma tsum_z_eq_P (s₀ s : ℂ) (B : ℝ) (hB : ∀ n, ‖A χ s₀ n‖ ≤ B) (hw : 0 < (s - s₀).re)
    (hs : 1 < s.re) : ∑' p, z χ s p = P χ s₀ s := by
  have hsum : Summable (b χ s) :=
    (Real.summable_nat_rpow.mpr (by linarith)).of_norm_bounded (norm_b_le χ s)
  have e : ∑' p, z χ s p = ∑' n, b χ s n := by
    have := tsum_subtype {p : ℕ | p.Prime} (fun n => χ n * (n:ℂ)^(-s))
    refine this.trans ?_
    congr 1; funext n
    simp [Set.indicator_apply, b]
  rw [e]
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat (tendsto_P χ s₀ s B hB hw)

lemma tsum_log_eq (s₀ s : ℂ) (B : ℝ) (hB : ∀ n, ‖A χ s₀ n‖ ≤ B) (hw : 0 < (s - s₀).re)
    (hs : 1 < s.re) :
    ∑' p : Nat.Primes, -log (1 - χ p * ((p:ℕ):ℂ)^(-s)) = H χ s + P χ s₀ s := by
  have hh : Summable (h χ s) :=
    (summable_h_bound (3/4) (by norm_num)).of_norm_bounded
      (fun p => h_bound χ (3/4) (by norm_num) s (by linarith) p)
  have hz : Summable (z χ s) :=
    ((Nat.Primes.summable_rpow (r := -s.re)).mpr (by linarith)).of_norm_bounded (norm_z_le χ s)
  rw [← tsum_z_eq_P χ s₀ s B hB hw hs, H, ← hh.tsum_add hz]
  congr 1; funext p; simp [h, z]

end DeepRHProbe

open DeepRHProbe in
theorem LFunction_ne_zero_of_deepRH {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (s₀ : ℂ) (hs₀ : s₀.re = 1/2)
    (h : ∃ L, Tendsto (fun M : ℕ => ∑ p ∈ M.primesBelow, χ p * (p:ℂ)^(-s₀)) atTop (𝓝 L)) :
    ∀ s : ℂ, 1/2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨L, hL⟩ := h
  have hA : Tendsto (A χ s₀) atTop (𝓝 L) := by
    simp only [primesBelow_sum] at hL; exact hL
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hA)
  have hB' : ∀ n, ‖A χ s₀ n‖ ≤ B := fun n => hB _ ⟨n, rfl⟩
  let U : Set ℂ := {s | 1/2 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hw : ∀ s ∈ U, 0 < (s - s₀).re := by
    intro s hs; simp only [sub_re, hs₀]; have : 1/2 < s.re := hs; linarith
  let G : ℂ → ℂ := fun s => cexp (H χ s + P χ s₀ s)
  have hG : DifferentiableOn ℂ G U := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    exact ((differentiableAt_H χ s hs).add (differentiableAt_P χ s₀ s B hB' (hw s hs))).cexp
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ G U := hG.analyticOnNhd hUo
  have h2U : (2:ℂ) ∈ U := by show (1:ℝ)/2 < (2:ℂ).re; norm_num
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2:ℂ)] G := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
    have hs' : 1 < s.re := hs
    have hsU : s ∈ U := by show (1:ℝ)/2 < s.re; linarith
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs',
      ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs',
      tsum_log_eq χ s₀ s B hB' (hw s hsU) hs']
  have hEq := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt _).isPreconnected
    h2U heq
  intro s hs
  rw [hEq hs]
  exact Complex.exp_ne_zero _

theorem chi5_LFunction_ne_zero_of_deepRH (s₀ : ℂ) (hs₀ : s₀.re = 1/2)
    (h : ∃ L, Tendsto (fun M : ℕ => ∑ p ∈ M.primesBelow, RH.Golden.chi5 p * (p:ℂ)^(-s₀))
      atTop (𝓝 L)) :
    ∀ s : ℂ, 1/2 < s.re → DirichletCharacter.LFunction RH.Golden.chi5 s ≠ 0 :=
  LFunction_ne_zero_of_deepRH RH.Golden.chi5 RH.Golden.chi5_ne_one s₀ hs₀ h
```

## 2. Pole-corrected door for ζ (compiled 2026-10-30 with lean_run_code at 0df444a; standard axioms)

`ZetaPoleDoor.zeta_pole_corrected_door`: with C_N(s) = ∏_{p<N}(1 − p^{−s}) · exp(∫_{(1,N]} t^{−s}(1 − 1/t)/log t dt), if C_N → g
locally uniformly on {Re s > 1/2}, then ζ(s) ≠ 0 for every Re s > 1/2 (the root's leaf). `#print axioms`:
`[propext, Classical.choice, Quot.sound]`. Mechanism: each correction is a Mellin transform of a bounded kernel (entire
in s); on Re s > 1, E′(s) = −(1/(s − 1) − 1/s), so F(s) = exp(E(s))(1 − 1/s) is constant c ≠ 0 there (no Frullani
evaluation needed); hence g·(s − 1)·ζ = c·s on Re s > 1, extended by the identity theorem to the slit half-plane
(star-convex about 3/4); a zero of ζ there would force c·s = 0.
**Not vacuous (argued, not formalised):** the kernel differs from 1/log t by pieces converging locally uniformly on
Re s > 0; under RH, π(x) = li(x) + O(√x log x), so by partial summation Σ_{p<N} p^{−s} − ∫_2^N t^{−s}/log t dt converges
locally uniformly on Re s > 1/2, and the k ≥ 2 prime-power terms converge there; so RH implies the hypothesis. With the
door, the hypothesis is therefore equivalent to RH (the RH ⇒ hypothesis direction is classical, not in Lean).
The full verbatim source is in this session's transcript (2026-10-30, the pole-corrected door agent's report); it is to
be regenerated into a Solution when frozen. Key statement:

```lean
theorem zeta_pole_corrected_door (g : ℂ → ℂ)
    (hg : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
        Complex.exp (∫ t in Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
      g atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0
```
