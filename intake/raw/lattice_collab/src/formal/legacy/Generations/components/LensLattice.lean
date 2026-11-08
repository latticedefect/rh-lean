import Mathlib

/-!
# The de Branges function as a lens-weighted lattice sum, inside the strip

`deBranges_zeta_form` wrote `ξ' + cξ = s(s-1)Γℝ(s) · ((c + L)ζ + ζ')` (`L` the lens). With the lattice pinning of ζ
(`zeta_lattice`) this file writes the bracket, for every `N ≥ 1` and every `s` in `Re s > 0`, `s ≠ 1`, as

`(c + L)ζ + ζ' = Σ_{n ≤ N} (c + L(s) - log n) n^{-s} + N^{1-s}/(s-1) · (c + L(s) - log N - 1/(s-1)) + ε_N(s)`,

where `ε_N = (c + L) R_N + R_N'` (`R_N` the lattice remainder), with an explicit bound (Cauchy estimate on a disc).

* `hasDerivAt_latticeSum`, `deriv_zeta_lattice`: the derivative of the lattice representation.
* **`deBranges_lens_lattice`**: the exact identity.
* **`norm_lensLattice_err_le`**: `‖ε_N(s)‖ ≤ ‖c + L‖ ‖s‖ B(N, σ) + (‖s‖ + r) B(N, σ - r)/r` for `0 < r < σ`,
  `r < ‖s - 1‖`, where `B(N, σ) = N^{-σ-1} + N^{-σ}/σ`.

So the remaining inequality has an exact lattice form: each integer `n ≤ N` enters with weight `c + L(s) - log n`,
its log-distance from the lens level. The polar term vanishes to leading order at `log N = c + Re L(s)`.
-/

open Complex Real Set Filter Topology Metric

namespace Generations

/-- `B(N, σ) = N^{-σ-1} + N^{-σ}/σ`, the lattice pinning scale. -/
noncomputable def pinScale (N : ℕ) (σ : ℝ) : ℝ := (N : ℝ) ^ (-(σ + 1)) + (N : ℝ) ^ (-σ) / σ

lemma hasDerivAt_latticeSum (N : ℕ) (s : ℂ) :
    HasDerivAt (latticeSum N) (∑ n ∈ Finset.Icc 1 N, -(Complex.log n * (n : ℂ) ^ (-s))) s := by
  unfold latticeSum
  have h : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-(Complex.log n * (n : ℂ) ^ (-s))) s := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
    have := (hasDerivAt_id s).neg.const_cpow (c := (n : ℂ)) (Or.inl hn0)
    convert this using 1
    simp; ring
  exact HasDerivAt.fun_sum h

lemma hasDerivAt_polar {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1))
      (-(Complex.log N) * (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2) s := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hs : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hf : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub (1 : ℂ)
  have h1 : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z)) ((N : ℂ) ^ (1 - s) * Complex.log N * (-1)) s :=
    hf.const_cpow (Or.inl hN0)
  have h2 := h1.div ((hasDerivAt_id' s).sub_const 1) hs
  convert h2 using 1
  field_simp

lemma differentiableAt_latticeSum (N : ℕ) (s : ℂ) : DifferentiableAt ℂ (latticeSum N) s :=
  (hasDerivAt_latticeSum N s).differentiableAt

/-- The derivative of the lattice representation of ζ. -/
theorem deriv_zeta_lattice {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s = (∑ n ∈ Finset.Icc 1 N, -(Complex.log n * (n : ℂ) ^ (-s)))
      + (-(Complex.log N) * (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2)
      + deriv (latticeRem N) s := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : riemannZeta =ᶠ[𝓝 s]
      fun z => latticeSum N z + (N : ℂ) ^ (1 - z) / (z - 1) + latticeRem N z := by
    filter_upwards [hU.mem_nhds ⟨hs0, hs1⟩] with z hz
    exact zeta_lattice hN hz.1 hz.2
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_latticeSum N s).add (hasDerivAt_polar hN hs1)).add
    (differentiableAt_latticeRem hN hs0 hs1).hasDerivAt
  exact h.deriv

/-- **The de Branges bracket as a lens-weighted lattice sum** (exact, `Re s > 0`, `s ≠ 1`). -/
theorem deBranges_lens_lattice (c : ℂ) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    (c + lens s) * riemannZeta s + deriv riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (c + lens s - Complex.log n) * (n : ℂ) ^ (-s)
      + (N : ℂ) ^ (1 - s) / (s - 1) * (c + lens s - Complex.log N - 1 / (s - 1))
      + ((c + lens s) * latticeRem N s + deriv (latticeRem N) s) := by
  have hs : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [zeta_lattice hN hs0 hs1, deriv_zeta_lattice hN hs0 hs1]
  set A : ℂ := c + lens s with hA
  set P : ℂ := (N : ℂ) ^ (1 - s) / (s - 1) with hP
  have hS : A * latticeSum N s + ∑ n ∈ Finset.Icc 1 N, -(Complex.log n * (n : ℂ) ^ (-s))
      = ∑ n ∈ Finset.Icc 1 N, (A - Complex.log n) * (n : ℂ) ^ (-s) := by
    rw [latticeSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hPol : A * P + (-(Complex.log N) * (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2)
      = P * (A - Complex.log N - 1 / (s - 1)) := by
    rw [hP]; field_simp; ring
  calc A * (latticeSum N s + P + latticeRem N s)
        + ((∑ n ∈ Finset.Icc 1 N, -(Complex.log n * (n : ℂ) ^ (-s)))
          + (-(Complex.log N) * (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2)
          + deriv (latticeRem N) s)
      = (A * latticeSum N s + ∑ n ∈ Finset.Icc 1 N, -(Complex.log n * (n : ℂ) ^ (-s)))
        + (A * P + (-(Complex.log N) * (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2))
        + (A * latticeRem N s + deriv (latticeRem N) s) := by ring
    _ = _ := by rw [hS, hPol]

/-! ### The error bound -/

lemma norm_latticeRem_le_pinScale {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : 0 < w.re) :
    ‖latticeRem N w‖ ≤ ‖w‖ * pinScale N w.re :=
  (norm_zeta_lattice_remainder_le hN hw).trans
    (mul_le_mul_of_nonneg_left (tsum_shift_rpow_le hN hw) (norm_nonneg _))

lemma pinScale_anti {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pinScale N b ≤ pinScale N a := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  unfold pinScale
  have e1 : (N : ℝ) ^ (-(b + 1)) ≤ (N : ℝ) ^ (-(a + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have e2 : (N : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-a) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have e3 : (N : ℝ) ^ (-b) / b ≤ (N : ℝ) ^ (-a) / a := by
    calc (N : ℝ) ^ (-b) / b ≤ (N : ℝ) ^ (-a) / b := div_le_div_of_nonneg_right e2 (by linarith)
      _ ≤ (N : ℝ) ^ (-a) / a := div_le_div_of_nonneg_left (by positivity) ha hab
  linarith

/-- **The error of the lens-weighted lattice form**, by a Cauchy estimate on the disc of radius `r`. -/
theorem norm_lensLattice_err_le (c : ℂ) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} {r : ℝ} (hr : 0 < r)
    (hrσ : r < s.re) (hr1 : r < ‖s - 1‖) :
    ‖(c + lens s) * latticeRem N s + deriv (latticeRem N) s‖
      ≤ ‖c + lens s‖ * (‖s‖ * pinScale N s.re) + (‖s‖ + r) * pinScale N (s.re - r) / r := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hr1; linarith
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_latticeRem_le_pinScale hN hs0) (norm_nonneg _)
  · -- Cauchy estimate
    have hclosed : ∀ w ∈ closedBall s r, s.re - r ≤ w.re ∧ w ≠ 1 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      constructor
      · have := Complex.abs_re_le_norm (w - s)
        rw [Complex.sub_re] at this
        have := abs_le.mp (this.trans hw)
        linarith [this.1]
      · intro h
        rw [h] at hw
        have : ‖s - 1‖ ≤ r := by rw [norm_sub_rev]; exact hw
        linarith
    have hdiff : DifferentiableOn ℂ (latticeRem N) (closure (ball s r)) := by
      rw [closure_ball s hr.ne']
      intro w hw
      obtain ⟨hre, hw1⟩ := hclosed w hw
      exact (differentiableAt_latticeRem hN (by linarith) hw1).differentiableWithinAt
    have hbound : ∀ w ∈ sphere s r, ‖latticeRem N w‖ ≤ (‖s‖ + r) * pinScale N (s.re - r) := by
      intro w hw
      have hwc : w ∈ closedBall s r := sphere_subset_closedBall hw
      obtain ⟨hre, _⟩ := hclosed w hwc
      have hwpos : 0 < w.re := by linarith
      have hnorm : ‖w‖ ≤ ‖s‖ + r := by
        rw [mem_sphere, dist_eq_norm] at hw
        calc ‖w‖ = ‖s + (w - s)‖ := by ring_nf
          _ ≤ ‖s‖ + ‖w - s‖ := norm_add_le _ _
          _ = ‖s‖ + r := by rw [hw]
      have hps : pinScale N w.re ≤ pinScale N (s.re - r) := pinScale_anti hN (by linarith) hre
      have hpsnn : 0 ≤ pinScale N w.re := by unfold pinScale; positivity
      calc ‖latticeRem N w‖ ≤ ‖w‖ * pinScale N w.re := norm_latticeRem_le_pinScale hN hwpos
        _ ≤ (‖s‖ + r) * pinScale N (s.re - r) :=
            mul_le_mul hnorm hps hpsnn (by positivity)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff.diffContOnCl hbound

end Generations
