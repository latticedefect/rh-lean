import Mathlib
set_option maxHeartbeats 4000000
-- PORT of Prove2me closure of Bochner_bochner_theorem (inlined; platform Definitions/Theorems imports replaced by inline sections)

-- port helper (same pattern as the platform's p2m_exact_reverting): revert the context, then elaborate the term against the goal
open Lean Elab Tactic Meta in
elab "port_exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "port_exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

-- ===== Definitions.Def_PositiveDefinite =====
section Def_1

namespace Bochner

/-- A function `f : ℝ → ℂ` is **positive-definite** if, for every finite family of points
`x_1, …, x_n ∈ ℝ` and complex coefficients `c_1, …, c_n`, the associated Hermitian quadratic
form `∑_{i,j} conj(c_i) c_j f(x_i - x_j)` is real (has zero imaginary part) and nonnegative. -/
def IsPositiveDefinite (f : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * f (x i - x j)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * f (x i - x j)).re

/-- `f 0` is real: `(f 0).im = 0`. Take `n = 1`, the single point `0`, coefficient `1`. -/
theorem IsPositiveDefinite.zero_im {f : ℝ → ℂ} (hf : IsPositiveDefinite f) : (f 0).im = 0 := by
  have h := (hf 1 ![0] ![1]).1
  simpa using h

/-- `f 0` is nonnegative (and real, by `zero_im`). -/
theorem IsPositiveDefinite.zero_nonneg {f : ℝ → ℂ} (hf : IsPositiveDefinite f) :
    0 ≤ (f 0).re := by
  have h := (hf 1 ![0] ![1]).2
  simpa using h

/-- A positive-definite function is **Hermitian-symmetric**: `f (-x) = conj (f x)`. Take `n = 2`,
points `(0, x)`, and test both `c = (1, 1)` and `c = (1, i)`; the vanishing imaginary part of the
resulting quadratic form in each case pins down, respectively, the real and imaginary parts of
`f (-x) - conj (f x)`. -/
theorem IsPositiveDefinite.conj_neg {f : ℝ → ℂ} (hf : IsPositiveDefinite f) (x : ℝ) :
    f (-x) = starRingEnd ℂ (f x) := by
  have hA : (f 0).im = 0 := hf.zero_im
  have e1 : (2 * f 0 + f (-x) + f x).im = 0 := by
    have h := (hf 2 ![0, x] ![1, 1]).1
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        starRingEnd ℂ (![(1 : ℂ), 1] i) * ![(1 : ℂ), 1] j *
          f (![(0 : ℝ), x] i - ![(0 : ℝ), x] j))
        = 2 * f 0 + f (-x) + f x := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul, sub_self, sub_zero, zero_sub]
      ring
    rwa [hsum] at h
  have e2 : (2 * f 0 + Complex.I * (f (-x) - f x)).im = 0 := by
    have h := (hf 2 ![0, x] ![1, Complex.I]).1
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        starRingEnd ℂ (![(1 : ℂ), Complex.I] i) * ![(1 : ℂ), Complex.I] j *
          f (![(0 : ℝ), x] i - ![(0 : ℝ), x] j))
        = 2 * f 0 + Complex.I * (f (-x) - f x) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul, sub_self, sub_zero, zero_sub, Complex.conj_I]
      have hII : (-Complex.I) * Complex.I * f 0 = f 0 := by
        rw [neg_mul, Complex.I_mul_I]; ring
      rw [hII]
      ring
    rwa [hsum] at h
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at e1 e2
  norm_num at e1 e2
  refine Complex.ext ?_ ?_
  · simp only [Complex.conj_re]; nlinarith [e1, e2, hA]
  · simp only [Complex.conj_im]; nlinarith [e1, e2, hA]

/-- The (real part of the) Fourier transform of `f : ℝ → ℂ` at frequency `ξ`:
`∫ f(x) e^{-i2πξx} dx`. -/
noncomputable def fourierTransform (f : ℝ → ℂ) (ξ : ℝ) : ℝ :=
  (∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ξ * x)) * f x).re

end Bochner

end Def_1

-- ===== Solution of Bochner.posDef_continuous_extension =====
section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory Metric Topology Bochner
open scoped ENNReal NNReal BigOperators ComplexConjugate

/-
The uniform-grid Riemann-sum approximation below (`norm_intervalIntegral_sub_smul_le`
through `exists_close_double_sum`) follows the accepted proof of the real-valued twin
of this statement, `ClockRoPE.posDef_continuous_extension`, by PupAtlas. That machinery
is already stated for complex-valued kernels `H : ℝ → ℝ → ℂ` and says nothing about
positive-definiteness, so it transfers unchanged. What is new here is the complex-valued
positive-definiteness step: `Bochner.IsPositiveDefinite` constrains a Hermitian form in
`f` itself rather than in a real kernel read into `ℂ`.
-/

namespace BochnerPD

/-- One-cell rectangle estimate for interval integrals: if `G` is continuous on `[u,v]`
(with `u ≤ v`) and stays within `κ` of `G t` there, then the interval integral is within
`(v-u)·κ` of the rectangle value. -/
lemma norm_intervalIntegral_sub_smul_le {G : ℝ → ℂ} {u v t κ : ℝ} (hu : u ≤ v)
    (ht : t ∈ Set.Icc u v) (hGc : ContinuousOn G (Set.Icc u v))
    (hG : ∀ x ∈ Set.Icc u v, ‖G x - G t‖ ≤ κ) :
    ‖(∫ x in u..v, G x) - (v - u) • G t‖ ≤ (v - u) * κ := by
  have hI : IntervalIntegrable G volume u v := hGc.intervalIntegrable_of_Icc hu
  have h2 : (∫ x in u..v, (G x - G t)) = (∫ x in u..v, G x) - (v - u) • G t := by
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const]
    rw [intervalIntegral.integral_const]
  refine calc ‖(∫ x in u..v, G x) - (v - u) • G t‖
    _ = ‖∫ x in u..v, (G x - G t)‖ := congrArg norm h2.symm
    _ ≤ κ * |v - u| := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun x hx => hG x (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hu ▸ hx)))
    _ = (v - u) * κ := by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; ring

/-- Split the integral over `[A 0, A n]` into the sum of integrals over the consecutive cells
`[A i, A (i+1)]`. -/
theorem integral_cells {g : ℝ → ℂ} (hg : Continuous g) (δ : ℝ) (A : ℕ → ℝ)
    (hA : ∀ i, A (i + 1) = A i + δ) : ∀ n : ℕ,
    ∫ x in A 0..(A n), g x = ∑ i ∈ Finset.range n, ∫ x in A i..A (i + 1), g x := by
  intro n
  induction' n with n ih
  · rw [Finset.sum_range_zero]
    exact intervalIntegral.integral_same
  · rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), ih]

/-- Re-indexing a sum over `Finset.range n` as a sum over `Fin n`. -/
lemma range_sum_eq_fin_sum {α} [AddCommMonoid α] (n : ℕ) (F : ℕ → α) :
    ∑ i ∈ Finset.range n, F i = ∑ i : Fin n, F i.val := by
  classical
    have himg : ((Finset.univ : Finset (Fin n)).image Fin.val : Finset ℕ) = Finset.range n := by
      ext i
      rw [Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact a.2
      · intro hi
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [← himg]
    exact Finset.sum_image Fin.val_injective.injOn

/-- Two-variable version of `range_sum_eq_fin_sum`. -/
lemma range_double_sum_eq_fin_sum {α} [AddCommMonoid α] (n : ℕ) (F : ℕ → ℕ → α) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j =
      ∑ i : Fin n, ∑ j : Fin n, F i.val j.val := by
  classical
    refine (range_sum_eq_fin_sum n (fun i => ∑ j ∈ Finset.range n, F i j)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact range_sum_eq_fin_sum n (F ↑i)

/-- A continuous kernel's double integral over `[a,b]²` is arbitrarily close to diagonal
Riemann sums on the uniform grid. -/
lemma exists_close_double_sum {H : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (Hc : Continuous (Function.uncurry H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (δ : ℝ) (t : ℕ → ℝ), (0 : ℝ) < (n : ℝ) ∧ δ = (b - a) / (n : ℝ) ∧
      ‖(∫ x in a..b, ∫ y in a..b, H x y) -
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))‖ ≤ ε := by
  by_cases hlt : a < b
  · set g : ℝ → ℂ := fun x => ∫ y in a..b, H x y with hgdef
    have hg_cont : Continuous g := by
      show Continuous (fun x => ∫ y in a..b, H x y)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' Hc a b
    set L := b - a with hL
    have hL0 : 0 < L := sub_pos.mpr hlt
    obtain ⟨η₁, hη₁0, h1⟩ := Metric.uniformContinuousOn_iff_le.1
        (IsCompact.uniformContinuousOn_of_continuous
          (isCompact_Icc : IsCompact (Set.Icc a b)) hg_cont.continuousOn)
        (ε / (2 * L)) (div_pos hε (by positivity))
    obtain ⟨η₂, hη₂0, h2⟩ := Metric.uniformContinuousOn_iff_le.1
        (IsCompact.uniformContinuousOn_of_continuous
          ((isCompact_Icc : IsCompact (Set.Icc a b)).prod isCompact_Icc) Hc.continuousOn)
        (ε / (2 * L * L)) (div_pos hε (by positivity))
    set η := min η₁ η₂ with hηdef
    have hη0 : 0 < η := lt_min hη₁0 hη₂0
    obtain ⟨n, hn⟩ := exists_nat_gt (L / η)
    have hn0 : (0 : ℝ) < (n : ℝ) := div_pos hL0 hη0 |> lt_of_lt_of_le <| le_of_lt hn
    set δ := L / (n : ℝ) with hδdef
    have hδ0 : 0 < δ := div_pos hL0 hn0
    have hδlt : δ < η := by
      rw [hδdef]
      refine (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mpr ?_
      rw [mul_comm]
      have h'' := mul_lt_mul_of_pos_right hn hη0
      rwa [div_mul_cancel₀ L (ne_of_gt hη0)] at h''
    have hδlt₁ : δ < η₁ := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδlt₂ : δ < η₂ := lt_of_lt_of_le hδlt (min_le_right _ _)
    have hnb : a + (n : ℝ) * δ = b := by
      rw [hδdef, hL]
      field_simp [hn0.ne']
      linarith
    set t : ℕ → ℝ := fun i => a + (i : ℝ) * δ with htdef
    have ht_eq : ∀ i, t i = a + (i : ℝ) * δ := fun i => rfl
    have htA : ∀ i, t (i + 1) = t i + δ := by
      intro i
      rw [ht_eq, ht_eq]
      show a + ((i + 1 : ℕ) : ℝ) * δ = a + (i : ℝ) * δ + δ
      push_cast
      ring
    have ht0 : t 0 = a := by simp [htdef]
    have htn : t n = b := hnb
    have ht_le : ∀ i j : ℕ, i ≤ j → t i ≤ t j := by
      intro i j hij
      have hmul : (i : ℝ) * δ ≤ (j : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (le_of_lt hδ0)
      rw [ht_eq, ht_eq]
      linarith
    have htag : ∀ i ∈ Finset.range n, t i ∈ Set.Icc a b := by
      intro i hi
      have hinq := Finset.mem_range.mp hi
      rw [← ht0, ← htn]
      exact ⟨ht_le 0 i (Nat.zero_le i), ht_le i n (le_of_lt hinq)⟩
    have hcell_sub : ∀ j ∈ Finset.range n, Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b := by
      intro j hj z hz
      have hinj := Finset.mem_range.mp hj
      refine ⟨le_trans ?_ hz.1, le_trans hz.2 ?_⟩
      · rw [← ht0]
        exact ht_le 0 j (Nat.zero_le j)
      · rw [← htn]
        exact ht_le (j + 1) n (Nat.succ_le_of_lt hinj)
    /- The outer integral of the inner-integrated function is approximated by rectangle sums. -/
    have hκ₁ : ∀ i ∈ Finset.range n,
        ‖(∫ x in t i..t (i + 1), g x) - δ • g (t i)‖ ≤ δ * (ε / (2 * L)) := by
      intro i hi
      have hinq := Finset.mem_range.mp hi
      have hu : t i ≤ t (i + 1) := by rw [htA]; linarith
      have hdif : t (i + 1) - t i = δ := by rw [htA]; ring
      refine calc
        ‖(∫ x in t i..t (i + 1), g x) - δ • g (t i)‖
        _ = ‖(∫ x in t i..t (i + 1), g x) - (t (i + 1) - t i) • g (t i)‖ := by rw [hdif]
        _ ≤ (t (i + 1) - t i) * (ε / (2 * L)) := norm_intervalIntegral_sub_smul_le hu
              ⟨le_refl _, hu⟩ hg_cont.continuousOn fun x hx => ?_
        _ = δ * (ε / (2 * L)) := by rw [hdif]
      have hxi : x ∈ Set.Icc a b := hcell_sub i hi hx
      have hd : dist x (t i) ≤ δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hx2 : x ≤ t i + δ := by rw [← htA]; exact hx.2
        linarith
      have h' := h1 x hxi (t i) (htag i hi) (le_trans hd (le_of_lt hδlt₁))
      rwa [dist_eq_norm] at h'
    have hA : ‖(∫ x in a..b, g x) - ∑ i ∈ Finset.range n, δ • g (t i)‖ ≤ ε / 2 := by
      have hsplit : ∫ x in a..b, g x = ∑ i ∈ Finset.range n, ∫ x in t i..t (i + 1), g x := by
        rw [← ht0, ← htn]
        exact integral_cells hg_cont δ t htA n
      rw [hsplit, ← Finset.sum_sub_distrib]
      calc
        ‖∑ i ∈ Finset.range n, ((∫ x in t i..t (i + 1), g x) - δ • g (t i))‖
        _ ≤ ∑ i ∈ Finset.range n, ‖(∫ x in t i..t (i + 1), g x) - δ • g (t i)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, δ * (ε / (2 * L)) :=
              Finset.sum_le_sum fun i hi => hκ₁ i hi
        _ ≤ ε / 2 := by
            have hnd : (n : ℝ) * δ = L := by
              rw [hδdef]
              field_simp [hn0.ne']
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnd]
            field_simp
            norm_num
    /- Each rectangle value is in turn approximated by the inner Riemann sum. -/
    have hci : ∀ i, Continuous (fun y => H (t i) y) := by
      intro i
      have hpg : Continuous (fun y : ℝ => ((t i), y)) :=
        (continuous_const : Continuous (fun _ : ℝ => t i)).prodMk continuous_id
      have hcomp : (fun y : ℝ => H (t i) y) = Function.uncurry H ∘ fun y : ℝ => ((t i), y) := by
        funext y
        rfl
      exact (congrArg Continuous hcomp).mpr (Hc.comp hpg)
    have hκ₂ : ∀ (i : ℕ), i ∈ Finset.range n → ∀ j ∈ Finset.range n,
        ‖(∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j)‖ ≤ δ * (ε / (2 * L * L)) := by
      intro i hi j hj
      have hinj := Finset.mem_range.mp hj
      have hu : t j ≤ t (j + 1) := by rw [htA]; linarith
      have hdif : t (j + 1) - t j = δ := by rw [htA]; ring
      refine calc
        ‖(∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j)‖
        _ = ‖(∫ y in t j..t (j + 1), H (t i) y) - (t (j + 1) - t j) • H (t i) (t j)‖ := by
              rw [hdif]
        _ ≤ (t (j + 1) - t j) * (ε / (2 * L * L)) := norm_intervalIntegral_sub_smul_le hu
              ⟨le_refl _, hu⟩ (hci i).continuousOn fun y hy => ?_
        _ = δ * (ε / (2 * L * L)) := by rw [hdif]
      have hp : ((t i), y) ∈ Set.Icc a b ×ˢ Set.Icc a b :=
        ⟨htag i hi, hcell_sub j hj hy⟩
      have hq : ((t i), t j) ∈ Set.Icc a b ×ˢ Set.Icc a b := ⟨htag i hi, htag j hj⟩
      have hd : dist ((t i), y) ((t i), t j) ≤ δ := by
        have hy2 : y ≤ t j + δ := by rw [← htA]; exact hy.2
        have hd' : dist y (t j) ≤ δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
          linarith
        calc dist ((t i), y) ((t i), t j) = max (dist (t i) (t i)) (dist y (t j)) := Prod.dist_eq
          _ = dist y (t j) := by rw [dist_self, max_eq_right (dist_nonneg : (0 : ℝ) ≤ _)]
          _ ≤ δ := hd'
      have h'' := h2 ((t i), y) hp ((t i), t j) hq (le_trans hd (le_of_lt hδlt₂))
      have hgoal : ‖H (t i) y - H (t i) (t j)‖ ≤ ε / (2 * L * L) := by
        rw [← dist_eq_norm]
        exact h''
      exact hgoal
    have hinner : ∀ i ∈ Finset.range n, ‖g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j)‖ ≤
        ε / (2 * L) := by
      intro i hi
      have hspliti : g (t i) = ∑ j ∈ Finset.range n, ∫ y in t j..t (j + 1), H (t i) y := by
        show ∫ y in a..b, H (t i) y = _
        rw [← ht0, ← htn]
        exact integral_cells (hci i) δ t htA n
      rw [hspliti, ← Finset.sum_sub_distrib]
      calc
        ‖∑ j ∈ Finset.range n, ((∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j))‖
        _ ≤ ∑ j ∈ Finset.range n, ‖(∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j)‖ :=
              norm_sum_le _ _
        _ ≤ ε / (2 * L) := by
            refine calc (∑ j ∈ Finset.range n, ‖(∫ y in t j..t (j + 1), H (t i) y) -
                  δ • H (t i) (t j)‖) ≤ ∑ j ∈ Finset.range n, δ * (ε / (2 * L * L)) :=
                    Finset.sum_le_sum fun j hj => hκ₂ i hi j hj
                _ ≤ ε / (2 * L) := by
                    have hnd : (n : ℝ) * δ = L := by
                      rw [hδdef]
                      field_simp [hn0.ne']
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnd]
                    field_simp
                    norm_num
    have hB : ‖(∑ i ∈ Finset.range n, δ • g (t i)) -
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))‖ ≤ ε / 2 := by
      have hper : ∀ i ∈ Finset.range n, ‖δ • g (t i) -
          ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))‖ ≤ δ * (ε / (2 * L)) := by
        intro i hi
        have hfac : δ • g (t i) - ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)) =
            δ • (g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j)) := by
          rw [smul_sub]
          rw [Finset.smul_sum]
        calc
          ‖δ • g (t i) - ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))‖
          _ = ‖δ • (g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j))‖ :=
              congrArg norm hfac
          _ ≤ δ * ‖g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j)‖ :=
              (norm_smul_of_nonneg (le_of_lt hδ0) _).le
          _ ≤ δ * (ε / (2 * L)) :=
              mul_le_mul_of_nonneg_left (hinner i hi) (le_of_lt hδ0)
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ i ∈ Finset.range n, (δ • g (t i) -
            ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))‖
        _ ≤ ∑ i ∈ Finset.range n, ‖δ • g (t i) -
              ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, δ * (ε / (2 * L)) :=
              Finset.sum_le_sum fun i hi => hper i hi
        _ ≤ ε / 2 := by
            have hnd : (n : ℝ) * δ = L := by
              rw [hδdef]
              field_simp [hn0.ne']
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnd]
            field_simp
            norm_num
    refine ⟨n, δ, t, hn0, hδdef, ?_⟩
    have hineq : (∫ x in a..b, ∫ y in a..b, H x y) -
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)) =
        ((∫ x in a..b, g x) - ∑ i ∈ Finset.range n, δ • g (t i)) +
          (∑ i ∈ Finset.range n, δ • g (t i) -
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))) := by
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hineq]
    have htri := norm_add_le ((∫ x in a..b, g x) - ∑ i ∈ Finset.range n, δ • g (t i))
      ((∑ i ∈ Finset.range n, δ • g (t i)) -
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))
    linarith [htri, hA, hB]
  · have hab' : a = b := by linarith
    refine ⟨1, (b - a) / ((1 : ℕ) : ℝ), fun _ => a, by norm_num, rfl, ?_⟩
    rw [← hab']
    have hI0 : (∫ x in a..a, ∫ y in a..a, H x y) = 0 := intervalIntegral.integral_same
    have hd0 : ((a - a) / ((1 : ℕ) : ℝ)) = (0 : ℝ) := by norm_num
    rw [hI0, hd0]
    simp only [Finset.sum_range_one, zero_smul, sub_self, norm_zero]
    exact hε.le

end BochnerPD

open BochnerPD

/-- **Continuous extension of positive-definiteness, complex-valued case.** -/
theorem Sol_2_solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f)
    (a b : ℝ) (φ : ℝ → ℂ) (hφ_cont : Continuous φ) :
    (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).im = 0 ∧
    0 ≤ (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).re := by
  set H : ℝ → ℝ → ℂ := fun x y => (starRingEnd ℂ) (φ x) * φ y * f (x - y) with hHdef
  have hHc : Continuous (Function.uncurry H) := by
    show Continuous (fun p : ℝ × ℝ => (starRingEnd ℂ) (φ p.1) * φ p.2 * f (p.1 - p.2))
    fun_prop
  have key : ∀ (u v : ℝ), u ≤ v →
      ((∫ x in u..v, ∫ y in u..v, H x y).im = 0 ∧
        0 ≤ (∫ x in u..v, ∫ y in u..v, H x y).re) := by
    intro u v huv
    have hall : ∀ ε : ℝ, 0 < ε → ∃ S : ℂ, S.im = 0 ∧ 0 ≤ S.re ∧
        ‖(∫ x in u..v, ∫ y in u..v, H x y) - S‖ ≤ ε := by
      intro ε hε
      obtain ⟨n, δ, t, hn0, hδeq, happ⟩ := exists_close_double_sum huv hHc hε
      set cvec : Fin n → ℂ := fun i => (δ : ℂ) * φ (t i.val)
      set xvec : Fin n → ℝ := fun i => t i.val
      obtain ⟨him, hre⟩ := hf_pd n xvec cvec
      have hstarδ : (starRingEnd ℂ) (δ : ℂ) = (δ : ℂ) := by simp
      have hterm : ∀ i j : Fin n,
          (δ : ℝ) • ((δ : ℝ) • H (t i.val) (t j.val)) =
            (starRingEnd ℂ) (cvec i) * cvec j * f (xvec i - xvec j) := by
        intro i j
        show (↑δ : ℂ) * (↑δ * ((starRingEnd ℂ) (φ (t ↑i)) * φ (t ↑j) *
            f (t ↑i - t ↑j))) =
          ((starRingEnd ℂ) ((↑δ : ℂ) * φ (t ↑i))) * ((↑δ : ℂ) * φ (t ↑j)) *
            f (t ↑i - t ↑j)
        rw [map_mul, hstarδ]
        ring
      have hsum : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))) =
          ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (cvec i) * cvec j *
            f (xvec i - xvec j) := by
        rw [range_double_sum_eq_fin_sum n (fun i j => (δ : ℝ) • ((δ : ℝ) • H (t i) (t j)))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      have himS : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))).im = 0 :=
        (congrArg Complex.im hsum).trans him
      have hreS : 0 ≤ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))).re := by
        rw [congrArg Complex.re hsum]
        exact hre
      exact ⟨∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)),
        himS, hreS, happ⟩
    constructor
    · by_contra hne
      set w := ∫ x in u..v, ∫ y in u..v, H x y with hwdef
      have hz : 0 < |w.im| := abs_pos.mpr hne
      obtain ⟨S, hSim, _, hle⟩ := hall (|w.im| / 2) (half_pos hz)
      have h1' : (w - S).im = w.im := by rw [Complex.sub_im, hSim, sub_zero]
      have h2' : |(w - S).im| ≤ ‖w - S‖ := Complex.abs_im_le_norm _
      rw [h1'] at h2'
      rw [hwdef] at hz hle h2'
      linarith
    · by_contra hneg
      set z := (∫ x in u..v, ∫ y in u..v, H x y).re with hzdef
      have hz : z < 0 := not_le.mp hneg
      have hpos : 0 < -(z / 2) := by linarith
      obtain ⟨S, _, hSre, hle⟩ := hall (-(z / 2)) hpos
      have h1' : ((∫ x in u..v, ∫ y in u..v, H x y) - S).re = z - S.re := by
        rw [Complex.sub_re, hzdef]
      have h2' : |((∫ x in u..v, ∫ y in u..v, H x y) - S).re| ≤
          ‖(∫ x in u..v, ∫ y in u..v, H x y) - S‖ := Complex.abs_re_le_norm _
      rw [h1'] at h2'
      have h3' : z - S.re ≥ -‖(∫ x in u..v, ∫ y in u..v, H x y) - S‖ := by
        have htmp : -|z - S.re| ≤ z - S.re := neg_abs_le _
        linarith [h2', htmp]
      have h4' : z ≥ -( -(z / 2)) := by linarith [h3', hle, hSre]
      linarith [hz, h4']
  rcases le_total a b with hab | hba
  · exact key a b hab
  · have hinner : (fun x => ∫ y in a..b, H x y) = (fun x => -(∫ y in b..a, H x y)) := by
      funext x
      exact intervalIntegral.integral_symm b a
    have hsym : (∫ x in a..b, ∫ y in a..b, H x y) = (∫ x in b..a, ∫ y in b..a, H x y) := by
      calc (∫ x in a..b, ∫ y in a..b, H x y)
        _ = -(∫ x in b..a, ∫ y in a..b, H x y) := intervalIntegral.integral_symm b a
        _ = -(∫ x in b..a, -(∫ y in b..a, H x y)) :=
            congrArg (fun F => -(∫ x in b..a, F x)) hinner
        _ = -(-(∫ x in b..a, ∫ y in b..a, H x y)) := by rw [intervalIntegral.integral_neg]
        _ = ∫ x in b..a, ∫ y in b..a, H x y := neg_neg _
    obtain ⟨h1', h2'⟩ := key b a hba
    exact ⟨(congrArg Complex.im hsym).trans h1', by rw [congrArg Complex.re hsym]; exact h2'⟩

end

-- ----- statement stub Bochner.posDef_continuous_extension -----
section

open MeasureTheory
namespace Bochner

theorem posDef_continuous_extension
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f)
    (a b : ℝ) (φ : ℝ → ℂ) (hφ_cont : Continuous φ) :
    (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).im = 0 ∧
    0 ≤ (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).re := by port_exact_reverting @Sol_2_solution

end Bochner
end

-- ===== Solution of Bochner.fourierTransform_nonneg =====
section

open MeasureTheory Complex Bochner
open scoped FourierTransform RealInnerProductSpace

namespace BochnerNonneg

/-- Primitive of `G` based at `0`. -/
noncomputable def H (G : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in (0:ℝ)..t, G u

/-- Weighted primitive `∫₀ᵗ u G u du`. -/
noncomputable def K (G : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in (0:ℝ)..t, (u : ℂ) * G u

lemma hasDerivAt_H {G : ℝ → ℂ} (hGc : Continuous G) (s : ℝ) :
    HasDerivAt (H G) (G s) s := by
  refine intervalIntegral.integral_hasDerivAt_right
    (hGc.intervalIntegrable _ _) ?_ hGc.continuousAt
  exact (hGc.stronglyMeasurableAtFilter _ _)

lemma hasDerivAt_K {G : ℝ → ℂ} (hGc : Continuous G) (s : ℝ) :
    HasDerivAt (K G) ((s : ℂ) * G s) s := by
  have hc : Continuous fun u : ℝ => (u : ℂ) * G u := by fun_prop
  refine intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) ?_ hc.continuousAt
  exact (hc.stronglyMeasurableAtFilter _ _)

/-- Cauchy's formula for repeated integration, in the form we need. -/
lemma integral_H {G : ℝ → ℂ} (hGc : Continuous G) (T : ℝ) :
    ∫ t in (0:ℝ)..T, H G t = (T : ℂ) * H G T - K G T := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) T,
      HasDerivAt (fun s : ℝ => (s : ℂ) * H G s - K G s) (H G s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * H G s)
        (1 * H G s + (s : ℂ) * G s) s := by
      exact (Complex.ofRealCLM.hasDerivAt).mul (hasDerivAt_H hGc s)
    have h2 := hasDerivAt_K hGc s
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * H G s - K G s)
        (1 * H G s + (s : ℂ) * G s - (s : ℂ) * G s) s := h1.sub h2
    simpa using h3
  have hint : IntervalIntegrable (H G) volume 0 T := by
    have hcont : Continuous (H G) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_H hGc s).continuousAt
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [H, K]


lemma H_continuous {G : ℝ → ℂ} (hGc : Continuous G) : Continuous (H G) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_H hGc s).continuousAt

/-- The inner integral over the square, expressed through the primitive. -/
lemma inner_integral {G : ℝ → ℂ} (hGc : Continuous G) (x T : ℝ) :
    (∫ y in (0:ℝ)..T, G (x - y)) = H G x - H G (x - T) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => G u) x]
  simp only [sub_zero]
  rw [H, H, ← intervalIntegral.integral_interval_sub_left
    (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)]

/-- The double integral over the square `[0,T]²`, in terms of the primitives. -/
lemma square_integral {G : ℝ → ℂ} (hGc : Continuous G) (T : ℝ) :
    (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G (x - y))
      = ((T : ℂ) * H G T - K G T) - ((T : ℂ) * H G (-T) + K G (-T)) := by
  have hH : Continuous (H G) := H_continuous hGc
  have hstep : (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G (x - y))
      = ∫ x in (0:ℝ)..T, (H G x - H G (x - T)) :=
    intervalIntegral.integral_congr fun x _ => inner_integral hGc x T
  have hc2 : Continuous fun x : ℝ => H G (x - T) :=
    hH.comp (continuous_id.sub continuous_const)
  rw [hstep, intervalIntegral.integral_sub (hH.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right (fun x => H G x) T]
  simp only [zero_sub, sub_self]
  rw [integral_H hGc T,
    show (∫ t in (-T:ℝ)..0, H G t) = -(∫ t in (0:ℝ)..(-T), H G t) from
      intervalIntegral.integral_symm _ _,
    integral_H hGc (-T)]
  push_cast
  ring


/-- The Fejér-weighted integral, in terms of the same primitives. -/
lemma fejer_integral {G : ℝ → ℂ} (hGc : Continuous G) {T : ℝ} (hT : 0 ≤ T) :
    (∫ u : ℝ, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
      = ((T : ℂ) * H G T - K G T) - ((T : ℂ) * H G (-T) + K G (-T)) := by
  have hcont : Continuous fun u : ℝ => ((max (T - |u|) 0 : ℝ) : ℂ) * G u := by fun_prop
  have hsupp : ∀ u : ℝ, u ∉ Set.Ioc (-T) T → ((max (T - |u|) 0 : ℝ) : ℂ) * G u = 0 := by
    intro u hu
    have habs : T ≤ |u| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h | h
      · exact le_trans (by linarith [abs_nonneg u] : T ≤ -u) (neg_le_abs u)
      · exact le_trans h.le (le_abs_self u)
    have : max (T - |u|) 0 = 0 := max_eq_right (by linarith)
    simp [this]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : (-T : ℝ) ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := (-T : ℝ)) (b := (0:ℝ)) (c := T)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : (∫ u in (-T:ℝ)..0, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
      = (T : ℂ) * (H G 0 - H G (-T)) + (K G 0 - K G (-T)) := by
    rw [show (∫ u in (-T:ℝ)..0, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
        = ∫ u in (-T:ℝ)..0, ((T : ℂ) * G u + (u : ℂ) * G u) from
      intervalIntegral.integral_congr fun u hu => ?_]
    · rw [intervalIntegral.integral_add
        ((hGc.const_mul _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) * G u).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      rw [H, H, K, K]
      rw [show (∫ u in (0:ℝ)..(0:ℝ), G u) = 0 by simp,
        show (∫ u in (0:ℝ)..(0:ℝ), (u : ℂ) * G u) = 0 by simp]
      rw [show (∫ u in (-T:ℝ)..0, G u) = -(∫ u in (0:ℝ)..(-T), G u) from
        intervalIntegral.integral_symm _ _,
        show (∫ u in (-T:ℝ)..0, (u : ℂ) * G u)
          = -(∫ u in (0:ℝ)..(-T), (u : ℂ) * G u) from intervalIntegral.integral_symm _ _]
      ring
    · rw [Set.uIcc_of_le (by linarith : (-T:ℝ) ≤ 0)] at hu
      have hu0 : u ≤ 0 := hu.2
      rw [abs_of_nonpos hu0, max_eq_left (by linarith [hu.1] : (0:ℝ) ≤ T - -u)]
      push_cast
      ring
  have hright : (∫ u in (0:ℝ)..T, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
      = (T : ℂ) * H G T - K G T := by
    rw [show (∫ u in (0:ℝ)..T, ((max (T - |u|) 0 : ℝ) : ℂ) * G u)
        = ∫ u in (0:ℝ)..T, ((T : ℂ) * G u - (u : ℂ) * G u) from
      intervalIntegral.integral_congr fun u hu => ?_]
    · rw [intervalIntegral.integral_sub
        ((hGc.const_mul _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => (u : ℂ) * G u).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, H, K]
    · rw [Set.uIcc_of_le hT] at hu
      have hu0 : 0 ≤ u := hu.1
      rw [abs_of_nonneg hu0, max_eq_left (by linarith [hu.2] : (0:ℝ) ≤ T - u)]
      push_cast
      ring
  rw [hleft, hright, H, K]
  simp only [intervalIntegral.integral_same]
  ring


/-- The double integral over `[0,T]²` is the Fejér-weighted integral over the line. -/
lemma square_eq_fejer {G : ℝ → ℂ} (hGc : Continuous G) {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, G (x - y))
      = ∫ u : ℝ, ((max (T - |u|) 0 : ℝ) : ℂ) * G u := by
  rw [square_integral hGc T, fejer_integral hGc hT]

/-- Removing the Fejér weight in the limit. -/
lemma fejer_tendsto {G : ℝ → ℂ} (hGc : Continuous G) (hG : Integrable G volume) :
    Filter.Tendsto
      (fun n : ℕ => ∫ u : ℝ, ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u)
      Filter.atTop (nhds (∫ u : ℝ, G u)) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun u => ‖G u‖) (fun n => by fun_prop) hG.norm ?_ ?_
  · intro n
    refine Filter.Eventually.of_forall fun u => ?_
    have h0 : (0:ℝ) ≤ max (1 - |u| / ((n : ℝ) + 1)) 0 := le_max_right _ _
    have h1 : max (1 - |u| / ((n : ℝ) + 1)) 0 ≤ 1 := by
      refine max_le ?_ zero_le_one
      have : 0 ≤ |u| / ((n : ℝ) + 1) := by positivity
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    nth_rewrite 2 [← one_mul ‖G u‖]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun u => ?_
    have hd : Filter.Tendsto (fun n : ℕ => |u| / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |u|)
    have hm : Filter.Tendsto (fun n : ℕ => max (1 - |u| / ((n : ℝ) + 1)) 0)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 1 - |u| / ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by simpa using hd.const_sub 1
      have hcm : Continuous fun t : ℝ => max t (0:ℝ) := continuous_id.max continuous_const
      have hcomp := hcm.continuousAt.tendsto.comp h1
      simpa [Function.comp_def] using hcomp
    have := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul_const (G u)
    simpa using this


/-- Child A, granted the continuous extension of positive-definiteness. -/
theorem nonneg_of_extension {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf_pd : Bochner.IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ Bochner.fourierTransform f ξ := by
  set G : ℝ → ℂ := fun u => Complex.exp (-(2 * Real.pi * Complex.I * ξ * u)) * f u with hG
  have hGc : Continuous G := by fun_prop
  have hGnorm : ∀ u : ℝ, ‖G u‖ = ‖f u‖ := by
    intro u
    rw [hG]
    simp only [norm_mul, Complex.norm_exp]
    norm_num
  have hGint : Integrable G volume :=
    Integrable.mono' hf_int.norm hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => le_of_eq (hGnorm u))
  -- the damped square integrals are nonnegative
  have hsq : ∀ n : ℕ, 0 ≤ (∫ u : ℝ,
      ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u).re := by
    intro n
    have hTpos : (0:ℝ) < (n : ℝ) + 1 := by positivity
    set φ : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * ξ * x) with hφ
    have hφc : Continuous φ := by fun_prop
    have hkey : ∀ x y : ℝ, (starRingEnd ℂ) (φ x) * φ y * f (x - y) = G (x - y) := by
      intro x y
      rw [hφ, hG]
      simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofNat]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hext := Bochner.posDef_continuous_extension f hf_cont hf_pd 0 ((n : ℝ) + 1) φ hφc
    have hrw : (∫ x in (0:ℝ)..((n : ℝ) + 1), ∫ y in (0:ℝ)..((n : ℝ) + 1),
        (starRingEnd ℂ) (φ x) * φ y * f (x - y))
        = ∫ x in (0:ℝ)..((n : ℝ) + 1), ∫ y in (0:ℝ)..((n : ℝ) + 1), G (x - y) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      exact intervalIntegral.integral_congr fun y _ => hkey x y
    rw [hrw, square_eq_fejer hGc hTpos.le] at hext
    have hscale : (∫ u : ℝ, ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u)
        = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          ∫ u : ℝ, ((max (((n : ℝ) + 1) - |u|) 0 : ℝ) : ℂ) * G u := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have : max (1 - |u| / ((n : ℝ) + 1)) 0
          = ((n : ℝ) + 1)⁻¹ * max (((n : ℝ) + 1) - |u|) 0 := by
        rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ ((n : ℝ) + 1)⁻¹), mul_zero]
        congr 1
        field_simp
      rw [this]
      push_cast
      ring
    rw [hscale]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) hext.2
  -- pass to the limit
  have hlim := fejer_tendsto hGc hGint
  have hre : Filter.Tendsto
      (fun n : ℕ => (∫ u : ℝ, ((max (1 - |u| / ((n : ℝ) + 1)) 0 : ℝ) : ℂ) * G u).re)
      Filter.atTop (nhds ((∫ u : ℝ, G u).re)) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hlim
  exact ge_of_tendsto' hre hsq


end BochnerNonneg

open BochnerNonneg

theorem Sol_3_solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ fourierTransform f ξ :=
  nonneg_of_extension hf_cont hf_int hf_pd ξ

end

-- ----- statement stub Bochner.fourierTransform_nonneg -----
section

open MeasureTheory
namespace Bochner

theorem fourierTransform_nonneg
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ fourierTransform f ξ := by port_exact_reverting @Sol_3_solution

end Bochner
end

-- ===== Solution of Bochner.fourierTransform_integrable =====
section

open MeasureTheory Complex Bochner
open scoped FourierTransform RealInnerProductSpace ENNReal

namespace BochnerIntegrable

/-- `Bochner.fourierTransform` is the real part of Mathlib's Fourier integral `𝓕`. -/
lemma ft_eq_re (f : ℝ → ℂ) (ξ : ℝ) :
    Bochner.fourierTransform f ξ = (𝓕 f ξ).re := by
  unfold Bochner.fourierTransform
  congr 1
  rw [Real.fourier_eq' f ξ]
  congr 1
  ext x
  rw [Real.inner_apply x ξ, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Hermitian symmetry of `f` transported to the Fourier integrand: `conj (F x) = F (-x)`. -/
lemma conj_integrand {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (ξ x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x)
      = Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x) := by
  rw [hf_pd.conj_neg x, Real.inner_apply x ξ, Real.inner_apply (-x) ξ]
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The Fourier transform of a positive-definite function is real-valued. -/
lemma fourier_im_eq_zero {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (ξ : ℝ) :
    (𝓕 f ξ).im = 0 := by
  have hconj : (starRingEnd ℂ) (𝓕 f ξ) = 𝓕 f ξ := by
    rw [Real.fourier_eq' f ξ, ← integral_conj]
    rw [show (fun x : ℝ => (starRingEnd ℂ)
        (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x))
        = (fun x : ℝ =>
          Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x)) from
      funext (conj_integrand hf_pd ξ)]
    exact integral_neg_eq_self
      (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x) volume
  exact Complex.conj_eq_iff_im.mp hconj

/-- Consequently `Bochner.fourierTransform f` is `𝓕 f` read as a real-valued function. -/
lemma ofReal_ft {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (ξ : ℝ) :
    ((Bochner.fourierTransform f ξ : ℝ) : ℂ) = 𝓕 f ξ := by
  refine Complex.ext ?_ ?_
  · simp [ft_eq_re f ξ]
  · simp [fourier_im_eq_zero hf_pd ξ]


/-- A positive-definite function attains its maximum modulus at the origin. -/
lemma norm_le_zero_re {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (x : ℝ) :
    ‖f x‖ ≤ (f 0).re := by
  rcases eq_or_ne (f x) 0 with h | h
  · simpa [h] using hf_pd.zero_nonneg
  · have hnx : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr h
    set u : ℂ := -f x / (‖f x‖ : ℂ) with hu
    have h2 := (hf_pd 2 ![0, x] ![1, u]).2
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        starRingEnd ℂ (![(1 : ℂ), u] i) * ![(1 : ℂ), u] j *
          f (![(0 : ℝ), x] i - ![(0 : ℝ), x] j))
        = 2 * f 0 - 2 * (‖f x‖ : ℂ) := by
      have hfx : f (-x) = starRingEnd ℂ (f x) := hf_pd.conj_neg x
      have hnc : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast hnx
      have hmulconj : f x * starRingEnd ℂ (f x) = ((‖f x‖ : ℂ)) ^ 2 := by
        rw [Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      have hconju : starRingEnd ℂ u = -starRingEnd ℂ (f x) / (‖f x‖ : ℂ) := by
        rw [hu]
        simp [Complex.conj_ofReal]
      have h1 : u * starRingEnd ℂ u = 1 := by
        rw [hu, hconju]
        field_simp
        rw [Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      have h2' : u * starRingEnd ℂ (f x) = -(‖f x‖ : ℂ) := by
        rw [hu]
        field_simp
        rw [Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      have h3 : starRingEnd ℂ u * f x = -(‖f x‖ : ℂ) := by
        rw [hconju]
        field_simp
        rw [mul_comm, Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul, sub_self, sub_zero, zero_sub, hfx]
      linear_combination h2' + h3 + f 0 * h1
    rw [hsum] at h2
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h2
    norm_num at h2
    linarith


/-- Self-adjointness of the Fourier transform on `ℝ`, in multiplicative form. -/
lemma mult_formula {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ ξ : ℝ, (𝓕 f ξ) * g ξ = ∫ x : ℝ, f x * (𝓕 g x) := by
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  rw [hflip] at h
  simp only [smul_eq_mul] at h
  exact h


/-- The complex Gaussian `exp (-π c ξ²)`, the damping factor. -/
noncomputable def gauss (c : ℝ) : ℝ → ℂ :=
  fun ξ => Complex.exp (-(Real.pi : ℂ) * (c : ℂ) * (ξ : ℂ) ^ 2)

/-- Its Fourier transform, as a real-valued function: a probability density. -/
noncomputable def gaussKer (c : ℝ) : ℝ → ℝ :=
  fun x => (Real.sqrt c)⁻¹ * Real.exp (-(Real.pi / c) * x ^ 2)

lemma gauss_integrable {c : ℝ} (hc : 0 < c) : Integrable (gauss c) volume := by
  have hB : 0 < ((Real.pi : ℂ) * (c : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
    positivity
  have h := integrable_cexp_quadratic hB 0 0
  simp only [zero_mul, add_zero] at h
  have heq : gauss c = fun x : ℝ => Complex.exp (-((Real.pi : ℂ) * (c : ℂ)) * (x : ℂ) ^ 2) := by
    funext x
    unfold gauss
    congr 1
    ring
  rw [heq]
  exact h

lemma fourier_gauss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    𝓕 (gauss c) x = ((gaussKer c x : ℝ) : ℂ) := by
  have hb : 0 < ((c : ℂ)).re := by simpa using hc
  have h := congrFun (fourier_gaussian_pi (b := (c : ℂ)) hb) x
  have hg : gauss c = fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (c : ℂ) * (x : ℂ) ^ 2) := rfl
  rw [hg, h]
  have hsqrt : ((c : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]
    norm_num
  rw [hsqrt]
  simp only [gaussKer, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
  congr 1
  · rw [one_div]
  · congr 1
    push_cast
    ring


lemma gaussKer_nonneg (c : ℝ) (x : ℝ) : 0 ≤ gaussKer c x := by
  unfold gaussKer
  positivity

lemma gaussKer_integrable {c : ℝ} (hc : 0 < c) : Integrable (gaussKer c) volume := by
  unfold gaussKer
  exact (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < Real.pi / c)).const_mul _

/-- The Gaussian kernel is a probability density. -/
lemma gaussKer_integral_one {c : ℝ} (hc : 0 < c) : ∫ x : ℝ, gaussKer c x = 1 := by
  unfold gaussKer
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / (Real.pi / c) = c by field_simp,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hc))]


lemma gauss_ofReal (c ξ : ℝ) :
    gauss c ξ = ((Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ) := by
  unfold gauss
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The damped integral equals a Gaussian average of `f`. -/
lemma damped_eq {f : ℝ → ℂ} (hf_int : Integrable f volume)
    (hf_pd : Bochner.IsPositiveDefinite f) {c : ℝ} (hc : 0 < c) :
    ((∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ)
      = ∫ x : ℝ, f x * ((gaussKer c x : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  rw [show (fun ξ : ℝ =>
      ((Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ))
      = fun ξ : ℝ => 𝓕 f ξ * gauss c ξ from
    funext fun ξ => by rw [gauss_ofReal, ← ofReal_ft hf_pd ξ]; push_cast; ring]
  rw [mult_formula hf_int (gauss_integrable hc)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only; rw [fourier_gauss hc x])

/-- The damped integrals are bounded by `(f 0).re`, uniformly in the damping parameter. -/
lemma damped_bound {f : ℝ → ℂ} (hf_int : Integrable f volume)
    (hf_pd : Bochner.IsPositiveDefinite f) {c : ℝ} (hc : 0 < c) :
    |∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2)|
      ≤ (f 0).re := by
  have hker_meas : Continuous (gaussKer c) := by
    unfold gaussKer; fun_prop
  have hbdd : ∀ x : ℝ, gaussKer c x ≤ (Real.sqrt c)⁻¹ := by
    intro x
    unfold gaussKer
    have hexp : Real.exp (-(Real.pi / c) * x ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ (Real.pi / c) * x ^ 2 := by positivity
      linarith
    calc (Real.sqrt c)⁻¹ * Real.exp (-(Real.pi / c) * x ^ 2)
        ≤ (Real.sqrt c)⁻¹ * 1 := by
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt c)⁻¹ := mul_one _
  -- the product `‖f‖ * gaussKer` is integrable
  have hint1 : Integrable (fun x : ℝ => ‖f x‖ * gaussKer c x) volume := by
    refine Integrable.mono' (hf_int.norm.const_mul (Real.sqrt c)⁻¹)
      (hf_int.aestronglyMeasurable.norm.mul hker_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (gaussKer_nonneg c x)),
      mul_comm ((Real.sqrt c)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg _)
  have hstep : ‖∫ x : ℝ, f x * ((gaussKer c x : ℝ) : ℂ)‖ ≤ (f 0).re := by
    calc ‖∫ x : ℝ, f x * ((gaussKer c x : ℝ) : ℂ)‖
        ≤ ∫ x : ℝ, ‖f x * ((gaussKer c x : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ‖f x‖ * gaussKer c x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (gaussKer_nonneg c x)]
      _ ≤ ∫ x : ℝ, (f 0).re * gaussKer c x := by
          refine integral_mono hint1 ((gaussKer_integrable hc).const_mul _) fun x => ?_
          exact mul_le_mul_of_nonneg_right (norm_le_zero_re hf_pd x) (gaussKer_nonneg c x)
      _ = (f 0).re := by rw [integral_const_mul, gaussKer_integral_one hc, mul_one]
  rw [show |∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2)|
      = ‖((∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ)‖
      from by rw [Complex.norm_real, Real.norm_eq_abs],
    damped_eq hf_int hf_pd hc]
  exact hstep


lemma ft_continuous {f : ℝ → ℂ} (hf_int : Integrable f volume) :
    Continuous (Bochner.fourierTransform f) := by
  have hFTcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  have hre : Bochner.fourierTransform f = fun ξ => (𝓕 f ξ).re := funext (ft_eq_re f)
  rw [hre]
  exact Complex.continuous_re.comp hFTcont

/-- The Fourier transform is bounded by the `L¹` norm of `f`. -/
lemma ft_bdd {f : ℝ → ℂ} (hf_int : Integrable f volume) (ξ : ℝ) :
    |Bochner.fourierTransform f ξ| ≤ ∫ x : ℝ, ‖f x‖ := by
  have hnorm : ‖𝓕 f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ := by
    rw [Real.fourier_eq f ξ]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [Circle.norm_smul])
  calc |Bochner.fourierTransform f ξ| = |(𝓕 f ξ).re| := by rw [ft_eq_re f ξ]
    _ ≤ ‖𝓕 f ξ‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ x : ℝ, ‖f x‖ := hnorm

/-- The Gaussian-damped transform is integrable. -/
lemma damped_integrable {f : ℝ → ℂ} (hf_int : Integrable f volume) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ => Bochner.fourierTransform f ξ *
      Real.exp (-(Real.pi * c) * ξ ^ 2)) volume := by
  set M : ℝ := ∫ x : ℝ, ‖f x‖ with hM
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < Real.pi * c)).const_mul M)
    (((ft_continuous hf_int).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun ξ : ℝ => Real.exp (-(Real.pi * c) * ξ ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (ft_bdd hf_int ξ) (Real.exp_nonneg _)


/-- Child B, granted the nonnegativity of the transform. -/
theorem integrable_of_nonneg {f : ℝ → ℂ} (hf_int : Integrable f volume)
    (hf_pd : Bochner.IsPositiveDefinite f)
    (hnn : ∀ ξ, 0 ≤ Bochner.fourierTransform f ξ) :
    Integrable (Bochner.fourierTransform f) volume := by
  have hτcont : Continuous (Bochner.fourierTransform f) := ft_continuous hf_int
  refine ⟨hτcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hcpos : ∀ n, 0 < c n := fun n => by positivity
  set u : ℕ → ℝ → ℝ≥0∞ := fun n ξ =>
    ENNReal.ofReal (Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c n) * ξ ^ 2)) with hu
  have hmeas : ∀ n, Measurable (u n) :=
    fun n => ENNReal.measurable_ofReal.comp (hτcont.mul (by fun_prop)).measurable
  -- pointwise: the damped values increase to the undamped one
  have hptwise : ∀ ξ, Filter.liminf (fun n => u n ξ) Filter.atTop
      = ENNReal.ofReal (Bochner.fourierTransform f ξ) := by
    intro ξ
    have h0 : Filter.Tendsto (fun n : ℕ => -(Real.pi * c n) * ξ ^ 2) Filter.atTop (nhds 0) := by
      have hz : Filter.Tendsto c Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((hz.const_mul Real.pi).neg.mul_const (ξ ^ 2))
    have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-(Real.pi * c n) * ξ ^ 2))
        Filter.atTop (nhds 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp h0
      simpa [Function.comp_def] using hcomp
    have htend : Filter.Tendsto
        (fun n : ℕ => Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c n) * ξ ^ 2))
        Filter.atTop (nhds (Bochner.fourierTransform f ξ)) := by
      simpa using h1.const_mul (Bochner.fourierTransform f ξ)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend).liminf_eq
  -- each damped integral is bounded by `(f 0).re`
  have hbound : ∀ n, ∫⁻ ξ : ℝ, u n ξ ≤ ENNReal.ofReal ((f 0).re) := by
    intro n
    have hint := damped_integrable hf_int (hcpos n)
    have hnn' : 0 ≤ᵐ[volume]
        (fun ξ : ℝ => Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c n) * ξ ^ 2)) :=
      Filter.Eventually.of_forall fun ξ => mul_nonneg (hnn ξ) (Real.exp_nonneg _)
    rw [hu]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn']
    refine ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (damped_bound hf_int hf_pd (hcpos n))
  calc ∫⁻ ξ : ℝ, ENNReal.ofReal (Bochner.fourierTransform f ξ)
      = ∫⁻ ξ : ℝ, Filter.liminf (fun n => u n ξ) Filter.atTop :=
        lintegral_congr fun ξ => (hptwise ξ).symm
    _ ≤ Filter.liminf (fun n => ∫⁻ ξ : ℝ, u n ξ) Filter.atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal ((f 0).re) :=
        Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hbound)
    _ < ⊤ := ENNReal.ofReal_lt_top


end BochnerIntegrable

open BochnerIntegrable

theorem Sol_4_solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) :
    Integrable (fourierTransform f) (volume : Measure ℝ) :=
  integrable_of_nonneg hf_int hf_pd
    (Bochner.fourierTransform_nonneg f hf_cont hf_int hf_pd)

end

-- ----- statement stub Bochner.fourierTransform_integrable -----
section

open MeasureTheory
namespace Bochner

theorem fourierTransform_integrable
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) :
    Integrable (fourierTransform f) (volume : Measure ℝ) := by port_exact_reverting @Sol_4_solution

end Bochner
end

-- ===== Solution of Bochner.bochner_L1_case =====
section

open MeasureTheory Complex Bochner
open scoped FourierTransform RealInnerProductSpace

namespace BochnerReduction

/-- `Bochner.fourierTransform` is the real part of Mathlib's Fourier integral `𝓕`. -/
lemma ft_eq_re (f : ℝ → ℂ) (ξ : ℝ) :
    Bochner.fourierTransform f ξ = (𝓕 f ξ).re := by
  unfold Bochner.fourierTransform
  congr 1
  rw [Real.fourier_eq' f ξ]
  congr 1
  ext x
  rw [Real.inner_apply x ξ, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Hermitian symmetry of `f` transported to the Fourier integrand: `conj (F x) = F (-x)`. -/
lemma conj_integrand {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) (ξ x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x)
      = Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x) := by
  rw [hf_pd.conj_neg x, Real.inner_apply x ξ, Real.inner_apply (-x) ξ]
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The Fourier transform of a positive-definite function is real-valued. -/
lemma fourier_im_eq_zero {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    (𝓕 f ξ).im = 0 := by
  have hconj : (starRingEnd ℂ) (𝓕 f ξ) = 𝓕 f ξ := by
    rw [Real.fourier_eq' f ξ, ← integral_conj]
    rw [show (fun x : ℝ => (starRingEnd ℂ)
        (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x))
        = (fun x : ℝ =>
          Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x)) from
      funext (conj_integrand hf_pd ξ)]
    exact integral_neg_eq_self
      (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x) volume
  exact Complex.conj_eq_iff_im.mp hconj

/-- Consequently `Bochner.fourierTransform f` is `𝓕 f` read as a real-valued function. -/
lemma ofReal_ft {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    ((Bochner.fourierTransform f ξ : ℝ) : ℂ) = 𝓕 f ξ := by
  refine Complex.ext ?_ ?_
  · simp [ft_eq_re f ξ]
  · simp [fourier_im_eq_zero hf_pd ξ]

end BochnerReduction

open BochnerReduction

theorem Sol_5_solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    Continuous (fourierTransform f) ∧
      (∀ ξ : ℝ, 0 ≤ fourierTransform f ξ) ∧
      (∫ ξ : ℝ, fourierTransform f ξ = 1) ∧
      (∀ x : ℝ, f x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (fourierTransform f ξ : ℂ)) := by
  -- `𝓕 f` is continuous because `f` is integrable.
  have hFTcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  -- Child lemma B, transported from the real-valued `fourierTransform` to `𝓕 f`.
  have hτint : Integrable (Bochner.fourierTransform f) (volume : Measure ℝ) :=
    Bochner.fourierTransform_integrable f hf_cont hf_int hf_pd
  have hFTint : Integrable (𝓕 f) (volume : Measure ℝ) := by
    have heq : (𝓕 f) = fun ξ => ((Bochner.fourierTransform f ξ : ℝ) : ℂ) :=
      funext fun ξ => (ofReal_ft hf_pd ξ).symm
    rw [heq]
    exact hτint.ofReal
  -- Mathlib's Fourier inversion now applies.
  have hinv : 𝓕⁻ (𝓕 f) = f := hf_cont.fourierInv_fourier_eq hf_int hFTint
  have h4 : ∀ x : ℝ, f x =
      ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (Bochner.fourierTransform f ξ : ℂ) := by
    intro x
    have key : (𝓕⁻ (𝓕 f)) x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
          (Bochner.fourierTransform f ξ : ℂ) := by
      rw [Real.fourierInv_eq' (𝓕 f) x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [ofReal_ft hf_pd ξ, Real.inner_apply ξ x, smul_eq_mul]
      congr 2
      push_cast
      ring
    rw [← key, hinv]
  refine ⟨?_, Bochner.fourierTransform_nonneg f hf_cont hf_int hf_pd, ?_, h4⟩
  · have hre : Bochner.fourierTransform f = fun ξ => (𝓕 f ξ).re := funext (ft_eq_re f)
    rw [hre]
    exact Complex.continuous_re.comp hFTcont
  · -- Total mass: evaluate the inversion formula at `x = 0` and use `f 0 = 1`.
    have h0 := (h4 0).symm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    rw [integral_complex_ofReal] at h0
    exact_mod_cast h0.trans hf0

end

-- ----- statement stub Bochner.bochner_L1_case -----
section


namespace Bochner

open MeasureTheory

/-- **Bochner's theorem, `L¹` case.** If `f : ℝ → ℂ` is continuous, Lebesgue-integrable,
positive-definite, and normalized (`f 0 = 1`), then its Fourier transform `fourierTransform f`
is everywhere nonnegative, integrates to `1`, and recovers `f` by Fourier inversion. Together
these say the Fourier transform of `f` is (the density of) a probability measure, and `f` is
recovered from it — the density special case of the general representation theorem
(`bochner_theorem`), where the representing measure is absolutely continuous. -/
theorem bochner_L1_case
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    Continuous (fourierTransform f) ∧
      (∀ ξ : ℝ, 0 ≤ fourierTransform f ξ) ∧
      (∫ ξ : ℝ, fourierTransform f ξ = 1) ∧
      (∀ x : ℝ, f x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (fourierTransform f ξ : ℂ)) := by port_exact_reverting @Sol_5_solution

end Bochner

end

-- ===== Solution of Bochner.fejerDamp_isPositiveDefinite =====
section

open MeasureTheory Bochner

namespace FejerDamp

/-- Indicator of the window `[-a, T-a]`, i.e. of `{s | s + a ∈ [0,T]}`. -/
noncomputable def win (T a : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (-a) (T - a)) (fun _ => (1:ℝ))

lemma win_measurable (T a : ℝ) : Measurable (win T a) :=
  (measurable_const.indicator measurableSet_Icc)

lemma win_mul (T a b : ℝ) (s : ℝ) :
    win T a s * win T b s =
      Set.indicator (Set.Icc (-a) (T - a) ∩ Set.Icc (-b) (T - b)) (fun _ => (1:ℝ)) s := by
  unfold win
  by_cases ha : s ∈ Set.Icc (-a) (T - a) <;> by_cases hb : s ∈ Set.Icc (-b) (T - b) <;>
    simp [ha, hb, Set.mem_inter_iff]

/-- The overlap of the two windows has length `(T - |a-b|)⁺`: this is the Fejér weight. -/
lemma integral_win_mul {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    ∫ s : ℝ, win T a s * win T b s = max (T - |a - b|) 0 := by
  simp_rw [win_mul]
  have hkey : min (T - a) (T - b) - max (-a) (-b) = T - |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith : a - b ≤ 0)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith),
        abs_of_nonneg (by linarith : 0 ≤ a - b)]
      ring
  rw [Set.Icc_inter_Icc,
    MeasureTheory.integral_indicator_const (1:ℝ) measurableSet_Icc,
    Real.volume_real_Icc, smul_eq_mul, mul_one, hkey]


lemma win_integrable (T a b : ℝ) :
    Integrable (fun s : ℝ => ((win T a s * win T b s : ℝ) : ℂ)) volume := by
  have hb : ∀ s : ℝ, ‖((win T a s * win T b s : ℝ) : ℂ)‖ ≤
      Set.indicator (Set.Icc (-a) (T - a)) (fun _ => (1:ℝ)) s := by
    intro s
    unfold win
    by_cases ha : s ∈ Set.Icc (-a) (T - a) <;> by_cases hb' : s ∈ Set.Icc (-b) (T - b) <;>
      simp [ha, hb']
  refine Integrable.mono' ?_ ?_ (Filter.Eventually.of_forall hb)
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const measure_Icc_lt_top.ne)
  · exact (Complex.continuous_ofReal.measurable.comp
      (((win_measurable T a).mul (win_measurable T b)))).aestronglyMeasurable

end FejerDamp

open FejerDamp

theorem Sol_6_solution (f : ℝ → ℂ) (hf_pd : IsPositiveDefinite f) (T : ℝ) (hT : 0 < T) :
    IsPositiveDefinite (fun u : ℝ => ((max (1 - |u| / T) 0 : ℝ) : ℂ) * f u) := by
  intro n x c
  set A : Fin n → Fin n → ℂ := fun j k => starRingEnd ℂ (c j) * c k * f (x j - x k) with hA
  set F : ℝ → ℂ := fun s => ∑ j : Fin n, ∑ k : Fin n,
    A j k * ((win T (x j) s * win T (x k) s : ℝ) : ℂ) with hF
  -- pointwise, `F s` is a positive-definite form for `f`
  have hFpt : ∀ s : ℝ, (F s).im = 0 ∧ 0 ≤ (F s).re := by
    intro s
    have h := hf_pd n x (fun j => c j * ((win T (x j) s : ℝ) : ℂ))
    have hrw : (∑ j : Fin n, ∑ k : Fin n,
        starRingEnd ℂ (c j * ((win T (x j) s : ℝ) : ℂ)) * (c k * ((win T (x k) s : ℝ) : ℂ)) *
          f (x j - x k)) = F s := by
      rw [hF]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hA]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rwa [hrw] at h
  have hFint : Integrable F volume := by
    rw [hF]
    exact integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (win_integrable T (x j) (x k)).const_mul _
  -- the sum in the goal is `T⁻¹` times the integral of `F`
  have hmax : ∀ u : ℝ, max (1 - |u| / T) 0 = T⁻¹ * max (T - |u|) 0 := by
    intro u
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ T⁻¹), mul_zero]
    congr 1
    field_simp
  have hgoal : (∑ j : Fin n, ∑ k : Fin n, starRingEnd ℂ (c j) * c k *
      (((max (1 - |x j - x k| / T) 0 : ℝ) : ℂ) * f (x j - x k)))
      = ((T : ℂ))⁻¹ * ∫ s : ℝ, F s := by
    rw [hF, integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (win_integrable T (x j) (x k)).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (win_integrable T (x j) (x k)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have hre : (∫ s : ℝ, ((win T (x j) s * win T (x k) s : ℝ) : ℂ))
        = ((max (T - |x j - x k|) 0 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_win_mul hT]
    rw [hre, hmax, hA]
    push_cast
    ring
  rw [hgoal]
  have hTinv : ((T : ℂ))⁻¹ = ((T⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hTinv]
  have him : ∫ s : ℝ, (F s).im = (∫ s : ℝ, F s).im := integral_im hFint
  have hre : ∫ s : ℝ, (F s).re = (∫ s : ℝ, F s).re := integral_re hFint
  constructor
  · rw [Complex.im_ofReal_mul, ← him]
    simp [fun s => (hFpt s).1]
  · rw [Complex.re_ofReal_mul, ← hre]
    exact mul_nonneg (by positivity) (integral_nonneg fun s => (hFpt s).2)

end

-- ----- statement stub Bochner.fejerDamp_isPositiveDefinite -----
section

open MeasureTheory
namespace Bochner

theorem fejerDamp_isPositiveDefinite
    (f : ℝ → ℂ) (hf_pd : IsPositiveDefinite f) (T : ℝ) (hT : 0 < T) :
    IsPositiveDefinite (fun u : ℝ => ((max (1 - |u| / T) 0 : ℝ) : ℂ) * f u) := by port_exact_reverting @Sol_6_solution

end Bochner
end

-- ===== Solution of Bochner.exists_measure_of_tendsto_charFun =====
section

open MeasureTheory Filter
open scoped Topology

theorem Sol_7_solution
    (μ : ℕ → Measure ℝ) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (g : ℝ → ℂ) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t : ℝ, charFun ν t = g t := by
  have _hμ : ∀ n, IsProbabilityMeasure (μ n) := hμ
  -- the sequence, packaged as probability measures
  set P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n, hμ n⟩ with hP
  have hPcoe : ∀ n, ((P n : Measure ℝ)) = μ n := fun n => rfl
  -- tightness from the convergence of characteristic functions
  have htight : IsTightMeasureSet (Set.range μ) :=
    isTightMeasureSet_of_tendsto_charFun hg h
  have hset : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range P} = Set.range μ := by
    ext m
    constructor
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨P n, ⟨n, rfl⟩, rfl⟩
  -- Prokhorov: the closure is compact
  have hcompact : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [hset]; exact htight)
  -- extract a weakly convergent subsequence
  obtain ⟨P₀, -, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (x := P) (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨(P₀ : Measure ℝ), P₀.2, fun t => ?_⟩
  -- along the subsequence the characteristic functions converge both ways
  have h1 : Tendsto (fun k => charFun ((P (φ k) : Measure ℝ)) t) atTop
      (𝓝 (charFun (P₀ : Measure ℝ) t)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim) t
  have h2 : Tendsto (fun k => charFun ((P (φ k) : Measure ℝ)) t) atTop (𝓝 (g t)) := by
    simpa [hPcoe, Function.comp_def] using (h t).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

end

-- ----- statement stub Bochner.exists_measure_of_tendsto_charFun -----
section

open MeasureTheory
namespace Bochner

theorem exists_measure_of_tendsto_charFun
    (μ : ℕ → Measure ℝ) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (g : ℝ → ℂ) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t : ℝ, charFun ν t = g t := by port_exact_reverting @Sol_7_solution

end Bochner
end

-- ===== Solution of Bochner.bochner_theorem =====
section

open MeasureTheory Complex Bochner
open scoped ENNReal

namespace BochnerGoal

/-- The Fejér damping factor, real-valued. -/
noncomputable def damp (T : ℝ) (u : ℝ) : ℝ := max (1 - |u| / T) 0

/-- `f` damped by the Fejér factor: continuous, compactly supported, still positive-definite. -/
noncomputable def damped (f : ℝ → ℂ) (T : ℝ) : ℝ → ℂ :=
  fun u => ((damp T u : ℝ) : ℂ) * f u

lemma damp_continuous {T : ℝ} (hT : 0 < T) : Continuous (damp T) := by
  unfold damp; fun_prop

lemma damp_zero {T : ℝ} (hT : 0 < T) : damp T 0 = 1 := by
  unfold damp; simp

lemma damp_eq_zero {T u : ℝ} (hT : 0 < T) (hu : T ≤ |u|) : damp T u = 0 := by
  unfold damp
  refine max_eq_right ?_
  rw [sub_nonpos, le_div_iff₀ hT]
  linarith

lemma damped_continuous {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    Continuous (damped f T) := by
  unfold damped
  exact (Complex.continuous_ofReal.comp (damp_continuous hT)).mul hf

lemma damped_zero {f : ℝ → ℂ} (hf0 : f 0 = 1) {T : ℝ} (hT : 0 < T) : damped f T 0 = 1 := by
  unfold damped
  rw [damp_zero hT, hf0]
  norm_num

lemma damped_hasCompactSupport {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (damped f T) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun u hu => ?_
  have : T ≤ |u| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · exact le_trans (by linarith) (neg_le_abs u)
    · exact le_trans h.le (le_abs_self u)
  unfold damped
  rw [damp_eq_zero hT this]
  norm_num

lemma damped_integrable {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    Integrable (damped f T) volume :=
  (damped_continuous hf hT).integrable_of_hasCompactSupport (damped_hasCompactSupport hT)

lemma damped_pd {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) {T : ℝ} (hT : 0 < T) :
    IsPositiveDefinite (damped f T) :=
  Bochner.fejerDamp_isPositiveDefinite f hf_pd T hT


/-- The density supplied by the `L¹` case, applied to the damped function. -/
noncomputable def tau (f : ℝ → ℂ) (T : ℝ) : ℝ → ℝ := Bochner.fourierTransform (damped f T)

/-- The probability measure with that density. -/
noncomputable def nu (f : ℝ → ℂ) (T : ℝ) : Measure ℝ :=
  volume.withDensity (fun ξ => ENNReal.ofReal (tau f T ξ))

section
variable {f : ℝ → ℂ} (hf : Continuous f) (hpd : IsPositiveDefinite f) (hf0 : f 0 = 1)
  {T : ℝ} (hT : 0 < T)

include hf hpd hf0 hT in
lemma L1facts :
    Continuous (tau f T) ∧ (∀ ξ : ℝ, 0 ≤ tau f T ξ) ∧ (∫ ξ : ℝ, tau f T ξ) = 1 ∧
      (∀ x : ℝ, damped f T x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (tau f T ξ : ℂ)) :=
  Bochner.bochner_L1_case (damped f T) (damped_continuous hf hT) (damped_integrable hf hT)
    (damped_pd hpd hT) (damped_zero hf0 hT)

include hf hpd hT in
lemma tau_integrable : Integrable (tau f T) volume :=
  Bochner.fourierTransform_integrable (damped f T) (damped_continuous hf hT)
    (damped_integrable hf hT) (damped_pd hpd hT)

include hf hpd hf0 hT in
lemma nu_isProbabilityMeasure : IsProbabilityMeasure (nu f T) := by
  obtain ⟨hcont, hnn, hint1, _⟩ := L1facts hf hpd hf0 hT
  constructor
  rw [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tau_integrable hf hpd hT)
      (Filter.Eventually.of_forall hnn), hint1]
  norm_num

include hf hpd hf0 hT in
lemma charFun_nu (t : ℝ) : charFun (nu f T) t = damped f T (t / (2 * Real.pi)) := by
  obtain ⟨hcont, hnn, _, hinv⟩ := L1facts hf hpd hf0 hT
  have hmeas : Measurable (fun ξ : ℝ => ENNReal.ofReal (tau f T ξ)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  rw [charFun_apply_real, nu,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top)]
  rw [hinv (t / (2 * Real.pi))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnn ξ), Complex.real_smul, mul_comm]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end


/-- The damping disappears in the limit. -/
lemma damped_tendsto {f : ℝ → ℂ} (x : ℝ) :
    Filter.Tendsto (fun n : ℕ => damped f ((n : ℝ) + 1) x) Filter.atTop (nhds (f x)) := by
  have hd : Filter.Tendsto (fun n : ℕ => |x| / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |x|)
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - |x| / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using hd.const_sub 1
  have hcm : Continuous fun t : ℝ => max t (0:ℝ) := continuous_id.max continuous_const
  have hm : Filter.Tendsto (fun n : ℕ => damp ((n : ℝ) + 1) x) Filter.atTop (nhds 1) := by
    have hcomp := hcm.continuousAt.tendsto.comp h1
    simpa [damp, Function.comp_def] using hcomp
  have := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul_const (f x)
  simpa [damped, Function.comp_def] using this

end BochnerGoal

open BochnerGoal

theorem Sol_8_solution (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ x : ℝ, f x = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  set μ : ℕ → Measure ℝ := fun n => nu f ((n : ℝ) + 1) with hμdef
  have hTn : ∀ n : ℕ, (0:ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hprob : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => nu_isProbabilityMeasure hf_cont hf_pd hf0 (hTn n)
  set g : ℝ → ℂ := fun t => f (t / (2 * Real.pi)) with hgdef
  have hgc : ContinuousAt g 0 := (hf_cont.comp (continuous_id.div_const _)).continuousAt
  have hlim : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t)) := by
    intro t
    have hrw : ∀ n : ℕ, charFun (μ n) t = damped f ((n : ℝ) + 1) (t / (2 * Real.pi)) :=
      fun n => charFun_nu hf_cont hf_pd hf0 (hTn n) t
    simpa [hrw, hgdef] using damped_tendsto (f := f) (t / (2 * Real.pi))
  obtain ⟨ν, hνprob, hν⟩ :=
    Bochner.exists_measure_of_tendsto_charFun μ hprob g hgc hlim
  refine ⟨ν, hνprob, fun x => ?_⟩
  have hx := hν (2 * Real.pi * x)
  rw [charFun_apply_real] at hx
  rw [hgdef] at hx
  simp only at hx
  have hsimp : 2 * Real.pi * x / (2 * Real.pi) = x := by
    field_simp
  rw [hsimp] at hx
  rw [← hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  push_cast
  ring_nf

end

-- ----- statement stub Bochner.bochner_theorem -----
section


namespace Bochner

open MeasureTheory

/-- **Bochner's theorem** (Bochner–Herglotz representation theorem). If `f : ℝ → ℂ` is
continuous, positive-definite, and normalized (`f 0 = 1`), then `f` is the Fourier–Stieltjes
transform of a probability measure `ν` on `ℝ`: there exists a probability measure `ν` such that
`f x = ∫ e^{i2πξx} dν(ξ)` for every `x`. No integrability hypothesis on `f` itself is needed
here — this is the general representation theorem, of which the `L¹` case (where `f` is
additionally Lebesgue-integrable, so that `ν` has a continuous density given directly by the
Fourier transform of `f`) is a corollary. -/
theorem bochner_theorem
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ x : ℝ, f x = ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν := by port_exact_reverting @Sol_8_solution

end Bochner

end
