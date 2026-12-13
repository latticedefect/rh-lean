import NFVonKoch

/-!
# The converse: OpenAI's ERH gives von Koch's `lcm` bound for every number field

Direction: ERH for `ζ_K` ⟹ `|ψ_K(x) − x| ≤ C √x log² x` ⟹ (`RH.NFVonKoch.lcmBoundK_iff_psiBoundK`) the `lcm` of the
ideals of norm `≤ x` has `log N(lcm_x) = x + O(√x log² x)`: the arithmetic content of OpenAI's `CriticalLine`.

The chain (Davenport ch. 15–17 for `ζ_K`, as in Lang, *Algebraic Number Theory* XVII, and Lagarias–Odlyzko 1977):
* `HeckeFE K g`, `FiniteOrder g`: Hecke's functional equation for the completed `Λ_K`, and order `1` growth. Hecke 1917.
  Neither is in Mathlib at the pin nor in the record; OpenAI's statement gives the entire continuation `g` but not these.
  **Open input.**
* `zero_density` (node): `#{ρ : |γ − t| ≤ 1} ≤ C log(|t| + 2)`, from `HeckeFE` and `FiniteOrder` by Jensen's formula
  (Mathlib's `Analysis/Complex/JensenFormula.lean`) and Stirling. **Node, `sorry`.**
* `recip_bound_of_density` (proved here): the zero density gives `Σ_{|γ| ≤ T} 1/|ρ| ≤ C log² T`.
* `explicit_formula` (node): `ψ_K(x) = x − Σ_{|γ| ≤ x} x^ρ/ρ + O(log² x)`, the truncated explicit formula at height `T = x`:
  Perron's formula and the contour shift. **Node, `sorry`.**
* `psiBoundK_of_explicit` (proved here): under ERH, `|Σ_{|γ| ≤ x} x^ρ/ρ| ≤ √x Σ 1/|ρ|`, so `|ψ_K(x) − x| ≤ C √x log² x`.
  The same assembly as the record's `RH.ExplicitPull.psi_grh_bound` for Dirichlet characters.
* `lcmBoundK_of_criticalLine`: OpenAI's `CriticalLine`, with `HeckeFE` and `FiniteOrder` for its continuation, gives
  `LcmBoundK K` for every number field, through the two nodes.
-/

set_option autoImplicit false

namespace RH.NFExplicit

open NumberField NumberField.InfinitePlace RH.NFIdeals RH.NFVonKoch

/-- The zeros of `g` in the critical strip with `|Im ρ| ≤ T`. -/
def zerosBox (g : ℂ → ℂ) (T : ℝ) : Set ℂ := {ρ | g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- The zeros of `g` in the critical strip with `|Im ρ − t| ≤ 1`. -/
def zerosNear (g : ℂ → ℂ) (t : ℝ) : Set ℂ := {ρ | g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1}

/-- `Σ_{ρ ∈ zerosBox g T} m(ρ) f(ρ)`, with multiplicity `m(ρ) = analyticOrderNatAt g ρ`. -/
noncomputable def zsum (g : ℂ → ℂ) (T : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∑ᶠ ρ ∈ zerosBox g T, (analyticOrderNatAt g ρ : ℂ) * f ρ

/-- The same with real values. -/
noncomputable def zsumR (g : ℂ → ℂ) (T : ℝ) (f : ℂ → ℝ) : ℝ :=
  ∑ᶠ ρ ∈ zerosBox g T, (analyticOrderNatAt g ρ : ℝ) * f ρ

/-- The number of zeros with `|γ − t| ≤ 1`, with multiplicity. -/
noncomputable def countNear (g : ℂ → ℂ) (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ zerosNear g t, (analyticOrderNatAt g ρ : ℝ)

variable (K : Type) [Field K] [NumberField K]

/-- `g` continues `(s − 1) ζ_K`: entire, `g(1) ≠ 0`, `g = (s − 1) ζ_K` on `Re s > 1` (the first three clauses of OpenAI's
`CriticalLine`). -/
def IsContinuation (g : ℂ → ℂ) : Prop :=
  Differentiable ℂ g ∧ g 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s

/-- ERH for `g`: every zero in the critical strip is on `Re s = ½` (the fourth clause of `CriticalLine`). -/
def ERH (g : ℂ → ℂ) : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2

/-- The completed Dedekind zeta function through `g`: `Λ_K(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)/(s − 1)`. -/
noncomputable def completed (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((|discr K| : ℝ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
    (g s / (s - 1))

/-- **Hecke's functional equation** (open input): `Λ_K(1 − s) = Λ_K(s)` at every non-integer `s`. Off the integers `Γ_ℝ`,
`Γ_ℂ` and `1/(s − 1)` are regular at `s` and `1 − s`; at the integers Mathlib's value `Γ(−n) = 0` would make the
product formula false (at `s = −2`, `Λ_K(3) ≠ 0 = ` the product), and they are a discrete set. -/
def HeckeFE (g : ℂ → ℂ) : Prop := ∀ s : ℂ, (∀ n : ℤ, s ≠ n) → completed K g (1 - s) = completed K g s

/-- **Order `1`** (open input): `|g(s)| ≤ C exp(C |s| log(|s| + 2))`. -/
def FiniteOrder (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2))

/-- **Zero density** (node): `#{ρ : |γ − t| ≤ 1} ≤ C log(|t| + 2)`. Jensen's formula on discs of radius `O(1)` around
`2 + it`, with the growth from `FiniteOrder` and the left half-plane from `HeckeFE`. -/
theorem zero_density (g : ℂ → ℂ) (hg : IsContinuation K g) (hFE : HeckeFE K g) (hord : FiniteOrder g) :
    ∃ C : ℝ, ∀ t : ℝ, countNear g t ≤ C * Real.log (|t| + 2) := by
  sorry

/-- **The truncated explicit formula at `T = x`** (node): `ψ_K(x) = x − Σ_{|γ| ≤ x} x^ρ/ρ + O(log² x)`. Perron's
formula for `−ζ_K'/ζ_K` on `Re s = 1 + 1/log x`, then the contour shift past the zeros, with `zero_density` and
`HeckeFE` bounding `ζ_K'/ζ_K` on the horizontal segments and the left line. -/
theorem explicit_formula (g : ℂ → ℂ) (hg : IsContinuation K g) (hFE : HeckeFE K g) (hord : FiniteOrder g) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖((psiK K x : ℝ) : ℂ) - x + zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤ C * Real.log x ^ 2 := by
  sorry

/-- The zeros of a continuation in a box are finite. -/
theorem zerosBox_finite (g : ℂ → ℂ) (hg : IsContinuation K g) (T : ℝ) : (zerosBox g T).Finite := by
  have han : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.1.analyticAt z
  have hcod : g ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.closedBall (0 : ℂ) (1 + |T|)) :=
    Filter.codiscreteWithin_mono (Set.subset_univ _) (han.preimage_zero_mem_codiscrete hg.2.1)
  refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).finite_sdiff_of_mem_codiscreteWithin hcod).subset ?_
  rintro ρ ⟨h0, hre0, hre1, him⟩
  refine ⟨?_, by simpa using h0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + |T| := by rw [abs_of_pos hre0]; linarith [le_abs_self T]

/-- `zsumR` as a `Finset` sum over the finite box. -/
theorem zsumR_eq (g : ℂ → ℂ) (hg : IsContinuation K g) (T : ℝ) (f : ℂ → ℝ) :
    zsumR g T f = ∑ ρ ∈ (zerosBox_finite K g hg T).toFinset, (analyticOrderNatAt g ρ : ℝ) * f ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- The zeros with `|γ − t| ≤ 1` lie in the box of height `|t| + 1`. -/
theorem zerosNear_subset (g : ℂ → ℂ) (t : ℝ) : zerosNear g t ⊆ zerosBox g (|t| + 1) := by
  rintro ρ ⟨h0, h1, h2, h3⟩
  refine ⟨h0, h1, h2, ?_⟩
  calc |ρ.im| = |(ρ.im - t) + t| := by ring_nf
    _ ≤ |ρ.im - t| + |t| := abs_add_le _ _
    _ ≤ |t| + 1 := by linarith

/-- `countNear` as a `Finset` sum. -/
theorem countNear_eq (g : ℂ → ℂ) (hg : IsContinuation K g) (t : ℝ) :
    countNear g t = ∑ ρ ∈ ((zerosBox_finite K g hg (|t| + 1)).subset (zerosNear_subset g t)).toFinset,
      (analyticOrderNatAt g ρ : ℝ) :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- Zeros with `⌊|γ|⌋ = n ≥ 1` contribute at most `(1/n)(countNear (n + ½) + countNear (−(n + ½)))` to
`Σ m(ρ)/|ρ|`: the step from the zero density to `recip_bound_of_density`. -/
theorem fiber_bound (g : ℂ → ℂ) (hg : IsContinuation K g) (n : ℕ) (hn : 1 ≤ n) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ⌊|ρ.im|⌋₊ = n) :
    ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖) ≤
      (1 / (n : ℝ)) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∀ ρ ∈ F, (n : ℝ) ≤ |ρ.im| := fun ρ hρ => by
    rw [← (hF ρ hρ).2.2.2]; exact Nat.floor_le (abs_nonneg _)
  have hlt : ∀ ρ ∈ F, |ρ.im| < n + 1 := fun ρ hρ => by
    rw [← (hF ρ hρ).2.2.2]; exact Nat.lt_floor_add_one _
  have h1 : ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖) ≤
      ∑ ρ ∈ F, (1 / (n : ℝ)) * (analyticOrderNatAt g ρ : ℝ) := by
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hnorm : (n : ℝ) ≤ ‖ρ‖ := (hle ρ hρ).trans (Complex.abs_im_le_norm ρ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hn0 hnorm) (Nat.cast_nonneg _)
  rw [← Finset.mul_sum] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => 0 ≤ ρ.im)]
  refine add_le_add ?_ ?_
  · rw [countNear_eq K g hg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, him⟩ := hρ
    obtain ⟨h0, hre0, hre1, -⟩ := hF ρ hρF
    have a := hle ρ hρF
    have b := hlt ρ hρF
    rw [abs_of_nonneg him] at a b
    rw [Set.Finite.mem_toFinset]
    refine ⟨h0, hre0, hre1, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · rw [countNear_eq K g hg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, him⟩ := hρ
    obtain ⟨h0, hre0, hre1, -⟩ := hF ρ hρF
    have a := hle ρ hρF
    have b := hlt ρ hρF
    rw [abs_of_neg (not_le.mp him)] at a b
    rw [Set.Finite.mem_toFinset]
    refine ⟨h0, hre0, hre1, ?_⟩
    rw [abs_le]; constructor <;> linarith

/-- The zero density gives `Σ_{|γ| ≤ T} 1/|ρ| ≤ C log² T`. -/
theorem recip_bound_of_density (g : ℂ → ℂ) (hg : IsContinuation K g)
    (hdens : ∃ C : ℝ, ∀ t : ℝ, countNear g t ≤ C * Real.log (|t| + 2)) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ C * Real.log T ^ 2 := by
  obtain ⟨C, hC⟩ := hdens
  obtain ⟨C', hC'0, hC'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, countNear g t ≤ C' * Real.log (|t| + 2) :=
    ⟨max C 0, le_max_right _ _, fun t => (hC t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith [abs_nonneg t])))⟩
  obtain ⟨A, hA0, hAdef⟩ : ∃ A : ℝ, 0 ≤ A ∧ zsumR g 1 (fun ρ => 1 / ‖ρ‖) = A :=
    ⟨_, by rw [zsumR_eq K g hg]; exact Finset.sum_nonneg fun ρ _ => by positivity, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.log 2 ^ 2 + 6 * C' * (1 / Real.log 2 + 1), fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  -- the main estimate
  have hmain : zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ A + 2 * C' * Real.log (T + 3) * (1 + Real.log T) := by
    rw [zsumR_eq K g hg T]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ρ => |ρ.im| ≤ 1)]
    refine add_le_add ?_ ?_
    · rw [← hAdef, zsumR_eq K g hg 1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ => by positivity)
      intro ρ hρ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      rw [Set.Finite.mem_toFinset]
      obtain ⟨⟨h0, h1, h2, -⟩, h3⟩ := hρ
      exact ⟨h0, h1, h2, h3⟩
    · have hmaps : ∀ ρ ∈ (zerosBox_finite K g hg T).toFinset.filter (fun ρ => ¬ |ρ.im| ≤ 1),
          (fun ρ : ℂ => ⌊|ρ.im|⌋₊) ρ ∈ Finset.Icc 1 ⌊T⌋₊ := by
        intro ρ hρ
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
        obtain ⟨⟨-, -, -, h3⟩, h4⟩ := hρ
        rw [Finset.mem_Icc]
        refine ⟨Nat.le_floor ?_, Nat.floor_le_floor h3⟩
        push_cast; linarith [not_le.mp h4]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hharm : ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) ≤ 1 + Real.log T := by
        have h := harmonic_le_one_add_log ⌊T⌋₊
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
        simp only [one_div]
        refine h.trans ?_
        have hN : (0 : ℝ) < ⌊T⌋₊ := by
          have : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
          exact_mod_cast this
        linarith [Real.log_le_log hN (Nat.floor_le hT0.le)]
      calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
              (1 / (n : ℝ)) * (countNear g (n + 1 / 2) + countNear g (-(n + 1 / 2))) := by
            refine Finset.sum_le_sum fun n hn => fiber_bound K g hg n (Finset.mem_Icc.mp hn).1 _ ?_
            intro ρ hρ
            rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
            obtain ⟨⟨⟨h0, h1, h2, -⟩, -⟩, h5⟩ := hρ
            exact ⟨h0, h1, h2, h5⟩
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) * (2 * C' * Real.log (T + 3)) := by
            refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnT : (n : ℝ) ≤ T := by
              have := (Finset.mem_Icc.mp hn).2
              exact (Nat.cast_le.mpr this).trans (Nat.floor_le hT0.le)
            have hlog : Real.log ((n : ℝ) + 1 / 2 + 2) ≤ Real.log (T + 3) :=
              Real.log_le_log (by positivity) (by linarith)
            have e1 : |(n : ℝ) + 1 / 2| = n + 1 / 2 := abs_of_pos (by positivity)
            have e2 : |-((n : ℝ) + 1 / 2)| = n + 1 / 2 := by rw [abs_neg, e1]
            have c1 := hC' ((n : ℝ) + 1 / 2)
            have c2 := hC' (-((n : ℝ) + 1 / 2))
            rw [e1] at c1
            rw [e2] at c2
            have := mul_le_mul_of_nonneg_left hlog hC'0
            linarith
        _ = 2 * C' * Real.log (T + 3) * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (1 / (n : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        _ ≤ 2 * C' * Real.log (T + 3) * (1 + Real.log T) := by
            refine mul_le_mul_of_nonneg_left hharm ?_
            have : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
            positivity
  -- from `log (T + 3)` and `1 + log T` to `log² T`
  have h3 : Real.log (T + 3) ≤ 3 * Real.log T := by
    have hp : T + 3 ≤ T ^ 3 := by
      have h4 : 4 ≤ T ^ 2 := by nlinarith
      have h5 : T ^ 3 = T * T ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_left h4 hT0.le]
    calc Real.log (T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) hp
      _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
  have h1 : 1 + Real.log T ≤ (1 / Real.log 2 + 1) * Real.log T := by
    have : 1 ≤ Real.log T / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    calc 1 + Real.log T ≤ Real.log T / Real.log 2 + Real.log T := by linarith
      _ = (1 / Real.log 2 + 1) * Real.log T := by ring
  have hA : A ≤ A / Real.log 2 ^ 2 * Real.log T ^ 2 := by
    have : 1 ≤ (Real.log T / Real.log 2) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hl2]; linarith)
    calc A = A * 1 := by ring
      _ ≤ A * (Real.log T / Real.log 2) ^ 2 := mul_le_mul_of_nonneg_left this hA0
      _ = A / Real.log 2 ^ 2 * Real.log T ^ 2 := by ring
  have hlogT : 0 ≤ Real.log T := hl2.le.trans hL
  have hP : 2 * C' * Real.log (T + 3) * (1 + Real.log T) ≤
      6 * C' * (1 / Real.log 2 + 1) * Real.log T ^ 2 := by
    have hl3 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    calc 2 * C' * Real.log (T + 3) * (1 + Real.log T)
        ≤ 2 * C' * (3 * Real.log T) * ((1 / Real.log 2 + 1) * Real.log T) := by
          gcongr
      _ = 6 * C' * (1 / Real.log 2 + 1) * Real.log T ^ 2 := by ring
  calc zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ A + 2 * C' * Real.log (T + 3) * (1 + Real.log T) := hmain
    _ ≤ A / Real.log 2 ^ 2 * Real.log T ^ 2 + 6 * C' * (1 / Real.log 2 + 1) * Real.log T ^ 2 :=
        add_le_add hA hP
    _ = (A / Real.log 2 ^ 2 + 6 * C' * (1 / Real.log 2 + 1)) * Real.log T ^ 2 := by ring

/-- The zero sum is bounded by the sum of norms. -/
theorem norm_zsum_le (g : ℂ → ℂ) (hg : IsContinuation K g) (T : ℝ) (f : ℂ → ℂ) :
    ‖zsum g T f‖ ≤ zsumR g T (fun ρ => ‖f ρ‖) := by
  rw [zsumR_eq K g hg]
  unfold zsum
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosBox_finite K g hg T)]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [norm_mul, Complex.norm_natCast]

/-- Under ERH, `|Σ_{|γ| ≤ T} x^ρ/ρ| ≤ √x Σ_{|γ| ≤ T} 1/|ρ|`. -/
theorem norm_zsum_erh (g : ℂ → ℂ) (hg : IsContinuation K g) (hE : ERH g) (x : ℝ) (hx : 0 < x) (T : ℝ) :
    ‖zsum g T (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤ Real.sqrt x * zsumR g T (fun ρ => 1 / ‖ρ‖) := by
  refine (norm_zsum_le K g hg T _).trans (le_of_eq ?_)
  rw [zsumR_eq K g hg, zsumR_eq K g hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨h0, hre0, hre1, -⟩ := hρ
  have hre : ρ.re = 1 / 2 := hE ρ hre0 hre1 h0
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, ← Real.sqrt_eq_rpow]
  ring

/-- **The assembly.** ERH, the explicit formula and the reciprocal bound give von Koch's bound for `K`. -/
theorem psiBoundK_of_explicit (g : ℂ → ℂ) (hg : IsContinuation K g) (hE : ERH g)
    (hexp : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖((psiK K x : ℝ) : ℂ) - x + zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤ C * Real.log x ^ 2)
    (hrec : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ C * Real.log T ^ 2) :
    PsiBoundK K := by
  obtain ⟨C₁, h₁⟩ := hexp
  obtain ⟨C₂, h₂⟩ := hrec
  refine ⟨|C₁| + |C₂|, 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hZ : ‖zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤ Real.sqrt x * (C₂ * Real.log x ^ 2) :=
    (norm_zsum_erh K g hg hE x hx0 x).trans
      (mul_le_mul_of_nonneg_left (h₂ x hx) (Real.sqrt_nonneg x))
  have hkey : |psiK K x - x| = ‖((psiK K x : ℝ) : ℂ) - x‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖((psiK K x : ℝ) : ℂ) - x‖ ≤
      ‖((psiK K x : ℝ) : ℂ) - x + zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ)‖ +
        ‖zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ)‖ := by
    have := norm_sub_le (((psiK K x : ℝ) : ℂ) - x + zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ))
      (zsum g x (fun ρ => (x : ℂ) ^ ρ / ρ))
    simpa using this
  have hsq : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hlog : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  have e1 : C₁ * Real.log x ^ 2 ≤ |C₁| * Real.sqrt x * Real.log x ^ 2 := by
    calc C₁ * Real.log x ^ 2 ≤ |C₁| * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self C₁) hlog
      _ = (|C₁| * Real.log x ^ 2) * 1 := by ring
      _ ≤ (|C₁| * Real.log x ^ 2) * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (abs_nonneg _) hlog)
      _ = |C₁| * Real.sqrt x * Real.log x ^ 2 := by ring
  have e2 : Real.sqrt x * (C₂ * Real.log x ^ 2) ≤ |C₂| * Real.sqrt x * Real.log x ^ 2 := by
    calc Real.sqrt x * (C₂ * Real.log x ^ 2) = (Real.sqrt x * Real.log x ^ 2) * C₂ := by ring
      _ ≤ (Real.sqrt x * Real.log x ^ 2) * |C₂| :=
          mul_le_mul_of_nonneg_left (le_abs_self C₂) (mul_nonneg (Real.sqrt_nonneg _) hlog)
      _ = |C₂| * Real.sqrt x * Real.log x ^ 2 := by ring
  have := h₁ x hx
  rw [hkey]
  linarith

/-- **The converse, through the nodes.** OpenAI's `CriticalLine`, with Hecke's functional equation and order `1` for its
continuations, gives von Koch's `lcm` bound for every number field. -/
theorem lcmBoundK_of_criticalLine (hCL : OpenAICriticalLine)
    (hHecke : ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g → HeckeFE K g ∧ FiniteOrder g)
    (K : Type) [Field K] [NumberField K] : LcmBoundK K := by
  obtain ⟨g, hgd, hg1, hgz, hz⟩ := hCL K
  have hg : IsContinuation K g := ⟨hgd, hg1, hgz⟩
  obtain ⟨hFE, hord⟩ := hHecke K g hg
  rw [lcmBoundK_iff_psiBoundK]
  exact psiBoundK_of_explicit K g hg hz (explicit_formula K g hg hFE hord)
    (recip_bound_of_density K g hg (zero_density K g hg hFE hord))

end RH.NFExplicit
