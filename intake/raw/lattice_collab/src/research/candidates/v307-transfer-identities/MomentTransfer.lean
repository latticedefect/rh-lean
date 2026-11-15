import KernelDilation

/-!
V307 MomentTransfer (source candidate; structural identities only).

No estimate is claimed and no RH node moves. Over the pinned V282 block
`blk y w = Ico ⌈y⌉₊ ⌈w*y⌉₊` this file records the exact moment transfer of
`CODEX_RESULT_P4C.md`:

* `mem_scaled_blk`: `r * m ∈ blk y w ↔ m ∈ blk (y / r) w` for `0 < r` (all real `y, w`);
* `moments f y w = (Σ f/n, Σ f/√n, Σ f log n, Σ f)` over `blk y w` and the dilation
  action `transfer r v = (v₀/r, v₁/√r, v₂ + log r · v₃, v₃)`;
* `moments_convolution`: `moments (a*f) y w = Σ_{r=1}^{⌈w y⌉₊-1} a(r) • transfer r (moments f (y/r) w)`
  for every real `y > 0` and every real `w` (the plan's `1 < w` is not needed);
* `Dtilde_eq_dot_moments`: the projected reader is the dot product of
  `(A_y, -H_y, -b_y, b_y mu_y)` with the moment vector (`n^{-1/2}`, `√n / n` and `1/√n`
  reconciled through `V282.kW` and `V298.ktilde` directly);
* `moments_one_of_one_lt`: the Dirichlet unit has zero moments on every block with `1 < y`.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V307

/-- Scaling the block: `r * m ∈ blk y w ↔ m ∈ blk (y / r) w` for `0 < r`. -/
theorem mem_scaled_blk {y w : ℝ} {r m : ℕ} (hr : 0 < r) :
    r * m ∈ V282.blk y w ↔ m ∈ V282.blk (y / r) w := by
  rw [← V295.dilation_mem hr, V282.blk, mul_div_assoc]

/-- The child block is exactly the set of `d ≤ ⌈w y⌉₊ - 1` with `r * d` in the parent block. -/
theorem filter_scaled_blk {y w : ℝ} (hy : 0 < y) {r : ℕ} (hr : 0 < r) :
    (Icc 1 (⌈w * y⌉₊ - 1)).filter (fun d => r * d ∈ V282.blk y w) = V282.blk (y / r) w := by
  ext d
  rw [Finset.mem_filter, Finset.mem_Icc, mem_scaled_blk hr]
  constructor
  · exact fun h => h.2
  · intro hd
    have hmem : r * d ∈ V282.blk y w := (mem_scaled_blk hr).mpr hd
    have hpos := V282.pos_of_mem_blk hy hmem
    refine ⟨⟨?_, ?_⟩, hd⟩
    · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    · have hlt := Nat.lt_ceil.mpr ((V282.mem_blk y w _).mp hmem).2
      have hle : d ≤ r * d := Nat.le_mul_of_pos_left d hr
      omega

/-- Factor-pair reindexing specialised to the V282 block: the inner index set is the
child block `blk (y / r) w`. -/
theorem conv_reindex_blk (g : ℕ → ℝ) (a f : ArithmeticFunction ℝ) {y w : ℝ} (hy : 0 < y) :
    ∑ n ∈ V282.blk y w, g n * (a * f) n =
      ∑ r ∈ Icc 1 (⌈w * y⌉₊ - 1), a r * ∑ d ∈ V282.blk (y / r) w, g (r * d) * f d := by
  have h0 : 0 ∉ V282.blk y w := by
    intro h
    have hpos := V282.pos_of_mem_blk hy h
    simp at hpos
  have hAN : ∀ n ∈ V282.blk y w, n ≤ ⌈w * y⌉₊ - 1 := by
    intro n hn
    have hlt := Nat.lt_ceil.mpr ((V282.mem_blk y w n).mp hn).2
    omega
  rw [conv_reindex g a f (V282.blk y w) (⌈w * y⌉₊ - 1) h0 hAN]
  apply Finset.sum_congr rfl
  intro r hr
  rw [filter_scaled_blk hy (Finset.mem_Icc.mp hr).1]

/-- Raw moment vector `(Σ f/n, Σ f/√n, Σ f log n, Σ f)` over `blk y w`. -/
def moments (f : ArithmeticFunction ℝ) (y w : ℝ) : Fin 4 → ℝ
  | 0 => ∑ n ∈ V282.blk y w, f n / n
  | 1 => ∑ n ∈ V282.blk y w, f n / Real.sqrt n
  | 2 => ∑ n ∈ V282.blk y w, f n * Real.log n
  | 3 => ∑ n ∈ V282.blk y w, f n

/-- Dilation action `R_r v = (v₀/r, v₁/√r, v₂ + log r · v₃, v₃)`. -/
def transfer (r : ℕ) (v : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => v 0 / r
  | 1 => v 1 / Real.sqrt r
  | 2 => v 2 + Real.log r * v 3
  | 3 => v 3

theorem moments_zero (f : ArithmeticFunction ℝ) (y w : ℝ) :
    moments f y w 0 = ∑ n ∈ V282.blk y w, f n / n := rfl
theorem moments_one (f : ArithmeticFunction ℝ) (y w : ℝ) :
    moments f y w 1 = ∑ n ∈ V282.blk y w, f n / Real.sqrt n := rfl
theorem moments_two (f : ArithmeticFunction ℝ) (y w : ℝ) :
    moments f y w 2 = ∑ n ∈ V282.blk y w, f n * Real.log n := rfl
theorem moments_three (f : ArithmeticFunction ℝ) (y w : ℝ) :
    moments f y w 3 = ∑ n ∈ V282.blk y w, f n := rfl
theorem transfer_zero (r : ℕ) (v : Fin 4 → ℝ) : transfer r v 0 = v 0 / r := rfl
theorem transfer_one (r : ℕ) (v : Fin 4 → ℝ) : transfer r v 1 = v 1 / Real.sqrt r := rfl
theorem transfer_two (r : ℕ) (v : Fin 4 → ℝ) : transfer r v 2 = v 2 + Real.log r * v 3 := rfl
theorem transfer_three (r : ℕ) (v : Fin 4 → ℝ) : transfer r v 3 = v 3 := rfl

theorem moments_convolution_zero (a f : ArithmeticFunction ℝ) {y w : ℝ} (hy : 0 < y) :
    moments (a * f) y w 0 =
      ∑ r ∈ Icc 1 (⌈w * y⌉₊ - 1), a r * transfer r (moments f (y / r) w) 0 := by
  simp only [moments_zero, transfer_zero]
  rw [Finset.sum_congr rfl (fun n _ => div_eq_inv_mul ((a * f) n) (n : ℝ)),
    conv_reindex_blk (fun n : ℕ => ((n : ℝ))⁻¹) a f hy]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  ring

theorem moments_convolution_one (a f : ArithmeticFunction ℝ) {y w : ℝ} (hy : 0 < y) :
    moments (a * f) y w 1 =
      ∑ r ∈ Icc 1 (⌈w * y⌉₊ - 1), a r * transfer r (moments f (y / r) w) 1 := by
  simp only [moments_one, transfer_one]
  rw [Finset.sum_congr rfl (fun n _ => div_eq_inv_mul ((a * f) n) (Real.sqrt n)),
    conv_reindex_blk (fun n : ℕ => (Real.sqrt n)⁻¹) a f hy]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg r)]
  ring

theorem moments_convolution_two (a f : ArithmeticFunction ℝ) {y w : ℝ} (hy : 0 < y) :
    moments (a * f) y w 2 =
      ∑ r ∈ Icc 1 (⌈w * y⌉₊ - 1), a r * transfer r (moments f (y / r) w) 2 := by
  simp only [moments_two, moments_three, transfer_two]
  rw [Finset.sum_congr rfl (fun n _ => mul_comm ((a * f) n) (Real.log n)),
    conv_reindex_blk (fun n : ℕ => Real.log n) a f hy]
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  rw [Finset.mul_sum _ _ (Real.log (r : ℝ)), ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := V282.pos_of_mem_blk (div_pos hy hr0) hd
  push_cast
  rw [Real.log_mul hr0.ne' hd0.ne']
  ring

theorem moments_convolution_three (a f : ArithmeticFunction ℝ) {y w : ℝ} (hy : 0 < y) :
    moments (a * f) y w 3 =
      ∑ r ∈ Icc 1 (⌈w * y⌉₊ - 1), a r * transfer r (moments f (y / r) w) 3 := by
  simp only [moments_three, transfer_three]
  rw [Finset.sum_congr rfl (fun n _ => (one_mul ((a * f) n)).symm),
    conv_reindex_blk (fun _ : ℕ => (1 : ℝ)) a f hy]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Exact moment transfer under Dirichlet convolution (P4'-C `(N1)`), for every real
`y > 0` and every real width `w`; all `r` from `1` to `⌈w y⌉₊ - 1` are retained. -/
theorem moments_convolution (a f : ArithmeticFunction ℝ) {y w : ℝ} (hy : 0 < y) :
    moments (a * f) y w =
      ∑ r ∈ Icc 1 (⌈w * y⌉₊ - 1), a r • transfer r (moments f (y / r) w) := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact moments_convolution_zero a f hy
  · exact moments_convolution_one a f hy
  · exact moments_convolution_two a f hy
  · exact moments_convolution_three a f hy

/-- Termwise kernel split with `m = t²`: `((A - √m H)/m - b (log m - mu)) g =
A (g/m) - H (g/√m) - b (g log m) + b mu g`. -/
theorem term_split (A H b mu g m : ℝ) (hm : 0 < m) :
    ((A - Real.sqrt m * H) / m - b * (Real.log m - mu)) * g =
      A * (g / m) - H * (g / Real.sqrt m) - b * (g * Real.log m) + b * mu * g := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ t * t = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hm, Real.mul_self_sqrt hm.le⟩
  rw [Real.sqrt_mul_self ht.le]
  field_simp
  ring

/-- The projected reader is the dot product `ℓ_y · V_f(y)` with
`ℓ_y = (A_y, -H_y, -b_y, b_y mu_y)` (P4'-C). Exact; `√n / n = 1 / √n` on the block. -/
theorem Dtilde_eq_dot_moments {y w : ℝ} (hy : 0 < y) (f : ArithmeticFunction ℝ) :
    V298.Dtilde y w f =
      halfMass y w * moments f y w 0 - invMass y w * moments f y w 1 -
        V298.b y w * moments f y w 2 + V298.b y w * V298.logMean y w * moments f y w 3 := by
  simp only [moments_zero, moments_one, moments_two, moments_three]
  rw [V298.Dtilde, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 := V282.pos_of_mem_blk hy hn
  rw [ktilde_eq, kW_eq_mass]
  exact term_split (halfMass y w) (invMass y w) (V298.b y w) (V298.logMean y w) (f n) n hn0

/-- The Dirichlet unit `1` has zero moments on every block with `1 < y`, since `1 ∉ blk y w`. -/
theorem moments_one_of_one_lt {y : ℝ} (w : ℝ) (hy : 1 < y) :
    moments (1 : ArithmeticFunction ℝ) y w = 0 := by
  have hz : ∀ n ∈ V282.blk y w, (1 : ArithmeticFunction ℝ) n = 0 := by
    intro n hn
    have h1 := ((V282.mem_blk y w n).mp hn).1
    have hne : n ≠ 1 := by
      rintro rfl
      simp at h1
      linarith
    exact ArithmeticFunction.one_apply_ne hne
  funext i
  fin_cases i
  · show ∑ n ∈ V282.blk y w, (1 : ArithmeticFunction ℝ) n / (n : ℝ) = 0
    exact Finset.sum_eq_zero fun n hn => by rw [hz n hn, zero_div]
  · show ∑ n ∈ V282.blk y w, (1 : ArithmeticFunction ℝ) n / Real.sqrt n = 0
    exact Finset.sum_eq_zero fun n hn => by rw [hz n hn, zero_div]
  · show ∑ n ∈ V282.blk y w, (1 : ArithmeticFunction ℝ) n * Real.log n = 0
    exact Finset.sum_eq_zero fun n hn => by rw [hz n hn, zero_mul]
  · show ∑ n ∈ V282.blk y w, (1 : ArithmeticFunction ℝ) n = 0
    exact Finset.sum_eq_zero hz

end DesertTargetAudit.V307
