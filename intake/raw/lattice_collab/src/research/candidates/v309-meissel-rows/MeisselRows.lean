import ColumnIdentities
import Renormalization

/-!
V309 MeisselRows (source candidate; Moebius rows and the Meissel-Bezout bilinear
compression of the sparse column sum; exact finite identities and one rearrangement
of the already proved V308 bounds; no new estimate).

No estimate on any signed reader is claimed in this file, SC1 is not claimed, the
(CI) estimate is not claimed and no RH node moves. Over the frozen V308
`ColumnIdentities` (`blockTop`, `columnReader`, `r_le`, `h_le`, `reader_eq_columns`,
`sum_Icc_split`, `column_eq_zero_of_gt_top`, `columnReader_eq_zero_of_gt_half`,
`dense_abs_le`, `sparse_squareful_tail_abs_le`), the frozen V307 `conv_reindex` and
the pinned V295/V298 declarations (`V295.muAF`, `V295.r`, `V295.h = μ * r`,
`V295.zetaAF`, `V295.muAF_mul_zetaAF`, `V295.E`, `V298.Dtilde`, `V298.C0`) it records,
with `N = blockTop x w`, `E = V295.E x`, `G = columnReader x w`, `L = ⌈√√x⌉₊`:

* `rowSum x w b = Σ_{1 ≤ a ≤ N, E < b a ≤ N} μ(a) G(b a)` (the row `M_b` of MC-1');
* `sparse_eq_rows` (every real `x`, `w`): `Σ_{E < d ≤ N} h(d) G(d) = Σ_{b ≤ N} r(b) rowSum b`;
* `sparse_head_eq_rows_le` (every real `x`, `w`, every `M`):
  `Σ_{E < d ≤ N} h_le M (d) G(d) = Σ_{b ≤ M} r(b) rowSum b`, with `rowSum_eq_zero_of_gt_top`;
* `rowSum_eq_half` (`0 < b`): `rowSum b = Σ_{E/b < a ≤ N/(2b)} μ(a) G(b a)`;
* the generic finite Meissel identity `sum_Icc_mu_eq_neg_meissel` (`1 ≤ A`, every `U`,
  every `F : ℕ → ℝ`):
  `Σ_{A < d ≤ U} μ(d) F(d) = -Σ_{a ≤ A} Σ_{j ≤ U/(A+1)} μ(a) μ(j) Σ_{A/a < k ≤ U/(a j)} F(a j k)`,
  from `μ * ζ = 1` alone;
* `meisselMatrix x w b a j = Σ_{(E/b)/a < k ≤ (N/(2b))/(a j)} G(b a j k)` and
  `meissel_bilinear_M_b` (`0 < b`, `1 ≤ E/b`):
  `rowSum b = -Σ_{a ≤ E/b} Σ_{j ≤ (N/(2b))/(E/b+1)} μ(a) μ(j) meisselMatrix b a j` (MB-1);
* bridges `one_le_E_div_of_le_L` (`256 ≤ x`, `b ∈ Icc 1 L`: `1 ≤ E/b`) and
  `head_eq_neg_meissel_bilinear` (`256 ≤ x`, every real `w`);
* `reader_sub_head_abs_le` (`256 ≤ x`, `w ∈ {2,4}`):
  `|Dtilde x w f - Σ_{b ≤ L} r(b) rowSum b| ≤ 39 C0 (1 + log 4x)`, composed from the
  already proved `dense_abs_le` (13 C0) and `sparse_squareful_tail_abs_le` (26 C0).

All natural-number divisions are the literal `ℕ` floor divisions. Every quantity is
a finite sum over the literal block; nothing is discarded. The one-sided sparse
estimate (the V305 premise) is not addressed here; nothing here signs or bounds
`Σ_{b ≤ L} r(b) rowSum b`.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V309

/-! ### Moebius rows -/

/-- The Moebius row `M_b = Σ_{1 ≤ a ≤ N, E < b a ≤ N} μ(a) G(b a)` of the sparse column
sum (MC-1'). No estimate is claimed. -/
def rowSum (x w : ℝ) (b : ℕ) : ℝ :=
  ∑ a ∈ (Icc 1 (V308.blockTop x w)).filter
      (fun a => b * a ∈ Icc (V295.E x + 1) (V308.blockTop x w)),
    V295.muAF a * V308.columnReader x w (b * a)

/-- Rows with `b > N` are empty. -/
theorem rowSum_eq_zero_of_gt_top {x w : ℝ} {b : ℕ} (hb : V308.blockTop x w < b) :
    rowSum x w b = 0 := by
  unfold rowSum
  apply Finset.sum_eq_zero
  intro a ha
  exfalso
  simp only [Finset.mem_filter, Finset.mem_Icc] at ha
  have h2 : b ≤ b * a := Nat.le_mul_of_pos_right b (by omega)
  omega

/-- The sparse column sum regrouped by rows: `Σ_{E < d ≤ N} h(d) G(d) = Σ_{b ≤ N} r(b) M_b`.
Exact for every real `x` and `w` (`h = μ * r`, factor-pair reindexing). -/
theorem sparse_eq_rows (x w : ℝ) :
    ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w), V295.h d * V308.columnReader x w d =
      ∑ b ∈ Icc 1 (V308.blockTop x w), V295.r b * rowSum x w b := by
  have hA0 : 0 ∉ Icc (V295.E x + 1) (V308.blockTop x w) := by
    intro h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hAN : ∀ n ∈ Icc (V295.E x + 1) (V308.blockTop x w), n ≤ V308.blockTop x w :=
    fun n hn => (Finset.mem_Icc.mp hn).2
  have h1 : ∀ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
      V295.h d * V308.columnReader x w d =
        V308.columnReader x w d * (V295.r * V295.muAF) d := by
    intro d _
    rw [V295.h, mul_comm V295.muAF V295.r]
    ring
  rw [Finset.sum_congr rfl h1,
    V307.conv_reindex (V308.columnReader x w) V295.r V295.muAF
      (Icc (V295.E x + 1) (V308.blockTop x w)) (V308.blockTop x w) hA0 hAN]
  apply Finset.sum_congr rfl
  intro b _
  unfold rowSum
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The `h_le M`-weighted sparse column sum is the row head `Σ_{b ≤ M} r(b) M_b`, for
every cutoff `M` (rows with `b > N` are empty). Exact for every real `x` and `w`. -/
theorem sparse_head_eq_rows_le (x w : ℝ) (M : ℕ) :
    ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w), V308.h_le M d * V308.columnReader x w d =
      ∑ b ∈ Icc 1 M, V295.r b * rowSum x w b := by
  have hA0 : 0 ∉ Icc (V295.E x + 1) (V308.blockTop x w) := by
    intro h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hAN : ∀ n ∈ Icc (V295.E x + 1) (V308.blockTop x w), n ≤ V308.blockTop x w :=
    fun n hn => (Finset.mem_Icc.mp hn).2
  have h1 : ∀ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
      V308.h_le M d * V308.columnReader x w d =
        V308.columnReader x w d * (V308.r_le M * V295.muAF) d := by
    intro d _
    rw [V308.h_le, mul_comm V295.muAF (V308.r_le M)]
    ring
  rw [Finset.sum_congr rfl h1,
    V307.conv_reindex (V308.columnReader x w) (V308.r_le M) V295.muAF
      (Icc (V295.E x + 1) (V308.blockTop x w)) (V308.blockTop x w) hA0 hAN]
  have h2 : ∀ b ∈ Icc 1 (V308.blockTop x w),
      V308.r_le M b * ∑ a ∈ (Icc 1 (V308.blockTop x w)).filter
          (fun a => b * a ∈ Icc (V295.E x + 1) (V308.blockTop x w)),
          V308.columnReader x w (b * a) * V295.muAF a =
        if b ≤ M then V295.r b * rowSum x w b else 0 := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    rw [V308.r_le_apply]
    by_cases hbM : b ≤ M
    · rw [if_neg (by omega : ¬ (b = 0 ∨ M < b)), if_pos hbM]
      unfold rowSum
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
    · rw [if_pos (Or.inr (by omega) : b = 0 ∨ M < b), if_neg hbM, zero_mul]
  rw [Finset.sum_congr rfl h2]
  refine (Finset.sum_filter (fun b => b ≤ M) (fun b => V295.r b * rowSum x w b)).symm.trans ?_
  apply Finset.sum_subset
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨hb.1.1, hb.2⟩
  · intro b hb hb'
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb hb'
    have hNb : V308.blockTop x w < b := by omega
    rw [rowSum_eq_zero_of_gt_top hNb, mul_zero]

/-- The row `M_b` over the literal half-block range `E/b < a ≤ N/(2b)` (`ℕ` divisions):
columns `G(b a)` with `b a > N/2` vanish (`B 1 = 0`). -/
theorem rowSum_eq_half {x w : ℝ} {b : ℕ} (hb : 0 < b) :
    rowSum x w b =
      ∑ a ∈ Icc (V295.E x / b + 1) (V308.blockTop x w / (2 * b)),
        V295.muAF a * V308.columnReader x w (b * a) := by
  unfold rowSum
  symm
  apply Finset.sum_subset
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have h2b : 0 < 2 * b := by omega
    have hd0 : 0 ≤ V295.E x / b := Nat.zero_le _
    have hlt : V295.E x / b < a := by omega
    have h1 : V295.E x < a * b := (Nat.div_lt_iff_lt_mul hb).mp hlt
    have h2 : a * (2 * b) ≤ V308.blockTop x w := (Nat.le_div_iff_mul_le h2b).mp ha.2
    have h3 : a * b = b * a := Nat.mul_comm a b
    have h4 : a * (2 * b) = 2 * (b * a) := by ring
    have h5 : a ≤ b * a := Nat.le_mul_of_pos_left a hb
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · intro a ha ha'
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ha'
    have h2b : 0 < 2 * b := by omega
    have h3 : a * b = b * a := Nat.mul_comm a b
    have hlow : V295.E x / b < a := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
    have hhigh : V308.blockTop x w / (2 * b) < a := by omega
    have h5 : V308.blockTop x w < a * (2 * b) := (Nat.div_lt_iff_lt_mul h2b).mp hhigh
    have h4 : a * (2 * b) = b * a * 2 := by ring
    have h6 : V308.blockTop x w / 2 < b * a := (Nat.div_lt_iff_lt_mul two_pos).mpr (by omega)
    rw [V308.columnReader_eq_zero_of_gt_half h6, mul_zero]

/-! ### The generic finite Meissel identity -/

/-- `μ` cut off at `A`: `muLe A a = μ(a)` for `a ≤ A`, else `0`. -/
def muLe (A : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun a => if a ≤ A then V295.muAF a else 0, by simp⟩

theorem muLe_apply (A a : ℕ) : muLe A a = if a ≤ A then V295.muAF a else 0 := rfl

/-- `nuLe A = muLe A * ζ` (Dirichlet convolution): `nuLe A m = Σ_{a ∣ m, a ≤ A} μ(a)`. -/
def nuLe (A : ℕ) : ArithmeticFunction ℝ := muLe A * V295.zetaAF

/-- The strict tail `m > A` of `nuLe A`. -/
def tauGt (A : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if A < m then nuLe A m else 0, by simp⟩

theorem tauGt_apply (A m : ℕ) : tauGt A m = if A < m then nuLe A m else 0 := rfl

/-- Below the cutoff every divisor is admitted, so `nuLe A m = (μ * ζ)(m) = δ(m)`. -/
theorem nuLe_apply_of_le {A m : ℕ} (hm : m ≤ A) : nuLe A m = (1 : ArithmeticFunction ℝ) m := by
  rw [← V295.muAF_mul_zetaAF, nuLe, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  have hm0 : m ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hp).2
  have hdvd : p.1 ∣ m := Dvd.intro p.2 (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hle : p.1 ≤ A := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd).trans hm
  rw [muLe_apply, if_pos hle]

/-- `nuLe A = 1 + tauGt A` for `1 ≤ A`. -/
theorem nuLe_eq_one_add_tauGt {A : ℕ} (hA : 1 ≤ A) : nuLe A = 1 + tauGt A := by
  ext m
  rw [ArithmeticFunction.add_apply, tauGt_apply]
  by_cases hm : A < m
  · rw [if_pos hm, ArithmeticFunction.one_apply, if_neg (by omega : ¬ m = 1), zero_add]
  · rw [if_neg hm, add_zero, nuLe_apply_of_le (by omega)]

/-- Pointwise Meissel inversion above the cutoff: `μ(d) = -(μ * tauGt A)(d)` for `d > A`,
from `μ * ζ = 1` alone. -/
theorem muAF_eq_neg_conv_tauGt {A d : ℕ} (hA : 1 ≤ A) (hd : A < d) :
    V295.muAF d = -((V295.muAF * tauGt A) d) := by
  have h1 : V295.muAF * nuLe A = muLe A := by
    rw [nuLe, mul_left_comm, V295.muAF_mul_zetaAF, mul_one]
  have h2 : V295.muAF * nuLe A = V295.muAF + V295.muAF * tauGt A := by
    rw [nuLe_eq_one_add_tauGt hA, mul_add, mul_one]
  have h3 : muLe A d = (V295.muAF + V295.muAF * tauGt A) d := by rw [← h1, h2]
  rw [muLe_apply, if_neg (not_le.mpr hd), ArithmeticFunction.add_apply] at h3
  linarith

/-- Inner reindexing step: the `tauGt`-weighted filter sum over `j m ∈ (A, U]` is the
`nuLe`-weighted sum over `A < m ≤ U/j`. -/
theorem inner_filter_eq (A U : ℕ) {j : ℕ} (hj : 1 ≤ j) (F : ℕ → ℝ) :
    ∑ m ∈ (Icc 1 U).filter (fun m => j * m ∈ Icc (A + 1) U), F (j * m) * tauGt A m =
      ∑ m ∈ Icc (A + 1) (U / j), F (j * m) * nuLe A m := by
  have hset : ((Icc 1 U).filter (fun m => j * m ∈ Icc (A + 1) U)).filter (fun m => A < m) =
      Icc (A + 1) (U / j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have h1 : m ≤ j * m := Nat.le_mul_of_pos_left m hj
    rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm m j]
    omega
  rw [← hset, Finset.sum_filter (fun m => A < m)]
  apply Finset.sum_congr rfl
  intro m _
  rw [tauGt_apply]
  split_ifs <;> simp

/-- Inner Meissel reindexing: `Σ_{A < m ≤ U/j} F(j m) nuLe A m` over the factor pairs
`m = a k`, `a ≤ A`. -/
theorem inner_meissel_eq (A U j : ℕ) (F : ℕ → ℝ) :
    ∑ m ∈ Icc (A + 1) (U / j), F (j * m) * nuLe A m =
      ∑ a ∈ Icc 1 A, V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
  have hA0 : 0 ∉ Icc (A + 1) (U / j) := by
    intro h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hAN : ∀ n ∈ Icc (A + 1) (U / j), n ≤ max A (U / j) :=
    fun n hn => (Finset.mem_Icc.mp hn).2.trans (le_max_right _ _)
  rw [nuLe, V307.conv_reindex (fun m => F (j * m)) (muLe A) V295.zetaAF
    (Icc (A + 1) (U / j)) (max A (U / j)) hA0 hAN]
  have hterm : ∀ a ∈ Icc 1 (max A (U / j)),
      muLe A a * ∑ k ∈ (Icc 1 (max A (U / j))).filter (fun k => a * k ∈ Icc (A + 1) (U / j)),
          F (j * (a * k)) * V295.zetaAF k =
        muLe A a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
    intro a ha
    have ha1 : 0 < a := (Finset.mem_Icc.mp ha).1
    have hdiv : U / (a * j) = U / j / a := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm j a]
    have hset : (Icc 1 (max A (U / j))).filter (fun k => a * k ∈ Icc (A + 1) (U / j)) =
        Icc (A / a + 1) (U / (a * j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hk3, hk4⟩
        refine ⟨?_, ?_⟩
        · have : A / a < k := (Nat.div_lt_iff_lt_mul ha1).mpr (by rw [Nat.mul_comm k a]; omega)
          omega
        · rw [hdiv, Nat.le_div_iff_mul_le ha1, Nat.mul_comm k a]
          exact hk4
      · rintro ⟨hk1, hk2⟩
        rw [hdiv, Nat.le_div_iff_mul_le ha1, Nat.mul_comm k a] at hk2
        have hd0 : 0 ≤ A / a := Nat.zero_le _
        have h3 : A < a * k := by
          have := (Nat.div_lt_iff_lt_mul ha1).mp (by omega : A / a < k)
          rw [Nat.mul_comm k a] at this
          exact this
        have h4 : k ≤ a * k := Nat.le_mul_of_pos_left k ha1
        have h5 : U / j ≤ max A (U / j) := le_max_right _ _
        exact ⟨⟨by omega, by omega⟩, by omega, hk2⟩
    congr 1
    rw [hset]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      have hd0 : 0 ≤ A / a := Nat.zero_le _
      omega
    rw [V295.zetaAF_apply hk0, mul_one]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  have hR : ∑ a ∈ Icc 1 A, V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) =
      ∑ a ∈ Icc 1 A, muLe A a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [muLe_apply, if_pos (Finset.mem_Icc.mp ha).2]
  rw [hR]
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_left _ _))
  intro a ha ha'
  simp only [Finset.mem_Icc] at ha ha'
  rw [muLe_apply, if_neg (by omega), zero_mul]

/-- The generic finite Meissel identity: for `1 ≤ A`, every `U` and every `F : ℕ → ℝ`,
`Σ_{A < d ≤ U} μ(d) F(d) = -Σ_{a ≤ A} Σ_{j ≤ U/(A+1)} μ(a) μ(j) Σ_{A/a < k ≤ U/(a j)} F(a j k)`
(`ℕ` floor divisions). It uses only `μ * ζ = 1` and exact finite reindexing. -/
theorem sum_Icc_mu_eq_neg_meissel (F : ℕ → ℝ) {A : ℕ} (hA : 1 ≤ A) (U : ℕ) :
    ∑ d ∈ Icc (A + 1) U, V295.muAF d * F d =
      -∑ a ∈ Icc 1 A, ∑ j ∈ Icc 1 (U / (A + 1)),
        V295.muAF a * V295.muAF j * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
  have hA0 : 0 ∉ Icc (A + 1) U := by
    intro h
    have := (Finset.mem_Icc.mp h).1
    omega
  have hAN : ∀ n ∈ Icc (A + 1) U, n ≤ U := fun n hn => (Finset.mem_Icc.mp hn).2
  have h1 : ∀ d ∈ Icc (A + 1) U,
      V295.muAF d * F d = -(F d * (V295.muAF * tauGt A) d) := by
    intro d hd
    have hd' : A < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    rw [muAF_eq_neg_conv_tauGt hA hd']
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
    V307.conv_reindex F V295.muAF (tauGt A) (Icc (A + 1) U) U hA0 hAN]
  congr 1
  have h2 : ∀ j ∈ Icc 1 U,
      V295.muAF j * ∑ m ∈ (Icc 1 U).filter (fun m => j * m ∈ Icc (A + 1) U),
          F (j * m) * tauGt A m =
        V295.muAF j * ∑ a ∈ Icc 1 A,
          V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [inner_filter_eq A U hj1 F, inner_meissel_eq A U j F]
  rw [Finset.sum_congr rfl h2]
  have hsub : ∑ j ∈ Icc 1 U, V295.muAF j * ∑ a ∈ Icc 1 A,
        V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) =
      ∑ j ∈ Icc 1 (U / (A + 1)), V295.muAF j * ∑ a ∈ Icc 1 A,
        V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self U (A + 1)))
    intro j hj hj'
    simp only [Finset.mem_Icc] at hj hj'
    have hjgt : U / (A + 1) < j := by omega
    have hU : U < j * (A + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hjgt
    have hzero : ∑ a ∈ Icc 1 A,
        V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ha1 : 0 < a := (Finset.mem_Icc.mp ha).1
      have hempty : ¬ (A / a + 1 ≤ U / (a * j)) := by
        intro hle
        have h3 : (A / a + 1) * (a * j) ≤ U :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos ha1 (by omega))).mp hle
        have h4 : A < (A / a + 1) * a := (Nat.div_lt_iff_lt_mul ha1).mp (by omega)
        exact absurd
          (calc U < j * (A + 1) := hU
            _ = (A + 1) * j := Nat.mul_comm _ _
            _ ≤ (A / a + 1) * a * j := Nat.mul_le_mul_right j h4
            _ = (A / a + 1) * (a * j) := Nat.mul_assoc _ _ _
            _ ≤ U := h3)
          (lt_irrefl U)
      rw [Finset.Icc_eq_empty hempty, Finset.sum_empty, mul_zero]
    rw [hzero, mul_zero]
  rw [hsub]
  calc ∑ j ∈ Icc 1 (U / (A + 1)), V295.muAF j * ∑ a ∈ Icc 1 A,
          V295.muAF a * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k)
      = ∑ j ∈ Icc 1 (U / (A + 1)), ∑ a ∈ Icc 1 A,
          V295.muAF a * V295.muAF j * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = ∑ a ∈ Icc 1 A, ∑ j ∈ Icc 1 (U / (A + 1)),
          V295.muAF a * V295.muAF j * ∑ k ∈ Icc (A / a + 1) (U / (a * j)), F (a * j * k) :=
        Finset.sum_comm

/-! ### Meissel-Bezout bilinear compression of a row (MB-1) -/

/-- The progression matrix `H_b(a, j) = Σ_{(E/b)/a < k ≤ (N/(2b))/(a j)} G(b a j k)`
(`ℕ` floor divisions). No estimate is claimed. -/
def meisselMatrix (x w : ℝ) (b a j : ℕ) : ℝ :=
  ∑ k ∈ Icc (V295.E x / b / a + 1) (V308.blockTop x w / (2 * b) / (a * j)),
    V308.columnReader x w (b * a * j * k)

/-- MB-1: for `0 < b` with `1 ≤ E/b`, the row `M_b` is minus the Moebius-bilinear form of
the progression matrix: `rowSum b = -Σ_{a ≤ E/b} Σ_{j ≤ (N/(2b))/(E/b+1)} μ(a) μ(j) H_b(a, j)`.
Exact identity; no sign or size of either side is claimed. -/
theorem meissel_bilinear_M_b {x w : ℝ} {b : ℕ} (hb : 0 < b) (hA : 1 ≤ V295.E x / b) :
    rowSum x w b =
      -∑ a ∈ Icc 1 (V295.E x / b),
        ∑ j ∈ Icc 1 (V308.blockTop x w / (2 * b) / (V295.E x / b + 1)),
          V295.muAF a * V295.muAF j * meisselMatrix x w b a j := by
  rw [rowSum_eq_half hb,
    sum_Icc_mu_eq_neg_meissel (fun m => V308.columnReader x w (b * m)) hA
      (V308.blockTop x w / (2 * b))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold meisselMatrix
  apply Finset.sum_congr rfl
  intro k _
  show V308.columnReader x w (b * (a * j * k)) = V308.columnReader x w (b * a * j * k)
  congr 1
  ring

/-! ### Bridges to the head of the row sum -/

/-- `⌈√√x⌉₊ ≤ E x` for `256 ≤ x`. -/
theorem ceil_root4_le_E {x : ℝ} (hx : 256 ≤ x) : ⌈Real.sqrt (Real.sqrt x)⌉₊ ≤ V295.E x := by
  have h16 : (16 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  have h4 : (4 : ℝ) ≤ Real.sqrt (Real.sqrt x) := Real.le_sqrt_of_sq_le (by norm_num; exact h16)
  have hsq : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hceil : (⌈Real.sqrt (Real.sqrt x)⌉₊ : ℝ) < Real.sqrt (Real.sqrt x) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hle : (⌈Real.sqrt (Real.sqrt x)⌉₊ : ℝ) ≤ Real.sqrt x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h4)]
  show ⌈Real.sqrt (Real.sqrt x)⌉₊ ≤ ⌊Real.sqrt x⌋₊
  exact Nat.le_floor hle

/-- Bridge B1: every head index `b ∈ Icc 1 ⌈√√x⌉₊` satisfies `1 ≤ E x / b` when `256 ≤ x`. -/
theorem one_le_E_div_of_le_L {x : ℝ} (hx : 256 ≤ x) {b : ℕ}
    (hb : b ∈ Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊) : 1 ≤ V295.E x / b := by
  have hb' := Finset.mem_Icc.mp hb
  have hL := ceil_root4_le_E hx
  rw [Nat.le_div_iff_mul_le (by omega), one_mul]
  omega

/-- Bridge B1: the head `Σ_{b ≤ L} r(b) rowSum b` in MB-1 bilinear form, `256 ≤ x`,
every real `w`. Exact identity; no estimate is claimed. -/
theorem head_eq_neg_meissel_bilinear {x w : ℝ} (hx : 256 ≤ x) :
    ∑ b ∈ Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊, V295.r b * rowSum x w b =
      -∑ b ∈ Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊, V295.r b *
        ∑ a ∈ Icc 1 (V295.E x / b),
          ∑ j ∈ Icc 1 (V308.blockTop x w / (2 * b) / (V295.E x / b + 1)),
            V295.muAF a * V295.muAF j * meisselMatrix x w b a j := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have hb1 : 0 < b := (Finset.mem_Icc.mp hb).1
  rw [meissel_bilinear_M_b hb1 (one_le_E_div_of_le_L hx hb)]
  ring

/-! ### The reader minus the row head -/

/-- `|Dtilde x w f - Σ_{b ≤ ⌈√√x⌉₊} r(b) rowSum b| ≤ 39 C0 (1 + log 4x)` for `256 ≤ x`,
`w ∈ {2, 4}`: the dense columns (`dense_abs_le`, `13 C0`) plus the squareful `r`-tail
(`sparse_squareful_tail_abs_le`, `26 C0`). A rearrangement of already proved bounds;
the head itself is neither signed nor bounded here. -/
theorem reader_sub_head_abs_le {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V298.Dtilde x w V282.f -
        ∑ b ∈ Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊, V295.r b * rowSum x w b| ≤
      39 * V298.C0 * (1 + Real.log (4 * x)) := by
  have hx0 : 0 < x := by linarith
  have hsplit : ∑ d ∈ Icc 1 (V308.blockTop x w), V295.h d * V308.columnReader x w d =
      ∑ d ∈ Icc 1 (V295.E x), V295.h d * V308.columnReader x w d +
        ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w), V295.h d * V308.columnReader x w d :=
    V308.sum_Icc_split _ (fun d hd => by
      rw [V308.columnReader_eq_column, V308.column_eq_zero_of_gt_top _ hd, mul_zero])
  have hsparse : ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
        V295.h d * V308.columnReader x w d =
      ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
          V308.h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d * V308.columnReader x w d +
        ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
          (V295.h d - V308.h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) * V308.columnReader x w d := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hD := V308.reader_eq_columns (w := w) hx0
  have hhead := sparse_head_eq_rows_le x w ⌈Real.sqrt (Real.sqrt x)⌉₊
  have hdense := V308.dense_abs_le hx hw
  have htail := V308.sparse_squareful_tail_abs_le hx hw
  have heq : V298.Dtilde x w V282.f -
      ∑ b ∈ Icc 1 ⌈Real.sqrt (Real.sqrt x)⌉₊, V295.r b * rowSum x w b =
      (∑ d ∈ Icc 1 (V295.E x), V295.h d * V308.columnReader x w d) +
        ∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
          (V295.h d - V308.h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) * V308.columnReader x w d := by
    rw [hD, hsplit, hsparse, hhead]
    ring
  rw [heq]
  calc
    _ ≤ |∑ d ∈ Icc 1 (V295.E x), V295.h d * V308.columnReader x w d| +
        |∑ d ∈ Icc (V295.E x + 1) (V308.blockTop x w),
          (V295.h d - V308.h_le ⌈Real.sqrt (Real.sqrt x)⌉₊ d) * V308.columnReader x w d| :=
      abs_add_le _ _
    _ ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) + 26 * V298.C0 * (1 + Real.log (4 * x)) :=
      add_le_add hdense htail
    _ = 39 * V298.C0 * (1 + Real.log (4 * x)) := by ring

end DesertTargetAudit.V309
