import V312SignZones

/-!
V312 (T4): the ordered-triad identity for the projected reader `V298.Dtilde` and
positivity of the kernel-side triad weights.

Objects: `V282.blk`, `V282.kW`, `V282.f`, `V298.variance`, `V298.Dtilde` exactly as
imported. New definitions: `orderedTriads`, `logVandermonde3`, `logDet3`,
`logDivDiff2`, `triadWeight`, `logGramDet`, and the generic three-row minor `det3`
used in the proof.

Proof route: the summand `det3 l k * det3 l g` is symmetric in its three indices and
vanishes when two coincide, so the full triple sum is six times the ordered sum; the
full triple sum is also six times `∑ l b * g c * det3 l k a b c`, which factors into
products of single sums. No exterior-algebra import is used.

Scope: an exact algebraic identity and positivity of kernel-side weights. The signed
second divided differences of the paired function `g` are left untouched; nothing
here bounds or signs the reader.
-/

noncomputable section

namespace DesertTargetAudit.V312

/-! ### Definitions -/

def orderedTriads (I : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (I ×ˢ (I ×ˢ I)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def logVandermonde3 (n1 n2 n3 : ℕ) : ℝ :=
  (Real.log (n2 : ℝ) - Real.log (n1 : ℝ)) *
    (Real.log (n3 : ℝ) - Real.log (n1 : ℝ)) *
    (Real.log (n3 : ℝ) - Real.log (n2 : ℝ))

def logDet3 (g : ℕ → ℝ) (n1 n2 n3 : ℕ) : ℝ :=
  (Real.log (n2 : ℝ) * g n3 - Real.log (n3 : ℝ) * g n2) -
    (Real.log (n1 : ℝ) * g n3 - Real.log (n3 : ℝ) * g n1) +
    (Real.log (n1 : ℝ) * g n2 - Real.log (n2 : ℝ) * g n1)

def logDivDiff2 (g : ℕ → ℝ) (n1 n2 n3 : ℕ) : ℝ :=
  logDet3 g n1 n2 n3 / logVandermonde3 n1 n2 n3

def triadWeight (x w : ℝ) (n1 n2 n3 : ℕ) : ℝ :=
  (logVandermonde3 n1 n2 n3) ^ 2 * logDivDiff2 (V282.kW x w) n1 n2 n3

def logGramDet (x w : ℝ) : ℝ :=
  ((V282.blk x w).card : ℝ) * V298.variance x w

/-- Generic three-row minor with rows `1`, `l`, `f` at the columns `a`, `b`, `c`;
`logDet3 g = det3 (fun n => Real.log n) g` by definition. -/
def det3 (l f : ℕ → ℝ) (a b c : ℕ) : ℝ :=
  (l b * f c - l c * f b) - (l a * f c - l c * f a) + (l a * f b - l b * f a)

/-! ### Triads, the Vandermonde factor and the weights -/

theorem mem_orderedTriads {I : Finset ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ orderedTriads I ↔
      (t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  simp only [orderedTriads, Finset.mem_filter, Finset.mem_product]

theorem logVandermonde3_pos_of_lt {n1 n2 n3 : ℕ} (h0 : 0 < n1) (h12 : n1 < n2)
    (h23 : n2 < n3) : 0 < logVandermonde3 n1 n2 n3 := by
  have c1 : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast h0
  have c12 : (n1 : ℝ) < (n2 : ℝ) := by exact_mod_cast h12
  have c23 : (n2 : ℝ) < (n3 : ℝ) := by exact_mod_cast h23
  have l12 := Real.log_lt_log c1 c12
  have l23 := Real.log_lt_log (c1.trans c12) c23
  unfold logVandermonde3
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem logVandermonde3_pos {x w : ℝ} (hx : 0 < x)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriads (V282.blk x w)) :
    0 < logVandermonde3 t.1 t.2.1 t.2.2 := by
  obtain ⟨⟨h1, _, _⟩, h12, h23⟩ := mem_orderedTriads.mp ht
  have c1 : (0 : ℝ) < (t.1 : ℝ) := V282.pos_of_mem_blk hx h1
  have p1 : 0 < t.1 := by exact_mod_cast c1
  exact logVandermonde3_pos_of_lt p1 h12 h23

theorem sq_mul_div_self {V D : ℝ} (hV : V ≠ 0) : V ^ 2 * (D / V) = V * D := by
  have hinv : V * V⁻¹ = 1 := mul_inv_cancel₀ hV
  calc V ^ 2 * (D / V) = V * D * (V * V⁻¹) := by ring
    _ = V * D := by rw [hinv, mul_one]

theorem sq_mul_div_mul_div {V A B : ℝ} (hV : V ≠ 0) :
    V ^ 2 * (A / V) * (B / V) = A * B := by
  have hinv : V * V⁻¹ = 1 := mul_inv_cancel₀ hV
  calc V ^ 2 * (A / V) * (B / V) = A * B * (V * V⁻¹) * (V * V⁻¹) := by ring
    _ = A * B := by rw [hinv, mul_one, mul_one]

theorem triadWeight_eq_vandermonde_mul_det3 (x w : ℝ)
    {t : ℕ × ℕ × ℕ} (ht : 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    triadWeight x w t.1 t.2.1 t.2.2 =
      logVandermonde3 t.1 t.2.1 t.2.2 * logDet3 (V282.kW x w) t.1 t.2.1 t.2.2 := by
  have hV := (logVandermonde3_pos_of_lt ht.1 ht.2.1 ht.2.2).ne'
  unfold triadWeight logDivDiff2
  exact sq_mul_div_self hV

/-- Strict convexity of the unprojected log-profile makes the kernel minor positive on
increasing columns of the block. -/
theorem logDet3_kW_pos {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16) {n1 n2 n3 : ℕ}
    (h1 : n1 ∈ V282.blk x w) (h3 : n3 ∈ V282.blk x w) (h12 : n1 < n2) (h23 : n2 < n3) :
    0 < logDet3 (V282.kW x w) n1 n2 n3 := by
  have hne : (V282.blk x w).Nonempty := ⟨n1, h1⟩
  have m1 := (mem_blk_iff x w n1).mp h1
  have m3 := (mem_blk_iff x w n3).mp h3
  have hL := Nat.ceil_pos.mpr hx
  have p1 : 0 < n1 := by omega
  have p2 : 0 < n2 := by omega
  have p3 : 0 < n3 := by omega
  have c1 : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast p1
  have c12 : (n1 : ℝ) < (n2 : ℝ) := by exact_mod_cast h12
  have c23 : (n2 : ℝ) < (n3 : ℝ) := by exact_mod_cast h23
  have l12 := Real.log_lt_log c1 c12
  have l23 := Real.log_lt_log (c1.trans c12) c23
  have d1 : 0 < Real.log (n2 : ℝ) - Real.log (n1 : ℝ) := by linarith
  have d2 : 0 < Real.log (n3 : ℝ) - Real.log (n2 : ℝ) := by linarith
  have hconv := kWLogProfile_strictConvexOn_Iio (w := w) hx hne
  have hm1 := log_mem_Iio_of_lt_ceil hx hw p1 m1.2
  have hm3 := log_mem_Iio_of_lt_ceil hx hw p3 m3.2
  have key := hconv.slope_strict_mono_adjacent hm1 hm3 l12 l23
  rw [div_lt_div_iff₀ d1 d2] at key
  rw [← kW_eq_kWLogProfile_log x w p1, ← kW_eq_kWLogProfile_log x w p2,
    ← kW_eq_kWLogProfile_log x w p3] at key
  unfold logDet3
  linarith

theorem triadWeight_pos {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriads (V282.blk x w)) :
    0 < triadWeight x w t.1 t.2.1 t.2.2 := by
  obtain ⟨⟨h1, _, h3⟩, h12, h23⟩ := mem_orderedTriads.mp ht
  have c1 : (0 : ℝ) < (t.1 : ℝ) := V282.pos_of_mem_blk hx h1
  have p1 : 0 < t.1 := by exact_mod_cast c1
  rw [triadWeight_eq_vandermonde_mul_det3 x w (t := t) ⟨p1, h12, h23⟩]
  exact mul_pos (logVandermonde3_pos_of_lt p1 h12 h23) (logDet3_kW_pos hx hw h1 h3 h12 h23)

/-! ### Triple sums: relabelling, factoring and the six-fold symmetric fold -/

theorem sum3_swap12 (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F a b c = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F b a c :=
  Finset.sum_comm

theorem sum3_swap23 (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F a b c = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F a c b :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem sum3_rot1 (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F a b c = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F c a b :=
  (sum3_swap12 I F).trans (sum3_swap23 I (fun a b c => F b a c))

theorem sum3_rot2 (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F a b c = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F b c a :=
  (sum3_swap23 I F).trans (sum3_swap12 I (fun a b c => F a c b))

theorem sum3_swap13 (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F a b c = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, F c b a :=
  (sum3_rot1 I F).trans (sum3_swap12 I (fun a b c => F c a b))

theorem sum_mul_mul (I : Finset ℕ) (u : ℕ → ℝ) (V S : ℝ) :
    ∑ a ∈ I, u a * V * S = (∑ a ∈ I, u a) * V * S := by
  rw [Finset.sum_mul, Finset.sum_mul]

theorem mul_sum_mul (I : Finset ℕ) (v : ℕ → ℝ) (c S : ℝ) :
    ∑ b ∈ I, c * v b * S = c * (∑ b ∈ I, v b) * S := by
  rw [Finset.mul_sum, Finset.sum_mul]

theorem sum3_mul (I : Finset ℕ) (u v w : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, u a * v b * w c =
      (∑ a ∈ I, u a) * (∑ b ∈ I, v b) * (∑ c ∈ I, w c) := by
  have h1 : ∀ a b : ℕ, ∑ c ∈ I, u a * v b * w c = u a * v b * ∑ c ∈ I, w c := by
    intro a b
    rw [Finset.mul_sum]
  have h2 : ∀ a : ℕ, ∑ b ∈ I, ∑ c ∈ I, u a * v b * w c =
      u a * (∑ b ∈ I, v b) * ∑ c ∈ I, w c := by
    intro a
    rw [← mul_sum_mul I v (u a) (∑ c ∈ I, w c)]
    exact Finset.sum_congr rfl (fun b _ => h1 a b)
  rw [← sum_mul_mul I u (∑ b ∈ I, v b) (∑ c ∈ I, w c)]
  exact Finset.sum_congr rfl (fun a _ => h2 a)

theorem six_split (a b c : ℕ) (v : ℝ) (h : a = b ∨ b = c ∨ a = c → v = 0) :
    v = (if a < b ∧ b < c then v else 0) + (if a < c ∧ c < b then v else 0) +
      (if b < a ∧ a < c then v else 0) + (if b < c ∧ c < a then v else 0) +
      (if c < a ∧ a < b then v else 0) + (if c < b ∧ b < a then v else 0) := by
  by_cases hd : a = b ∨ b = c ∨ a = c
  · rw [h hd]
    simp
  · split_ifs <;> first | (exfalso; omega) | simp

theorem ordered_congr (I : Finset ℕ) (T T' : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, T' a b c = T a b c) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T' a b c else 0) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) := by
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => ?_)))
  rw [h a b c]

/-- A fully symmetric summand vanishing on coincident indices: the full triple sum is
six times the sum over strictly increasing triples. -/
theorem sum3_eq_six_ordered (I : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (hdiag : ∀ a b c, (a = b ∨ b = c ∨ a = c) → T a b c = 0)
    (h12 : ∀ a b c, T b a c = T a b c) (h23 : ∀ a b c, T a c b = T a b c) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, T a b c =
      6 * ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) := by
  have hrot1 : ∀ a b c, T c a b = T a b c := fun a b c => (h12 a c b).trans (h23 a b c)
  have hrot2 : ∀ a b c, T b c a = T a b c := fun a b c => (h23 b a c).trans (h12 a b c)
  have h13 : ∀ a b c, T c b a = T a b c := fun a b c => (h12 b c a).trans (hrot2 a b c)
  have e2 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < c ∧ c < b then T a b c else 0) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) :=
    (sum3_swap23 I (fun a b c => if a < c ∧ c < b then T a b c else 0)).trans
      (ordered_congr I T (fun a b c => T a c b) h23)
  have e3 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if b < a ∧ a < c then T a b c else 0) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) :=
    (sum3_swap12 I (fun a b c => if b < a ∧ a < c then T a b c else 0)).trans
      (ordered_congr I T (fun a b c => T b a c) h12)
  have e4 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if b < c ∧ c < a then T a b c else 0) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) :=
    (sum3_rot1 I (fun a b c => if b < c ∧ c < a then T a b c else 0)).trans
      (ordered_congr I T (fun a b c => T c a b) hrot1)
  have e5 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if c < a ∧ a < b then T a b c else 0) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) :=
    (sum3_rot2 I (fun a b c => if c < a ∧ a < b then T a b c else 0)).trans
      (ordered_congr I T (fun a b c => T b c a) hrot2)
  have e6 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if c < b ∧ b < a then T a b c else 0) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then T a b c else 0) :=
    (sum3_swap13 I (fun a b c => if c < b ∧ b < a then T a b c else 0)).trans
      (ordered_congr I T (fun a b c => T c b a) h13)
  have hsplit : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, T a b c =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
        ((if a < b ∧ b < c then T a b c else 0) + (if a < c ∧ c < b then T a b c else 0) +
          (if b < a ∧ a < c then T a b c else 0) + (if b < c ∧ c < a then T a b c else 0) +
          (if c < a ∧ a < b then T a b c else 0) + (if c < b ∧ b < a then T a b c else 0)) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => six_split a b c (T a b c) (hdiag a b c))))
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  rw [e2, e3, e4, e5, e6]
  ring

theorem sum_orderedTriads (I : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ t ∈ orderedTriads I, F t.1 t.2.1 t.2.2 =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (if a < b ∧ b < c then F a b c else 0) := by
  unfold orderedTriads
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_product I I
    (fun y : ℕ × ℕ => if a < y.1 ∧ y.1 < y.2 then F a y.1 y.2 else 0)

/-! ### The three-row Cauchy-Binet identity on ordered triples -/

theorem det3_mul_det3_eq (l k g : ℕ → ℝ) (a b c : ℕ) :
    det3 l k a b c * det3 l g a b c =
      l b * g c * det3 l k a b c + l c * g b * det3 l k a c b +
        l a * g c * det3 l k b a c + l c * g a * det3 l k b c a +
        l a * g b * det3 l k c a b + l b * g a * det3 l k c b a := by
  unfold det3
  ring

theorem sum3_det3_mul_det3 (I : Finset ℕ) (l k g : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, det3 l k a b c * det3 l g a b c =
      6 * ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c := by
  have e0 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, det3 l k a b c * det3 l g a b c =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
        (l b * g c * det3 l k a b c + l c * g b * det3 l k a c b +
          l a * g c * det3 l k b a c + l c * g a * det3 l k b c a +
          l a * g b * det3 l k c a b + l b * g a * det3 l k c b a) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => det3_mul_det3_eq l k g a b c)))
  have e2 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l c * g b * det3 l k a c b =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c :=
    (sum3_swap23 I (fun a b c => l b * g c * det3 l k a b c)).symm
  have e3 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l a * g c * det3 l k b a c =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c :=
    (sum3_swap12 I (fun a b c => l b * g c * det3 l k a b c)).symm
  have e4 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l c * g a * det3 l k b c a =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c :=
    (sum3_rot2 I (fun a b c => l b * g c * det3 l k a b c)).symm
  have e5 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l a * g b * det3 l k c a b =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c :=
    (sum3_rot1 I (fun a b c => l b * g c * det3 l k a b c)).symm
  have e6 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g a * det3 l k c b a =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c :=
    (sum3_swap13 I (fun a b c => l b * g c * det3 l k a b c)).symm
  rw [e0]
  simp only [Finset.sum_add_distrib]
  rw [e2, e3, e4, e5, e6]
  ring

theorem sum3_weight_det3 (I : Finset ℕ) (l k g : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c =
      (I.card : ℝ) * (∑ n ∈ I, l n * l n) * (∑ n ∈ I, k n * g n) -
        (I.card : ℝ) * (∑ n ∈ I, k n * l n) * (∑ n ∈ I, l n * g n) -
        (∑ n ∈ I, l n) * (∑ n ∈ I, l n) * (∑ n ∈ I, k n * g n) +
        (∑ n ∈ I, k n) * (∑ n ∈ I, l n) * (∑ n ∈ I, l n * g n) +
        (∑ n ∈ I, l n) * (∑ n ∈ I, k n * l n) * (∑ n ∈ I, g n) -
        (∑ n ∈ I, k n) * (∑ n ∈ I, l n * l n) * (∑ n ∈ I, g n) := by
  have e : ∀ a b c : ℕ, l b * g c * det3 l k a b c =
      (1 : ℝ) * (l b * l b) * (k c * g c) - (1 : ℝ) * (k b * l b) * (l c * g c) -
        l a * l b * (k c * g c) + k a * l b * (l c * g c) +
        l a * (k b * l b) * g c - k a * (l b * l b) * g c := by
    intro a b c
    unfold det3
    ring
  have m1 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℝ) * (l b * l b) * (k c * g c) =
      (∑ a ∈ I, (1 : ℝ)) * (∑ b ∈ I, l b * l b) * (∑ c ∈ I, k c * g c) :=
    sum3_mul I (fun _ => (1 : ℝ)) (fun b => l b * l b) (fun c => k c * g c)
  have m2 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℝ) * (k b * l b) * (l c * g c) =
      (∑ a ∈ I, (1 : ℝ)) * (∑ b ∈ I, k b * l b) * (∑ c ∈ I, l c * g c) :=
    sum3_mul I (fun _ => (1 : ℝ)) (fun b => k b * l b) (fun c => l c * g c)
  have m3 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l a * l b * (k c * g c) =
      (∑ a ∈ I, l a) * (∑ b ∈ I, l b) * (∑ c ∈ I, k c * g c) :=
    sum3_mul I l l (fun c => k c * g c)
  have m4 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, k a * l b * (l c * g c) =
      (∑ a ∈ I, k a) * (∑ b ∈ I, l b) * (∑ c ∈ I, l c * g c) :=
    sum3_mul I k l (fun c => l c * g c)
  have m5 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l a * (k b * l b) * g c =
      (∑ a ∈ I, l a) * (∑ b ∈ I, k b * l b) * (∑ c ∈ I, g c) :=
    sum3_mul I l (fun b => k b * l b) g
  have m6 : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, k a * (l b * l b) * g c =
      (∑ a ∈ I, k a) * (∑ b ∈ I, l b * l b) * (∑ c ∈ I, g c) :=
    sum3_mul I k (fun b => l b * l b) g
  have hone : ∑ a ∈ I, (1 : ℝ) = (I.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  calc ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l b * g c * det3 l k a b c
      = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
          ((1 : ℝ) * (l b * l b) * (k c * g c) - (1 : ℝ) * (k b * l b) * (l c * g c) -
            l a * l b * (k c * g c) + k a * l b * (l c * g c) +
            l a * (k b * l b) * g c - k a * (l b * l b) * g c) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun c _ => e a b c)))
    _ = (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℝ) * (l b * l b) * (k c * g c)) -
          (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℝ) * (k b * l b) * (l c * g c)) -
          (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l a * l b * (k c * g c)) +
          (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, k a * l b * (l c * g c)) +
          (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, l a * (k b * l b) * g c) -
          (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, k a * (l b * l b) * g c) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
        rw [m1, m2, m3, m4, m5, m6, hone]

/-- Three-row Cauchy-Binet on strictly increasing triples of an arbitrary finite set of
naturals, for arbitrary real rows `l`, `k`, `g` (first row constant `1`). -/
theorem orderedSum_det3_mul (I : Finset ℕ) (l k g : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
        (if a < b ∧ b < c then det3 l k a b c * det3 l g a b c else 0) =
      (I.card : ℝ) * (∑ n ∈ I, l n * l n) * (∑ n ∈ I, k n * g n) -
        (I.card : ℝ) * (∑ n ∈ I, k n * l n) * (∑ n ∈ I, l n * g n) -
        (∑ n ∈ I, l n) * (∑ n ∈ I, l n) * (∑ n ∈ I, k n * g n) +
        (∑ n ∈ I, k n) * (∑ n ∈ I, l n) * (∑ n ∈ I, l n * g n) +
        (∑ n ∈ I, l n) * (∑ n ∈ I, k n * l n) * (∑ n ∈ I, g n) -
        (∑ n ∈ I, k n) * (∑ n ∈ I, l n * l n) * (∑ n ∈ I, g n) := by
  have hfold : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, det3 l k a b c * det3 l g a b c =
      6 * ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
        (if a < b ∧ b < c then det3 l k a b c * det3 l g a b c else 0) := by
    apply sum3_eq_six_ordered I (fun a b c => det3 l k a b c * det3 l g a b c)
    · intro a b c h
      show det3 l k a b c * det3 l g a b c = 0
      unfold det3
      rcases h with h | h | h <;> subst h <;> ring
    · intro a b c
      show det3 l k b a c * det3 l g b a c = det3 l k a b c * det3 l g a b c
      unfold det3
      ring
    · intro a b c
      show det3 l k a c b * det3 l g a c b = det3 l k a b c * det3 l g a b c
      unfold det3
      ring
  have h6 : 6 * ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
        (if a < b ∧ b < c then det3 l k a b c * det3 l g a b c else 0) =
      6 * ((I.card : ℝ) * (∑ n ∈ I, l n * l n) * (∑ n ∈ I, k n * g n) -
        (I.card : ℝ) * (∑ n ∈ I, k n * l n) * (∑ n ∈ I, l n * g n) -
        (∑ n ∈ I, l n) * (∑ n ∈ I, l n) * (∑ n ∈ I, k n * g n) +
        (∑ n ∈ I, k n) * (∑ n ∈ I, l n) * (∑ n ∈ I, l n * g n) +
        (∑ n ∈ I, l n) * (∑ n ∈ I, k n * l n) * (∑ n ∈ I, g n) -
        (∑ n ∈ I, k n) * (∑ n ∈ I, l n * l n) * (∑ n ∈ I, g n)) := by
    rw [← hfold, sum3_det3_mul_det3, sum3_weight_det3]
  exact mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0) h6

/-! ### (T4) the reader identity -/

theorem gram_algebra {N μ S1 S2 A0 A1 B0 B1 C var b : ℝ} (hμ : N * μ = S1)
    (hvar : var = S2 - μ * S1) (hb : b * var = A1) (hA0 : A0 = 0) :
    N * var * (C - b * (B1 - μ * B0)) =
      N * S2 * C - N * A1 * B1 - S1 * S1 * C + A0 * S1 * B1 + S1 * A1 * B0 -
        A0 * S2 * B0 := by
  subst hA0 hvar hμ hb
  ring

theorem orderedTriads_blk_sum_eq_zero_of_card_le_one {x w : ℝ}
    (hcard : (V282.blk x w).card ≤ 1) (F : ℕ × ℕ × ℕ → ℝ) :
    ∑ t ∈ orderedTriads (V282.blk x w), F t = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  exfalso
  obtain ⟨⟨h1, _, h3⟩, h12, h23⟩ := mem_orderedTriads.mp ht
  have m1 := (mem_blk_iff x w _).mp h1
  have m3 := (mem_blk_iff x w _).mp h3
  have hc := card_blk x w
  omega

theorem logGramDet_mul_Dtilde_eq_triads {x : ℝ} (w : ℝ) (hx : 0 < x) (g : ℕ → ℝ) :
    logGramDet x w * V298.Dtilde x w g =
      ∑ t ∈ orderedTriads (V282.blk x w),
        triadWeight x w t.1 t.2.1 t.2.2 * logDivDiff2 g t.1 t.2.1 t.2.2 := by
  by_cases hv : V298.variance x w = 0
  · have hcard : (V282.blk x w).card ≤ 1 := by
      by_contra hc
      have := variance_pos_of_two_le_card hx (by omega : 2 ≤ (V282.blk x w).card)
      linarith
    rw [orderedTriads_blk_sum_eq_zero_of_card_le_one hcard]
    unfold logGramDet
    rw [hv, mul_zero, zero_mul]
  · have hterm : ∀ t ∈ orderedTriads (V282.blk x w),
        triadWeight x w t.1 t.2.1 t.2.2 * logDivDiff2 g t.1 t.2.1 t.2.2 =
          det3 (fun n => Real.log (n : ℝ)) (V282.kW x w) t.1 t.2.1 t.2.2 *
            det3 (fun n => Real.log (n : ℝ)) g t.1 t.2.1 t.2.2 := by
      intro t ht
      obtain ⟨⟨h1, _, _⟩, h12, h23⟩ := mem_orderedTriads.mp ht
      have c1 : (0 : ℝ) < (t.1 : ℝ) := V282.pos_of_mem_blk hx h1
      have p1 : 0 < t.1 := by exact_mod_cast c1
      have hV := (logVandermonde3_pos_of_lt p1 h12 h23).ne'
      show (logVandermonde3 t.1 t.2.1 t.2.2) ^ 2 *
          (logDet3 (V282.kW x w) t.1 t.2.1 t.2.2 / logVandermonde3 t.1 t.2.1 t.2.2) *
          (logDet3 g t.1 t.2.1 t.2.2 / logVandermonde3 t.1 t.2.1 t.2.2) =
        logDet3 (V282.kW x w) t.1 t.2.1 t.2.2 * logDet3 g t.1 t.2.1 t.2.2
      exact sq_mul_div_mul_div hV
    have hR : ∑ t ∈ orderedTriads (V282.blk x w),
          triadWeight x w t.1 t.2.1 t.2.2 * logDivDiff2 g t.1 t.2.1 t.2.2 =
        ∑ a ∈ V282.blk x w, ∑ b ∈ V282.blk x w, ∑ c ∈ V282.blk x w,
          (if a < b ∧ b < c then
            det3 (fun n => Real.log (n : ℝ)) (V282.kW x w) a b c *
              det3 (fun n => Real.log (n : ℝ)) g a b c else 0) :=
      (Finset.sum_congr rfl hterm).trans
        (sum_orderedTriads (V282.blk x w) (fun a b c =>
          det3 (fun n => Real.log (n : ℝ)) (V282.kW x w) a b c *
            det3 (fun n => Real.log (n : ℝ)) g a b c))
    have hN : ((V282.blk x w).card : ℝ) ≠ 0 := by
      intro h
      apply hv
      have hempty : V282.blk x w = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h)
      unfold V298.variance
      rw [hempty]
      exact Finset.sum_empty
    have hμ : ((V282.blk x w).card : ℝ) * V298.logMean x w =
        ∑ n ∈ V282.blk x w, Real.log (n : ℝ) := by
      rw [V298.logMean, mul_comm, div_mul_cancel₀ _ hN]
    have hvar : V298.variance x w =
        (∑ n ∈ V282.blk x w, Real.log (n : ℝ) * Real.log (n : ℝ)) -
          V298.logMean x w * ∑ n ∈ V282.blk x w, Real.log (n : ℝ) := by
      rw [← V298.ell_log_moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      unfold V298.ell
      ring
    have hb : V298.b x w * V298.variance x w =
        ∑ n ∈ V282.blk x w, V282.kW x w n * Real.log (n : ℝ) := by
      rw [V298.b, div_mul_cancel₀ _ hv]
    have hellg : ∑ n ∈ V282.blk x w, V298.ell x w n * g n =
        (∑ n ∈ V282.blk x w, Real.log (n : ℝ) * g n) -
          V298.logMean x w * ∑ n ∈ V282.blk x w, g n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      unfold V298.ell
      ring
    have hD : V298.Dtilde x w g =
        (∑ n ∈ V282.blk x w, V282.kW x w n * g n) -
          V298.b x w * ∑ n ∈ V282.blk x w, V298.ell x w n * g n := by
      unfold V298.Dtilde
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      show (V282.kW x w n - V298.b x w * V298.ell x w n) * g n =
        V282.kW x w n * g n - V298.b x w * (V298.ell x w n * g n)
      ring
    have hA0 : ∑ n ∈ V282.blk x w, V282.kW x w n = 0 := V282.kW_sum_zero x w hx
    rw [hR, orderedSum_det3_mul (V282.blk x w) (fun n => Real.log (n : ℝ)) (V282.kW x w) g]
    unfold logGramDet
    rw [hD, hellg]
    exact gram_algebra hμ hvar hb hA0

theorem logGramDet_mul_Dtilde_f_eq_vonMangoldt_triads {x : ℝ} (w : ℝ) (hx : 0 < x) :
    logGramDet x w * V298.Dtilde x w V282.f =
      ∑ t ∈ orderedTriads (V282.blk x w),
        triadWeight x w t.1 t.2.1 t.2.2 *
          logDivDiff2 (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) t.1 t.2.1 t.2.2 := by
  have h := logGramDet_mul_Dtilde_eq_triads w hx
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
  rw [V298.Dtilde_f_eq_vonMangoldt w hx]
  exact h

end DesertTargetAudit.V312
