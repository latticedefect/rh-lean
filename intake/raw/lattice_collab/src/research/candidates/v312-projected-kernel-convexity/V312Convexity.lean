import ProjectedReader

/-!
V312 (T1): the unprojected kernel `V282.kW` and the projected kernel `V298.ktilde`
as samples of smooth profiles in `t = Real.log n`, and strict convexity of those
profiles.

Objects: `V282.blk x w = Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊`, `V282.kW`, and
`V298.logMean`, `V298.ell`, `V298.b`, `V298.ktilde` exactly as imported; nothing is
re-defined. New definitions are only `halfMass`, `recipMass` (the two literal sums
inside `V282.kW`) and the profiles `kWLogProfile`, `ktildeLogProfile`.

Scope: kernel-side structure only. Nothing here bounds or signs a paired arithmetic
sum.
-/

noncomputable section

namespace DesertTargetAudit.V312

/-- `h = ∑_{n ∈ blk} n^(-1/2)`, literally the first sum inside `V282.kW`. -/
def halfMass (x w : ℝ) : ℝ :=
  ∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- `H = ∑_{n ∈ blk} 1/n`, literally the second sum inside `V282.kW`. -/
def recipMass (x w : ℝ) : ℝ :=
  ∑ n ∈ V282.blk x w, (1 : ℝ) / n

/-- `t ↦ h e^{-t} - H e^{-t/2}`; `V282.kW x w n` is its value at `t = log n` for `n > 0`. -/
def kWLogProfile (x w : ℝ) (t : ℝ) : ℝ :=
  halfMass x w * Real.exp (-t) - recipMass x w * Real.exp (-t / 2)

/-- `kWLogProfile` minus the affine fit `b (t - logMean)`; `V298.ktilde x w n` is its
value at `t = log n` for `n > 0`. -/
def ktildeLogProfile (x w : ℝ) (t : ℝ) : ℝ :=
  kWLogProfile x w t - V298.b x w * (t - V298.logMean x w)

/-! ### Block bookkeeping -/

theorem mem_blk_iff (x w : ℝ) (n : ℕ) :
    n ∈ V282.blk x w ↔ ⌈x⌉₊ ≤ n ∧ n < ⌈w * x⌉₊ := by
  simp only [V282.blk, Finset.mem_Ico]

theorem card_blk (x w : ℝ) : (V282.blk x w).card = ⌈w * x⌉₊ - ⌈x⌉₊ := by
  simp only [V282.blk, Nat.card_Ico]

theorem ceil_lt_ceil_of_nonempty {x w : ℝ} (hne : (V282.blk x w).Nonempty) :
    ⌈x⌉₊ < ⌈w * x⌉₊ := by
  obtain ⟨n, hn⟩ := hne
  have := (mem_blk_iff x w n).mp hn
  omega

theorem ceil_mul_le_sixteen_mul_ceil {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16) :
    ⌈w * x⌉₊ ≤ 16 * ⌈x⌉₊ := by
  apply Nat.ceil_le.mpr
  have h1 : w * x ≤ 16 * x := mul_le_mul_of_nonneg_right hw hx.le
  have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  push_cast
  linarith

/-- Every positive natural below the block's upper ceiling has its logarithm in the
half-line on which the profiles are strictly convex. -/
theorem log_mem_Iio_of_lt_ceil {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16) {n : ℕ}
    (hn0 : 0 < n) (hn : n < ⌈w * x⌉₊) :
    Real.log (n : ℝ) ∈ Set.Iio (Real.log (16 * (⌈x⌉₊ : ℝ))) := by
  have h2 := ceil_mul_le_sixteen_mul_ceil hx hw
  have h3 : n < 16 * ⌈x⌉₊ := by omega
  have h4 : (n : ℝ) < 16 * (⌈x⌉₊ : ℝ) := by exact_mod_cast h3
  have h5 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  exact Real.log_lt_log h5 h4

/-! ### Log-evaluation bridges -/

theorem kW_eq_kWLogProfile_log (x w : ℝ) {n : ℕ} (hn : 0 < n) :
    V282.kW x w n = kWLogProfile x w (Real.log (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have h1 : Real.exp (-Real.log (n : ℝ)) = ((n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hn0]
  have h2 : Real.exp (-Real.log (n : ℝ) / 2) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [neg_div, ← Real.log_sqrt hn0.le, Real.exp_neg, Real.exp_log hs0]
  have h3 : (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) / (n : ℝ) := Real.sqrt_div_self.symm
  simp only [kWLogProfile, V282.kW, halfMass, recipMass, h1, h2]
  rw [h3]
  ring

theorem kW_eq_kWLogProfile_of_mem_blk {x w : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : n ∈ V282.blk x w) :
    V282.kW x w n = kWLogProfile x w (Real.log (n : ℝ)) := by
  have h : (0 : ℝ) < (n : ℝ) := V282.pos_of_mem_blk hx hn
  exact kW_eq_kWLogProfile_log x w (by exact_mod_cast h)

theorem ktilde_eq_ktildeLogProfile_log (x w : ℝ) {n : ℕ} (hn : 0 < n) :
    V298.ktilde x w n = ktildeLogProfile x w (Real.log (n : ℝ)) := by
  show V282.kW x w n - V298.b x w * (Real.log (n : ℝ) - V298.logMean x w) =
    kWLogProfile x w (Real.log (n : ℝ)) -
      V298.b x w * (Real.log (n : ℝ) - V298.logMean x w)
  rw [kW_eq_kWLogProfile_log x w hn]

/-! ### Derivatives -/

theorem kWLogProfile_hasDerivAt (x w t : ℝ) :
    HasDerivAt (kWLogProfile x w)
      (-(halfMass x w) * Real.exp (-t) + recipMass x w / 2 * Real.exp (-t / 2)) t := by
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg' t).exp
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (Real.exp (-t / 2) * (-1 / 2)) t :=
    ((hasDerivAt_neg' t).div_const 2).exp
  have key := (h1.const_mul (halfMass x w)).sub (h2.const_mul (recipMass x w))
  refine key.congr_deriv ?_
  ring

theorem deriv_kWLogProfile (x w : ℝ) :
    deriv (kWLogProfile x w) = fun t =>
      -(halfMass x w) * Real.exp (-t) + recipMass x w / 2 * Real.exp (-t / 2) :=
  funext fun t => (kWLogProfile_hasDerivAt x w t).deriv

theorem ktildeLogProfile_hasDerivAt (x w t : ℝ) :
    HasDerivAt (ktildeLogProfile x w)
      (-(halfMass x w) * Real.exp (-t) + recipMass x w / 2 * Real.exp (-t / 2) -
        V298.b x w) t := by
  have h3 : HasDerivAt (fun z : ℝ => V298.b x w * (z - V298.logMean x w))
      (V298.b x w * 1) t :=
    ((hasDerivAt_id' t).sub_const _).const_mul _
  have key := (kWLogProfile_hasDerivAt x w t).sub h3
  refine key.congr_deriv ?_
  ring

theorem deriv_ktildeLogProfile (x w : ℝ) :
    deriv (ktildeLogProfile x w) = fun t =>
      -(halfMass x w) * Real.exp (-t) + recipMass x w / 2 * Real.exp (-t / 2) -
        V298.b x w :=
  funext fun t => (ktildeLogProfile_hasDerivAt x w t).deriv

theorem deriv2_kWLogProfile (x w t : ℝ) :
    deriv^[2] (kWLogProfile x w) t =
      Real.exp (-t / 2) * (halfMass x w * Real.exp (-t / 2) - recipMass x w / 4) := by
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg' t).exp
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (Real.exp (-t / 2) * (-1 / 2)) t :=
    ((hasDerivAt_neg' t).div_const 2).exp
  have key := (h1.const_mul (-(halfMass x w))).add (h2.const_mul (recipMass x w / 2))
  have hd : deriv (fun z => -(halfMass x w) * Real.exp (-z) +
      recipMass x w / 2 * Real.exp (-z / 2)) t =
      -(halfMass x w) * (Real.exp (-t) * (-1)) +
        recipMass x w / 2 * (Real.exp (-t / 2) * (-1 / 2)) := key.deriv
  have hexp : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  show deriv (deriv (kWLogProfile x w)) t = _
  rw [deriv_kWLogProfile, hd, hexp]
  ring

theorem deriv2_ktildeLogProfile (x w t : ℝ) :
    deriv^[2] (ktildeLogProfile x w) t =
      Real.exp (-t / 2) * (halfMass x w * Real.exp (-t / 2) - recipMass x w / 4) := by
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg' t).exp
  have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (Real.exp (-t / 2) * (-1 / 2)) t :=
    ((hasDerivAt_neg' t).div_const 2).exp
  have key := ((h1.const_mul (-(halfMass x w))).add
    (h2.const_mul (recipMass x w / 2))).sub_const (V298.b x w)
  have hd : deriv (fun z => -(halfMass x w) * Real.exp (-z) +
      recipMass x w / 2 * Real.exp (-z / 2) - V298.b x w) t =
      -(halfMass x w) * (Real.exp (-t) * (-1)) +
        recipMass x w / 2 * (Real.exp (-t / 2) * (-1 / 2)) := key.deriv
  have hexp : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  show deriv (deriv (ktildeLogProfile x w)) t = _
  rw [deriv_ktildeLogProfile, hd, hexp]
  ring

theorem deriv2_ktildeLogProfile_eq (x w t : ℝ) :
    deriv^[2] (ktildeLogProfile x w) t = deriv^[2] (kWLogProfile x w) t := by
  rw [deriv2_ktildeLogProfile, deriv2_kWLogProfile]

/-! ### Second-derivative positivity -/

theorem recipMass_pos {x w : ℝ} (hx : 0 < x) (hne : (V282.blk x w).Nonempty) :
    0 < recipMass x w :=
  Finset.sum_pos (fun _ hn => one_div_pos.mpr (V282.pos_of_mem_blk hx hn)) hne

theorem sqrt_ceil_mul_recipMass_le_halfMass {x : ℝ} (w : ℝ) (hx : 0 < x) :
    Real.sqrt (⌈x⌉₊ : ℝ) * recipMass x w ≤ halfMass x w := by
  unfold recipMass halfMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hLn : ⌈x⌉₊ ≤ n := ((mem_blk_iff x w n).mp hn).1
  have hn0 : (0 : ℝ) < n := V282.pos_of_mem_blk hx hn
  have hLn' : ((⌈x⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_div_self, mul_one_div]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hLn') hn0.le

theorem deriv2_kWLogProfile_pos {x w : ℝ} (hx : 0 < x)
    (hne : (V282.blk x w).Nonempty) {t : ℝ}
    (ht : t < Real.log (16 * (⌈x⌉₊ : ℝ))) :
    0 < deriv^[2] (kWLogProfile x w) t := by
  have hL : (0 : ℝ) < (⌈x⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hx
  have hH := recipMass_pos hx hne
  have hhH := sqrt_ceil_mul_recipMass_le_halfMass w hx
  have hsq : Real.sqrt (⌈x⌉₊ : ℝ) * Real.sqrt (⌈x⌉₊ : ℝ) = (⌈x⌉₊ : ℝ) :=
    Real.mul_self_sqrt hL.le
  rw [deriv2_kWLogProfile]
  have hu0 : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hv0 : 0 < Real.exp (t / 2) := Real.exp_pos _
  have huv : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add]
    have : -t / 2 + t / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hv2 : Real.exp (t / 2) * Real.exp (t / 2) < 16 * (⌈x⌉₊ : ℝ) := by
    rw [← Real.exp_add]
    have : t / 2 + t / 2 = t := by ring
    rw [this]
    calc Real.exp t < Real.exp (Real.log (16 * (⌈x⌉₊ : ℝ))) := Real.exp_lt_exp.mpr ht
      _ = 16 * (⌈x⌉₊ : ℝ) := Real.exp_log (by linarith)
  have hv' : Real.exp (t / 2) < 4 * Real.sqrt (⌈x⌉₊ : ℝ) := by
    by_contra h
    push_neg at h
    have : (4 * Real.sqrt (⌈x⌉₊ : ℝ)) * (4 * Real.sqrt (⌈x⌉₊ : ℝ)) ≤
        Real.exp (t / 2) * Real.exp (t / 2) :=
      mul_le_mul h h (by positivity) hv0.le
    nlinarith
  have hsu : 1 / 4 < Real.sqrt (⌈x⌉₊ : ℝ) * Real.exp (-t / 2) := by
    have := mul_lt_mul_of_pos_left hv' hu0
    rw [huv] at this
    linarith
  have hhu : recipMass x w / 4 < halfMass x w * Real.exp (-t / 2) := by
    calc recipMass x w / 4 = recipMass x w * (1 / 4) := by ring
      _ < recipMass x w * (Real.sqrt (⌈x⌉₊ : ℝ) * Real.exp (-t / 2)) :=
        mul_lt_mul_of_pos_left hsu hH
      _ = (Real.sqrt (⌈x⌉₊ : ℝ) * recipMass x w) * Real.exp (-t / 2) := by ring
      _ ≤ halfMass x w * Real.exp (-t / 2) := mul_le_mul_of_nonneg_right hhH hu0.le
  exact mul_pos hu0 (by linarith)

/-! ### Strict convexity -/

theorem kWLogProfile_strictConvexOn_Iio {x w : ℝ} (hx : 0 < x)
    (hne : (V282.blk x w).Nonempty) :
    StrictConvexOn ℝ (Set.Iio (Real.log (16 * (⌈x⌉₊ : ℝ)))) (kWLogProfile x w) := by
  apply strictConvexOn_of_deriv2_pos (convex_Iio _)
  · exact fun z _ => (kWLogProfile_hasDerivAt x w z).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Iio] at hz
    exact deriv2_kWLogProfile_pos hx hne hz

theorem ktildeLogProfile_strictConvexOn_Iio {x w : ℝ} (hx : 0 < x)
    (hne : (V282.blk x w).Nonempty) :
    StrictConvexOn ℝ (Set.Iio (Real.log (16 * (⌈x⌉₊ : ℝ)))) (ktildeLogProfile x w) := by
  apply strictConvexOn_of_deriv2_pos (convex_Iio _)
  · exact fun z _ => (ktildeLogProfile_hasDerivAt x w z).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Iio] at hz
    rw [deriv2_ktildeLogProfile_eq]
    exact deriv2_kWLogProfile_pos hx hne hz

theorem ceil_mul_sub_one_lt_sixteen_mul_ceil {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hne : (V282.blk x w).Nonempty) :
    ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) < 16 * (⌈x⌉₊ : ℝ) := by
  have h1 := ceil_lt_ceil_of_nonempty hne
  have h2 := ceil_mul_le_sixteen_mul_ceil hx hw
  have h3 : ⌈w * x⌉₊ - 1 < 16 * ⌈x⌉₊ := by omega
  exact_mod_cast h3

theorem Icc_log_subset_Iio {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hne : (V282.blk x w).Nonempty) :
    Set.Icc (Real.log (⌈x⌉₊ : ℝ)) (Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ)) ⊆
      Set.Iio (Real.log (16 * (⌈x⌉₊ : ℝ))) := by
  intro t ht
  have h1 := ceil_lt_ceil_of_nonempty hne
  have hL := Nat.ceil_pos.mpr hx
  have hpos : 0 < ⌈w * x⌉₊ - 1 := by omega
  have h2 : Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) < Real.log (16 * (⌈x⌉₊ : ℝ)) :=
    log_mem_Iio_of_lt_ceil hx hw hpos (by omega)
  have h3 : t ≤ Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ) := ht.2
  exact lt_of_le_of_lt h3 h2

theorem kWLogProfile_strictConvexOn_Icc {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hne : (V282.blk x w).Nonempty) :
    StrictConvexOn ℝ
      (Set.Icc (Real.log (⌈x⌉₊ : ℝ)) (Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ)))
      (kWLogProfile x w) :=
  (kWLogProfile_strictConvexOn_Iio hx hne).subset (Icc_log_subset_Iio hx hw hne)
    (convex_Icc _ _)

theorem ktildeLogProfile_strictConvexOn_Icc {x w : ℝ} (hx : 0 < x) (hw : w ≤ 16)
    (hne : (V282.blk x w).Nonempty) :
    StrictConvexOn ℝ
      (Set.Icc (Real.log (⌈x⌉₊ : ℝ)) (Real.log ((⌈w * x⌉₊ - 1 : ℕ) : ℝ)))
      (ktildeLogProfile x w) :=
  (ktildeLogProfile_strictConvexOn_Iio hx hne).subset (Icc_log_subset_Iio hx hw hne)
    (convex_Icc _ _)

end DesertTargetAudit.V312
