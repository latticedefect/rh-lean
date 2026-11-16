-- VENDORED from intake/raw/plans_2026-11-11/qi_level_four/CheckSound.lean@b64d42b5 (whole file, sealed as it is; source sha256 a602e0005cafe949dc8b964abefb3881ccbe8c6f7c48a4169afac789dc5db876): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Soundness of the numeric primitives of `CheckComp.lean`: rounding, interval products, the cos/sin
-- enclosures, the lower bound of `k`, the upper bound of `exp`.
import Mathlib
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_gt_sharp
import Theorems.Thm_RH_ArchEnclosure_archKernel_mono
import Vendor.Nov11.CheckComp

set_option autoImplicit false

namespace RH.QiCheck

/-- `x ∈ [I.1, I.2]`. -/
def mem (x : ℝ) (I : ℚ × ℚ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

theorem dn_le (q : ℚ) : dn q ≤ q := by
  unfold dn
  have hP : (0 : ℚ) < P := by unfold P; positivity
  rw [div_le_iff₀ hP]
  exact Int.floor_le _

theorem le_up (q : ℚ) : q ≤ up q := by
  unfold up; have := dn_le (-q); linarith

theorem dn_le_real {q : ℚ} {x : ℝ} (h : (q : ℝ) ≤ x) : ((dn q : ℚ) : ℝ) ≤ x :=
  le_trans (by exact_mod_cast dn_le q) h

theorem le_up_real {q : ℚ} {x : ℝ} (h : x ≤ (q : ℝ)) : x ≤ ((up q : ℚ) : ℝ) :=
  le_trans h (by exact_mod_cast le_up q)

theorem corners {a1 a2 b1 b2 x y : ℝ} (hx : a1 ≤ x ∧ x ≤ a2) (hy : b1 ≤ y ∧ y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
      x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  have hl1 : min (a1 * y) (a2 * y) ≤ x * y := by
    rcases le_total 0 y with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 h)
  have hu1 : x * y ≤ max (a1 * y) (a2 * y) := by
    rcases le_total 0 y with h | h
    · exact (mul_le_mul_of_nonneg_right hx2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx1 h).trans (le_max_left _ _)
  have hl2 : ∀ a : ℝ, min (a * b1) (a * b2) ≤ a * y := by
    intro a
    rcases le_total 0 a with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 h)
  have hu2 : ∀ a : ℝ, a * y ≤ max (a * b1) (a * b2) := by
    intro a
    rcases le_total 0 a with h | h
    · exact (mul_le_mul_of_nonneg_left hy2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 h).trans (le_max_left _ _)
  constructor
  · calc min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ min (a1 * y) (a2 * y) :=
          min_le_min (hl2 a1) (hl2 a2)
      _ ≤ x * y := hl1
  · calc x * y ≤ max (a1 * y) (a2 * y) := hu1
      _ ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := max_le_max (hu2 a1) (hu2 a2)

theorem imul_mem {x y : ℝ} {A B : ℚ × ℚ} (hx : mem x A) (hy : mem y B) : mem (x * y) (imul A B) := by
  obtain ⟨h1, h2⟩ := corners hx hy
  unfold imul mem
  constructor
  · apply dn_le_real; push_cast; exact h1
  · apply le_up_real; push_cast; exact h2

theorem clamp_mem {x : ℝ} {I : ℚ × ℚ} (h : mem x I) (h1 : -1 ≤ x) (h2 : x ≤ 1) : mem x (clamp I) := by
  unfold clamp mem
  constructor
  · push_cast; exact max_le h.1 h1
  · push_cast; exact le_min h.2 h2

/-! ## cos and sin -/

theorem csBase_mem (y : ℚ) (hy : |y| ≤ 1) :
    mem (Real.cos y) (csBase y).1 ∧ mem (Real.sin y) (csBase y).2 := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have hc := abs_le.mp (Real.cos_bound hy')
  have hs := abs_le.mp (Real.sin_bound hy')
  unfold csBase mem
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply dn_le_real; push_cast; linarith [hc.1]
  · apply le_up_real; push_cast; linarith [hc.2]
  · apply dn_le_real; push_cast; linarith [hs.1]
  · apply le_up_real; push_cast; linarith [hs.2]

theorem csStep_mem {θ : ℝ} {cs : (ℚ × ℚ) × (ℚ × ℚ)} (hc : mem (Real.cos θ) cs.1) (hs : mem (Real.sin θ) cs.2) :
    mem (Real.cos (2 * θ)) (csStep cs).1 ∧ mem (Real.sin (2 * θ)) (csStep cs).2 := by
  have hcc := imul_mem hc hc
  have hsc := imul_mem hs hc
  unfold csStep
  refine ⟨clamp_mem ?_ (Real.neg_one_le_cos _) (Real.cos_le_one _),
    clamp_mem ?_ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩
  · rw [Real.cos_two_mul]
    unfold mem at hcc ⊢
    constructor
    · apply dn_le_real; push_cast; nlinarith [hcc.1]
    · apply le_up_real; push_cast; nlinarith [hcc.2]
  · rw [Real.sin_two_mul]
    unfold mem at hsc ⊢
    constructor
    · apply dn_le_real; push_cast; nlinarith [hsc.1]
    · apply le_up_real; push_cast; nlinarith [hsc.2]

theorem csIter_mem : ∀ (n : ℕ) {θ : ℝ} {cs : (ℚ × ℚ) × (ℚ × ℚ)}, mem (Real.cos θ) cs.1 → mem (Real.sin θ) cs.2 →
    mem (Real.cos (2 ^ n * θ)) (csIter n cs).1 ∧ mem (Real.sin (2 ^ n * θ)) (csIter n cs).2
  | 0, θ, cs, hc, hs => by simpa [csIter] using ⟨hc, hs⟩
  | n + 1, θ, cs, hc, hs => by
    obtain ⟨hc', hs'⟩ := csStep_mem hc hs
    have := csIter_mem n hc' hs'
    simpa [csIter, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

/-- **The cos/sin enclosures are sound.** -/
theorem cosSin_mem (x : ℚ) : mem (Real.cos x) (cosSin x).1 ∧ mem (Real.sin x) (cosSin x).2 := by
  unfold cosSin
  dsimp only
  split_ifs with h
  · obtain ⟨hc, hs⟩ := csBase_mem _ h
    have := csIter_mem (nhalf x) hc hs
    have hx : (2 : ℝ) ^ nhalf x * ((x / 2 ^ nhalf x : ℚ) : ℝ) = x := by
      push_cast; field_simp
    rw [hx] at this
    exact this
  · exact ⟨⟨by push_cast; exact Real.neg_one_le_cos _, by push_cast; exact Real.cos_le_one _⟩,
      ⟨by push_cast; exact Real.neg_one_le_sin _, by push_cast; exact Real.sin_le_one _⟩⟩

/-! ## The lower bound of `k` -/

theorem tq_eq (n : ℕ) (a : ℚ) : ((tq n a : ℚ) : ℝ) = RH.Thesis.CC.termK n (a : ℝ) := by
  unfold tq RH.Thesis.CC.termK; push_cast; ring

theorem list_sum_range (g : ℕ → ℝ) (N : ℕ) : ((List.range N).map g).sum = ∑ n ∈ Finset.range N, g n := by
  simp [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range]

/-- **`kLow a ≤ k(a)`**: `k(0) > −5.381` plus 60 rounded-down terms of the series lower bound. -/
theorem kLow_le (a : ℚ) : ((kLow a : ℚ) : ℝ) ≤ RH.Thesis.archKernel (a : ℝ) := by
  have h0 := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_gt_sharp
  have hp := RH.Thesis.CC.archKernel_ge_partial (a : ℝ) 60
  have hcast : ((kLow a : ℚ) : ℝ) = -5381 / 1000 + ∑ n ∈ Finset.range 60, ((dn (tq n a) : ℚ) : ℝ) := by
    unfold kLow
    push_cast
    rw [List.map_map, list_sum_range]
    rfl
  have hle : ∑ n ∈ Finset.range 60, ((dn (tq n a) : ℚ) : ℝ) ≤ ∑ n ∈ Finset.range 60, RH.Thesis.CC.termK n (a : ℝ) :=
    Finset.sum_le_sum fun n _ => by rw [← tq_eq]; exact_mod_cast dn_le _
  rw [hcast]
  norm_num at h0 ⊢
  linarith

/-! ## The upper bound of `exp` -/

theorem sqIter_ge : ∀ (n : ℕ) (e : ℚ), 0 ≤ e → e ^ (2 ^ n) ≤ sqIter n e
  | 0, e, _ => by simp [sqIter]
  | n + 1, e, he => by
    have h1 : e * e ≤ up (e * e) := le_up _
    have h2 : 0 ≤ up (e * e) := le_trans (mul_nonneg he he) h1
    have ih := sqIter_ge n (up (e * e)) h2
    calc e ^ (2 ^ (n + 1)) = (e * e) ^ (2 ^ n) := by rw [pow_succ, pow_mul, sq, mul_pow]
      _ ≤ (up (e * e)) ^ (2 ^ n) := pow_le_pow_left₀ (mul_nonneg he he) h1 _
      _ ≤ sqIter n (up (e * e)) := ih
      _ = sqIter (n + 1) e := rfl

/-- **`eˣ ≤ expUp x`** when the reduction is checked (`expGuard`). -/
theorem exp_le_expUp {x : ℚ} (hg : expGuard x = true) : Real.exp x ≤ ((expUp x : ℚ) : ℝ) := by
  unfold expGuard at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hy0, hy1⟩, hyx⟩ := hg
  set y := (expUpAux 64 x 0).1 with hydef
  set m := (expUpAux 64 x 0).2 with hmdef
  have hy1' : |(y : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast hy0)]; exact_mod_cast hy1
  have hb := abs_le.mp (Real.exp_bound hy1' (n := 3) (by norm_num))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hey : Real.exp y ≤ ((up (1 + y + y ^ 2 / 2 + y ^ 3 * (4 / 18)) : ℚ) : ℝ) := by
    apply le_up_real
    push_cast
    rw [abs_of_nonneg (by exact_mod_cast hy0)] at hb
    nlinarith [hb.2]
  have hx : (x : ℝ) = ((2 ^ m : ℕ) : ℝ) * y := by
    rw [← hyx]; push_cast; ring
  rw [hx, Real.exp_nat_mul]
  have he0 : (0 : ℚ) ≤ up (1 + y + y ^ 2 / 2 + y ^ 3 * (4 / 18)) :=
    le_trans (by positivity) (le_up _)
  have hsq := sqIter_ge m _ he0
  unfold expUp
  calc Real.exp y ^ (2 ^ m) ≤ (((up (1 + y + y ^ 2 / 2 + y ^ 3 * (4 / 18))) : ℚ) : ℝ) ^ (2 ^ m) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hey _
    _ ≤ ((sqIter m (up (1 + y + y ^ 2 / 2 + y ^ 3 * (4 / 18))) : ℚ) : ℝ) := by exact_mod_cast hsq

/-! ## The cosine sum, second-order centred form -/

theorem abs_le_max_of_mem {x : ℝ} {I : ℚ × ℚ} (h : mem x I) : |x| ≤ ((max |I.1| |I.2| : ℚ) : ℝ) := by
  push_cast
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_trans h.2 ((le_abs_self _).trans (le_max_right _ _))
  · rw [abs_of_nonpos hx]; exact le_trans (by linarith [h.1]) ((neg_le_abs _).trans (le_max_left _ _))

/-- **One term.** For `τ = t + u`, `|u| ≤ r`, `0 ≤ s`, `r s ≤ 1`:
`d cos(τ s) ≥ s0f − u · (d s sin(t s)) − corrf`, and `d s sin(t s) ∈ s1f`. -/
theorem term_bound (t r : ℚ) (ds : ℚ × ℚ) (u : ℝ) (hu : |u| ≤ r) (hs : 0 ≤ ds.2) (hrs : r * ds.2 ≤ 1) :
    ((s0f t ds : ℚ) : ℝ) - u * ((ds.1 : ℝ) * ds.2 * Real.sin ((t * ds.2 : ℚ) : ℝ)) - ((corrf t r ds : ℚ) : ℝ)
      ≤ (ds.1 : ℝ) * Real.cos (((t : ℝ) + u) * ds.2) ∧
    mem ((ds.1 : ℝ) * ds.2 * Real.sin ((t * ds.2 : ℚ) : ℝ)) (s1f t ds) := by
  obtain ⟨hc, hsn⟩ := cosSin_mem (t * ds.2)
  have hs' : (0 : ℝ) ≤ (ds.2 : ℝ) := by exact_mod_cast hs
  have hrs' : (r : ℝ) * (ds.2 : ℝ) ≤ 1 := by exact_mod_cast hrs
  set c := Real.cos ((t * ds.2 : ℚ) : ℝ) with hcdef
  set sn := Real.sin ((t * ds.2 : ℚ) : ℝ) with hsdef
  set d : ℝ := (ds.1 : ℝ) with hddef
  set s : ℝ := (ds.2 : ℝ) with hsdef'
  have hr0 : (0 : ℝ) ≤ r := le_trans (abs_nonneg _) hu
  have hus : |u * s| ≤ r * s := by rw [abs_mul, abs_of_nonneg hs']; exact mul_le_mul_of_nonneg_right hu hs'
  have hus1 : |u * s| ≤ 1 := hus.trans hrs'
  -- the expansion
  have hexp : d * Real.cos (((t : ℝ) + u) * s)
      = d * c - d * c * (1 - Real.cos (u * s)) - u * (d * s * sn) + d * sn * (u * s - Real.sin (u * s)) := by
    have : ((t : ℝ) + u) * s = ((t * ds.2 : ℚ) : ℝ) + u * s := by push_cast; ring
    rw [this, Real.cos_add]; ring
  -- the four pieces
  have hcm := abs_le_max_of_mem hc
  have hsm := abs_le_max_of_mem hsn
  have h1 : ((s0f t ds : ℚ) : ℝ) ≤ d * c := by
    unfold s0f
    split_ifs with hd
    · push_cast; exact mul_le_mul_of_nonneg_left hc.1 (by exact_mod_cast hd)
    · push_cast; exact mul_le_mul_of_nonpos_left hc.2 (by exact_mod_cast (not_le.mp hd).le)
  have hcos1 : 0 ≤ 1 - Real.cos (u * s) := by linarith [Real.cos_le_one (u * s)]
  have hcos2 : 1 - Real.cos (u * s) ≤ (u * s) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := u * s)]
  have hsq : (u * s) ^ 2 ≤ ((r : ℝ) * s) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hus 2
  have h2 : -(|d| * ((max |(cosSin (t * ds.2)).1.1| |(cosSin (t * ds.2)).1.2| : ℚ) : ℝ) * ((r : ℝ) * s) ^ 2 / 2)
      ≤ -(d * c * (1 - Real.cos (u * s))) := by
    have hdc : |d * c| ≤ |d| * ((max |(cosSin (t * ds.2)).1.1| |(cosSin (t * ds.2)).1.2| : ℚ) : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcm (abs_nonneg _)
    have : d * c * (1 - Real.cos (u * s)) ≤ |d * c| * ((u * s) ^ 2 / 2) := by
      calc d * c * (1 - Real.cos (u * s)) ≤ |d * c| * (1 - Real.cos (u * s)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hcos1
        _ ≤ |d * c| * ((u * s) ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos2 (abs_nonneg _)
    have hM : 0 ≤ ((max |(cosSin (t * ds.2)).1.1| |(cosSin (t * ds.2)).1.2| : ℚ) : ℝ) :=
      le_trans (abs_nonneg _) hcm
    nlinarith [abs_nonneg d, abs_nonneg (d * c), sq_nonneg (u * s)]
  have hsinb := abs_le.mp (Real.sin_bound hus1)
  have hrem : |u * s - Real.sin (u * s)| ≤ |u * s| ^ 3 / 6 + |u * s| ^ 5 / 100 := by
    rw [abs_le]
    have h3 : (u * s) ^ 3 ≤ |u * s| ^ 3 := by
      calc (u * s) ^ 3 ≤ |(u * s) ^ 3| := le_abs_self _
        _ = |u * s| ^ 3 := abs_pow _ _
    have h3' : -(|u * s| ^ 3) ≤ (u * s) ^ 3 := by
      have : |(u * s) ^ 3| = |u * s| ^ 3 := abs_pow _ _
      linarith [neg_abs_le ((u * s) ^ 3)]
    constructor <;> nlinarith [hsinb.1, hsinb.2]
  have hrem' : |u * s| ^ 3 / 6 + |u * s| ^ 5 / 100 ≤ ((r : ℝ) * s) ^ 3 / 6 + ((r : ℝ) * s) ^ 5 / 100 := by
    have := abs_nonneg (u * s)
    have h3 := pow_le_pow_left₀ this hus 3
    have h5 := pow_le_pow_left₀ this hus 5
    linarith
  have h4 : -(|d| * ((max |(cosSin (t * ds.2)).2.1| |(cosSin (t * ds.2)).2.2| : ℚ) : ℝ)
        * (((r : ℝ) * s) ^ 3 / 6 + ((r : ℝ) * s) ^ 5 / 100))
      ≤ d * sn * (u * s - Real.sin (u * s)) := by
    have hds : |d * sn| ≤ |d| * ((max |(cosSin (t * ds.2)).2.1| |(cosSin (t * ds.2)).2.2| : ℚ) : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsm (abs_nonneg _)
    have : |d * sn * (u * s - Real.sin (u * s))|
        ≤ |d| * ((max |(cosSin (t * ds.2)).2.1| |(cosSin (t * ds.2)).2.2| : ℚ) : ℝ)
          * (((r : ℝ) * s) ^ 3 / 6 + ((r : ℝ) * s) ^ 5 / 100) := by
      rw [abs_mul]
      exact mul_le_mul hds (hrem.trans hrem') (abs_nonneg _) (le_trans (abs_nonneg _) hds)
    linarith [neg_abs_le (d * sn * (u * s - Real.sin (u * s)))]
  refine ⟨?_, ?_⟩
  · rw [hexp]
    have hcorr : ((corrf t r ds : ℚ) : ℝ)
        = |d| * ((max |(cosSin (t * ds.2)).1.1| |(cosSin (t * ds.2)).1.2| : ℚ) : ℝ) * ((r : ℝ) * s) ^ 2 / 2
          + |d| * ((max |(cosSin (t * ds.2)).2.1| |(cosSin (t * ds.2)).2.2| : ℚ) : ℝ)
            * (((r : ℝ) * s) ^ 3 / 6 + ((r : ℝ) * s) ^ 5 / 100) := by
      unfold corrf; push_cast; ring
    rw [hcorr]
    linarith
  · have hpt : mem (d * s) ((ds.1 * ds.2 : ℚ), (ds.1 * ds.2 : ℚ)) := by
      unfold mem; push_cast; exact ⟨le_refl _, le_refl _⟩
    exact imul_mem hpt hsn

/-- **The cosine part over a list of terms**, by induction. -/
theorem list_bound (t r : ℚ) (u : ℝ) (hu : |u| ≤ r) :
    ∀ l : List (ℚ × ℚ), (∀ ds ∈ l, 0 ≤ ds.2 ∧ r * ds.2 ≤ 1) →
      (((l.map (s0f t)).sum : ℚ) : ℝ)
          - u * (l.map fun ds => (ds.1 : ℝ) * ds.2 * Real.sin ((t * ds.2 : ℚ) : ℝ)).sum
          - (((l.map (corrf t r)).sum : ℚ) : ℝ)
        ≤ (l.map fun ds => (ds.1 : ℝ) * Real.cos (((t : ℝ) + u) * ds.2)).sum ∧
      mem (l.map fun ds => (ds.1 : ℝ) * ds.2 * Real.sin ((t * ds.2 : ℚ) : ℝ)).sum
        ((l.map fun ds => (s1f t ds).1).sum, (l.map fun ds => (s1f t ds).2).sum)
  | [], _ => by simp [mem]
  | ds :: l, h => by
    obtain ⟨hb1, hb2⟩ := term_bound t r ds u hu (h ds (by simp)).1 (h ds (by simp)).2
    obtain ⟨ih1, ih2⟩ := list_bound t r u hu l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    unfold mem at hb2 ih2 ⊢
    push_cast at hb1 hb2 ih1 ih2 ⊢
    constructor
    · rw [mul_add]; linarith
    · constructor <;> linarith [hb2.1, hb2.2, ih2.1, ih2.2]

/-! ## The parts of a piece -/

/-- The certificate function with the kernel and the photon kernel written out
(`KQ_eq`, `photonK_four` of `Lift`). -/
noncomputable def Fexp (τ : ℝ) : ℝ :=
  (τ ^ 2 + 1 / 4) ^ 2 * (2 * RH.Thesis.archKernel τ + Real.pi / Real.cosh (Real.pi * τ) + Real.log 4
      - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2))
    + (cC : ℝ) * (τ ^ 2 + 1 / 4) * ((3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4))
    + (cDS.map fun ds => (ds.1 : ℝ) * Real.cos (τ * ds.2)).sum

section parts
variable {a b : ℚ} {τ : ℝ} (ha0 : 0 ≤ a) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ (b : ℝ))
include ha0 haτ hτb

theorem W_mem : mem ((τ ^ 2 + 1 / 4) ^ 2) (Wq a, Wq b) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  unfold mem Wq; push_cast
  constructor
  · have : (a : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ha haτ 2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · have : τ ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hτb 2
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem Q_mem : mem (τ ^ 2 + 1 / 4) (Qq a, Qq b) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  unfold mem Qq; push_cast
  constructor
  · nlinarith
  · nlinarith

theorem partK_le : ((partK a b : ℚ) : ℝ) ≤ (τ ^ 2 + 1 / 4) ^ 2 * (2 * RH.Thesis.archKernel τ) := by
  have hW := W_mem ha0 haτ hτb
  unfold mem at hW
  have hk1 := kLow_le a
  have hk2 := RH.ArchEnclosure.archKernel_mono (by exact_mod_cast ha0) haτ
  have hWa : (0 : ℝ) ≤ (Wq a : ℚ) := by unfold Wq; push_cast; positivity
  unfold partK
  split_ifs with hk
  · have hk' : (0 : ℝ) ≤ (kLow a : ℚ) := by exact_mod_cast hk
    push_cast
    nlinarith
  · have hk' : ((kLow a : ℚ) : ℝ) < 0 := by exact_mod_cast not_le.mp hk
    push_cast
    nlinarith

theorem partL4_le : ((partL4 a : ℚ) : ℝ) ≤ (τ ^ 2 + 1 / 4) ^ 2 * Real.log 4 := by
  have hW := W_mem ha0 haτ hτb
  unfold mem at hW
  have hl := Real.log_two_gt_d9
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hWa : (0 : ℝ) ≤ (Wq a : ℚ) := by unfold Wq; push_cast; positivity
  unfold partL4 LOG2L
  push_cast
  rw [hl4]
  norm_num at hl ⊢
  nlinarith

theorem partSech_le : ((partSech a b : ℚ) : ℝ) ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) := by
  have hW := W_mem ha0 haτ hτb
  unfold mem at hW
  have hτ0 : (0 : ℝ) ≤ τ := le_trans (by exact_mod_cast ha0) haτ
  have hpos : 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) :=
    mul_nonneg (by positivity) (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)
  unfold partSech
  split_ifs with hc
  · obtain ⟨hb2, hg⟩ := hc
    have hE := exp_le_expUp hg
    have hpiL : ((PIL : ℚ) : ℝ) ≤ Real.pi := by
      unfold PIL; have := Real.pi_gt_d6; push_cast; norm_num at this ⊢; linarith
    have hpiH : Real.pi ≤ ((PIH : ℚ) : ℝ) := by
      unfold PIH; have := Real.pi_lt_d6; push_cast; norm_num at this ⊢; linarith
    have hx0 : (0 : ℝ) ≤ ((PIH * b : ℚ) : ℝ) := by
      push_cast; exact mul_nonneg (le_trans Real.pi_pos.le hpiH) (le_trans hτ0 hτb)
    have hcosh1 : Real.cosh (Real.pi * τ) ≤ Real.cosh ((PIH * b : ℚ) : ℝ) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg Real.pi_pos.le hτ0), abs_of_nonneg hx0]
      push_cast
      exact mul_le_mul hpiH hτb hτ0 (le_trans Real.pi_pos.le hpiH)
    have hcosh2 : Real.cosh ((PIH * b : ℚ) : ℝ) ≤ (Real.exp ((PIH * b : ℚ) : ℝ) + 1) / 2 := by
      rw [Real.cosh_eq]
      have : Real.exp (-((PIH * b : ℚ) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hden : 0 < ((expUp (PIH * b) : ℚ) : ℝ) + 1 := by linarith [Real.exp_pos ((PIH * b : ℚ) : ℝ)]
    have hval : ((PIL / ((expUp (PIH * b) + 1) / 2) : ℚ) : ℝ) ≤ Real.pi / Real.cosh (Real.pi * τ) := by
      push_cast
      apply div_le_div₀ Real.pi_pos.le hpiL (Real.cosh_pos _)
      linarith
    have hdn := dn_le_real hval
    have hWa : (0 : ℝ) ≤ (Wq a : ℚ) := by unfold Wq; push_cast; positivity
    have hsech0 : 0 ≤ Real.pi / Real.cosh (Real.pi * τ) := div_nonneg Real.pi_pos.le (Real.cosh_pos _).le
    push_cast
    rcases le_total 0 ((dn (PIL / ((expUp (PIH * b) + 1) / 2)) : ℚ) : ℝ) with h | h
    · calc ((Wq a : ℚ) : ℝ) * ((dn (PIL / ((expUp (PIH * b) + 1) / 2)) : ℚ) : ℝ)
          ≤ (τ ^ 2 + 1 / 4) ^ 2 * ((dn (PIL / ((expUp (PIH * b) + 1) / 2)) : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_right hW.1 h
        _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) :=
            mul_le_mul_of_nonneg_left hdn (by positivity)
    · nlinarith
  · push_cast; exact hpos

end parts

theorem log2_mem : mem (Real.log 2) (LOG2L, LOG2H) := by
  unfold mem LOG2L LOG2H
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  push_cast; norm_num at h1 h2 ⊢; exact ⟨h1.le, h2.le⟩

theorem log2_close : |Real.log 2 - ((LOG2M : ℚ) : ℝ)| ≤ 5 / 10 ^ 10 := by
  unfold LOG2M
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  push_cast; norm_num at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith

theorem sqrt2_mem : mem (Real.sqrt 2) (SQ2L, SQ2H) := by
  unfold mem SQ2L SQ2H
  push_cast
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem cDS_s : ∀ ds ∈ cDS, 0 ≤ ds.2 ∧ ds.2 ≤ 2680647 / 500000 := by
  intro ds hds
  simp only [cDS, cD, cS, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

section parts2
variable {a b : ℚ} {τ : ℝ} (ha0 : 0 ≤ a) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ (b : ℝ))
include ha0 haτ hτb

theorem centre_radius : |τ - (((a + b) / 2 : ℚ) : ℝ)| ≤ (((b - a) / 2 : ℚ) : ℝ) ∧ (0 : ℝ) ≤ (((a + b) / 2 : ℚ) : ℝ) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  push_cast
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem encC1_mem : mem (Real.cos (τ * Real.log 2)) (encC1 a b) := by
  unfold encC1
  obtain ⟨hu, ht0⟩ := centre_radius ha0 haτ hτb
  have hc := (cosSin_mem ((a + b) / 2 * LOG2M)).1
  have hl : ((LOG2L : ℚ) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((LOG2H : ℚ) : ℝ) := log2_mem
  have hlc := log2_close
  set tq : ℚ := (a + b) / 2 with htq
  set rq : ℚ := (b - a) / 2 with hrq
  have hlip := Real.abs_cos_sub_cos_le (τ * Real.log 2) (((tq * LOG2M : ℚ)) : ℝ)
  have hd : |τ * Real.log 2 - ((tq * LOG2M : ℚ) : ℝ)| ≤ ((rq * LOG2H + tq * (5 / 10 ^ 10) : ℚ) : ℝ) := by
    push_cast
    have e : τ * Real.log 2 - (tq : ℝ) * (LOG2M : ℝ) = (τ - tq) * Real.log 2 + tq * (Real.log 2 - LOG2M) := by ring
    rw [e]
    calc |(τ - tq) * Real.log 2 + tq * (Real.log 2 - LOG2M)|
        ≤ |(τ - tq) * Real.log 2| + |(tq : ℝ) * (Real.log 2 - LOG2M)| := abs_add_le _ _
      _ = |τ - tq| * Real.log 2 + tq * |Real.log 2 - LOG2M| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num)), abs_of_nonneg ht0]
      _ ≤ (rq : ℝ) * (LOG2H : ℝ) + tq * (5 / 10 ^ 10) := by
          have hr0 : (0 : ℝ) ≤ rq := le_trans (abs_nonneg _) hu
          gcongr
          · exact hl.2
  apply clamp_mem _ (Real.neg_one_le_cos _) (Real.cos_le_one _)
  unfold mem at hc ⊢
  have habs := abs_le.mp (hlip.trans hd)
  push_cast at hc habs ⊢
  constructor <;> linarith [hc.1, hc.2, habs.1, habs.2]

theorem partC1_le : ((partC1 a b : ℚ) : ℝ)
    ≤ -((τ ^ 2 + 1 / 4) ^ 2 * (Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2))) := by
  have h := imul_mem (imul_mem (imul_mem sqrt2_mem log2_mem) (W_mem ha0 haτ hτb)) (encC1_mem ha0 haτ hτb)
  unfold mem at h
  unfold partC1
  push_cast
  have e : Real.sqrt 2 * Real.log 2 * (τ ^ 2 + 1 / 4) ^ 2 * Real.cos (τ * Real.log 2)
      = (τ ^ 2 + 1 / 4) ^ 2 * (Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)) := by ring
  rw [e] at h
  linarith [h.2]

theorem encCS4_mem : mem (Real.cos (τ * Real.log 4)) (encCS4 a b).1 ∧ mem (Real.sin (τ * Real.log 4)) (encCS4 a b).2 := by
  unfold encCS4
  obtain ⟨hu, ht0⟩ := centre_radius ha0 haτ hτb
  obtain ⟨hc, hs⟩ := cosSin_mem ((a + b) / 2 * (2 * LOG2M))
  have hl : ((LOG2L : ℚ) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((LOG2H : ℚ) : ℝ) := log2_mem
  have hlc := log2_close
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  set tq : ℚ := (a + b) / 2 with htq
  set rq : ℚ := (b - a) / 2 with hrq
  have hd : |τ * Real.log 4 - ((tq * (2 * LOG2M) : ℚ) : ℝ)| ≤ ((rq * (2 * LOG2H) + tq * (1 / 10 ^ 9) : ℚ) : ℝ) := by
    push_cast
    rw [hl4]
    have e : τ * (2 * Real.log 2) - (tq : ℝ) * (2 * (LOG2M : ℝ))
        = (τ - tq) * (2 * Real.log 2) + 2 * tq * (Real.log 2 - LOG2M) := by ring
    rw [e]
    calc |(τ - tq) * (2 * Real.log 2) + 2 * tq * (Real.log 2 - LOG2M)|
        ≤ |(τ - tq) * (2 * Real.log 2)| + |2 * (tq : ℝ) * (Real.log 2 - LOG2M)| := abs_add_le _ _
      _ = |τ - tq| * (2 * Real.log 2) + 2 * tq * |Real.log 2 - LOG2M| := by
          have h2l : 0 < 2 * Real.log 2 := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
          rw [abs_mul (τ - tq), abs_of_pos h2l, abs_mul (2 * (tq : ℝ)), abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * tq)]
      _ ≤ (rq : ℝ) * (2 * (LOG2H : ℝ)) + tq * (1 / 10 ^ 9) := by
          have hr0 : (0 : ℝ) ≤ rq := le_trans (abs_nonneg _) hu
          have h1 : |τ - tq| * (2 * Real.log 2) ≤ (rq : ℝ) * (2 * (LOG2H : ℝ)) := by
            apply mul_le_mul hu (by linarith [hl.2]) (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith) hr0
          have h2 : 2 * (tq : ℝ) * |Real.log 2 - LOG2M| ≤ tq * (1 / 10 ^ 9) := by
            have := mul_le_mul_of_nonneg_left hlc ht0
            nlinarith [this]
          linarith
  have hlc' := Real.abs_cos_sub_cos_le (τ * Real.log 4) ((tq * (2 * LOG2M) : ℚ) : ℝ)
  have hls' := Real.abs_sin_sub_sin_le (τ * Real.log 4) ((tq * (2 * LOG2M) : ℚ) : ℝ)
  have hca := abs_le.mp (hlc'.trans hd)
  have hsa := abs_le.mp (hls'.trans hd)
  refine ⟨clamp_mem ?_ (Real.neg_one_le_cos _) (Real.cos_le_one _), clamp_mem ?_ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩
  · unfold mem at hc ⊢; push_cast at hc hca ⊢; constructor <;> linarith [hc.1, hc.2, hca.1, hca.2]
  · unfold mem at hs ⊢; push_cast at hs hsa ⊢; constructor <;> linarith [hs.1, hs.2, hsa.1, hsa.2]

theorem partPh_le : ((partPh a b : ℚ) : ℝ)
    ≤ (cC : ℝ) * (τ ^ 2 + 1 / 4) * ((3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4)) := by
  obtain ⟨hc4, hs4⟩ := encCS4_mem ha0 haτ hτb
  have hτm : mem τ (a, b) := ⟨haτ, hτb⟩
  have hts := imul_mem hτm hs4
  have hP : mem ((3 / 4) * Real.cos (τ * Real.log 4) + (5 / 2) * τ * Real.sin (τ * Real.log 4)) (encP a b) := by
    unfold encP mem
    unfold mem at hc4 hts
    constructor
    · apply dn_le_real; push_cast; linarith [hc4.1, hts.1]
    · apply le_up_real; push_cast; linarith [hc4.2, hts.2]
  have hcm : mem (cC : ℝ) (cC, cC) := ⟨le_refl _, le_refl _⟩
  have h := imul_mem (imul_mem hcm (Q_mem ha0 haτ hτb)) hP
  unfold mem at h
  unfold partPh
  exact h.1

theorem cosPart_le (hr : (b - a) / 2 * (2680647 / 500000) ≤ 1) :
    ((cosPart ((a + b) / 2) ((b - a) / 2) : ℚ) : ℝ) ≤ (cDS.map fun ds => (ds.1 : ℝ) * Real.cos (τ * ds.2)).sum := by
  obtain ⟨hu, ht0⟩ := centre_radius ha0 haτ hτb
  set tq : ℚ := (a + b) / 2 with htq
  set rq : ℚ := (b - a) / 2 with hrq
  have hrq0 : (0 : ℚ) ≤ rq := by have := le_trans (abs_nonneg _) hu; exact_mod_cast this
  have hcond : ∀ ds ∈ cDS, 0 ≤ ds.2 ∧ rq * ds.2 ≤ 1 := by
    intro ds hds
    obtain ⟨h0, h1⟩ := cDS_s ds hds
    exact ⟨h0, le_trans (mul_le_mul_of_nonneg_left h1 hrq0) hr⟩
  obtain ⟨hL, hX⟩ := list_bound tq rq (τ - tq) hu cDS hcond
  have hτ : ∀ ds : ℚ × ℚ, ((tq : ℝ) + (τ - tq)) * ds.2 = τ * ds.2 := fun ds => by ring
  simp only [hτ] at hL
  have hXa := abs_le_max_of_mem hX
  set X := (cDS.map fun ds => (ds.1 : ℝ) * ds.2 * Real.sin ((tq * ds.2 : ℚ) : ℝ)).sum with hXdef
  have huX : (τ - tq) * X ≤ (rq : ℝ) * |X| := by
    calc (τ - tq) * X ≤ |τ - tq| * |X| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ rq * |X| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hrX : (rq : ℝ) * |X| ≤ (rq : ℝ) * ((max |(cDS.map fun ds => (s1f tq ds).1).sum| |(cDS.map fun ds => (s1f tq ds).2).sum| : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hXa (by exact_mod_cast hrq0)
  unfold cosPart
  dsimp only
  have h1 := dn_le_real (le_refl (((cDS.map (s0f tq)).sum : ℚ) : ℝ))
  have h2 := le_up_real (le_refl (((cDS.map (corrf tq rq)).sum : ℚ) : ℝ))
  push_cast at h1 h2 hrX hL ⊢
  linarith

end parts2

/-- **One piece.** If a piece passes its check, the certificate function is positive on it. -/
theorem piece_sound (a b : ℚ) (h : checkPiece (a, b) = true) (τ : ℝ) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ b) :
    0 < Fexp τ := by
  unfold checkPiece at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha0, hab⟩, hb20⟩, hr⟩, hpos⟩ := h
  have hK := partK_le ha0 haτ hτb
  have hS := partSech_le ha0 haτ hτb
  have hL := partL4_le ha0 haτ hτb
  have hC := partC1_le ha0 haτ hτb
  have hP := partPh_le ha0 haτ hτb
  have hcs := cosPart_le ha0 haτ hτb hr
  have hpos' : (0 : ℝ) < ((pieceLB a b : ℚ) : ℝ) := by exact_mod_cast hpos
  have hsum : ((pieceLB a b : ℚ) : ℝ) ≤ Fexp τ := by
    unfold pieceLB Fexp
    push_cast at hK hS hL hC hP hcs ⊢
    nlinarith [hK, hS, hL, hC, hP, hcs]
  linarith

end RH.QiCheck

#print axioms RH.QiCheck.imul_mem
#print axioms RH.QiCheck.cosSin_mem
#print axioms RH.QiCheck.kLow_le
#print axioms RH.QiCheck.exp_le_expUp
#print axioms RH.QiCheck.term_bound
#print axioms RH.QiCheck.list_bound
#print axioms RH.QiCheck.partK_le
#print axioms RH.QiCheck.partL4_le
#print axioms RH.QiCheck.partSech_le
#print axioms RH.QiCheck.partC1_le
#print axioms RH.QiCheck.partPh_le
#print axioms RH.QiCheck.cosPart_le
#print axioms RH.QiCheck.piece_sound
