-- MOVED from intake/raw/plans_2026-11-12/odd_prime_two/check/OddCheckSound.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. Soundness of the odd-sector checker of `OddCheckComp.lean`: if a piece `[a, b]` passes `checkPiece`,
-- the certificate function `oddCertG` is positive on it (`piece_sound`). The interval primitives' lemmas (`imul_mem`,
-- `cosSin_mem`, …) are level 4's `CheckSound` (`intake/raw/plans_2026-11-11/qi_level_four/CheckSound.lean`), verbatim.
import Mathlib
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_ArchEnclosure_tail_enclosure
import Vendor.Whole.Nov12.OddPrimeTwo.OddCertDefs
import Vendor.Whole.Nov12.OddPrimeTwo.OddCheckComp
import Vendor.Whole.Nov12.OddPrimeTwo.OddK0

set_option autoImplicit false

namespace RH.OddPrimeTwo.Check

/-! ## Interval primitives (level 4's `CheckSound`) -/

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

theorem abs_le_max_of_mem {x : ℝ} {I : ℚ × ℚ} (h : mem x I) : |x| ≤ ((max |I.1| |I.2| : ℚ) : ℝ) := by
  push_cast
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_trans h.2 ((le_abs_self _).trans (le_max_right _ _))
  · rw [abs_of_nonpos hx]; exact le_trans (by linarith [h.1]) ((neg_le_abs _).trans (le_max_left _ _))

/-! ## Rotations: the enclosures of the 29 certificate cosines -/

/-- `E` encloses `cos θ` and `sin θ`. -/
def EncOK (θ : ℝ) (E : (ℚ × ℚ) × (ℚ × ℚ)) : Prop := mem (Real.cos θ) E.1 ∧ mem (Real.sin θ) E.2

theorem encTop_ok (θ : ℝ) : EncOK θ encTop := by
  unfold EncOK encTop mem
  push_cast
  exact ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩

theorem cosSin_ok (x : ℚ) : EncOK (x : ℝ) (cosSin x) := cosSin_mem x

/-- One rotation is sound: `cos(θ + δ) = cos θ cos δ − sin θ sin δ`, `sin(θ + δ) = sin θ cos δ + cos θ sin δ`. -/
theorem rot_ok {θ δ : ℝ} {A B : (ℚ × ℚ) × (ℚ × ℚ)} (hA : EncOK θ A) (hB : EncOK δ B) : EncOK (θ + δ) (rot A B) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  have hcc := imul_mem hA1 hB1
  have hss := imul_mem hA2 hB2
  have hsc := imul_mem hA2 hB1
  have hcs := imul_mem hA1 hB2
  unfold rot
  refine ⟨clamp_mem ?_ (Real.neg_one_le_cos _) (Real.cos_le_one _),
    clamp_mem ?_ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩
  · rw [Real.cos_add]
    unfold mem at hcc hss ⊢
    constructor
    · apply dn_le_real; push_cast; linarith [hcc.1, hss.2]
    · apply le_up_real; push_cast; linarith [hcc.2, hss.1]
  · rw [Real.sin_add]
    unfold mem at hsc hcs ⊢
    constructor
    · apply dn_le_real; push_cast; linarith [hsc.1, hcs.1]
    · apply le_up_real; push_cast; linarith [hsc.2, hcs.2]

/-- The `m`-th entry of `encList n A B` encloses `θ + m δ` (beyond the list, the trivial enclosure). -/
theorem encList_ok : ∀ (n : ℕ) {θ δ : ℝ} {A B : (ℚ × ℚ) × (ℚ × ℚ)}, EncOK θ A → EncOK δ B →
    ∀ m : ℕ, EncOK (θ + m * δ) ((encList n A B).getD m encTop)
  | 0, θ, δ, A, B, hA, _, m => by
    cases m with
    | zero => simpa [encList] using hA
    | succ m => simp only [encList, List.getD_cons_succ, List.getD_nil]; exact encTop_ok _
  | n + 1, θ, δ, A, B, hA, hB, m => by
    cases m with
    | zero => simpa [encList] using hA
    | succ m =>
      have h := encList_ok n (rot_ok hA hB) hB m
      simp only [encList, List.getD_cons_succ]
      have e : θ + ((m + 1 : ℕ) : ℝ) * δ = θ + δ + (m : ℝ) * δ := by push_cast; ring
      rw [e]
      exact h

theorem certTerms_m : ∀ c ∈ certTerms, c.2.2 ≤ 31 := by decide

/-- Every term at centre `t` has its frequency in `[0, SMAX]` and encloses `cos(tσ)`, `sin(tσ)`. -/
theorem pTerms_ok (t : ℚ) : ∀ tm ∈ pTerms t,
    EncOK ((t : ℝ) * (tm.2.2.1 : ℝ)) tm.2.2.2 ∧ 0 ≤ tm.2.2.1 ∧ tm.2.2.1 ≤ SMAX := by
  intro tm htm
  unfold pTerms at htm
  simp only [List.mem_cons, List.mem_map] at htm
  rcases htm with rfl | ⟨c, hc, rfl⟩
  · refine ⟨?_, by unfold LOG2M; norm_num, by unfold LOG2M SMAX; norm_num⟩
    have := cosSin_ok (t * LOG2M)
    push_cast at this
    exact this
  · have hm := certTerms_m c hc
    have hmR : ((c.2.2 : ℕ) : ℚ) ≤ 31 := by exact_mod_cast hm
    refine ⟨?_, ?_, ?_⟩
    · have h := encList_ok 31 (cosSin_ok (t * S1)) (cosSin_ok (t / 10)) c.2.2
      have e : ((t * S1 : ℚ) : ℝ) + ((c.2.2 : ℕ) : ℝ) * ((t / 10 : ℚ) : ℝ)
          = (t : ℝ) * ((S1 + (c.2.2 : ℚ) / 10 : ℚ) : ℝ) := by push_cast; ring
      rw [e] at h
      exact h
    · unfold S1; positivity
    · unfold S1 SMAX; linarith

/-! ## One term: the degree-6 Taylor model in `u` -/

/-- `|cos y − (1 − y²/2 + y⁴/24)| ≤ |y|⁶/600` for `|y| ≤ 2`, from `cos y = 1 − 2 sin²(y/2)` and Mathlib's
`Real.sin_bound`: the sixth-order cosine remainder of the Taylor model of each certificate term. -/
theorem cos6_bound {y : ℝ} (hy : |y| ≤ 2) : |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤ |y| ^ 6 / 600 := by
  set h := y / 2 with hh
  have hy2 : y = 2 * h := by rw [hh]; ring
  have hh1 : |h| ≤ 1 := by rw [hh, abs_div]; norm_num; linarith
  have hs := Real.sin_bound hh1
  have hcos : Real.cos y = 1 - 2 * Real.sin h ^ 2 := by
    rw [hy2, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq h]
  set R := Real.sin h - (h - h ^ 3 / 6) with hR
  have hsin : Real.sin h = (h - h ^ 3 / 6) + R := by rw [hR]; ring
  have key : Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24) = -(h ^ 6 / 18) - 4 * (h - h ^ 3 / 6) * R - 2 * R ^ 2 := by
    rw [hcos, hsin, hy2]; ring
  rw [key]
  have hA : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
  have hP : |h - h ^ 3 / 6| ≤ |h| := by
    have e : h - h ^ 3 / 6 = h * (1 - h ^ 2 / 6) := by ring
    rw [e, abs_mul]
    have hsq : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
    have h1 : 0 ≤ 1 - h ^ 2 / 6 := by nlinarith
    rw [abs_of_nonneg h1]
    have : 1 - h ^ 2 / 6 ≤ 1 := by nlinarith [sq_nonneg h]
    nlinarith [abs_nonneg h]
  have hR5 : |R| ≤ |h| ^ 5 / 100 := hs
  have hh0 := abs_nonneg h
  have h6 : |h ^ 6 / 18| = |h| ^ 6 / 18 := by rw [abs_div, abs_pow]; norm_num
  have hPR : |4 * (h - h ^ 3 / 6) * R| ≤ 4 * |h| * (|h| ^ 5 / 100) := by
    rw [abs_mul, abs_mul]; norm_num
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hR5 (abs_nonneg _) (by positivity)
  have hRR : |2 * R ^ 2| ≤ 2 * (|h| ^ 5 / 100) ^ 2 := by
    rw [abs_mul, abs_pow, abs_two]
    have := pow_le_pow_left₀ (abs_nonneg R) hR5 2
    linarith
  have htri : |-(h ^ 6 / 18) - 4 * (h - h ^ 3 / 6) * R - 2 * R ^ 2|
      ≤ |h ^ 6 / 18| + |4 * (h - h ^ 3 / 6) * R| + |2 * R ^ 2| := by
    have e : -(h ^ 6 / 18) - 4 * (h - h ^ 3 / 6) * R - 2 * R ^ 2
        = -(h ^ 6 / 18) + (-(4 * (h - h ^ 3 / 6) * R)) + (-(2 * R ^ 2)) := by ring
    rw [e]
    calc |-(h ^ 6 / 18) + (-(4 * (h - h ^ 3 / 6) * R)) + (-(2 * R ^ 2))|
        ≤ |-(h ^ 6 / 18) + (-(4 * (h - h ^ 3 / 6) * R))| + |(-(2 * R ^ 2))| := abs_add_le _ _
      _ ≤ |-(h ^ 6 / 18)| + |(-(4 * (h - h ^ 3 / 6) * R))| + |(-(2 * R ^ 2))| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_neg, abs_neg]
  have hy6 : |y| ^ 6 = 64 * |h| ^ 6 := by rw [hy2, abs_mul]; norm_num; ring
  have h10 : |h| ^ 10 ≤ |h| ^ 6 := pow_le_pow_of_le_one hh0 hh1 (by norm_num)
  rw [hy6]
  have : 2 * (|h| ^ 5 / 100) ^ 2 = |h| ^ 10 / 5000 := by ring
  have : 4 * |h| * (|h| ^ 5 / 100) = |h| ^ 6 / 25 := by ring
  nlinarith [pow_nonneg hh0 6]

/-- The real coefficient identity: `(β + γ (t+u)²)(C (1 − y²/2 + y⁴/24) − S (y − y³/6)) = Σ_k (x_k C + y_k S) u^k`. -/
theorem poly_identity (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) (C S u : ℝ) :
    ((tm.1 : ℝ) + (tm.2.1 : ℝ) * ((t : ℝ) + u) ^ 2)
        * (C * (1 - (u * tm.2.2.1) ^ 2 / 2 + (u * tm.2.2.1) ^ 4 / 24) - S * (u * tm.2.2.1 - (u * tm.2.2.1) ^ 3 / 6))
      = ∑ k ∈ Finset.range 7, (((xk t tm k : ℚ) : ℝ) * C + ((yk t tm k : ℚ) : ℝ) * S) * u ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, xk, yk]
  push_cast
  ring

theorem loM_le {x : ℚ} {c : ℝ} {I : ℚ × ℚ} (h : mem c I) : ((loM x I : ℚ) : ℝ) ≤ (x : ℝ) * c := by
  unfold loM
  split_ifs with hx
  · push_cast; exact mul_le_mul_of_nonneg_left h.1 (by exact_mod_cast hx)
  · push_cast; exact mul_le_mul_of_nonpos_left h.2 (by exact_mod_cast (not_le.mp hx).le)

theorem le_hiM {x : ℚ} {c : ℝ} {I : ℚ × ℚ} (h : mem c I) : (x : ℝ) * c ≤ ((hiM x I : ℚ) : ℝ) := by
  unfold hiM
  split_ifs with hx
  · push_cast; exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast hx)
  · push_cast; exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast (not_le.mp hx).le)

/-- The real `u^k` coefficient of one term. -/
noncomputable def coefR (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) (k : ℕ) : ℝ :=
  ((xk t tm k : ℚ) : ℝ) * Real.cos ((t : ℝ) * tm.2.2.1) + ((yk t tm k : ℚ) : ℝ) * Real.sin ((t : ℝ) * tm.2.2.1)

theorem coefR_mem (t : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) (hE : EncOK ((t : ℝ) * tm.2.2.1) tm.2.2.2)
    (k : ℕ) : ((cLo k t tm : ℚ) : ℝ) ≤ coefR t tm k ∧ coefR t tm k ≤ ((cHi k t tm : ℚ) : ℝ) := by
  obtain ⟨hc, hs⟩ := hE
  unfold cLo cHi coefR
  constructor
  · apply dn_le_real; push_cast
    linarith [loM_le (x := xk t tm k) hc, loM_le (x := yk t tm k) hs]
  · apply le_up_real; push_cast
    linarith [le_hiM (x := xk t tm k) hc, le_hiM (x := yk t tm k) hs]

/-- **One term.** For `τ = t + u`, `|u| ≤ r`, `0 ≤ σ`, `r σ ≤ 1`, `τ² ≤ b²`:
`(β + γ τ²) cos(τ σ) ≥ Σ_k coefR_k u^k − remT`. -/
theorem term_bound (t r b : ℚ) (tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))) (hE : EncOK ((t : ℝ) * tm.2.2.1) tm.2.2.2)
    (hσ : 0 ≤ tm.2.2.1) (hrσ : r * tm.2.2.1 ≤ 1) (u : ℝ) (hu : |u| ≤ r) (hb : ((t : ℝ) + u) ^ 2 ≤ (b : ℝ) ^ 2) :
    ∑ k ∈ Finset.range 7, coefR t tm k * u ^ k - ((remT r b tm : ℚ) : ℝ)
      ≤ ((tm.1 : ℝ) + (tm.2.1 : ℝ) * ((t : ℝ) + u) ^ 2) * Real.cos (((t : ℝ) + u) * tm.2.2.1) := by
  obtain ⟨hc, hs⟩ := hE
  set σ : ℝ := (tm.2.2.1 : ℝ) with hσdef
  set C := Real.cos ((t : ℝ) * σ) with hCdef
  set S := Real.sin ((t : ℝ) * σ) with hSdef
  have hσ' : (0 : ℝ) ≤ σ := by rw [hσdef]; exact_mod_cast hσ
  have hrσ' : (r : ℝ) * σ ≤ 1 := by rw [hσdef]; exact_mod_cast hrσ
  set y := u * σ with hy
  have hr0 : (0 : ℝ) ≤ r := le_trans (abs_nonneg _) hu
  have hyr : |y| ≤ r * σ := by rw [hy, abs_mul, abs_of_nonneg hσ']; exact mul_le_mul_of_nonneg_right hu hσ'
  have hy1 : |y| ≤ 1 := hyr.trans hrσ'
  -- the expansion of cos((t+u)σ)
  have hadd : Real.cos (((t : ℝ) + u) * σ) = C * Real.cos y - S * Real.sin y := by
    rw [show ((t : ℝ) + u) * σ = (t : ℝ) * σ + y by rw [hy]; ring, Real.cos_add]
  set Rc := Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24) with hRc
  set Rs := Real.sin y - (y - y ^ 3 / 6) with hRs
  have hRc' : |Rc| ≤ ((r : ℝ) * σ) ^ 6 / 600 := by
    have := cos6_bound (y := y) (by linarith)
    have h6 : |y| ^ 6 ≤ ((r : ℝ) * σ) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hyr 6
    linarith
  have hRs' : |Rs| ≤ ((r : ℝ) * σ) ^ 5 / 100 := by
    have := Real.sin_bound hy1
    have h5 : |y| ^ 5 ≤ ((r : ℝ) * σ) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hyr 5
    linarith
  have hcm := abs_le_max_of_mem hc
  have hsm := abs_le_max_of_mem hs
  -- the error E = C Rc − S Rs
  set MC : ℝ := ((mx tm.2.2.2.1 : ℚ) : ℝ) with hMC
  set MS : ℝ := ((mx tm.2.2.2.2 : ℚ) : ℝ) with hMS
  have hMC' : |C| ≤ MC := by rw [hMC]; unfold mx; exact hcm
  have hMS' : |S| ≤ MS := by rw [hMS]; unfold mx; exact hsm
  have hE : |C * Rc - S * Rs| ≤ MC * (((r : ℝ) * σ) ^ 6 / 600) + MS * (((r : ℝ) * σ) ^ 5 / 100) := by
    calc |C * Rc - S * Rs| ≤ |C * Rc| + |S * Rs| := abs_sub _ _
      _ = |C| * |Rc| + |S| * |Rs| := by rw [abs_mul, abs_mul]
      _ ≤ MC * (((r : ℝ) * σ) ^ 6 / 600) + MS * (((r : ℝ) * σ) ^ 5 / 100) := by
          gcongr
          · exact le_trans (abs_nonneg _) hMC'
          · exact le_trans (abs_nonneg _) hMS'
  -- the weight W = β + γ τ²
  set W := (tm.1 : ℝ) + (tm.2.1 : ℝ) * ((t : ℝ) + u) ^ 2 with hW
  have hWb : |W| ≤ |(tm.1 : ℝ)| + |(tm.2.1 : ℝ)| * (b : ℝ) ^ 2 := by
    calc |W| ≤ |(tm.1 : ℝ)| + |(tm.2.1 : ℝ) * ((t : ℝ) + u) ^ 2| := abs_add_le _ _
      _ = |(tm.1 : ℝ)| + |(tm.2.1 : ℝ)| * ((t : ℝ) + u) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ((t : ℝ) + u))]
      _ ≤ |(tm.1 : ℝ)| + |(tm.2.1 : ℝ)| * (b : ℝ) ^ 2 := by gcongr
  have hmain : W * Real.cos (((t : ℝ) + u) * σ)
      = W * (C * (1 - y ^ 2 / 2 + y ^ 4 / 24) - S * (y - y ^ 3 / 6)) + W * (C * Rc - S * Rs) := by
    rw [hadd, hRc, hRs]; ring
  have hpoly := poly_identity t tm C S u
  have hsumeq : ∑ k ∈ Finset.range 7, coefR t tm k * u ^ k
      = W * (C * (1 - y ^ 2 / 2 + y ^ 4 / 24) - S * (y - y ^ 3 / 6)) := by
    rw [hW, hy, hσdef, hpoly]
    rfl
  have hrem : ((remT r b tm : ℚ) : ℝ)
      ≥ (|(tm.1 : ℝ)| + |(tm.2.1 : ℝ)| * (b : ℝ) ^ 2)
          * (MC * (((r : ℝ) * σ) ^ 6 / 600) + MS * (((r : ℝ) * σ) ^ 5 / 100)) := by
    unfold remT
    apply le_up_real
    rw [hMC, hMS, hσdef]
    push_cast
    ring_nf
    exact le_refl _
  have hWE : -( (|(tm.1 : ℝ)| + |(tm.2.1 : ℝ)| * (b : ℝ) ^ 2)
          * (MC * (((r : ℝ) * σ) ^ 6 / 600) + MS * (((r : ℝ) * σ) ^ 5 / 100))) ≤ W * (C * Rc - S * Rs) := by
    have h1 : |W * (C * Rc - S * Rs)| ≤ (|(tm.1 : ℝ)| + |(tm.2.1 : ℝ)| * (b : ℝ) ^ 2)
        * (MC * (((r : ℝ) * σ) ^ 6 / 600) + MS * (((r : ℝ) * σ) ^ 5 / 100)) := by
      rw [abs_mul]; exact mul_le_mul hWb hE (abs_nonneg _) (le_trans (abs_nonneg _) hWb)
    linarith [neg_abs_le (W * (C * Rc - S * Rs))]
  rw [hsumeq, hmain]
  linarith

/-! ## The sum over the terms -/

/-- The real sum `Σ (β + γ τ²) cos(τ σ)` over a list of terms. -/
noncomputable def trigSum (τ : ℝ) (l : List (ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ)))) : ℝ :=
  (l.map fun tm => ((tm.1 : ℝ) + (tm.2.1 : ℝ) * τ ^ 2) * Real.cos (τ * tm.2.2.1)).sum

/-- **The terms of a list**, by induction: interval coefficients `A_k` and the summed remainder. -/
theorem list_bound (t r b : ℚ) (u : ℝ) (hu : |u| ≤ r) (hb : ((t : ℝ) + u) ^ 2 ≤ (b : ℝ) ^ 2) (hr : r * SMAX ≤ 1) :
    ∀ l : List (ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ))),
      (∀ tm ∈ l, EncOK ((t : ℝ) * (tm.2.2.1 : ℝ)) tm.2.2.2 ∧ 0 ≤ tm.2.2.1 ∧ tm.2.2.1 ≤ SMAX) →
      ∃ A : ℕ → ℝ, (∀ k, (((l.map (cLo k t)).sum : ℚ) : ℝ) ≤ A k ∧ A k ≤ (((l.map (cHi k t)).sum : ℚ) : ℝ)) ∧
        ∑ k ∈ Finset.range 7, A k * u ^ k - (((l.map (remT r b)).sum : ℚ) : ℝ) ≤ trigSum ((t : ℝ) + u) l
  | [], _ => ⟨fun _ => 0, fun k => by simp, by simp [trigSum]⟩
  | tm :: l, h => by
    obtain ⟨hE, hσ0, hσS⟩ := h tm (by simp)
    obtain ⟨A, hA, hS⟩ := list_bound t r b u hu hb hr l (fun x hx => h x (by simp [hx]))
    have hr0 : (0 : ℚ) ≤ r := by have := le_trans (abs_nonneg _) hu; exact_mod_cast this
    have hrσ : r * tm.2.2.1 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hσS hr0) hr
    have hT := term_bound t r b tm hE hσ0 hrσ u hu hb
    refine ⟨fun k => coefR t tm k + A k, fun k => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := coefR_mem t tm hE k
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      constructor <;> linarith [(hA k).1, (hA k).2]
    · simp only [List.map_cons, List.sum_cons, trigSum, Rat.cast_add] at hS ⊢
      have e : ∑ k ∈ Finset.range 7, (coefR t tm k + A k) * u ^ k
          = ∑ k ∈ Finset.range 7, coefR t tm k * u ^ k + ∑ k ∈ Finset.range 7, A k * u ^ k := by
        rw [← Finset.sum_add_distrib]; congr 1; ext k; ring
      rw [e]
      linarith

/-! ## The polynomial lower bound -/

theorem qmin_le (M1 L2 r : ℚ) (hM : 0 ≤ M1) (v : ℝ) (hv0 : 0 ≤ v) (hvr : v ≤ r) :
    ((qmin M1 L2 r : ℚ) : ℝ) ≤ (L2 : ℝ) * v ^ 2 - M1 * v := by
  unfold qmin
  have hM' : (0 : ℝ) ≤ M1 := by exact_mod_cast hM
  split_ifs with hc
  · obtain ⟨hL, _⟩ := hc
    have hL' : (0 : ℝ) < L2 := by exact_mod_cast hL
    push_cast
    have key : (L2 : ℝ) * v ^ 2 - M1 * v + (M1 : ℝ) ^ 2 / (4 * L2) = L2 * (v - M1 / (2 * L2)) ^ 2 := by
      field_simp; ring
    have : 0 ≤ (L2 : ℝ) * (v - M1 / (2 * L2)) ^ 2 := mul_nonneg hL'.le (sq_nonneg _)
    linarith
  · push_cast
    have hc' : ¬ ((0 : ℝ) < L2 ∧ (M1 : ℝ) ≤ 2 * L2 * r) := by
      intro h'; exact hc ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    -- f(v) − f(r) = (v − r)(L2 (v + r) − M1) ≥ 0
    have key : (L2 : ℝ) * v ^ 2 - M1 * v - (L2 * (r : ℝ) ^ 2 - M1 * r) = (v - r) * (L2 * (v + r) - M1) := by ring
    have hfac : L2 * (v + r) - M1 ≤ (0 : ℝ) := by
      by_cases hL : (0 : ℝ) < L2
      · have : (2 * L2 * r : ℝ) < M1 := lt_of_not_ge fun h' => hc' ⟨hL, h'⟩
        nlinarith
      · have hL' : (L2 : ℝ) ≤ 0 := le_of_not_gt hL
        nlinarith
    nlinarith

/-- **The polynomial lower bound** on `|u| ≤ r` from interval coefficients. -/
theorem poly_lb (B : ℕ → ℝ) (u : ℝ) (r L0 L2 M1 M3 M4 M5 M6 : ℚ) (hu : |u| ≤ r)
    (h0 : (L0 : ℝ) ≤ B 0) (h1 : |B 1| ≤ M1) (h2 : (L2 : ℝ) ≤ B 2) (h3 : |B 3| ≤ M3) (h4 : |B 4| ≤ M4)
    (h5 : |B 5| ≤ M5) (h6 : |B 6| ≤ M6) :
    ((L0 + qmin M1 L2 r - (M3 * r ^ 3 + M4 * r ^ 4 + M5 * r ^ 5 + M6 * r ^ 6) : ℚ) : ℝ)
      ≤ ∑ k ∈ Finset.range 7, B k * u ^ k := by
  have hM1 : (0 : ℚ) ≤ M1 := by have := le_trans (abs_nonneg _) h1; exact_mod_cast this
  set v := |u| with hv
  have hv0 : 0 ≤ v := abs_nonneg u
  have hq := qmin_le M1 L2 r hM1 v hv0 hu
  have hu2 : u ^ 2 = v ^ 2 := (sq_abs u).symm
  have hlin : -((M1 : ℝ) * v) ≤ B 1 * u := by
    have : |B 1 * u| ≤ M1 * v := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 hv0
    linarith [neg_abs_le (B 1 * u)]
  have hquad : (L2 : ℝ) * v ^ 2 ≤ B 2 * u ^ 2 := by rw [hu2]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hk : ∀ (k : ℕ) (M : ℚ), |B k| ≤ M → -((M : ℝ) * (r : ℝ) ^ k) ≤ B k * u ^ k := by
    intro k M hM
    have hvk : v ^ k ≤ (r : ℝ) ^ k := pow_le_pow_left₀ hv0 hu k
    have hMn : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) hM
    have : |B k * u ^ k| ≤ M * (r : ℝ) ^ k := by
      rw [abs_mul, abs_pow]; exact mul_le_mul hM hvk (by positivity) hMn
    linarith [neg_abs_le (B k * u ^ k)]
  have e3 := hk 3 M3 h3
  have e4 := hk 4 M4 h4
  have e5 := hk 5 M5 h5
  have e6 := hk 6 M6 h6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  simp only [pow_zero, mul_one, pow_one, zero_add]
  linarith

/-! ## The kernel `k` -/

theorem tq_eq (n : ℕ) (a : ℚ) : ((tq n a : ℚ) : ℝ) = RH.Thesis.CC.termK n (a : ℝ) := by
  unfold tq RH.Thesis.CC.termK; push_cast; ring

theorem list_sum_range (g : ℕ → ℝ) (N : ℕ) : ((List.range N).map g).sum = ∑ n ∈ Finset.range N, g n := by
  simp [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range]

theorem tlo_eq (s0 u : ℚ) : ((tlo s0 u : ℚ) : ℝ) = RH.ArchEnclosure.tailLo (s0 : ℝ) (u : ℝ) 0 := by
  unfold tlo q1 q2 q3 q4 RH.ArchEnclosure.tailLo RH.ArchEnclosure.Q1 RH.ArchEnclosure.Q2 RH.ArchEnclosure.Q3
    RH.ArchEnclosure.Q4
  push_cast
  ring

/-- **`kLow a ≤ k(a)`**: `K0L ≤ k(0)`, `NS` rounded-down terms of the sealed series `k(a) − k(0) = Σ termK n a`, and
the sealed tail polynomial below the rest of the series. -/
theorem kLow_le (a : ℚ) : ((kLow a : ℚ) : ℝ) ≤ RH.Thesis.archKernel (a : ℝ) := by
  have hS := RH.Thesis.CC.hasSum_termK (a : ℝ)
  have hsplit := hS.summable.sum_add_tsum_nat_add NS
  rw [hS.tsum_eq] at hsplit
  have htail := (RH.ArchEnclosure.tail_enclosure NS (by norm_num [NS]) (((a : ℝ) / 2) ^ 2) 0 le_rfl
    (by positivity)).2.1
  have heT : ∀ n, RH.ArchEnclosure.eTerm (((a : ℝ) / 2) ^ 2) 0 n = RH.Thesis.CC.termK n (a : ℝ) := by
    intro n
    unfold RH.ArchEnclosure.eTerm RH.Thesis.CC.termK
    have : (n : ℝ) + 1 / 4 ≠ 0 := by positivity
    field_simp
    ring
  simp only [heT] at htail
  have hk0 := k0_ge
  have hcast : ((kLow a : ℚ) : ℝ) = (K0L : ℝ) + ∑ n ∈ Finset.range NS, ((dn (tq n a) : ℚ) : ℝ)
      + ((dn (tlo ((NS : ℚ) - 19 / 4) ((a / 2) ^ 2)) : ℚ) : ℝ) := by
    unfold kLow
    push_cast
    rw [List.map_map, list_sum_range]
    rfl
  have hle : ∑ n ∈ Finset.range NS, ((dn (tq n a) : ℚ) : ℝ) ≤ ∑ n ∈ Finset.range NS, RH.Thesis.CC.termK n (a : ℝ) :=
    Finset.sum_le_sum fun n _ => by rw [← tq_eq]; exact_mod_cast dn_le _
  have htl : ((dn (tlo ((NS : ℚ) - 19 / 4) ((a / 2) ^ 2)) : ℚ) : ℝ)
      ≤ RH.ArchEnclosure.tailLo ((NS : ℝ) - 19 / 4) (((a : ℝ) / 2) ^ 2) 0 := by
    apply dn_le_real
    rw [tlo_eq]
    push_cast
    exact le_refl _
  rw [hcast]
  linarith

/-- The slope term: `termK n τ − termK n a ≥ kt n a b (τ² − a²)` for `0 ≤ a ≤ τ ≤ b`. -/
theorem termK_sub_ge (n : ℕ) (a b : ℚ) (τ : ℝ) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ b) (ha : 0 ≤ (a : ℝ)) :
    ((kt n a b : ℚ) : ℝ) * (τ ^ 2 - (a : ℝ) ^ 2)
      ≤ RH.Thesis.CC.termK n τ - RH.Thesis.CC.termK n (a : ℝ) := by
  set c : ℝ := (n : ℝ) + 1 / 4 with hc
  have hc0 : 0 < c := by positivity
  have hτ0 : 0 ≤ τ := le_trans ha haτ
  set X := c ^ 2 + ((a : ℝ) / 2) ^ 2 with hX
  set Y := c ^ 2 + (τ / 2) ^ 2 with hY
  set Z := c ^ 2 + (b : ℝ) ^ 2 / 4 with hZ
  have hX0 : 0 < X := by positivity
  have hY0 : 0 < Y := by positivity
  have hZ0 : 0 < Z := by positivity
  have hYZ : Y ≤ Z := by
    rw [hY, hZ]
    have : τ ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτb 2
    nlinarith
  have hd : 0 ≤ τ ^ 2 - (a : ℝ) ^ 2 := by nlinarith
  have hdiff : RH.Thesis.CC.termK n τ - RH.Thesis.CC.termK n (a : ℝ) = c * (τ ^ 2 - (a : ℝ) ^ 2) / (4 * X * Y) := by
    unfold RH.Thesis.CC.termK
    rw [← hc]
    rw [show c ^ 2 + (τ / 2) ^ 2 = Y from rfl, show c ^ 2 + ((a : ℝ) / 2) ^ 2 = X from rfl]
    field_simp
    rw [hX, hY]
    ring
  have hkt : ((kt n a b : ℚ) : ℝ) = c / (4 * X * Z) := by
    unfold kt
    push_cast
    rw [hc, hX, hZ]
    ring
  rw [hdiff, hkt]
  rw [div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) (by rw [mul_comm]) (by positivity)
  exact mul_le_mul_of_nonneg_left hYZ (by positivity)

/-- **The slope of `k` on a piece**: `k(τ) ≥ k(a) + κ (τ² − a²)` for `0 ≤ a ≤ τ ≤ b`, from the sealed series with
nonnegative terms. -/
theorem kap_le (a b : ℚ) (τ : ℝ) (ha : 0 ≤ (a : ℝ)) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ b) :
    RH.Thesis.archKernel (a : ℝ) + ((kap a b : ℚ) : ℝ) * (τ ^ 2 - (a : ℝ) ^ 2) ≤ RH.Thesis.archKernel τ := by
  have hτ := RH.Thesis.CC.hasSum_termK τ
  have ha' := RH.Thesis.CC.hasSum_termK (a : ℝ)
  have hd := hτ.sub ha'
  have hτ0 : 0 ≤ τ := le_trans ha haτ
  have hnn : ∀ n : ℕ, 0 ≤ RH.Thesis.CC.termK n τ - RH.Thesis.CC.termK n (a : ℝ) := by
    intro n
    have := termK_sub_ge n a b τ haτ hτb ha
    have hk : (0 : ℝ) ≤ ((kt n a b : ℚ) : ℝ) := by
      unfold kt; push_cast; positivity
    have hd2 : 0 ≤ τ ^ 2 - (a : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hle := sum_le_hasSum (Finset.range NS) (fun n _ => hnn n) hd
  have hcast : ((kap a b : ℚ) : ℝ) = ∑ n ∈ Finset.range NS, ((dn (kt n a b) : ℚ) : ℝ) := by
    unfold kap
    push_cast
    rw [List.map_map, list_sum_range]
    rfl
  have hd2 : 0 ≤ τ ^ 2 - (a : ℝ) ^ 2 := by nlinarith
  have hterm : ((kap a b : ℚ) : ℝ) * (τ ^ 2 - (a : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.range NS, (RH.Thesis.CC.termK n τ - RH.Thesis.CC.termK n (a : ℝ)) := by
    rw [hcast, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n _
    have h1 := termK_sub_ge n a b τ haτ hτb ha
    have h2 : ((dn (kt n a b) : ℚ) : ℝ) ≤ ((kt n a b : ℚ) : ℝ) := by exact_mod_cast dn_le _
    nlinarith
  linarith

/-! ## The prime term -/

theorem log2_close : |Real.log 2 - ((LOG2M : ℚ) : ℝ)| ≤ ((EL2 : ℚ) : ℝ) := by
  unfold LOG2M EL2
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  push_cast; norm_num at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith

theorem sqrt2_close : |Real.sqrt 2 - ((SQ2M : ℚ) : ℝ)| ≤ 1 / 10 ^ 10 := by
  unfold SQ2M
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  push_cast
  rw [abs_le]; constructor <;> nlinarith

theorem rho_close : |Real.sqrt 2 * Real.log 2 - ((RHO : ℚ) : ℝ)| ≤ ((ERHO : ℚ) : ℝ) := by
  have hs := sqrt2_close
  have hl := log2_close
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 := Real.log_two_lt_d9
  unfold RHO ERHO
  unfold EL2 at hl
  push_cast at hl hs ⊢
  have e : Real.sqrt 2 * Real.log 2 - (SQ2M : ℝ) * (LOG2M : ℝ)
      = (Real.sqrt 2 - SQ2M) * Real.log 2 + (SQ2M : ℝ) * (Real.log 2 - LOG2M) := by ring
  rw [e]
  have hSQ : ((SQ2M : ℚ) : ℝ) = 14142135624 / 10 ^ 10 := by unfold SQ2M; push_cast; ring
  calc |(Real.sqrt 2 - SQ2M) * Real.log 2 + (SQ2M : ℝ) * (Real.log 2 - LOG2M)|
      ≤ |(Real.sqrt 2 - SQ2M) * Real.log 2| + |(SQ2M : ℝ) * (Real.log 2 - LOG2M)| := abs_add_le _ _
    _ = |Real.sqrt 2 - SQ2M| * Real.log 2 + (SQ2M : ℝ) * |Real.log 2 - LOG2M| := by
        rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos (show (0 : ℝ) < (SQ2M : ℝ) by rw [hSQ]; norm_num)]
    _ ≤ (1 / 10 ^ 10) * 0.6931471808 + (14142135624 / 10 ^ 10) * (5 / 10 ^ 10) := by
        have hl1' : Real.log 2 ≤ 0.6931471808 := hl1.le
        have h1 : |Real.sqrt 2 - SQ2M| * Real.log 2 ≤ (1 / 10 ^ 10) * 0.6931471808 :=
          mul_le_mul hs hl1' hl0.le (by norm_num)
        have h2 : (SQ2M : ℝ) * |Real.log 2 - LOG2M| ≤ (14142135624 / 10 ^ 10) * (5 / 10 ^ 10) := by
          rw [hSQ]; exact mul_le_mul_of_nonneg_left hl (by norm_num)
        linarith
    _ ≤ 1 / 10 ^ 9 := by norm_num

/-- **The prime term with rational constants**: `−√2 log 2 τ² cos(τ log 2) ≥ −RHO τ² cos(τ LOG2M) − epsP b` for
`0 ≤ τ ≤ b`. -/
theorem prime_term_ge (b : ℚ) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτb : τ ≤ b) :
    ((0 : ℚ) + ((-RHO : ℚ) : ℝ) * τ ^ 2) * Real.cos (τ * ((LOG2M : ℚ) : ℝ)) - ((epsP b : ℚ) : ℝ)
      ≤ -(τ ^ 2 * (Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2))) := by
  have hr := rho_close
  have hl := log2_close
  have hRHO : (0 : ℝ) < ((RHO : ℚ) : ℝ) := by unfold RHO SQ2M LOG2M; push_cast; norm_num
  have hτ2 : τ ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτb 2
  have hτ3 : τ ^ 3 ≤ (b : ℝ) ^ 3 := pow_le_pow_left₀ hτ0 hτb 3
  -- |cos(τ log 2) − cos(τ LOG2M)| ≤ τ EL2
  have hcos : |Real.cos (τ * Real.log 2) - Real.cos (τ * ((LOG2M : ℚ) : ℝ))| ≤ τ * ((EL2 : ℚ) : ℝ) := by
    calc |Real.cos (τ * Real.log 2) - Real.cos (τ * ((LOG2M : ℚ) : ℝ))|
        ≤ |τ * Real.log 2 - τ * ((LOG2M : ℚ) : ℝ)| := Real.abs_cos_sub_cos_le _ _
      _ = τ * |Real.log 2 - ((LOG2M : ℚ) : ℝ)| := by rw [← mul_sub, abs_mul, abs_of_nonneg hτ0]
      _ ≤ τ * ((EL2 : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hl hτ0
  have hc1 := Real.abs_cos_le_one (τ * Real.log 2)
  set ρ := Real.sqrt 2 * Real.log 2 with hρ
  set C2 := Real.cos (τ * Real.log 2) with hC2
  set CM := Real.cos (τ * ((LOG2M : ℚ) : ℝ)) with hCM
  -- the difference
  have e : -(τ ^ 2 * (ρ * C2)) - (((0 : ℚ) + ((-RHO : ℚ) : ℝ) * τ ^ 2) * CM)
      = -((ρ - RHO) * τ ^ 2 * C2) - (RHO : ℝ) * τ ^ 2 * (C2 - CM) := by push_cast; ring
  have b1 : |(ρ - RHO) * τ ^ 2 * C2| ≤ ((ERHO : ℚ) : ℝ) * (b : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    have hE0 : (0 : ℝ) ≤ ((ERHO : ℚ) : ℝ) := le_trans (abs_nonneg _) hr
    calc |ρ - RHO| * τ ^ 2 * |C2| ≤ ((ERHO : ℚ) : ℝ) * (b : ℝ) ^ 2 * 1 := by
          gcongr
      _ = _ := by ring
  have b2 : |(RHO : ℝ) * τ ^ 2 * (C2 - CM)| ≤ (RHO : ℝ) * (b : ℝ) ^ 3 * ((EL2 : ℚ) : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos hRHO, abs_of_nonneg (sq_nonneg τ)]
    have hEL : (0 : ℝ) ≤ ((EL2 : ℚ) : ℝ) := le_trans (abs_nonneg _) hl
    calc (RHO : ℝ) * τ ^ 2 * |C2 - CM| ≤ (RHO : ℝ) * τ ^ 2 * (τ * ((EL2 : ℚ) : ℝ)) := by gcongr
      _ = (RHO : ℝ) * τ ^ 3 * ((EL2 : ℚ) : ℝ) := by ring
      _ ≤ (RHO : ℝ) * (b : ℝ) ^ 3 * ((EL2 : ℚ) : ℝ) := by gcongr
  have heps : ((epsP b : ℚ) : ℝ) = (b : ℝ) ^ 2 * ((ERHO : ℚ) : ℝ) + (RHO : ℝ) * (b : ℝ) ^ 3 * ((EL2 : ℚ) : ℝ) := by
    unfold epsP; push_cast; ring
  rw [heps]
  have := neg_abs_le ((ρ - RHO) * τ ^ 2 * C2)
  have := neg_abs_le ((RHO : ℝ) * τ ^ 2 * (C2 - CM))
  have := le_abs_self ((ρ - RHO) * τ ^ 2 * C2)
  have := le_abs_self ((RHO : ℝ) * τ ^ 2 * (C2 - CM))
  linarith

/-! ## The certificate in the checker's form -/

theorem certTerms_sum (τ : ℝ) :
    (certTerms.map fun c => ((c.1 : ℝ) + (c.2.1 : ℝ) * τ ^ 2) * Real.cos (τ * ((S1 + (c.2.2 : ℚ) / 10 : ℚ) : ℝ))).sum
      = ∑ j : Fin 29, ((certD j : ℝ) + (certE j : ℝ) * τ ^ 2) * Real.cos (τ * (certS j : ℝ)) := by
  simp [certTerms, Fin.sum_univ_succ, certD, certE, certS, S1]
  norm_num

/-- `oddCertG τ = τ² (k(τ) − λ) − √2 log 2 τ² cos(τ log 2) + Σ_{certificate terms}` with the terms of `pTerms`. -/
theorem oddCertG_eq (τ : ℝ) (t : ℚ) :
    oddCertG τ = τ ^ 2 * (RH.Thesis.archKernel τ - (LAMq : ℝ))
      + (-(τ ^ 2 * (Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2))))
      + trigSum τ ((pTerms t).tail) := by
  have h := certTerms_sum τ
  unfold trigSum pTerms
  simp only [List.tail_cons, List.map_map]
  have hl : ((lam : ℚ) : ℝ) = ((LAMq : ℚ) : ℝ) := by unfold lam LAMq; rfl
  unfold oddCertG
  rw [hl]
  have e : (certTerms.map ((fun tm : ℚ × ℚ × ℚ × ((ℚ × ℚ) × (ℚ × ℚ)) =>
        ((tm.1 : ℝ) + (tm.2.1 : ℝ) * τ ^ 2) * Real.cos (τ * tm.2.2.1)) ∘
        fun c => (c.1, c.2.1, S1 + (c.2.2 : ℚ) / 10, (encAll t).getD c.2.2 encTop))).sum
      = (certTerms.map fun c => ((c.1 : ℝ) + (c.2.1 : ℝ) * τ ^ 2)
          * Real.cos (τ * ((S1 + (c.2.2 : ℚ) / 10 : ℚ) : ℝ))).sum := by
    congr 1
  rw [e, h]
  ring

/-! ## One piece -/

/-- **One piece.** If a piece `[a, b]` passes its check, the certificate function is positive on it. -/
theorem piece_sound (a b : ℚ) (h : checkPiece (a, b) = true) (τ : ℝ) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ b) :
    0 < oddCertG τ := by
  unfold checkPiece at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha0, hab⟩, hr⟩, hpos⟩ := h
  have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hτ0 : 0 ≤ τ := le_trans ha0' haτ
  set t : ℚ := (a + b) / 2 with ht
  set r : ℚ := (b - a) / 2 with hrdef
  set u : ℝ := τ - t with hu
  have hτu : τ = (t : ℝ) + u := by rw [hu]; ring
  have hur : |u| ≤ r := by
    rw [hu, ht, hrdef, abs_le]; push_cast; constructor <;> linarith
  have hb2 : ((t : ℝ) + u) ^ 2 ≤ (b : ℝ) ^ 2 := by rw [← hτu]; exact pow_le_pow_left₀ hτ0 hτb 2
  -- the kernel part
  have hk1 := kLow_le a
  have hk2 := kap_le a b τ ha0' haτ hτb
  have hal : ((alph a b : ℚ) : ℝ) ≤ ((kLow a : ℚ) : ℝ) - ((kap a b : ℚ) : ℝ) * (a : ℝ) ^ 2 - ((LAMq : ℚ) : ℝ) := by
    unfold alph; apply dn_le_real; push_cast; exact le_refl _
  have hK : ((alph a b : ℚ) : ℝ) * τ ^ 2 + ((kap a b : ℚ) : ℝ) * τ ^ 4
      ≤ τ ^ 2 * (RH.Thesis.archKernel τ - (LAMq : ℝ)) := by
    have e1 : ((kap a b : ℚ) : ℝ) * (τ ^ 2 - (a : ℝ) ^ 2)
        = ((kap a b : ℚ) : ℝ) * τ ^ 2 - ((kap a b : ℚ) : ℝ) * (a : ℝ) ^ 2 := by ring
    have h1 : ((alph a b : ℚ) : ℝ) + ((kap a b : ℚ) : ℝ) * τ ^ 2 ≤ RH.Thesis.archKernel τ - (LAMq : ℝ) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)
    have e2 : τ ^ 2 * (((alph a b : ℚ) : ℝ) + ((kap a b : ℚ) : ℝ) * τ ^ 2)
        = ((alph a b : ℚ) : ℝ) * τ ^ 2 + ((kap a b : ℚ) : ℝ) * τ ^ 4 := by ring
    linarith
  have hpolyK : ((alph a b : ℚ) : ℝ) * τ ^ 2 + ((kap a b : ℚ) : ℝ) * τ ^ 4
      = ∑ k ∈ Finset.range 7, ((polyK (alph a b) (kap a b) t k : ℚ) : ℝ) * u ^ k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, polyK]
    rw [hτu]
    push_cast
    ring
  -- the prime term
  have hP := prime_term_ge b τ hτ0 hτb
  -- the terms
  obtain ⟨A, hA, hS⟩ := list_bound t r b u hur hb2 hr (pTerms t) (pTerms_ok t)
  have htrig : trigSum τ (pTerms t)
      = ((0 : ℚ) + ((-RHO : ℚ) : ℝ) * τ ^ 2) * Real.cos (τ * ((LOG2M : ℚ) : ℝ)) + trigSum τ ((pTerms t).tail) := by
    unfold pTerms trigSum
    simp only [List.map_cons, List.sum_cons, List.tail_cons]
  rw [← hτu] at hS
  -- the coefficients B_k
  set B : ℕ → ℝ := fun k => ((polyK (alph a b) (kap a b) t k : ℚ) : ℝ) + A k with hB
  have hBmem : ∀ k, ((Lo a b k : ℚ) : ℝ) ≤ B k ∧ B k ≤ ((Hi a b k : ℚ) : ℝ) := by
    intro k
    unfold Lo Hi
    rw [← ht]
    simp only [Rat.cast_add, hB]
    constructor <;> linarith [(hA k).1, (hA k).2]
  have hBabs : ∀ k, |B k| ≤ ((Mk a b k : ℚ) : ℝ) := fun k => by
    have := abs_le_max_of_mem (I := (Lo a b k, Hi a b k)) (hBmem k)
    unfold Mk
    exact this
  have hpoly := poly_lb B u r (Lo a b 0) (Lo a b 2) (Mk a b 1) (Mk a b 3) (Mk a b 4) (Mk a b 5) (Mk a b 6) hur
    (hBmem 0).1 (hBabs 1) (hBmem 2).1 (hBabs 3) (hBabs 4) (hBabs 5) (hBabs 6)
  have hsumB : ∑ k ∈ Finset.range 7, B k * u ^ k
      = ∑ k ∈ Finset.range 7, ((polyK (alph a b) (kap a b) t k : ℚ) : ℝ) * u ^ k
        + ∑ k ∈ Finset.range 7, A k * u ^ k := by
    rw [← Finset.sum_add_distrib]; congr 1; ext k; rw [hB]; ring
  have hLBq : pieceLB a b = (Lo a b 0 + qmin (Mk a b 1) (Lo a b 2) r
      - (Mk a b 3 * r ^ 3 + Mk a b 4 * r ^ 4 + Mk a b 5 * r ^ 5 + Mk a b 6 * r ^ 6))
      - ((pTerms t).map (remT r b)).sum - epsP b := by
    unfold pieceLB
    rw [← ht, ← hrdef]
  have hLB : ((pieceLB a b : ℚ) : ℝ) = ((Lo a b 0 + qmin (Mk a b 1) (Lo a b 2) r
      - (Mk a b 3 * r ^ 3 + Mk a b 4 * r ^ 4 + Mk a b 5 * r ^ 5 + Mk a b 6 * r ^ 6) : ℚ) : ℝ)
      - ((((pTerms t).map (remT r b)).sum : ℚ) : ℝ) - ((epsP b : ℚ) : ℝ) := by
    rw [hLBq, Rat.cast_sub, Rat.cast_sub]
  have hpos' : (0 : ℝ) < ((pieceLB a b : ℚ) : ℝ) := by exact_mod_cast hpos
  rw [oddCertG_eq τ t]
  linarith [hK, hpolyK, hP, hS, htrig, hpoly, hsumB, hLB]

end RH.OddPrimeTwo.Check

#print axioms RH.OddPrimeTwo.Check.cosSin_mem
#print axioms RH.OddPrimeTwo.Check.rot_ok
#print axioms RH.OddPrimeTwo.Check.encList_ok
#print axioms RH.OddPrimeTwo.Check.pTerms_ok
#print axioms RH.OddPrimeTwo.Check.cos6_bound
#print axioms RH.OddPrimeTwo.Check.term_bound
#print axioms RH.OddPrimeTwo.Check.list_bound
#print axioms RH.OddPrimeTwo.Check.poly_lb
#print axioms RH.OddPrimeTwo.Check.kLow_le
#print axioms RH.OddPrimeTwo.Check.kap_le
#print axioms RH.OddPrimeTwo.Check.prime_term_ge
#print axioms RH.OddPrimeTwo.Check.oddCertG_eq
#print axioms RH.OddPrimeTwo.Check.piece_sound
