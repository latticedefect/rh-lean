-- VENDORED from intake/raw/plans_2026-11-19/heat_step/BoundGivesHeat.lean@f8547e875 (whole file, sealed as it is; source sha256 965c80e9b2bb2bf9bcb3dced34949ac7a781a33058e9ed8b7395c5db3fbbf07b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov18.RamanujanDoor
import Vendor.Whole.Nov18.Reflection
import Vendor.Whole.Nov15.FarPairingDoor
import Vendor.Whole.Nov19.HeatStep
import Vendor.Whole.Nov19.HeatRamanujan
import Definitions.Def_RH_Triangle_Companion

/-!
# The Ramanujan bound gives the heat back

On windows: the window form of the Ramanujan bound at one prime `q`, `W(T_q v) ≤ 4q · W(v)` on pole-free windows
(`RamanujanAt q`), gives Mathlib's `RiemannHypothesis` (`riemannHypothesis_of_ramanujanAt`), so every pair pays its heat at
every level (`paysHeat_of_ramanujanBound`), and the bound at the primes and at every dilation are one condition
(`dilationRamanujan_iff_ramanujanBound`). With `L = log q`, the bound on the window of two copies of one pole-free piece a
distance `S` apart bounds the second difference of their pairing `Q` along `2L`:
`Q(S + 2L) + Q(S − 2L) − 2Q(S) ≤ 2(Q(0) − Q(2L))` (`pairAt_secondDiff_le`); so `Q` grows at most like `S²`
(`pairAt_le_sq`), the one-sided bound of the sealed far-pairing door with the sign `σ = 1`.

Zero by zero: the Hecke step multiplies a window's transform at `ρ − ½` by `q^ρ + q^{1−ρ}` (`lap_heckeW`); the bound
`|q^ρ + q^{1−ρ}|² ≤ 4q` on one zero is `sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ · log q)` (`pairWithin_iff`); the prime `q`
clears the zeros with `|Re ρ − ½| ≥ 1 / log q` (`not_pairWithin_of_band`) and no single prime clears them all
(`exists_offLine_pairWithin`); RH holds exactly when every zero is within the bound at every prime (`rh_iff_pairsWithin`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.BoundGivesHeat

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree RH.OneSided RH.LevinsonReflection
open scoped ContDiff

/-! ### The bound at one prime -/

/-- The window form of the Ramanujan bound at the one prime `q`: `W(T_q v) ≤ 4q · W(v)` for every window `v` of zero pole
moment at every level `y > 1` whose Hecke image is a window of that level. The input of this door. -/
def RamanujanAt (q : ℕ) : Prop :=
  ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
    weilForm y (RH.NaturalHodge.heckeW q v) ≤ 4 * q * weilForm y v

/-- The record's Ramanujan bound holds at each prime. -/
theorem ramanujanAt_of_ramanujanBound (h : RH.Companion.RamanujanBound) {q : ℕ} (hq : q.Prime) : RamanujanAt q :=
  fun y hy v hv hTv hm => h q hq y hy v hv hTv hm

/-! ### Pairings of translates -/

/-- The pairing of a function with its translate by `d`. Proof path: the far pairing whose growth the door reads. -/
def pairAt (c : ℝ → ℝ) (d : ℝ) : ℝ := weilSB c (shift d c)

lemma shift_zero' (c : ℝ → ℝ) : shift 0 c = c := by
  funext w; simp [shift]

lemma isBump_shift_wide {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) {s M : ℝ} (hM : r + |s| ≤ M) :
    IsBump (-M) M (shift s c) :=
  (hc.shift s).mono (by have := neg_abs_le s; linarith) (by have := le_abs_self s; linarith)

lemma weilSB_shift_shift {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (s t : ℝ) :
    weilSB (shift s c) (shift t c) = pairAt c (t - s) := by
  unfold pairAt
  have h0 := abs_nonneg (t - s)
  have h1 : IsBump (-(r + |t - s|)) (r + |t - s|) c := hc.mono (by linarith) (by linarith)
  have h2 : IsBump (-(r + |t - s|)) (r + |t - s|) (shift (t - s) c) := isBump_shift_wide hc le_rfl
  rw [← weilSB_shift h1 h2 s, shift_shift, show s + (t - s) = t by ring]

lemma pairAt_neg {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (d : ℝ) : pairAt c (-d) = pairAt c d := by
  have e1 := weilSB_shift_shift hc d 0
  have e2 := weilSB_shift_shift hc 0 d
  rw [weilSB_comm, e2, zero_sub] at e1
  rw [← e1, sub_zero]

lemma weilS_shift_eq {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (s : ℝ) : weilS (shift s c) = pairAt c 0 := by
  unfold pairAt
  rw [weilS_shift hc, shift_zero', weilSB_self hc]

lemma weilS_add_eq (f g : ℝ → ℝ) : weilS (fun w => f w + g w) = weilS f + weilS g + 2 * weilSB f g := by
  unfold weilSB; ring

/-- The Weil form of two translates `c(· − s) + c(· − t)`: `2Q(0) + 2Q(t − s)`. -/
lemma weilS_two {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (s t : ℝ) :
    weilS (fun w => shift s c w + shift t c w) = 2 * pairAt c 0 + 2 * pairAt c (t - s) := by
  rw [weilS_add_eq, weilS_shift_eq hc, weilS_shift_eq hc, weilSB_shift_shift hc]; ring

/-- The pairing of two sums of two translates. -/
lemma weilSB_two_two {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (s₁ s₂ t₁ t₂ : ℝ) :
    weilSB (fun w => shift s₁ c w + shift s₂ c w) (fun w => shift t₁ c w + shift t₂ c w)
      = pairAt c (t₁ - s₁) + pairAt c (t₂ - s₁) + pairAt c (t₁ - s₂) + pairAt c (t₂ - s₂) := by
  set M := r + |s₁| + |s₂| + |t₁| + |t₂|
  have b : ∀ x : ℝ, |x| ≤ |s₁| + |s₂| + |t₁| + |t₂| → IsBump (-M) M (shift x c) := fun x hx =>
    isBump_shift_wide hc (by simp only [M]; linarith)
  have hs₁ := b s₁ (by have := abs_nonneg s₂; have := abs_nonneg t₁; have := abs_nonneg t₂; linarith)
  have hs₂ := b s₂ (by have := abs_nonneg s₁; have := abs_nonneg t₁; have := abs_nonneg t₂; linarith)
  have ht₁ := b t₁ (by have := abs_nonneg s₁; have := abs_nonneg s₂; have := abs_nonneg t₂; linarith)
  have ht₂ := b t₂ (by have := abs_nonneg s₁; have := abs_nonneg s₂; have := abs_nonneg t₁; linarith)
  rw [weilSB_add_left hs₁ hs₂ (ht₁.add ht₂), weilSB_add_right hs₁ ht₁ ht₂, weilSB_add_right hs₂ ht₁ ht₂,
    weilSB_shift_shift hc, weilSB_shift_shift hc, weilSB_shift_shift hc, weilSB_shift_shift hc]
  ring

/-- `weilS_two` with the distance named. -/
lemma weilS_two' {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (s t d : ℝ) (hd : t - s = d) :
    weilS (fun w => shift s c w + shift t c w) = 2 * pairAt c 0 + 2 * pairAt c d := by
  rw [weilS_two hc, hd]

/-- `weilSB_two_two` with the four distances named. -/
lemma weilSB_two_two' {c : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r c) (s₁ s₂ t₁ t₂ d₁ d₂ d₃ d₄ : ℝ)
    (h₁ : t₁ - s₁ = d₁) (h₂ : t₂ - s₁ = d₂) (h₃ : t₁ - s₂ = d₃) (h₄ : t₂ - s₂ = d₄) :
    weilSB (fun w => shift s₁ c w + shift s₂ c w) (fun w => shift t₁ c w + shift t₂ c w)
      = pairAt c d₁ + pairAt c d₂ + pairAt c d₃ + pairAt c d₄ := by
  rw [weilSB_two_two hc, h₁, h₂, h₃, h₄]

/-! ### Windows made of translates -/

lemma dilSym_eq_shifts (t : ℝ) (g : ℝ → ℝ) : dilSym t g = fun w => shift (-t) g w + shift t g w := by
  funext w; simp only [dilSym, shift, sub_neg_eq_add]

lemma contDiff_dilSym {t : ℝ} {g : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (dilSym t g) :=
  (hs.comp (contDiff_id.add contDiff_const)).add (hs.comp (contDiff_id.sub contDiff_const))

lemma dilSym_even {t : ℝ} {g : ℝ → ℝ} (he : ∀ w, g (-w) = g w) (w : ℝ) : dilSym t g (-w) = dilSym t g w := by
  show g (-w + t) + g (-w - t) = g (w + t) + g (w - t)
  rw [show -w + t = -(w - t) by ring, show -w - t = -(w + t) by ring, he, he, add_comm]

lemma dilSym_zero {t R : ℝ} {g : ℝ → ℝ} (hz : ∀ w, R < |w| → g w = 0) (w : ℝ) (hw : R + |t| < |w|) :
    dilSym t g w = 0 := by
  show g (w + t) + g (w - t) = 0
  have h1 := abs_sub_abs_le_abs_sub w (-t)
  have h2 := abs_sub_abs_le_abs_sub w t
  rw [abs_neg, sub_neg_eq_add] at h1
  rw [hz _ (by linarith), hz _ (by linarith), add_zero]

lemma isWindow_dilSym {y t R : ℝ} {g : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) g) (he : ∀ w, g (-w) = g w)
    (hz : ∀ w, R < |w| → g w = 0) (hR : R + |t| ≤ Real.log y / 2) : IsWindow y (dilSym t g) :=
  ⟨contDiff_dilSym hs, dilSym_even he, fun w hw => dilSym_zero hz w (by linarith)⟩

lemma poleMoment_dilSym {t α β : ℝ} {g : ℝ → ℝ} (hg : IsBump α β g) (h0 : poleMoment g = 0) :
    poleMoment (dilSym t g) = 0 := by
  have hb1 := hg.shift (-t)
  have hb2 := hg.shift t
  have key : ((poleMoment (dilSym t g) : ℝ) : ℂ) = 0 := by
    rw [dilSym_eq_shifts, ofReal_poleMoment (u := fun w => shift (-t) g w + shift t g w)
        (hb1.continuous.add hb2.continuous) (hb1.hasCompactSupport.add hb2.hasCompactSupport),
      lap_add hb1.continuous hb1.hasCompactSupport hb2.continuous hb2.hasCompactSupport, lap_shift, lap_shift,
      ← ofReal_poleMoment hg.continuous hg.hasCompactSupport, h0]
    simp
  exact_mod_cast key

/-- The centred pole-free piece `p(· + a/2)`, `p = φ″ − φ/4`. -/
def cen (a : ℝ) (φ : ℝ → ℝ) : ℝ → ℝ := shift (-(a / 2)) (polePiece φ)

lemma isBump_cen {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) : IsBump (-(a / 2)) (a / 2) (cen a φ) :=
  ((isBump_polePiece hφ).shift (-(a / 2))).mono (by linarith) (by linarith)

lemma cen_zero {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (w : ℝ) (hw : a / 2 < |w|) : cen a φ w = 0 := by
  refine (isBump_cen hφ).support w ?_
  rcases lt_abs.mp hw with h | h
  · right; exact h
  · left; linarith

lemma cen_facts {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) :
    ContDiff ℝ (⊤ : ℕ∞) (cen a φ) ∧ (∀ w, cen a φ (-w) = cen a φ w) ∧ poleMoment (cen a φ) = 0 := by
  obtain ⟨hw, hm⟩ := isWindow_centred (S := a + 1) hφ ha hsym (by linarith)
  exact ⟨hw.smooth, hw.even, hm⟩

/-- **The bound at one prime bounds the second difference of the far pairing.** For a piece `φ` on `[0, a]` with
`φ(a − w) = φ(w)`, its centred pole-free piece `c`, the prime `q`, `L = log q` and every `S`:
`Q(S + 2L) + Q(S − 2L) − 2Q(S) ≤ 2(Q(0) − Q(2L))`, `Q(d)` the pairing of `c` with its translate by `d`. The bound is
applied to the window `c(· + S/2) + c(· − S/2)`, whose Hecke image is four translates of `c`. -/
theorem pairAt_secondDiff_le {q : ℕ} (hq : q.Prime) (h : RamanujanAt q) {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) (S : ℝ) :
    pairAt (cen a φ) (S + 2 * Real.log q) + pairAt (cen a φ) (S - 2 * Real.log q) - 2 * pairAt (cen a φ) S
      ≤ 2 * (pairAt (cen a φ) 0 - pairAt (cen a φ) (2 * Real.log q)) := by
  set L := Real.log q with hLdef
  set c := cen a φ with hcdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hcb := isBump_cen hφ
  obtain ⟨hcs, hce, hcm⟩ := cen_facts hφ ha hsym
  set h' := S / 2 with hh'
  set y := Real.exp (2 * (a / 2 + |h'| + L) + 2) with hy
  have hy1 : 1 < y := by
    rw [hy, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  have hy0 : 0 < y := by linarith
  have hly : Real.log y / 2 = a / 2 + |h'| + L + 1 := by rw [hy, Real.log_exp]; ring
  have hv : IsWindow y (dilSym h' c) := isWindow_dilSym hcs hce (cen_zero hφ) (by rw [hly]; linarith)
  have hT' : IsWindow y (dilSym L (dilSym h' c)) :=
    isWindow_dilSym (contDiff_dilSym hcs) (dilSym_even hce) (dilSym_zero (cen_zero hφ))
      (by rw [hly, abs_of_pos hL]; linarith)
  have hT : IsWindow y (RH.NaturalHodge.heckeW q (dilSym h' c)) := by
    rw [heckeW_eq_smul_dilSym]; exact RH.Plans.FillM3M7.isWindow_smul _ hT'
  have hm : poleMoment (dilSym h' c) = 0 := poleMoment_dilSym hcb hcm
  have hR := h y hy1 _ hv hT hm
  rw [heckeW_eq_smul_dilSym, RH.Plans.FillM3M7.weilForm_smul, Real.sq_sqrt hq0.le,
    ← weilS_eq_weilForm hy0 hT', ← weilS_eq_weilForm hy0 hv] at hR
  have hR' : weilS (dilSym L (dilSym h' c)) ≤ 4 * weilS (dilSym h' c) := by
    by_contra hne
    nlinarith [mul_lt_mul_of_pos_left (not_le.mp hne) hq0]
  have e2 : dilSym h' c = fun w => shift (-h') c w + shift h' c w := dilSym_eq_shifts h' c
  have e4 : dilSym L (dilSym h' c) = fun w => (shift (-(L + h')) c w + shift (h' - L) c w)
      + (shift (L - h') c w + shift (L + h') c w) := by
    funext w
    simp only [dilSym, shift]
    congr 1 <;> congr 1 <;> (congr 1; ring)
  have w2 : weilS (dilSym h' c) = 2 * pairAt c 0 + 2 * pairAt c S := by
    rw [e2]; exact weilS_two' hcb _ _ _ (by rw [hh']; ring)
  have w4 : weilS (dilSym L (dilSym h' c)) = (2 * pairAt c 0 + 2 * pairAt c S) + (2 * pairAt c 0 + 2 * pairAt c S)
      + 2 * (pairAt c (2 * L) + pairAt c (S + 2 * L) + pairAt c (-(S - 2 * L)) + pairAt c (2 * L)) := by
    rw [e4, weilS_add_eq (fun w => shift (-(L + h')) c w + shift (h' - L) c w)
        (fun w => shift (L - h') c w + shift (L + h') c w),
      weilS_two' hcb _ _ S (by rw [hh']; ring), weilS_two' hcb _ _ S (by rw [hh']; ring),
      weilSB_two_two' hcb _ _ _ _ (2 * L) (S + 2 * L) (-(S - 2 * L)) (2 * L) (by rw [hh']; ring)
        (by rw [hh']; ring) (by rw [hh']; ring) (by rw [hh']; ring)]
  rw [w2, w4, pairAt_neg hcb] at hR'
  linarith

/-! ### Growth -/

/-- A second difference bounded by `D ≥ 0` keeps a sequence below a quadratic. -/
lemma seq_le_quadratic {e : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (h : ∀ k, e (k + 2) + e k - 2 * e (k + 1) ≤ D) (n : ℕ) :
    e n ≤ e 0 + n * (e 1 - e 0) + (n : ℝ) ^ 2 * D := by
  have hd : ∀ n : ℕ, e (n + 1) - e n ≤ (e 1 - e 0) + n * D := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h n
      push_cast
      linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have := hd n
    push_cast
    nlinarith [hD, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `|ψ(t) − t| ≤ t² + t`, `ψ(t) = Σ_{k ≤ t} Λ(k)`. -/
lemma abs_errP_le {t : ℝ} (ht : 0 ≤ t) : |errP t| ≤ t ^ 2 + t := by
  unfold errP
  set Ssum := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℝ) with hS
  have h0 : 0 ≤ Ssum := Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  have h1 : Ssum ≤ (Finset.Icc 1 ⌊t⌋₊).card • t := by
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    have hk' := (Finset.mem_Icc.mp hk).2
    have hkt : (k : ℝ) ≤ t := le_trans (by exact_mod_cast hk') (Nat.floor_le ht)
    exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_self (Nat.cast_nonneg k)).trans hkt)
  rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at h1
  have h2 : (⌊t⌋₊ : ℝ) * t ≤ t * t := mul_le_mul_of_nonneg_right (Nat.floor_le ht) ht
  rw [abs_le]
  constructor <;> nlinarith

/-- On a compact range of dilations the dilation average of `ψ(x) − x` is bounded. -/
lemma dilAvgP_bounded {k : ℝ → ℝ} (hk : Continuous k) {w : ℝ} (hw : 1 ≤ w) {X : ℝ} (hX : 1 ≤ X) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → x ≤ X → |dilAvgP k w x| ≤ K := by
  obtain ⟨Mk, hMk⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := w)).exists_bound_of_continuousOn hk.continuousOn
  have hMk0 : 0 ≤ Mk := le_trans (norm_nonneg _) (hMk 1 ⟨le_rfl, hw⟩)
  set B := (X * w) ^ 2 + X * w
  refine ⟨B * Mk * |w - 1|, fun x hx1 hxX => ?_⟩
  unfold dilAvgP
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  rw [Set.uIoc_of_le hw] at hu
  have hu1 : 1 ≤ u := hu.1.le
  have hxu0 : 0 ≤ x * u := by positivity
  have hxu : x * u ≤ X * w := mul_le_mul hxX hu.2 (by linarith) (by linarith)
  have he : |errP (x * u)| ≤ B := by
    refine (abs_errP_le hxu0).trans ?_
    have : (x * u) ^ 2 ≤ (X * w) ^ 2 := pow_le_pow_left₀ hxu0 hxu 2
    simp only [B]; linarith
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul he (hMk u ⟨hu1, hu.2⟩) (norm_nonneg _) (le_trans (abs_nonneg _) he)

lemma pairAt_cen {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) (S : ℝ) :
    pairAt (cen a φ) S = weilSB (polePiece φ) (shift S (polePiece φ)) := by
  have hp := isBump_polePiece hφ
  have hM := abs_nonneg S
  have h1 : IsBump (-(a + |S|)) (a + |S|) (polePiece φ) := hp.mono (by linarith) (by linarith)
  have h2 : IsBump (-(a + |S|)) (a + |S|) (shift S (polePiece φ)) :=
    (hp.shift S).mono (by have := neg_abs_le S; linarith) (by have := le_abs_self S; linarith)
  unfold pairAt cen
  rw [← weilSB_shift h1 h2 (-(a / 2)), shift_shift, shift_shift, add_comm]

/-- The far pairing of the pole-free piece is bounded on a compact range of distances. -/
lemma pairAt_bounded {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) {X : ℝ} (hX : 1 ≤ X) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → x ≤ X → |pairAt (cen a φ) (Real.log x + (a + 1 / 8))| ≤ K := by
  have hp := isBump_polePiece hφ
  have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
  have hXc : Continuous (crossCorr (polePiece φ) (polePiece φ)) :=
    continuous_crossCorr hp.continuous hp.hasCompactSupport hv1 hp.hasCompactSupport
  have hX'c : Continuous (crossCorr (polePiece φ) (deriv (polePiece φ))) :=
    continuous_crossCorr_deriv hp.continuous hp.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
      hp.hasCompactSupport
  have hcs : HasCompactSupport (crossCorr (polePiece φ) (polePiece φ)) :=
    HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) (fun r hr => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr
      · exact crossCorr_zero_left hp hp hr
      · exact crossCorr_zero_right hp hp hr)
  obtain ⟨Mx, hMx⟩ := hXc.bounded_above_of_compact_support hcs
  have hM : ∀ r : ℝ, |crossCorr (polePiece φ) (polePiece φ) r| ≤ Mx := fun r => by simpa using hMx r
  have hw : 1 ≤ Real.exp (a + a + 2 * (1 / 8)) := Real.one_le_exp (by positivity)
  obtain ⟨K, hK⟩ := dilAvgP_bounded (continuous_kap hXc hX'c (a + 1 / 8)) hw hX
  refine ⟨K + Mx / (1 - Real.exp (-(1 / 8))) * (a + a + 3 * (1 / 8) / 2), fun x hx1 hxX => ?_⟩
  rw [pairAt_cen hφ ha, weilSB_far_eq hp hp ha ha (by norm_num : (0 : ℝ) < 1 / 8) hx1]
  have hτ := abs_tau_le (by norm_num : (0 : ℝ) < 1 / 8) (by linarith : 0 ≤ a + a) hM hx1 (Real.log x + (a + 1 / 8))
  have hx0 : (0 : ℝ) < x := by linarith
  have hr1 : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hr0 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hx0 _).le
  have hD := hK x hx1 hxX
  have hA : |x ^ (-(1 / 2 : ℝ)) * dilAvgP (kap (crossCorr (polePiece φ) (polePiece φ))
      (crossCorr (polePiece φ) (deriv (polePiece φ))) (a + 1 / 8)) (Real.exp (a + a + 2 * (1 / 8))) x| ≤ K := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc _ ≤ 1 * |dilAvgP (kap (crossCorr (polePiece φ) (polePiece φ))
        (crossCorr (polePiece φ) (deriv (polePiece φ))) (a + 1 / 8)) (Real.exp (a + a + 2 * (1 / 8))) x| :=
          mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ ≤ K := by rw [one_mul]; exact hD
  exact (abs_sub _ _).trans (add_le_add hA hτ)

/-- **The far pairing grows at most quadratically in the distance.** Under the bound at the prime `q`, with
`L₂ = 2 log q`: `Q(log x + a + 1/8) ≤ A (log x / L₂ + 1)²` for every `x ≥ 1`. -/
theorem pairAt_le_sq {q : ℕ} (hq : q.Prime) (h : RamanujanAt q) {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) :
    ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x →
      pairAt (cen a φ) (Real.log x + (a + 1 / 8)) ≤ A * (Real.log x / (2 * Real.log q) + 1) ^ 2 := by
  set Q := pairAt (cen a φ) with hQ
  set L2 := 2 * Real.log q with hL2
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hL2p : 0 < L2 := by rw [hL2]; linarith
  set S0 := a + 1 / 8 with hS0
  set D' := max (2 * (Q 0 - Q L2)) 0 with hD'
  have hD'0 : 0 ≤ D' := le_max_right _ _
  obtain ⟨K, hK⟩ := pairAt_bounded hφ ha (X := Real.exp (2 * L2)) (Real.one_le_exp (by positivity))
  have hKu : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * L2 → |Q (u + S0)| ≤ K := fun u hu0 hu1 => by
    have := hK (Real.exp u) (Real.one_le_exp hu0) (Real.exp_le_exp.mpr hu1)
    rwa [Real.log_exp] at this
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hKu 0 le_rfl (by positivity))
  refine ⟨3 * K + D', fun x hx => ?_⟩
  set t := Real.log x with ht
  have ht0 : 0 ≤ t := Real.log_nonneg hx
  set n := ⌊t / L2⌋₊ with hn
  have hn1 : (n : ℝ) ≤ t / L2 := Nat.floor_le (div_nonneg ht0 hL2p.le)
  have hn2 : t / L2 < n + 1 := Nat.lt_floor_add_one _
  have hnL : (n : ℝ) * L2 ≤ t := by rwa [le_div_iff₀ hL2p] at hn1
  have hnL' : t < ((n : ℝ) + 1) * L2 := by rwa [div_lt_iff₀ hL2p] at hn2
  set S1 := t + S0 - n * L2 with hS1
  set e : ℕ → ℝ := fun k => Q (S1 + (k : ℝ) * L2) with he
  have hrec : ∀ k, e (k + 2) + e k - 2 * e (k + 1) ≤ D' := by
    intro k
    have h2 := pairAt_secondDiff_le hq h hφ ha hsym (S1 + ((k : ℝ) + 1) * L2)
    simp only [he]
    rw [show S1 + ((k + 2 : ℕ) : ℝ) * L2 = S1 + ((k : ℝ) + 1) * L2 + 2 * Real.log q by push_cast; rw [hL2]; ring,
      show S1 + (k : ℝ) * L2 = S1 + ((k : ℝ) + 1) * L2 - 2 * Real.log q by rw [hL2]; ring,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    exact h2.trans (by rw [← hL2]; exact le_max_left _ _)
  have hq2 := seq_le_quadratic hD'0 hrec n
  have he0 : |e 0| ≤ K := by
    simp only [he, Nat.cast_zero, zero_mul, add_zero]
    have := hKu (t - n * L2) (by linarith) (by nlinarith)
    rwa [show t - n * L2 + S0 = S1 by rw [hS1]; ring] at this
  have he1 : |e 1| ≤ K := by
    simp only [he, Nat.cast_one, one_mul]
    have := hKu (t - n * L2 + L2) (by linarith) (by nlinarith)
    rwa [show t - n * L2 + L2 + S0 = S1 + L2 by rw [hS1]; ring] at this
  have hen : e n = Q (t + S0) := by
    simp only [he]; congr 1; rw [hS1]; ring
  rw [← hen]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : e 1 - e 0 ≤ 2 * K := by
    have := (abs_le.mp he0).1; have := (abs_le.mp he1).2; linarith
  have hb1 : e n ≤ K + n * (2 * K) + (n : ℝ) ^ 2 * D' := by
    have := (abs_le.mp he0).2
    nlinarith [mul_le_mul_of_nonneg_left hd hn0]
  have hb2 : K + n * (2 * K) + (n : ℝ) ^ 2 * D' ≤ (3 * K + D') * ((n : ℝ) + 1) ^ 2 := by
    nlinarith [mul_nonneg hK0 (sq_nonneg (n : ℝ)), mul_nonneg hD'0 hn0, mul_nonneg hK0 hn0]
  have hb3 : ((n : ℝ) + 1) ^ 2 ≤ (t / L2 + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc e n ≤ (3 * K + D') * ((n : ℝ) + 1) ^ 2 := hb1.trans hb2
    _ ≤ (3 * K + D') * (t / L2 + 1) ^ 2 := mul_le_mul_of_nonneg_left hb3 (by positivity)

/-- **The one-sided bound of the far-pairing door.** Under the bound at the prime `q`, for every `e > 0` there is `C`
with `Q(log x + a + 1/8) ≤ C x^e` for every `x ≥ 1`. -/
theorem pairAt_le_rpow {q : ℕ} (hq : q.Prime) (h : RamanujanAt q) {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → pairAt (cen a φ) (Real.log x + (a + 1 / 8)) ≤ C * x ^ e := by
  obtain ⟨A, hA⟩ := pairAt_le_sq hq h hφ ha hsym
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set L2 := 2 * Real.log q with hL2
  have hL2p : 0 < L2 := by rw [hL2]; linarith
  set B := 2 / (e * L2) + 1 with hB
  refine ⟨max A 0 * B ^ 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hr1 : 1 ≤ x ^ (e / 2) := Real.one_le_rpow hx (by positivity)
  have hlog : Real.log x ≤ x ^ (e / 2) / (e / 2) := Real.log_le_rpow_div hx0.le (by positivity)
  have h1 : Real.log x / L2 + 1 ≤ B * x ^ (e / 2) := by
    have : Real.log x / L2 ≤ 2 / (e * L2) * x ^ (e / 2) := by
      rw [div_le_iff₀ hL2p]
      calc Real.log x ≤ x ^ (e / 2) / (e / 2) := hlog
        _ = 2 / (e * L2) * x ^ (e / 2) * L2 := by field_simp
    rw [hB]; nlinarith
  have hsq : (x ^ (e / 2)) ^ 2 = x ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h2 : (Real.log x / L2 + 1) ^ 2 ≤ B ^ 2 * x ^ e := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  calc pairAt (cen a φ) (Real.log x + (a + 1 / 8)) ≤ A * (Real.log x / L2 + 1) ^ 2 := hA x hx
    _ ≤ max A 0 * (Real.log x / L2 + 1) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max A 0 * (B ^ 2 * x ^ e) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = max A 0 * B ^ 2 * x ^ e := by ring

/-! ### The door -/

/-- **The bound at one prime gives zero-freeness right of the critical line.** If the window form of the Ramanujan bound
holds at the prime `q`, then `ζ(s) ≠ 0` for every `s` with `Re s > ½`. Proof path: the far-pairing door with the sign
`σ = 1` on a pole-free piece that is its own mirror image, its one-sided bound from `pairAt_le_rpow`. -/
theorem zeta_ne_zero_of_ramanujanAt {q : ℕ} (hq : q.Prime) (h : RamanujanAt q) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]
    exact riemannZeta_one_ne_zero
  have hden : 0 < |s.im| + 1 := by positivity
  have ha : 0 < min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := ⟨_, rfl⟩
  rw [← haeq] at ha
  have ha8 : a ≤ 1 / 8 := haeq ▸ min_le_left _ _
  have ha1 : a ≤ 1 / (|s.im| + 1) := haeq ▸ min_le_right _ _
  have haim : a * |s.im| ≤ 1 := by
    have h1 : a * |s.im| ≤ 1 / (|s.im| + 1) * |s.im| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 : 1 / (|s.im| + 1) * |s.im| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
      linarith
    linarith
  obtain ⟨φ, hφ, hnn, hmid0, hsym⟩ := exists_symm_nonneg_bump ha
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have he : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  obtain ⟨C, hC⟩ := pairAt_le_rpow hq h hφ ha hsym he
  refine zeta_ne_zero_of_oneSided_far hr hp ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen 1 (Or.inl rfl)
    ((s.re - 1 / 2) / 2) he ⟨C, 1, fun x hx => ?_⟩ s (by linarith) ?_
  · rw [one_mul, show (fun w => polePiece φ (a - w)) = polePiece φ from funext (polePiece_symm hsym),
      ← pairAt_cen hφ ha]
    exact hC x hx
  · have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
    have hXc : Continuous (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) :=
      continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    have hX'c : Continuous (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) :=
      continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
        hp.hasCompactSupport
    have hX : ∀ r, HasDerivAt (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
        (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) r) r :=
      hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    rw [dilMult_kap_eq hXc hX'c hX (a + 1 / 8) (by linarith) (crossCorr_zero_left hr hp (by linarith))
        (crossCorr_zero_right hr hp (by linarith)) s,
      integral_cexp_shift_eq_lap (X := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) (c := a + 1 / 8)
        (L := a + a + 2 * (1 / 8)) (fun r hr' => crossCorr_zero_left hr hp (by linarith))
        (fun r hr' => crossCorr_zero_right hr hp (by linarith)) (s - 1 / 2),
      lap_crossCorr hr hp, lap_reflect, neg_neg, lap_polePiece hφ]
    have hq' : (s - 1 / 2) ^ 2 - 1 / 4 ≠ 0 := by
      have e : (s - 1 / 2) ^ 2 - 1 / 4 = s * (s - 1) := by ring
      rw [e]
      exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have him : (s - 1 / 2).im = s.im := by simp
    have hlap : lap φ (s - 1 / 2) ≠ 0 := lap_ne_zero hφ hnn hmid0 (s - 1 / 2) (by rw [him]; exact haim)
    exact mul_ne_zero (neg_ne_zero.mpr hs0) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hq' hlap)) (mul_ne_zero hq' hlap)))

/-- **Door: the Ramanujan bound at one prime gives the Riemann hypothesis.** If `W(T_q v) ≤ 4q · W(v)` on every
pole-free window at one prime `q`, Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_ramanujanAt {q : ℕ} (hq : q.Prime) (h : RamanujanAt q) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => zeta_ne_zero_of_ramanujanAt hq h s hs)

/-- Under the Riemann hypothesis the bound holds at every prime. -/
theorem ramanujanAt_of_rh (hRH : _root_.RiemannHypothesis) {q : ℕ} (hq : q.Prime) : RamanujanAt q :=
  ramanujanAt_of_ramanujanBound (RH.HeatRamanujan.ramanujanBound_of_rh hRH) hq

/-- Mathlib's `RiemannHypothesis` holds exactly when the window form of the Ramanujan bound holds at the prime `q`. -/
theorem rh_iff_ramanujanAt {q : ℕ} (hq : q.Prime) : _root_.RiemannHypothesis ↔ RamanujanAt q :=
  ⟨fun hRH => ramanujanAt_of_rh hRH hq, riemannHypothesis_of_ramanujanAt hq⟩

/-- **Door: the record's Ramanujan bound gives the Riemann hypothesis** (its prime `2` alone). -/
theorem riemannHypothesis_of_ramanujanBound (h : RH.Companion.RamanujanBound) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_ramanujanAt Nat.prime_two (ramanujanAt_of_ramanujanBound h Nat.prime_two)

/-- Mathlib's `RiemannHypothesis` holds exactly when the record's Ramanujan bound holds. -/
theorem rh_iff_ramanujanBound : _root_.RiemannHypothesis ↔ RH.Companion.RamanujanBound :=
  ⟨RH.HeatRamanujan.ramanujanBound_of_rh, riemannHypothesis_of_ramanujanBound⟩

/-- **The bound gives the heat back.** The record's Ramanujan bound gives that at every level every zero pair off the
line pays its heat with its own cold. -/
theorem paysHeat_of_ramanujanBound (h : RH.Companion.RamanujanBound) (x : ℝ) : RH.HeatStep.PaysHeatAt x :=
  RH.HeatStep.paysHeat_of_rh (riemannHypothesis_of_ramanujanBound h) x

/-- The heat paid at every level `n ≥ 4` and the record's Ramanujan bound are the same condition. -/
theorem paysHeat_iff_ramanujanBound :
    (∀ n : ℕ, 4 ≤ n → RH.HeatStep.PaysHeatAt n) ↔ RH.Companion.RamanujanBound :=
  ⟨RH.HeatRamanujan.ramanujanBound_of_paysHeat, fun h n _ => paysHeat_of_ramanujanBound h n⟩

/-- **The join with the dilation door.** The Ramanujan bound at every dilation and at the primes are the same
condition. -/
theorem dilationRamanujan_iff_ramanujanBound : DilationRamanujan ↔ RH.Companion.RamanujanBound :=
  ⟨fun h => RH.HeatRamanujan.ramanujanBound_of_rh (riemannHypothesis_of_dilationRamanujan h),
    fun h => dilationRamanujan_of_riemannHypothesis (riemannHypothesis_of_ramanujanBound h)⟩

/-- The Ramanujan bound at every dilation and at the one prime `q` are the same condition. -/
theorem dilationRamanujan_iff_ramanujanAt {q : ℕ} (hq : q.Prime) : DilationRamanujan ↔ RamanujanAt q :=
  ⟨fun h => ramanujanAt_of_rh (riemannHypothesis_of_dilationRamanujan h) hq,
    fun h => dilationRamanujan_of_riemannHypothesis (riemannHypothesis_of_ramanujanAt hq h)⟩

/-! ### Zero by zero: the Hecke eigenvalue of a zero -/

/-- The Hecke eigenvalue of the zero `ρ` at the prime `q`: `q^ρ + q^{1−ρ}`. Proof path: the zero-level door; the factor
by which the Hecke step multiplies a window's transform at `ρ` (`lap_heckeW`). -/
def heckePair (q : ℕ) (ρ : ℂ) : ℂ := (q : ℂ) ^ ρ + (q : ℂ) ^ (1 - ρ)

lemma cpow_nat_eq_exp {q : ℕ} (hq : 0 < q) (z : ℂ) : (q : ℂ) ^ z = Complex.exp (z * (Real.log q : ℝ)) := by
  have e : (q : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log (Nat.cast_nonneg q), mul_comm]

/-- **The Hecke step on a zero.** For a piece `g`, the transform of `T_q g` at `ρ − ½` is `q^ρ + q^{1−ρ}` times that
of `g`: on each zero the window's Hecke operator is the pair. -/
theorem lap_heckeW {α β : ℝ} {g : ℝ → ℝ} (hg : IsBump α β g) {q : ℕ} (hq : 0 < q) (ρ : ℂ) :
    lap (RH.NaturalHodge.heckeW q g) (ρ - 1 / 2) = heckePair q ρ * lap g (ρ - 1 / 2) := by
  have hb1 := hg.shift (-Real.log q)
  have hb2 := hg.shift (Real.log q)
  have e : RH.NaturalHodge.heckeW q g
      = fun w => Real.sqrt q * (shift (-Real.log q) g w + shift (Real.log q) g w) := by
    funext w; simp only [RH.NaturalHodge.heckeW, shift, sub_neg_eq_add]
  rw [e, lap_const_mul, lap_add hb1.continuous hb1.hasCompactSupport hb2.continuous hb2.hasCompactSupport, lap_shift,
    lap_shift]
  unfold heckePair
  rw [cpow_nat_eq_exp hq, cpow_nat_eq_exp hq]
  have hs : ((Real.sqrt q : ℝ) : ℂ) = Complex.exp ((Real.log q : ℝ) / 2) := by
    rw [show ((Real.log q : ℝ) : ℂ) / 2 = ((Real.log q / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast hq)]
    ring_nf
  have h1 : Complex.exp ((Real.log q : ℝ) / 2) * Complex.exp (((-Real.log q : ℝ) : ℂ) * (ρ - 1 / 2))
      = Complex.exp ((1 - ρ) * (Real.log q : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp ((Real.log q : ℝ) / 2) * Complex.exp (((Real.log q : ℝ) : ℂ) * (ρ - 1 / 2))
      = Complex.exp (ρ * (Real.log q : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hs]
  linear_combination (lap g (ρ - 1 / 2)) * h1 + (lap g (ρ - 1 / 2)) * h2

/-- `|q^ρ + q^{1−ρ}|² = 4q (sinh²((Re ρ − ½) log q) + cos²(Im ρ · log q))`. -/
lemma normSq_heckePair {q : ℕ} (hq : 0 < q) (ρ : ℂ) :
    Complex.normSq (heckePair q ρ)
      = 4 * q * (Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 + Real.cos (ρ.im * Real.log q) ^ 2) := by
  unfold heckePair
  rw [cpow_nat_eq_exp hq, cpow_nat_eq_exp hq, Complex.normSq_apply]
  set L := Real.log q with hL
  simp only [Complex.add_re, Complex.add_im, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, mul_zero,
    sub_zero, zero_sub, neg_mul]
  simp only [zero_add, Real.cos_neg, Real.sin_neg]
  set E := Real.exp (L / 2)
  set P := Real.exp ((ρ.re - 1 / 2) * L)
  set M := Real.exp (-((ρ.re - 1 / 2) * L))
  have hA : Real.exp (ρ.re * L) = E * P := by rw [← Real.exp_add]; congr 1; ring
  have hB : Real.exp ((1 - ρ.re) * L) = E * M := by rw [← Real.exp_add]; congr 1; ring
  have hE : E ^ 2 = q := by
    rw [sq, ← Real.exp_add, show L / 2 + L / 2 = L by ring, hL, Real.exp_log (by exact_mod_cast hq)]
  have hPM : P * M = 1 := by rw [← Real.exp_add]; simp
  have hcs := Real.sin_sq_add_cos_sq (ρ.im * L)
  rw [hA, hB, Real.sinh_eq]
  linear_combination ((P + M) ^ 2 * Real.cos (ρ.im * L) ^ 2 + (P - M) ^ 2 * Real.sin (ρ.im * L) ^ 2) * hE
    + q * (P - M) ^ 2 * hcs + 4 * q * Real.cos (ρ.im * L) ^ 2 * hPM

/-- The zero `ρ` within the Ramanujan bound at the prime `q`: `|q^ρ + q^{1−ρ}|² ≤ 4q`. -/
def PairWithin (q : ℕ) (ρ : ℂ) : Prop := Complex.normSq (heckePair q ρ) ≤ 4 * q

/-- **The bound on one zero is heat against rotation.** `|q^ρ + q^{1−ρ}|² ≤ 4q` exactly when
`sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ · log q)`: the pair's heat at the step `log q` is paid by its turn. -/
theorem pairWithin_iff {q : ℕ} (hq : 0 < q) (ρ : ℂ) :
    PairWithin q ρ ↔ Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 ≤ Real.sin (ρ.im * Real.log q) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hcs := Real.sin_sq_add_cos_sq (ρ.im * Real.log q)
  unfold PairWithin
  rw [normSq_heckePair hq]
  constructor
  · intro h
    have : Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 + Real.cos (ρ.im * Real.log q) ^ 2 ≤ 1 := by
      by_contra hne
      nlinarith [not_le.mp hne]
    linarith
  · intro h
    nlinarith

/-- A zero on the line is within the bound at every prime. -/
theorem pairWithin_onLine {q : ℕ} (hq : 0 < q) {ρ : ℂ} (hρ : ρ.re = 1 / 2) : PairWithin q ρ := by
  rw [pairWithin_iff hq, hρ, sub_self, zero_mul, Real.sinh_zero, zero_pow two_ne_zero]
  exact sq_nonneg _

/-- **Each prime clears a band.** A zero with `|Re ρ − ½| · log q ≥ 1` is not within the bound at `q`. -/
theorem not_pairWithin_of_band {q : ℕ} (hq : 1 < q) {ρ : ℂ} (h : 1 ≤ |ρ.re - 1 / 2| * Real.log q) :
    ¬ PairWithin q ρ := by
  have hq0 : 0 < q := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  rw [pairWithin_iff hq0]
  intro hle
  set x := (ρ.re - 1 / 2) * Real.log q
  have hx : 1 ≤ |x| := by rw [abs_mul, abs_of_pos hL]; exact h
  have h1 : |x| < Real.sinh |x| := Real.self_lt_sinh_iff.mpr (by linarith)
  have h2 : Real.sinh x ^ 2 = Real.sinh |x| ^ 2 := by rw [← Real.abs_sinh, sq_abs]
  have h3 : Real.sin (ρ.im * Real.log q) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  nlinarith

/-- Within the bound at `q`, a zero lies within `1 / log q` of the line. -/
theorem band_of_pairWithin {q : ℕ} (hq : 1 < q) {ρ : ℂ} (h : PairWithin q ρ) :
    |ρ.re - 1 / 2| < 1 / Real.log q := by
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  by_contra hne
  rw [not_lt, div_le_iff₀ hL] at hne
  exact not_pairWithin_of_band hq hne h

/-- **No single prime decides.** At every `q > 1` there is a point off the line within the bound at `q`:
`Re ρ = ½ + arsinh 1 / log q`, `Im ρ = π / (2 log q)`. -/
theorem exists_offLine_pairWithin {q : ℕ} (hq : 1 < q) : ∃ ρ : ℂ, ρ.re ≠ 1 / 2 ∧ PairWithin q ρ := by
  have hq0 : 0 < q := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  refine ⟨⟨1 / 2 + Real.arsinh 1 / Real.log q, Real.pi / (2 * Real.log q)⟩, ?_, ?_⟩
  · show 1 / 2 + Real.arsinh 1 / Real.log q ≠ 1 / 2
    have : 0 < Real.arsinh 1 / Real.log q := div_pos (Real.arsinh_pos_iff.mpr one_pos) hL
    linarith
  · rw [pairWithin_iff hq0]
    show Real.sinh ((1 / 2 + Real.arsinh 1 / Real.log q - 1 / 2) * Real.log q) ^ 2
      ≤ Real.sin (Real.pi / (2 * Real.log q) * Real.log q) ^ 2
    rw [show (1 / 2 + Real.arsinh 1 / Real.log q - 1 / 2) * Real.log q = Real.arsinh 1 by field_simp; ring,
      show Real.pi / (2 * Real.log q) * Real.log q = Real.pi / 2 by field_simp, Real.sinh_arsinh, Real.sin_pi_div_two]

/-- **The zero-level door.** Mathlib's `RiemannHypothesis` holds exactly when every zero of `ξ` has its Hecke
eigenvalue within the Ramanujan bound at every prime, `|p^ρ + p^{1−ρ}|² ≤ 4p`. The prime `p` clears the zeros with
`|Re ρ − ½| ≥ 1 / log p` (`not_pairWithin_of_band`); no single prime clears them all (`exists_offLine_pairWithin`). -/
theorem rh_iff_pairsWithin : _root_.RiemannHypothesis ↔
    ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime → PairWithin p u.val := by
  constructor
  · intro hRH u p hp
    obtain ⟨hz, h0, h1⟩ := (RH.Thesis.Xi.xi_zero_iff u.val).1 u.property
    have hre : u.val.re = 1 / 2 := by
      refine hRH u.val hz ?_ ?_
      · rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · rintro h'
        rw [h'] at h1; norm_num at h1
    exact pairWithin_onLine hp.pos hre
  · intro h
    apply RH.riemann_hypothesis_of_zeta_ne_zero
    intro s hs hz
    have hs1 : s.re < 1 := by
      by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
    have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).2 ⟨hz, by linarith, hs1⟩
    set δ := s.re - 1 / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes ⌈Real.exp (1 / δ)⌉₊
    have hpe : Real.exp (1 / δ) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hNp)
    have hlog : 1 / δ ≤ Real.log p := by
      rw [← Real.log_exp (1 / δ)]; exact Real.log_le_log (Real.exp_pos _) hpe
    have hband : 1 ≤ |s.re - 1 / 2| * Real.log p := by
      rw [← hδ, abs_of_pos hδ0]
      calc (1 : ℝ) = δ * (1 / δ) := by field_simp
        _ ≤ δ * Real.log p := mul_le_mul_of_nonneg_left hlog hδ0.le
    exact not_pairWithin_of_band hp.one_lt hband (h ⟨s, hxi⟩ p hp)

end RH.BoundGivesHeat

#print axioms RH.BoundGivesHeat.pairAt_secondDiff_le
#print axioms RH.BoundGivesHeat.pairAt_le_sq
#print axioms RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt
#print axioms RH.BoundGivesHeat.rh_iff_ramanujanAt
#print axioms RH.BoundGivesHeat.riemannHypothesis_of_ramanujanBound
#print axioms RH.BoundGivesHeat.paysHeat_of_ramanujanBound
#print axioms RH.BoundGivesHeat.paysHeat_iff_ramanujanBound
#print axioms RH.BoundGivesHeat.dilationRamanujan_iff_ramanujanBound
#print axioms RH.BoundGivesHeat.lap_heckeW
#print axioms RH.BoundGivesHeat.pairWithin_iff
#print axioms RH.BoundGivesHeat.not_pairWithin_of_band
#print axioms RH.BoundGivesHeat.exists_offLine_pairWithin
#print axioms RH.BoundGivesHeat.rh_iff_pairsWithin
