-- MOVED from intake/raw/plans_2026-11-20/chessboard_rungs/ThermalChessboard.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov20.ChessboardRungs.ChessboardRungs
import Definitions.Def_RH_DoorsMisc_Counting
import Theorems.Thm_RH_Thesis_Throat_throat_posDef
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_EisChain_isWindow_mono
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# ThermalChessboard: which thermal positivity a chessboard can use, and the rungs `3 · 2^k`

Tom, 2026-11-21: "thermo is always positive". The thermal kernel `thermal h u = (cosh u)^(-2h)` is a positive-definite
*translation* kernel (sealed `throat_posDef` at `h = 1/4`), and a positive-definite form gives a Cauchy–Schwarz
inequality at every level. A chessboard estimate needs the Schwarz inequality across a wall, i.e. positivity of the
*reflected* kernel `K(u + v)` on a half line; that fails for the thermal kernel at every `h > 0` (§1). §2 states the
chessboard with the cross-wall pairing given by a Gram representation (any inner product, or the thermal Gram form on a
finite configuration), and computes what it gives on one coin: Cauchy–Schwarz again. §3 is the door on Tom's rungs: Weil
positivity at the levels `3 · 2^(k+1)` (6, 12, 24, 48, …) is Weil positivity at every level, so it gives
`RiemannHypothesis`; and the doubling carry `x → 2x` split into an inequality on the thermal part with the old primes
and an inequality on the new primes in `(x, 2x]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThermalChessboard

open Real RH.ChessboardRungs

/-! ## 1. The thermal kernel: positive under translation, not under reflection -/

section thermalKernel

open RH.Counting.A

/-- The thermal kernel is at most one for `h ≥ 0`. On the chessboard route it is the diagonal bound of the translation
Gram matrix. -/
theorem thermal_le_one {h : ℝ} (hh : 0 ≤ h) (u : ℝ) : thermal h u ≤ 1 := by
  unfold thermal
  exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh u) (by linarith)

/-- `cosh (a + b)² < cosh (2a) · cosh (2b)` for `a ≠ b`: strict log-concavity of `sech`. On the chessboard route it is
why the reflected thermal kernel is not positive. -/
theorem cosh_add_sq_lt {a b : ℝ} (hab : a ≠ b) :
    Real.cosh (a + b) ^ 2 < Real.cosh (2 * a) * Real.cosh (2 * b) := by
  have h1 : Real.cosh (2 * a) * Real.cosh (2 * b)
      = (Real.cosh (2 * a + 2 * b) + Real.cosh (2 * a - 2 * b)) / 2 := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  have h2 : Real.cosh (a + b) ^ 2 = (Real.cosh (2 * a + 2 * b) + 1) / 2 := by
    have e : 2 * a + 2 * b = 2 * (a + b) := by ring
    rw [e, Real.cosh_two_mul, Real.cosh_sq]; ring
  have h3 : 1 < Real.cosh (2 * a - 2 * b) := by
    rw [Real.one_lt_cosh]
    intro h0; apply hab; linarith
  rw [h1, h2]; linarith

/-- **The reflected thermal kernel fails at 2 × 2.** For `h > 0` and `a ≠ b`,
`thermal h (2a) · thermal h (2b) < thermal h (a + b)²`: the Gram matrix of `K(u + v)` at the points `a, b` has negative
determinant. On the chessboard route it says the Schwarz inequality across a wall is not supplied by the thermal kernel. -/
theorem thermal_hankel_det_neg {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≠ b) :
    thermal h (2 * a) * thermal h (2 * b) < thermal h (a + b) ^ 2 := by
  unfold thermal
  have hA : 0 ≤ Real.cosh (2 * a) := (Real.cosh_pos _).le
  have hB : 0 ≤ Real.cosh (2 * b) := (Real.cosh_pos _).le
  have hC : 0 ≤ Real.cosh (a + b) := (Real.cosh_pos _).le
  rw [← Real.mul_rpow hA hB, sq, ← Real.mul_rpow hC hC, ← sq]
  have hpos : 0 < Real.cosh (a + b) ^ 2 := by positivity
  exact Real.rpow_lt_rpow_of_neg hpos (cosh_add_sq_lt hab) (by linarith)

/-- **No reflection positivity for the thermal kernel.** For `h > 0` and `a ≠ b` there are coefficients `c₀, c₁` with
`Σ cᵢ cⱼ K(uᵢ + uⱼ) < 0` at `u = (a, b)`. On the chessboard route it is the negative answer to "the thermal side gives
the wall's Schwarz inequality". -/
theorem thermal_not_reflectionPositive {h : ℝ} (hh : 0 < h) {a b : ℝ} (hab : a ≠ b) :
    ∃ c₀ c₁ : ℝ, thermal h (2 * a) * c₀ ^ 2 + 2 * thermal h (a + b) * c₀ * c₁ + thermal h (2 * b) * c₁ ^ 2 < 0 := by
  refine ⟨thermal h (2 * b), -thermal h (a + b), ?_⟩
  have hd := thermal_hankel_det_neg hh hab
  have hb : 0 < thermal h (2 * b) := Real.rpow_pos_of_pos (Real.cosh_pos _) _
  have : thermal h (2 * a) * thermal h (2 * b) ^ 2 + 2 * thermal h (a + b) * thermal h (2 * b) * (-thermal h (a + b))
      + thermal h (2 * b) * (-thermal h (a + b)) ^ 2
      = thermal h (2 * b) * (thermal h (2 * a) * thermal h (2 * b) - thermal h (a + b) ^ 2) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg hb (by linarith)

/-- The translation Gram matrix at two points is positive semidefinite (`thermal h d ≤ 1`). On the chessboard route it is
the 2 × 2 case of the sealed `throat_posDef`, for every `h ≥ 0`. -/
theorem thermal_translation_two_nonneg {h : ℝ} (hh : 0 ≤ h) (d c₀ c₁ : ℝ) :
    0 ≤ c₀ ^ 2 + 2 * thermal h d * c₀ * c₁ + c₁ ^ 2 := by
  have h1 := thermal_le_one hh d
  have h0 : 0 < thermal h d := Real.rpow_pos_of_pos (Real.cosh_pos _) _
  nlinarith [sq_nonneg (c₀ + c₁), sq_nonneg (c₀ - c₁), abs_nonneg (c₀ * c₁), sq_abs (c₀ * c₁),
    mul_self_nonneg (c₀ + c₁), mul_self_nonneg (c₀ - c₁)]

end thermalKernel

/-! ## 2. The chessboard with a Gram representation of the cross-wall pairing -/

section gram

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Schwarz across a wall from a Gram representation.** If `z B = |⟪u, v⟫|` while the two folds of `B` have
`z = ‖u‖²` and `z = ‖v‖²` (inner products), then `z B² ≤ z(B ∘ fold₊) · z(B ∘ fold₋)`. On the chessboard route it is the
form of reflection positivity the chessboard needs: a positive form pairing the two sides of the wall. -/
theorem schwarz_of_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : Wall W)
    (z : (W → Bool) → ℝ) (B : W → Bool) (u v : E) (hz : z B = |inner ℝ u v|)
    (hP : z (B ∘ h.foldP) = inner ℝ u u) (hM : z (B ∘ h.foldM) = inner ℝ v v) :
    z B ^ 2 ≤ z (B ∘ h.foldP) * z (B ∘ h.foldM) := by
  rw [hz, hP, hM, sq_abs, sq]
  exact real_inner_mul_inner_self_le u v

/-- **The chessboard from Gram representations.** With a Gram representation of `z` across each wall of a list whose
positive folds reach one chamber, `z(B)^N ≤ c^{count B}`. On the chessboard route it is `chessboard` with its Schwarz
hypothesis replaced by a positive form across each wall. -/
theorem chessboard_of_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (walls : List (Wall W))
    (z : (W → Bool) → ℝ) (hz : ∀ B, 0 ≤ z B) {c : ℝ} (hc : 0 < c)
    (hG : ∀ h ∈ walls, ∀ B, ∃ u v : E, z B = |inner ℝ u v| ∧ z (B ∘ h.foldP) = inner ℝ u u ∧
      z (B ∘ h.foldM) = inner ℝ v v)
    (e : W) (hreach : ∀ w, comp walls w = e)
    (h0 : z (fun _ => false) ≤ 1) (h1 : z (fun _ => true) ≤ c) (B : W → Bool) :
    z B ^ Fintype.card W ≤ c ^ count B := by
  refine chessboard walls z hz hc ?_ e hreach h0 h1 B
  intro h hh B
  obtain ⟨u, v, h1, h2, h3⟩ := hG h hh B
  exact schwarz_of_gram h z B u v h1 h2 h3

/-- The thermal Gram form on a configuration `x : Fin n → ℝ`: `Σᵢⱼ aᵢ bⱼ / √cosh(xᵢ − xⱼ)`, the pairing of two
combinations of translates by the throat kernel `thermal (1/4)`. On the chessboard route it is the positive form the
thermal side offers. -/
def tpair {n : ℕ} (x a b : Fin n → ℝ) : ℝ := ∑ i, ∑ j, a i * b j * (1 / √(Real.cosh (x i - x j)))

lemma tpair_comm {n : ℕ} (x a b : Fin n → ℝ) : tpair x a b = tpair x b a := by
  unfold tpair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show x j - x i = -(x i - x j) by ring, Real.cosh_neg]; ring

/-- The thermal Gram form is nonnegative on the diagonal (the sealed `throat_posDef`). -/
lemma tpair_self_nonneg {n : ℕ} (x a : Fin n → ℝ) : 0 ≤ tpair x a a :=
  RH.Thesis.Throat.throat_posDef n a x

/-- **Cauchy–Schwarz for the thermal Gram form**, at every configuration (no level, no prime enters):
`tpair(a, b)² ≤ tpair(a, a) · tpair(b, b)`. On the chessboard route it is the Schwarz inequality "thermo is always
positive" supplies; it pairs two combinations of translates, not the two sides of a reflection. -/
theorem tpair_schwarz {n : ℕ} (x a b : Fin n → ℝ) : tpair x a b ^ 2 ≤ tpair x a a * tpair x b b := by
  have hq : ∀ t : ℝ, 0 ≤ tpair x b b * (t * t) + 2 * tpair x a b * t + tpair x a a := by
    intro t
    have h := tpair_self_nonneg x (fun i => a i + t * b i)
    have e : tpair x (fun i => a i + t * b i) (fun i => a i + t * b i)
        = tpair x a a + t * tpair x a b + t * tpair x b a + t ^ 2 * tpair x b b := by
      unfold tpair
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, tpair_comm x b a] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- **Schwarz across a wall from the thermal Gram form.** As `schwarz_of_gram`, with the thermal Gram form on a finite
configuration as the pairing. -/
theorem schwarz_of_tpair {n : ℕ} (x : Fin n → ℝ) (h : Wall W) (z : (W → Bool) → ℝ) (B : W → Bool)
    (u v : Fin n → ℝ) (hz : z B = |tpair x u v|) (hP : z (B ∘ h.foldP) = tpair x u u)
    (hM : z (B ∘ h.foldM) = tpair x v v) :
    z B ^ 2 ≤ z (B ∘ h.foldP) * z (B ∘ h.foldM) := by
  rw [hz, hP, hM, sq_abs]
  exact tpair_schwarz x u v

/-- The heads chamber of one coin. -/
def hd : Fin 1 → Bool := fun _ => true
/-- The tails chamber of one coin. -/
def tl : Fin 1 → Bool := fun _ => false

lemma fin1_eq_hd_or_tl (w : Fin 1 → Bool) : w = hd ∨ w = tl := by
  cases h : w 0
  · right; funext i; rw [Subsingleton.elim i 0, h]; rfl
  · left; funext i; rw [Subsingleton.elim i 0, h]; rfl

lemma foldP_one (w : Fin 1 → Bool) : (coinWall (0 : Fin 1)).foldP w = hd := by
  rw [foldP_coinWall]; funext i; rw [Subsingleton.elim i 0]; simp [hd]

lemma foldM_one (w : Fin 1 → Bool) : (coinWall (0 : Fin 1)).foldM w = tl := by
  funext i
  rw [Subsingleton.elim i 0]
  unfold Wall.foldM coinWall
  by_cases h : w 0 = true
  · simp [h, tl]
  · have h' : w 0 = false := by simpa using h
    simp [h', tl]

/-- The one-coin thermal marking: `z B = |tpair(v(B heads), v(B tails))|`, the thermal pairing of the vector put on
each chamber by the marking. -/
def zOne {n : ℕ} (x : Fin n → ℝ) (v : Bool → Fin n → ℝ) (B : (Fin 1 → Bool) → Bool) : ℝ :=
  |tpair x (v (B hd)) (v (B tl))|

/-- **What the thermal chessboard gives on one coin.** With the thermal Gram form as the cross-wall pairing (true at every
level by `tpair_schwarz`), the chessboard `chessboard_coins_one` on one coin, with `tpair(v false, v false) ≤ 1` (empty
marking) and `c = tpair(v true, v true) > 0` (full marking), gives `|tpair(v true, v false)|² ≤ c`: Cauchy–Schwarz for
the thermal form again. On the chessboard route it is the measured statement that the unconditionally true Schwarz
inequality brings no bound beyond itself. -/
theorem oneCoin_thermal_chessboard {n : ℕ} (x : Fin n → ℝ) (v : Bool → Fin n → ℝ)
    (h0 : tpair x (v false) (v false) ≤ 1) (hc : 0 < tpair x (v true) (v true)) :
    |tpair x (v true) (v false)| ^ 2 ≤ tpair x (v true) (v true) := by
  have hS : ∀ i : Fin 1, ∀ B, zOne x v B ^ 2 ≤ zOne x v (B ∘ (coinWall i).foldP) * zOne x v (B ∘ (coinWall i).foldM) := by
    intro i B
    rw [Subsingleton.elim i 0]
    refine schwarz_of_tpair x (coinWall 0) (zOne x v) B (v (B hd)) (v (B tl)) rfl ?_ ?_
    · simp only [zOne, Function.comp_apply, foldP_one]
      exact abs_of_nonneg (tpair_self_nonneg _ _)
    · simp only [zOne, Function.comp_apply, foldM_one]
      exact abs_of_nonneg (tpair_self_nonneg _ _)
  have hz : ∀ B, 0 ≤ zOne x v B := fun B => abs_nonneg _
  have h0' : zOne x v (fun _ => false) ≤ 1 := by
    simp only [zOne]; rw [abs_of_nonneg (tpair_self_nonneg _ _)]; exact h0
  have h1' : zOne x v (fun _ => true) ≤ tpair x (v true) (v true) := by
    simp only [zOne]; rw [abs_of_nonneg (tpair_self_nonneg _ _)]
  have := chessboard_coins_one (zOne x v) hz hc hS h0' h1' hd
  have hB : zOne x v (fun w => decide (w = hd)) = |tpair x (v true) (v false)| := by
    simp only [zOne]
    have htl : decide (tl = hd) = false := by
      simp only [decide_eq_false_iff_not]
      intro h; have := congrFun h 0; simp [hd, tl] at this
    rw [htl]; simp
  rw [hB] at this
  simpa using this

end gram

/-! ## 3. The rungs `3 · 2^k` and the doubling carry -/

section rungs

open RH.Thesis

/-- **Weil positivity on Tom's rungs is Weil positivity everywhere.** If `weilForm` is nonnegative on every window of
level `3 · 2^(k+1)` (6, 12, 24, 48, …), the stability hypothesis holds at every level: a window of level `x` is a window of
every higher level and sees no prime above `x` (sealed `isWindow_mono`, `weilForm_eq_of_le`). On the rung route it is
why only the rungs need to be carried. -/
theorem stability_of_rungs
    (H : ∀ k : ℕ, ∀ g : ℝ → ℝ, IsWindow (3 * 2 ^ (k + 1)) g → 0 ≤ weilForm (3 * 2 ^ (k + 1)) g) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨n, hn⟩ := exists_nat_ge x
  have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ n ≤ 3 * 2 ^ (n + 1) := by
    rw [pow_succ]; have := pow_pos (two_pos (α := ℝ)) n; linarith
  have hk : x ≤ 3 * 2 ^ (n + 1) := by linarith
  rw [← RH.Thesis.Transfer.weilForm_eq_of_le hx hk hg]
  exact H n g (RH.EisChain.isWindow_mono hx hk hg)

/-- **The rung door.** Weil positivity at the levels `3 · 2^(k+1)` gives Mathlib's `RiemannHypothesis`, through the
sealed `stability_iff_rh`. The rung 3 itself and every level up to `7/2` are the sealed base
`weilForm_nonneg_of_le_seven_halves` (`rung_three`). On the rung route. -/
theorem riemannHypothesis_of_rungs
    (H : ∀ k : ℕ, ∀ g : ℝ → ℝ, IsWindow (3 * 2 ^ (k + 1)) g → 0 ≤ weilForm (3 * 2 ^ (k + 1)) g) :
    _root_.RiemannHypothesis := by
  have hT : RH.Thesis.RiemannHypothesis := RH.Thesis.TheSwing.stability_iff_rh.mp (stability_of_rungs H)
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have := hT s ⟨hz, by linarith, by linarith⟩
    linarith

/-- The rung 3 is the sealed base. -/
theorem rung_three (g : ℝ → ℝ) (hg : IsWindow 3 g) : 0 ≤ weilForm 3 g :=
  RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves (by norm_num) (by norm_num) g hg

/-- **The doubling identity.** `W_{2x}(g) = W_x(g) − 2(Σ_{n≤2x} − Σ_{n≤x})`: the Weil form at the doubled level is the
form at `x` (the thermal part, the pole and the old primes) minus the new primes in `(x, 2x]`. On the rung route it is the
split of one doubling step. -/
theorem weilForm_double (x : ℝ) (g : ℝ → ℝ) :
    weilForm (2 * x) g = weilForm x g - 2 * (primeComb (2 * x) g - primeComb x g) := by
  unfold weilForm; ring

/-- **The split carry.** If on a window the form at `x` (thermal part and old primes) is at least `α‖g‖²` and the new
primes in `(x, 2x]` cost at most `β‖g‖²` with `β ≤ α`, the Weil form at `2x` is nonnegative there. On the rung route it is
one carry `x → 2x` from two measurable inequalities. -/
theorem carry_split {x α β : ℝ} {g : ℝ → ℝ} (hβ : β ≤ α) (h1 : α * ∫ w, g w ^ 2 ≤ weilForm x g)
    (h2 : 2 * (primeComb (2 * x) g - primeComb x g) ≤ β * ∫ w, g w ^ 2) : 0 ≤ weilForm (2 * x) g := by
  have hn : 0 ≤ ∫ w, g w ^ 2 := MeasureTheory.integral_nonneg fun w => sq_nonneg _
  rw [weilForm_double]
  nlinarith

/-- The split carry hypothesis at `x`: constants `β ≤ α` with the form at `x` at least `α‖g‖²` and the new primes at most
`β‖g‖²` on every window of level `2x`. Measured (THERMAL.md §D): false at `x` = 1.75, 3, 3.5, 4, 6, 8, 12, 24
already on even pole-free windows (the best `α` is negative). -/
def SplitCarryAt (x : ℝ) : Prop :=
  ∃ α β : ℝ, β ≤ α ∧ ∀ g : ℝ → ℝ, IsWindow (2 * x) g →
    α * ∫ w, g w ^ 2 ≤ weilForm x g ∧ 2 * (primeComb (2 * x) g - primeComb x g) ≤ β * ∫ w, g w ^ 2

/-- **The split-carry door.** The split carry at every rung `3 · 2^k` gives Mathlib's `RiemannHypothesis`. On the rung
route; its hypothesis is two eigenvalue inequalities per rung, measured false in THERMAL.md §D. -/
theorem riemannHypothesis_of_splitCarry (H : ∀ k : ℕ, SplitCarryAt (3 * 2 ^ k)) : _root_.RiemannHypothesis := by
  apply riemannHypothesis_of_rungs
  intro k g hg
  obtain ⟨α, β, hβ, hH⟩ := H k
  have e : (3 : ℝ) * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by ring
  rw [e] at hg ⊢
  obtain ⟨h1, h2⟩ := hH g hg
  exact carry_split hβ h1 h2

end rungs

end RH.ThermalChessboard
