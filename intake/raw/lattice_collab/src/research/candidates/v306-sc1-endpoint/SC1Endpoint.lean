import OneSidedProjectedRH

/-!
V306 Stage A (source candidate; lean_conditional at best, closes no RH node).

Objects: the V282 block `blk x w = Ico ⌈x⌉₊ ⌈w*x⌉₊`, the V298 projected kernel
`ktilde` and reader `Dtilde`, the actual arithmetic function `V282.f = Λ - 1`
with every prime power, and the V305 premise `OneSidedProjectedTwoWidthBound`.

Contents.
* Definitions `m`, `N`, `Psi`, `fitted`, `dK`, `Flip`, `SC1` (round-10 signatures).
* `Dtilde_partial_summation`: the exact finite Abel identity for every `g`,
  every real `x > 0` and `w ∈ {2, 4}`, including empty and singleton blocks.
* `Dtilde_fitted_eq`: the two zero moments remove the shared block fit.
* `oneSidedProjectedTwoWidthBound_of_SC1_of_terminal_pos`: `SC1 sigma` together
  with the explicit terminal positivity `0 < ktilde x w (N x w)` implies the V305
  premise with constant `5 * M0 * C`. The head mass `K m - K k` and the tail mass
  `K N - K k` are telescoped sums of `dK` with the signs given by `Flip`, each
  bounded by `2 * M0 / √x` through `ktilde_abs_le`; the terminal weight `K N` is
  bounded by `M0 / √x`. Positivity of `K m` is not needed and not assumed.
* `riemannHypothesis_of_SC1_of_flip`: composition with V305
  `riemannHypothesis_of_oneSidedProjectedTwoWidthBound`.

`SC1 sigma` is an OPEN arithmetic estimate; each admitted block `(x, w)` supplies
its flip index `k` with `Flip x w k` inside `SC1` itself. The endpoint positivities
are separate explicit hypotheses of the endpoint theorems, for every real `x ≥ 256`
and both widths: `0 < ktilde x w (N x w)` in
`oneSidedProjectedTwoWidthBound_of_SC1_of_terminal_pos`, and
`0 < ktilde x w (m x) ∧ 0 < ktilde x w (N x w)` in the brief-shaped variants.
These positivities are the Stage B obligations; nothing in this file asserts them.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V306

/-- First block index `m = ⌈x⌉₊`. -/
def m (x : ℝ) : ℕ := ⌈x⌉₊

/-- Last block index `N = ⌈w*x⌉₊ - 1` (natural subtraction; `N + 1 = ⌈w*x⌉₊`
whenever `0 < w * x`). -/
def N (x w : ℝ) : ℕ := ⌈w * x⌉₊ - 1

/-- Block-relative partial sum `Ψ_g(n) = ∑_{m ≤ j ≤ n} g j`; it vanishes for `n < m`. -/
def Psi (g : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Icc (m x) n, g j

/-- The actual summand `Λ - 1` with one shared affine-in-`log` fit removed. -/
def fitted (c1 c2 : ℝ) (j : ℕ) : ℝ := V282.f j - c1 - c2 * Real.log (j : ℝ)

/-- Forward kernel difference `ΔK(n) = K(n) - K(n+1)`. -/
def dK (x w : ℝ) (n : ℕ) : ℝ := V298.ktilde x w n - V298.ktilde x w (n + 1)

/-- `k` is the unique first nonpositive kernel difference: `ΔK > 0` on `[m, k)`,
`ΔK k ≤ 0`, `ΔK < 0` on `(k, N)`. A two-point minimum tie `ΔK k = 0` is allowed. -/
def Flip (x w : ℝ) (k : ℕ) : Prop :=
  m x < k ∧ k < N x w ∧
  (∀ n ∈ Ico (m x) k, 0 < dK x w n) ∧
  dK x w k ≤ 0 ∧
  (∀ n ∈ Ioo k (N x w), dK x w n < 0)

/-- The sign-clock sufficient condition SC-1: one fixed sign, and for every
`ε > 0` uniform `C, X0` such that every real start `x ≥ X0` and both widths have a
flip index and ONE shared fit `(c1, c2)` with one-sided `x^(1/2+ε)` control of the
fitted block-relative partial sums on the head, on the tail and at the terminal
index. This is an open arithmetic estimate; it is not asserted anywhere. -/
def SC1 (sigma : ℝ) : Prop :=
  (sigma = 1 ∨ sigma = -1) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
    ∀ x : ℝ, X0 ≤ x →
    ∀ w : ℝ, (w = 2 ∨ w = 4) →
    ∃ k : ℕ, ∃ c1 c2 : ℝ, Flip x w k ∧
      (∀ n ∈ Ico (m x) k,
        sigma * Psi (fitted c1 c2) x n ≤ C * x ^ ((1 / 2 : ℝ) + ε)) ∧
      (∀ n ∈ Ico k (N x w),
        (-sigma) * Psi (fitted c1 c2) x n ≤ C * x ^ ((1 / 2 : ℝ) + ε)) ∧
      sigma * Psi (fitted c1 c2) x (N x w) ≤ C * x ^ ((1 / 2 : ℝ) + ε)

/-! ### Block bookkeeping -/

theorem N_add_one {x w : ℝ} (hwx : 0 < w * x) : N x w + 1 = ⌈w * x⌉₊ := by
  unfold N
  have h : 0 < ⌈w * x⌉₊ := Nat.ceil_pos.mpr hwx
  omega

theorem blk_eq_Icc {x w : ℝ} (hwx : 0 < w * x) :
    V282.blk x w = Icc (m x) (N x w) := by
  ext n
  simp only [V282.blk, Finset.mem_Ico, Finset.mem_Icc, ← N_add_one hwx, m]
  omega

theorem mem_blk_of_le_le {x w : ℝ} (hwx : 0 < w * x) {n : ℕ}
    (h1 : m x ≤ n) (h2 : n ≤ N x w) : n ∈ V282.blk x w := by
  rw [blk_eq_Icc hwx, Finset.mem_Icc]
  exact ⟨h1, h2⟩

theorem wx_pos {x w : ℝ} (hx : 0 < x) (hw : w = 2 ∨ w = 4) : 0 < w * x := by
  rcases hw with rfl | rfl <;> linarith

/-! ### Finite Abel summation -/

/-- Generic finite Abel identity on `Icc a b` for `a ≤ b`, by induction on `b`. -/
theorem abel_Icc (K g : ℕ → ℝ) (a : ℕ) : ∀ b : ℕ, a ≤ b →
    ∑ n ∈ Icc a b, K n * g n =
      (∑ n ∈ Ico a b, (∑ j ∈ Icc a n, g j) * (K n - K (n + 1))) +
        K b * ∑ j ∈ Icc a b, g j := by
  intro b
  induction b with
  | zero =>
    intro hab
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    intro hab
    rcases Nat.lt_or_ge b a with hlt | hge
    · have heq : a = b + 1 := by omega
      subst heq
      simp
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hge,
        Finset.sum_Icc_succ_top (by omega), ih hge]
      ring

/-- The exact finite Abel identity for the projected reader: for every `g`, every
real `x > 0` and `w ∈ {2, 4}`,
`D(g) = ∑_{m ≤ n < N} Ψ_g(n) ΔK(n) + K(N) Ψ_g(N)`.
Empty blocks (`m > N`) and singleton blocks (`m = N`) are included. -/
theorem Dtilde_partial_summation (g : ℕ → ℝ) {x w : ℝ}
    (hx : 0 < x) (hw : w = 2 ∨ w = 4) :
    V298.Dtilde x w g =
      (∑ n ∈ Ico (m x) (N x w), Psi g x n * dK x w n) +
        V298.ktilde x w (N x w) * Psi g x (N x w) := by
  have hwx := wx_pos hx hw
  rw [V298.Dtilde, blk_eq_Icc hwx]
  by_cases hmn : m x ≤ N x w
  · exact abel_Icc (V298.ktilde x w) g (m x) (N x w) hmn
  · push_neg at hmn
    rw [Finset.Icc_eq_empty_of_lt hmn, Finset.Ico_eq_empty_of_le hmn.le]
    simp only [Psi, Finset.Icc_eq_empty_of_lt hmn, Finset.sum_empty, mul_zero, add_zero]

/-! ### The shared fit is invisible to the reader -/

/-- `D(f - c1 - c2 log) = D(f)` by the two zero moments `∑ K = 0`, `∑ K log = 0`. -/
theorem Dtilde_fitted_eq {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) (c1 c2 : ℝ) :
    V298.Dtilde x w (fitted c1 c2) = V298.Dtilde x w V282.f := by
  have hx0 : 0 < x := by linarith
  have h1 := V298.ktilde_sum_zero w hx0
  have h2 := V298.ktilde_log_moment hx hw
  simp only [V298.Dtilde, fitted]
  have hterm : ∀ n ∈ V282.blk x w,
      V298.ktilde x w n * (V282.f n - c1 - c2 * Real.log (n : ℝ)) =
        V298.ktilde x w n * V282.f n - c1 * V298.ktilde x w n -
          c2 * (V298.ktilde x w n * Real.log (n : ℝ)) := by
    intro n _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  ring

/-! ### Telescoped masses -/

theorem sum_dK_Ico (x w : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, dK x w n = V298.ktilde x w a - V298.ktilde x w b := by
  have h := Finset.sum_Ico_sub (V298.ktilde x w) hab
  have hneg : ∑ n ∈ Ico a b, dK x w n =
      -∑ n ∈ Ico a b, (V298.ktilde x w (n + 1) - V298.ktilde x w n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ => by simp only [dK]; ring)
  rw [hneg, h]
  ring

theorem dK_nonpos_of_flip {x w : ℝ} {k : ℕ} (hflip : Flip x w k) {n : ℕ}
    (hn : n ∈ Ico k (N x w)) : dK x w n ≤ 0 := by
  obtain ⟨hkn, hnN⟩ := Finset.mem_Ico.mp hn
  rcases hkn.lt_or_eq with hlt | heq
  · exact (hflip.2.2.2.2 n (Finset.mem_Ioo.mpr ⟨hlt, hnN⟩)).le
  · rw [← heq]
    exact hflip.2.2.2.1

/-- The flip index is unique (trichotomy on the run conditions; no convexity). -/
theorem Flip_unique {x w : ℝ} {k k' : ℕ} (h : Flip x w k) (h' : Flip x w k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hpos := h'.2.2.1 k (Finset.mem_Ico.mpr ⟨h.1.le, hlt⟩)
    linarith [h.2.2.2.1]
  · have hpos := h.2.2.1 k' (Finset.mem_Ico.mpr ⟨h'.1.le, hlt⟩)
    linarith [h'.2.2.2.1]

/-! ### Signed block bound -/

/-- Block-level inequality. Given a flip index, one-sided bounds `B` on the signed
partial sums of `g` (head, tail, terminal) and `0 < K N`, the signed reader is at most
`B * (5 * (M0 / √x))`: head mass `K m - K k`, tail mass `K N - K k`, terminal weight
`K N`, each through `ktilde_abs_le`. -/
theorem sigma_Dtilde_le_of_flip {sigma x w B : ℝ} (g : ℕ → ℝ) {k : ℕ}
    (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) (hB : 0 ≤ B) (hflip : Flip x w k)
    (hKN : 0 < V298.ktilde x w (N x w))
    (hhead : ∀ n ∈ Ico (m x) k, sigma * Psi g x n ≤ B)
    (htail : ∀ n ∈ Ico k (N x w), (-sigma) * Psi g x n ≤ B)
    (hterm : sigma * Psi g x (N x w) ≤ B) :
    sigma * V298.Dtilde x w g ≤ B * (5 * (V298.M0 / Real.sqrt x)) := by
  have hx0 : 0 < x := by linarith
  have hwx := wx_pos hx0 hw
  have hmk : m x ≤ k := hflip.1.le
  have hkN : k ≤ N x w := hflip.2.1.le
  -- kernel bounds at the three anchor indices
  have hKm := V298.ktilde_abs_le hx hw (mem_blk_of_le_le hwx le_rfl (hmk.trans hkN))
  have hKk := V298.ktilde_abs_le hx hw (mem_blk_of_le_le hwx hmk hkN)
  have hKNb := V298.ktilde_abs_le hx hw (mem_blk_of_le_le hwx (hmk.trans hkN) le_rfl)
  rw [abs_le] at hKm hKk hKNb
  -- Abel form and split at the flip
  have hPS := Dtilde_partial_summation g hx0 hw
  have hsplit := Finset.sum_Ico_consecutive (fun n => Psi g x n * dK x w n) hmk hkN
  -- head: weights dK > 0, bound sigma * Psi ≤ B
  have hhead' : sigma * ∑ n ∈ Ico (m x) k, Psi g x n * dK x w n ≤
      B * (V298.ktilde x w (m x) - V298.ktilde x w k) := by
    rw [Finset.mul_sum, ← sum_dK_Ico x w hmk, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hd := (hflip.2.2.1 n hn).le
    calc sigma * (Psi g x n * dK x w n) = (sigma * Psi g x n) * dK x w n := by ring
      _ ≤ B * dK x w n := mul_le_mul_of_nonneg_right (hhead n hn) hd
  -- tail: weights -dK ≥ 0, bound (-sigma) * Psi ≤ B
  have htail' : sigma * ∑ n ∈ Ico k (N x w), Psi g x n * dK x w n ≤
      B * (V298.ktilde x w (N x w) - V298.ktilde x w k) := by
    have hmass : V298.ktilde x w (N x w) - V298.ktilde x w k =
        ∑ n ∈ Ico k (N x w), -dK x w n := by
      rw [Finset.sum_neg_distrib, sum_dK_Ico x w hkN]
      ring
    rw [hmass, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hd : 0 ≤ -dK x w n := neg_nonneg.mpr (dK_nonpos_of_flip hflip hn)
    calc sigma * (Psi g x n * dK x w n) = ((-sigma) * Psi g x n) * (-dK x w n) := by ring
      _ ≤ B * (-dK x w n) := mul_le_mul_of_nonneg_right (htail n hn) hd
  -- terminal: weight K N > 0, bound sigma * Psi N ≤ B
  have hterm' : V298.ktilde x w (N x w) * (sigma * Psi g x (N x w)) ≤
      B * V298.ktilde x w (N x w) := by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left hterm hKN.le
  -- the three masses together
  have hmasses : (V298.ktilde x w (m x) - V298.ktilde x w k) +
      (V298.ktilde x w (N x w) - V298.ktilde x w k) + V298.ktilde x w (N x w) ≤
        5 * (V298.M0 / Real.sqrt x) := by
    linarith [hKm.1, hKm.2, hKk.1, hKk.2, hKNb.1, hKNb.2]
  calc sigma * V298.Dtilde x w g
      = sigma * ∑ n ∈ Ico (m x) k, Psi g x n * dK x w n +
          sigma * ∑ n ∈ Ico k (N x w), Psi g x n * dK x w n +
          V298.ktilde x w (N x w) * (sigma * Psi g x (N x w)) := by
        rw [hPS, ← hsplit]
        ring
    _ ≤ B * (V298.ktilde x w (m x) - V298.ktilde x w k) +
          B * (V298.ktilde x w (N x w) - V298.ktilde x w k) +
          B * V298.ktilde x w (N x w) :=
        add_le_add (add_le_add hhead' htail') hterm'
    _ = B * ((V298.ktilde x w (m x) - V298.ktilde x w k) +
          (V298.ktilde x w (N x w) - V298.ktilde x w k) + V298.ktilde x w (N x w)) := by
        ring
    _ ≤ B * (5 * (V298.M0 / Real.sqrt x)) := mul_le_mul_of_nonneg_left hmasses hB

/-! ### Conditional endpoints -/

theorem rpow_half_add_mul {x ε C : ℝ} (hx0 : 0 < x) :
    C * x ^ ((1 / 2 : ℝ) + ε) * (5 * (V298.M0 / Real.sqrt x)) =
      5 * V298.M0 * C * x ^ ε := by
  have hpos : 0 < x ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_add hx0, Real.sqrt_eq_rpow]
  calc C * (x ^ (1 / (2 : ℝ)) * x ^ ε) * (5 * (V298.M0 / x ^ (1 / (2 : ℝ))))
      = 5 * V298.M0 * C * x ^ ε * (x ^ (1 / (2 : ℝ)) / x ^ (1 / (2 : ℝ))) := by ring
    _ = 5 * V298.M0 * C * x ^ ε := by rw [div_self hpos.ne', mul_one]

/-- `SC1 sigma` plus terminal positivity `0 < K(N)` (for all real `x ≥ 256` and both
widths) gives the literal V305 premise with constant `5 * M0 * C` and the same `X0`.
No assumption on `K(m)` is needed: the head mass is positive by `Flip`. -/
theorem oneSidedProjectedTwoWidthBound_of_SC1_of_terminal_pos {sigma : ℝ} (h : SC1 sigma)
    (hKN : ∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      0 < V298.ktilde x w (N x w)) :
    V305.OneSidedProjectedTwoWidthBound sigma := by
  intro ε hε
  obtain ⟨C, X0, hC, hX0, hSC⟩ := h.2 ε hε
  refine ⟨5 * V298.M0 * C, X0, mul_nonneg (mul_nonneg (by norm_num) V298.M0_nonneg) hC,
    hX0, ?_⟩
  intro x hx w hw
  have hx256 : 256 ≤ x := hX0.trans hx
  have hx0 : 0 < x := by linarith
  obtain ⟨k, c1, c2, hflip, hhead, htail, hterm⟩ := hSC x hx w hw
  have hB : 0 ≤ C * x ^ ((1 / 2 : ℝ) + ε) :=
    mul_nonneg hC (Real.rpow_nonneg hx0.le _)
  rw [← Dtilde_fitted_eq hx256 hw c1 c2, ← rpow_half_add_mul hx0]
  exact sigma_Dtilde_le_of_flip (fitted c1 c2) hx256 hw hB hflip (hKN x hx256 w hw)
    hhead htail hterm

/-- Brief-shaped variant: the endpoint positivity hypothesis in the Stage B form
`0 < K(m) ∧ 0 < K(N)`; only the second component is used. -/
theorem oneSidedProjectedTwoWidthBound_of_SC1_of_flip {sigma : ℝ} (h : SC1 sigma)
    (hK : ∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      0 < V298.ktilde x w (m x) ∧ 0 < V298.ktilde x w (N x w)) :
    V305.OneSidedProjectedTwoWidthBound sigma :=
  oneSidedProjectedTwoWidthBound_of_SC1_of_terminal_pos h
    (fun x hx w hw => (hK x hx w hw).2)

/-- Conditional RH endpoint: `SC1 sigma` and the Stage B positivity facts imply
mathlib's `RiemannHypothesis`, through V305
`riemannHypothesis_of_oneSidedProjectedTwoWidthBound`. -/
theorem riemannHypothesis_of_SC1_of_flip {sigma : ℝ} (h : SC1 sigma)
    (hK : ∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      0 < V298.ktilde x w (m x) ∧ 0 < V298.ktilde x w (N x w)) :
    RiemannHypothesis :=
  V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound sigma h.1
    (oneSidedProjectedTwoWidthBound_of_SC1_of_flip h hK)

end DesertTargetAudit.V306
