import Definitions.Def_RH_Thesis_PhotonFree
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree

/-!
# The transfer shot (2026-10-31; Tom: "it transfers", "take the shot in lean")

On the frozen definitions (`Def_RH_Thesis_WeilForm`, `Def_RH_Thesis_PhotonFree`), checked through the Lean LSP at the pin.
* `zeta_ne_zero_of_base_and_transfer`: photon-free positivity on levels `(1, 2]` plus an upward transfer
  `[x, x + 1]` give the leaf (pure trio).
* `weilForm_eq_of_le`, `pfLevel_mono`: a window of level `y` sees no prime above `y`, so positivity transfers DOWN
  for free (pure trio).
* `transfer_attempt`: the upward step. Every window already of level `x` is closed by the hypothesis; the one open
  goal is a window that reaches past `½ log x` (the `sorry`, exactly the new directions). Intake (not built).
-/

namespace RH.Thesis.Transfer
open RH.Thesis RH.Thesis.PhotonFree

/-- Photon-free positivity at one level `x`. -/
def PFLevel (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

/-- **Base + transfer ⇒ photon-free positivity at every level.** -/
theorem photonFree_of_base_and_transfer
    (hbase : ∀ x : ℝ, 1 < x → x ≤ 2 → PFLevel x)
    (hstep : ∀ x : ℝ, 2 ≤ x → PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → PFLevel y) :
    PhotonFreePositivity := by
  have key : ∀ n : ℕ, ∀ y : ℝ, 1 < y → y ≤ 2 + n → PFLevel y := by
    intro n
    induction n with
    | zero => intro y hy hy2; exact hbase y hy (by simpa using hy2)
    | succ n ih =>
      intro y hy hyn
      by_cases h : y ≤ 2 + n
      · exact ih y hy h
      · push_neg at h
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        refine hstep (2 + n) (by linarith) (ih (2 + n) (by linarith) le_rfl) y h.le ?_
        push_cast at hyn; linarith
  intro x hx g hg hM
  exact key ⌈x⌉₊ x hx (by have := Nat.le_ceil x; linarith) g hg hM

/-- **The leaf from base + transfer.** -/
theorem zeta_ne_zero_of_base_and_transfer
    (hbase : ∀ x : ℝ, 1 < x → x ≤ 2 → PFLevel x)
    (hstep : ∀ x : ℝ, 2 ≤ x → PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → PFLevel y) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_photonFree (photonFree_of_base_and_transfer hbase hstep)

lemma autocorr_eq_zero {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) {t : ℝ} (ht : Real.log y < |t|) :
    autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log y / 2 < |w|
    · rw [hg.support w h]; ring
    · push_neg at h
      have h2 : Real.log y / 2 < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + t) h2]; ring
  rw [key]; simp

/-- **A window of level `y` sees no prime above `y`:** `W_x(g) = W_y(g)` for `y ≤ x`. -/
lemma weilForm_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilForm x g = weilForm y g := by
  have hP : primeComb x g = primeComb y g := by
    unfold primeComb
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, le_trans hn.2 (Nat.floor_le_floor hyx)⟩
    · intro n hn hn'
      simp only [Finset.mem_Icc, not_and, not_le] at hn hn'
      have hny : y < (n : ℝ) := Nat.lt_of_floor_lt (hn' hn.1)
      have hlog : Real.log y < |Real.log n| := by
        have h0 : 0 < Real.log n := Real.log_pos (by linarith)
        rw [abs_of_pos h0]
        exact Real.log_lt_log (by linarith) hny
      rw [autocorr_eq_zero hg hlog, mul_zero]
  unfold weilForm; rw [hP]

/-- **Downward transfer is free.** -/
theorem pfLevel_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevel x) : PFLevel y := by
  intro g hg hM
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← weilForm_eq_of_le hy hyx hg]
  exact h g hgx hM

/-- **The upward step, attempted.** The level-`x` windows close; the wider ones are the open goal. -/
theorem transfer_attempt (x : ℝ) (hx : 2 ≤ x) (h : PFLevel x) (y : ℝ) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    PFLevel y := by
  intro g hg hM
  by_cases hgx : ∀ w, Real.log x / 2 < |w| → g w = 0
  · -- `g` is already a level-`x` window: the new primes do not see it
    have hgx' : IsWindow x g := ⟨hg.smooth, hg.even, hgx⟩
    rw [weilForm_eq_of_le (by linarith) hxy hgx']
    exact h g hgx' hM
  · -- `g` reaches past `½ log x`: a new direction (OPEN)
    sorry

end RH.Thesis.Transfer
