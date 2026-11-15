-- rh-lean's own (2026-11-15; Tom: "can you try it here", "could the smoothness come from doing to higher dimensions",
-- "Yes, Riesz door"). The one-sided door at every Riesz order: for the sharp error `err0 x = Σ_{n ≤ x} (Λ(n) − 1)`
-- integrated `k` times (`errK k`), a one-sided bound `σ · errK k x ≤ C · x^(k + ½ + ε)` for one sign and every `ε > 0`
-- gives RH. The Mellin multiplier of order `k` is `1/(s (s + 1) ⋯ (s + k))`, which has no zeros, so no second kernel
-- ("two widths") is needed. Order 0 is `RieszReader.riemannHypothesis_of_oneSided_sharp`; each further order is one use of
-- `TailPrimitive.tail_primitive`. Intake only: not built, not in the DAG.
import RieszReader
import TailPrimitive

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- The reader's Mellin transform in terms of `errK`. -/
lemma tailMellin_reader (k : ℕ) (s : ℂ) :
    tailMellin (reader k) s
      = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + (k : ℂ) + 1)) * ((errK k x : ℝ) : ℂ) := by
  unfold tailMellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have h := tailFun_reader k s (lt_trans one_pos hx)
  simp only [tailFun] at h
  exact h

/-- **One more integration divides the transform by `s + k + 1`.** -/
theorem tailMellin_reader_succ (k : ℕ) {s : ℂ} (hs : 3 < s.re) :
    tailMellin (reader (k + 1)) s = (s + ((k + 1 : ℕ) : ℂ))⁻¹ * tailMellin (reader k) s := by
  have hbd : ∀ t : ℝ, 1 ≤ t → |errK k t| ≤ t ^ (((k + 2 : ℕ) : ℝ)) := fun t ht => by
    rw [Real.rpow_natCast]
    exact abs_errK_le k t ht
  have hw : (((k + 2 : ℕ) : ℝ)) + 1 < (s + ((k + 1 : ℕ) : ℂ)).re := by
    simp
    linarith
  have h := tail_primitive (errK k) (measurable_errK k) (((k + 2 : ℕ) : ℝ)) (Nat.cast_nonneg _) hbd
    (s + ((k + 1 : ℕ) : ℂ)) hw
  rw [tailMellin_reader (k + 1) s, tailMellin_reader k s]
  have e1 : ∀ x : ℝ, (x : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ) + 1)) * ((errK (k + 1) x : ℝ) : ℂ)
      = (x : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ) + 1)) * ((∫ t in (1 : ℝ)..x, errK k t : ℝ) : ℂ) := fun x => rfl
  have e2 : -(s + ((k + 1 : ℕ) : ℂ)) = -(s + (k : ℂ) + 1) := by
    push_cast
    ring
  simp only [e1]
  rw [h, e2]

/-- **The Mellin relation at every order**: `s (s+1) ⋯ (s+k) · zetaReg(s) · ∫₁^∞ x^(−s−k−1) errK k x dx
= −zetaReg′(s) − zetaSing(s) zetaReg(s)` for `Re s > 3`. -/
theorem reader_rel (k : ℕ) : ∀ s : ℂ, (3 : ℝ) < s.re →
    Dk k s * zetaReg s * tailMellin (reader k) s = -deriv zetaReg s - zetaSing s * zetaReg s := by
  induction k with
  | zero =>
    intro s hs
    exact reader_rel_zero (by linarith)
  | succ k ih =>
    intro s hs
    have hne : s + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [tailMellin_reader_succ k hs, ← ih s hs]
    show Dk k s * (s + ((k + 1 : ℕ) : ℂ)) * zetaReg s * ((s + ((k + 1 : ℕ) : ℂ))⁻¹ * tailMellin (reader k) s)
      = Dk k s * zetaReg s * tailMellin (reader k) s
    field_simp

/-- **The Riesz door.** For any order `k`: if for one sign `σ = ±1` and every `ε > 0` the `k`-fold integral of the sharp
error `Σ_{n ≤ x} (Λ(n) − 1)` satisfies `σ · errK k x ≤ C · x^(k + ½ + ε)` for all large `x`, then RH.
Proof path: Seth Schultz's V305 premise (one fixed sign of a reader of `Λ − 1`) with the kernel smoothed by `k` integrations,
the smoothing a sharp ball in `2k` further dimensions gives; the multiplier `1/(s(s+1)⋯(s+k))` has no zeros. -/
theorem riemannHypothesis_of_oneSided_riesz (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + ε)) : RiemannHypothesis :=
  riemannHypothesis_of_oneSided_of_rel k (reader_rel k) σ hσ hbound


/-! ### The graded door: one fixed exponent -/

/-- **A one-sided bound at one exponent gives a zero-free half-plane.** For any order `k`, one sign `σ` and one `e > 0`:
if `σ · errK k x ≤ C · x^(k + ½ + e)` for all large `x`, then `ζ` has no zero on `Re s > ½ + e`.
Proof path: the Riesz door at a fixed exponent; it feeds every statement whose hypothesis is a zero-free half-plane
(the fold step, the rungs, the de Bruijn statements `…_of_sevenEighths`). -/
theorem zeta_ne_zero_of_oneSided_exponent (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := X1 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hone : ∀ x : ℝ, 1 < x → σ * reader k x ≤ max C K * x ^ e := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    rcases le_or_gt X0 x with hX | hX
    · have h1' := hC x hX
      have hp : 0 < x ^ (-((k : ℝ) + 1 / 2)) := Real.rpow_pos_of_pos hx0 _
      calc σ * reader k x = (σ * errK k x) * x ^ (-((k : ℝ) + 1 / 2)) := by unfold reader; ring
        _ ≤ (C * x ^ ((k : ℝ) + 1 / 2 + e)) * x ^ (-((k : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_right h1' hp.le
        _ = C * x ^ e := by
            rw [mul_assoc, ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * reader k x ≤ |σ * reader k x| := le_abs_self _
        _ = |reader k x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ x ^ (3 / 2 : ℝ) := abs_reader_le k hx.le
        _ ≤ K := Real.rpow_le_rpow hx0.le hxX1 (by norm_num)
        _ ≤ K * x ^ e := le_mul_of_one_le_right hK0 hxe
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hz := zetaReg_ne_zero_of_oneSided (reader k) (Dk k) (differentiable_Dk k)
    (fun t ht => Dk_real_ne_zero k (by linarith)) (locallyIntegrableOn_reader k) 3
    (integrableOn_tailFun_reader k) (reader_rel k) σ hσ e (max C K) he hone s hs
  rw [zetaReg_of_ne hs1] at hz
  exact right_ne_zero_of_mul hz

/-! ### Order 1 in closed form -/

/-- **The order-1 reader is the first Riesz mean**: `errK 1 x = Σ_{n ≤ x} (x − n)(Λ(n) − 1)` for `x ≥ 1`, the weight
`1 − n/x` up to the factor `x`. Abel summation. Proof path: names the smoothing of the Riesz door at order 1. -/
theorem errK_one_eq {x : ℝ} (hx : 1 ≤ x) :
    errK 1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * (Λ n - 1) := by
  let c : ℕ → ℝ := fun k => if k = 0 then 0 else Λ k - 1
  have hc0 : c 0 = 0 := by simp [c]
  have hsplit : ∀ (g : ℕ → ℝ) (n : ℕ), ∑ k ∈ Finset.Icc 0 n, g k * c k = ∑ k ∈ Finset.Icc 1 n, g k * (Λ k - 1) := by
    intro g n
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hc0, mul_zero, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have : c k = Λ k - 1 := by simp [c, Nat.one_le_iff_ne_zero.mp hk1]
    rw [this]
  have hC : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = err0 t := by
    intro t
    have := hsplit (fun _ => 1) ⌊t⌋₊
    simpa [err0] using this
  have hd : ∀ t : ℝ, deriv (fun u : ℝ => x - u) t = -1 := fun t => by simp
  have h := sum_mul_eq_sub_integral_mul₀ (f := fun u : ℝ => x - u) c hc0 x
    (fun t _ => by fun_prop)
    (by
      have : deriv (fun u : ℝ => x - u) = fun _ => (-1 : ℝ) := funext hd
      rw [this]
      exact integrableOn_const (by simp) )
  rw [hsplit (fun k => x - (k : ℝ)) ⌊x⌋₊] at h
  rw [errK_succ, intervalIntegral.integral_of_le hx, h]
  simp only [sub_self, zero_mul, zero_sub, hd, hC, neg_mul, one_mul, integral_neg, neg_neg]
  rfl

end RH.OneSided

#print axioms RH.OneSided.zeta_ne_zero_of_oneSided_exponent
#print axioms RH.OneSided.errK_one_eq
#print axioms RH.OneSided.reader_rel
#print axioms RH.OneSided.riemannHypothesis_of_oneSided_riesz
