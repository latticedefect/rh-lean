import RiemannHypothesis.LevyEnergy
import RHClose.HurwitzTail

/-!
# Brick 4d: `archKernel(τ) − archKernel(45)` as a finite head plus a Hurwitz series

`termK n τ − termK n 45 = dₙ(τ/2)`, `dₙ(c) = α/(α²+C²) − α/(α²+c²)` (`α = n + ¼`, `C = 45/2`), so
`archKernel(τ) − archKernel(45) = ∑ₙ dₙ(τ/2)` (`archKernel_sub`, from `LevyEnergy.archKernel_series`). The exact
geometric identity `α/(α²+c²) = ∑_{r<K}(−1)^r c^{2r}/α^{2r+1} + (−1)^K (c²/α²)^K·α/(α²+c²)` (`geom_expand`) turns the tail
`n ≥ N` into `∑_{1≤r<K} (−1)^r (C^{2r} − c^{2r}) Z_{2r+1}(N)` (the `r = 0` terms cancel) plus a remainder of size
`≤ 2C^{2K} Z_{2K+1}(N)` for `0 ≤ c ≤ C` (`archKernel_sub_decomp`). So `γ` and `log π` never enter the node values of
`m − μ`.

Reuse: `LevyEnergy.termK`, `archKernel_series`, `summable_termK`; `HurwitzTail.zTail`, `summable_z`.
-/

namespace RHClose.ArchKernelNode

open Finset Filter Topology RiemannHypothesis RiemannHypothesis.LevyEnergy RHClose.HurwitzTail

noncomputable section

/-- `αₙ = n + ¼`. -/
def α (n : ℕ) : ℝ := (n : ℝ) + 1 / 4

theorem α_pos (n : ℕ) : 0 < α n := by unfold α; positivity

/-- `dₙ(c) = α/(α²+C²) − α/(α²+c²)`, `C = 45/2`. -/
def dTerm (n : ℕ) (c : ℝ) : ℝ := α n / (α n ^ 2 + (45 / 2) ^ 2) - α n / (α n ^ 2 + c ^ 2)

theorem termK_sub (n : ℕ) (τ : ℝ) : termK n τ - termK n 45 = dTerm n (τ / 2) := by
  unfold termK dTerm α; ring

theorem summable_dTerm (τ : ℝ) : Summable fun n => dTerm n (τ / 2) :=
  ((summable_termK τ).sub (summable_termK 45)).congr fun n => termK_sub n τ

theorem archKernel_sub (τ : ℝ) : archKernel τ - archKernel 45 = ∑' n, dTerm n (τ / 2) := by
  rw [archKernel_series τ, archKernel_series 45, add_sub_add_left_eq_sub,
    ← (summable_termK τ).tsum_sub (summable_termK 45)]
  exact tsum_congr fun n => termK_sub n τ

/-- **The exact geometric identity.** -/
theorem geom_expand {a : ℝ} (ha : 0 < a) (c : ℝ) (K : ℕ) :
    a / (a ^ 2 + c ^ 2) = ∑ r ∈ range K, (-1 : ℝ) ^ r * c ^ (2 * r) / a ^ (2 * r + 1) +
      (-1 : ℝ) ^ K * (c ^ 2 / a ^ 2) ^ K * (a / (a ^ 2 + c ^ 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have h1 : a ^ 2 + c ^ 2 ≠ 0 := by positivity
    have h2 : a ≠ 0 := ha.ne'
    have key2 : (-1 : ℝ) ^ K * c ^ (2 * K) / a ^ (2 * K + 1) +
        (-1 : ℝ) ^ (K + 1) * (c ^ 2 / a ^ 2) ^ (K + 1) * (a / (a ^ 2 + c ^ 2)) =
        (-1 : ℝ) ^ K * (c ^ 2 / a ^ 2) ^ K * (a / (a ^ 2 + c ^ 2)) := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      field_simp
      ring
    linear_combination ih - key2

/-- The remainder after `K` terms, for one `n`. -/
def remTerm (K n : ℕ) (c : ℝ) : ℝ :=
  (-1 : ℝ) ^ K * ((45 / 2 : ℝ) ^ 2 / α n ^ 2) ^ K * (α n / (α n ^ 2 + (45 / 2) ^ 2)) -
    (-1 : ℝ) ^ K * (c ^ 2 / α n ^ 2) ^ K * (α n / (α n ^ 2 + c ^ 2))

theorem dTerm_expand (K n : ℕ) (c : ℝ) :
    dTerm n c = ∑ r ∈ Ico 1 K, (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - c ^ (2 * r)) * (1 / α n ^ (2 * r + 1)) +
      remTerm K n c := by
  have e1 := geom_expand (α_pos n) (45 / 2) K
  have e2 := geom_expand (α_pos n) c K
  unfold dTerm remTerm
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp
  · have hs : ∑ r ∈ range K, (-1 : ℝ) ^ r * (45 / 2 : ℝ) ^ (2 * r) / α n ^ (2 * r + 1) -
        ∑ r ∈ range K, (-1 : ℝ) ^ r * c ^ (2 * r) / α n ^ (2 * r + 1) =
        ∑ r ∈ Ico 1 K, (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - c ^ (2 * r)) * (1 / α n ^ (2 * r + 1)) := by
      rw [← sum_sub_distrib, sum_range_eq_add_Ico _ hK]
      simp only [mul_zero, pow_zero, sub_self, zero_add]
      refine sum_congr rfl fun r _ => ?_
      ring
    linear_combination e1 - e2 + hs

theorem one_div_α_pow_eq (j k N : ℕ) : 1 / α (k + N) ^ j = 1 / ((k : ℝ) + N + 1 / 4) ^ j := by
  unfold α; push_cast; ring_nf

theorem summable_α_pow {j : ℕ} (hj : 2 ≤ j) {N : ℕ} (hN : 1 ≤ N) :
    Summable fun k : ℕ => 1 / α (k + N) ^ j := by
  exact (summable_z hj hN).congr fun k => (one_div_α_pow_eq j k N).symm

theorem summable_remTerm (τ : ℝ) {K N : ℕ} (hN : 1 ≤ N) :
    Summable fun k : ℕ => remTerm K (k + N) (τ / 2) := by
  have hd : Summable fun k : ℕ => dTerm (k + N) (τ / 2) := (summable_nat_add_iff N).mpr (summable_dTerm τ)
  have hf : Summable fun k : ℕ => ∑ r ∈ Ico 1 K,
      (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - (τ / 2) ^ (2 * r)) * (1 / α (k + N) ^ (2 * r + 1)) := by
    refine summable_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
    exact (summable_α_pow (j := 2 * r + 1) (by omega) hN).mul_left _
  refine (hd.sub hf).congr fun k => ?_
  rw [dTerm_expand K (k + N) (τ / 2)]; ring

theorem abs_remTerm_le (K n : ℕ) {c : ℝ} (hc : |c| ≤ 45 / 2) :
    |remTerm K n c| ≤ 2 * (45 / 2 : ℝ) ^ (2 * K) * (1 / α n ^ (2 * K + 1)) := by
  have hα := α_pos n
  have piece : ∀ x : ℝ, 0 ≤ x → x ≤ (45 / 2) ^ 2 →
      |(-1 : ℝ) ^ K * (x / α n ^ 2) ^ K * (α n / (α n ^ 2 + x))| ≤ (45 / 2 : ℝ) ^ (2 * K) * (1 / α n ^ (2 * K + 1)) := by
    intro x hx hxC
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (x / α n ^ 2) ^ K), abs_of_pos (by positivity : 0 < α n / (α n ^ 2 + x))]
    have h1 : α n / (α n ^ 2 + x) ≤ 1 / α n := by
      rw [div_le_div_iff₀ (by positivity) hα]; nlinarith
    have h2 : (x / α n ^ 2) ^ K ≤ ((45 / 2) ^ 2 / α n ^ 2) ^ K :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hxC (by positivity)) K
    calc (x / α n ^ 2) ^ K * (α n / (α n ^ 2 + x)) ≤ ((45 / 2) ^ 2 / α n ^ 2) ^ K * (1 / α n) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (45 / 2 : ℝ) ^ (2 * K) * (1 / α n ^ (2 * K + 1)) := by
          rw [div_pow, ← pow_mul, ← pow_mul, pow_succ]; field_simp
  unfold remTerm
  refine (abs_sub _ _).trans ?_
  have hc2 : c ^ 2 ≤ (45 / 2) ^ 2 := by
    have := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2; simpa using this
  have := add_le_add (piece ((45 / 2) ^ 2) (by positivity) le_rfl) (piece (c ^ 2) (sq_nonneg c) hc2)
  linarith

/-- **`archKernel(τ) − archKernel(45)`: head, Hurwitz series, remainder.** For `|τ| ≤ 45`, `N ≥ 1`. -/
theorem archKernel_sub_decomp {τ : ℝ} (hτ : |τ| ≤ 45) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (hK : 1 ≤ K) :
    |archKernel τ - archKernel 45 -
        (∑ n ∈ range N, dTerm n (τ / 2) +
          ∑ r ∈ Ico 1 K, (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - (τ / 2) ^ (2 * r)) * zTail (2 * r + 1) N)| ≤
      2 * (45 / 2 : ℝ) ^ (2 * K) * zTail (2 * K + 1) N := by
  have hc : |τ / 2| ≤ 45 / 2 := by rw [abs_div, abs_two]; linarith
  rw [archKernel_sub, ← (summable_dTerm τ).sum_add_tsum_nat_add N]
  have htail : ∑' k : ℕ, dTerm (k + N) (τ / 2) =
      ∑ r ∈ Ico 1 K, (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - (τ / 2) ^ (2 * r)) * zTail (2 * r + 1) N +
        ∑' k : ℕ, remTerm K (k + N) (τ / 2) := by
    have hsum : ∀ r ∈ Ico 1 K, Summable fun k : ℕ =>
        (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - (τ / 2) ^ (2 * r)) * (1 / α (k + N) ^ (2 * r + 1)) := by
      intro r hr
      have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
      exact (summable_α_pow (j := 2 * r + 1) (by omega) hN).mul_left _
    rw [tsum_congr fun k => dTerm_expand K (k + N) (τ / 2),
      (summable_sum hsum).tsum_add (summable_remTerm τ hN), Summable.tsum_finsetSum hsum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [tsum_mul_left]
    unfold zTail
    congr 1
    exact tsum_congr fun k => one_div_α_pow_eq _ k N
  rw [htail]
  have key : ∑ n ∈ range N, dTerm n (τ / 2) +
      (∑ r ∈ Ico 1 K, (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - (τ / 2) ^ (2 * r)) * zTail (2 * r + 1) N +
        ∑' k : ℕ, remTerm K (k + N) (τ / 2)) -
      (∑ n ∈ range N, dTerm n (τ / 2) +
        ∑ r ∈ Ico 1 K, (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - (τ / 2) ^ (2 * r)) * zTail (2 * r + 1) N) =
      ∑' k : ℕ, remTerm K (k + N) (τ / 2) := by ring
  rw [key]
  have hs := summable_remTerm τ (K := K) hN
  have hb : Summable fun k : ℕ => 2 * (45 / 2 : ℝ) ^ (2 * K) * (1 / α (k + N) ^ (2 * K + 1)) :=
    (summable_α_pow (j := 2 * K + 1) (by omega) hN).mul_left _
  calc |∑' k : ℕ, remTerm K (k + N) (τ / 2)| ≤ ∑' k : ℕ, |remTerm K (k + N) (τ / 2)| := by
        have := norm_tsum_le_tsum_norm hs.norm
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' k : ℕ, 2 * (45 / 2 : ℝ) ^ (2 * K) * (1 / α (k + N) ^ (2 * K + 1)) :=
        hs.abs.tsum_le_tsum (fun k => abs_remTerm_le K (k + N) hc) hb
    _ = 2 * (45 / 2 : ℝ) ^ (2 * K) * zTail (2 * K + 1) N := by
        rw [tsum_mul_left]; unfold zTail
        congr 1
        exact tsum_congr fun k => one_div_α_pow_eq _ k N

end
end RHClose.ArchKernelNode

#print axioms RHClose.ArchKernelNode.archKernel_sub
#print axioms RHClose.ArchKernelNode.geom_expand
#print axioms RHClose.ArchKernelNode.dTerm_expand
#print axioms RHClose.ArchKernelNode.archKernel_sub_decomp
