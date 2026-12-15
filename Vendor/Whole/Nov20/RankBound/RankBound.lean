-- MOVED from intake/raw/plans_2026-11-20/rank_bound/RankBound.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.GzAuxiliary.GzAuxiliary

/-!
# RankBound — the count over many nodes, paid once

The statement shape is taken from the outside tree's per-unit bound
`each_unit_bound_statement` (`Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`, used as
`ch_top`, `…/DedekindLFunctions/LandauTheorems/ChTop.lean:37`): the sum over `t ∈ TT` and the `m` nodes `j` of the inert-prime
counts `ASK (a t) t (w u0 j)` is at most the sum of the main terms plus one error that carries no factor `m`; in that tree the
bound is an input (`SizeData₂`, reduced to the single pointwise inequality by `exists_data_completion`,
`…/ChainSlopeWindows/PChain.lean:306`). Here it is stated on our objects, `Sz` and `Gz` of `RH.GzDoor`, and the definitions and
proofs are ours.

`RankAux y c E`: an integer whose divisibility dominates the weighted count `Σ_j c_j Sz(y_j)` over finitely many nodes `y_j`,
with `log |N| ≤ Σ_j c_j (y_j log y_j − (1 + γ) y_j) + E`. Then `Σ_j c_j Gz(y_j) ≤ E`, and for nodes in `[x, x + 1]` with total
weight `W`, `Gz x ≤ E / W + log (x + 1)`. `RankBoundHyp` (nodes of total weight `≥ x^{1/2−ε}` and excess `C x^{1+ε}` at every large
`x`) gives RH, and contains the multiplicity door's hypothesis (all nodes at `x`, weight one each).
-/

set_option autoImplicit false

namespace RH.RankBound

open RH.GzDoor RH.GzAuxiliary

open scoped ArithmeticFunction

/-- `Sz` is monotone on `[0, ∞)`: `Sz x ≤ Sz y` for `0 ≤ x ≤ y`. On the proof path it moves the count from a node `y ≥ x` back
to `x`. -/
theorem Sz_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Sz x ≤ Sz y := by
  unfold Sz
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy)
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (x / n - 1)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (y / n - 1) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
        have : x / n ≤ y / n := div_le_div_of_nonneg_right hxy hnpos.le
        linarith
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (y / n - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
        have hn' := Finset.mem_Icc.1 hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn'.1
        have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hn'.2) (Nat.floor_le (le_trans hx hxy))
        refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
        rw [sub_nonneg, le_div_iff₀ hnpos, one_mul]
        exact hny

/-- For `0 < x ≤ y`, `(y log y − (1 + γ) y) − (x log x − (1 + γ) x) ≤ (y − x) log y`. On the proof path it bounds the change of
the main term between a node and `x`. -/
theorem main_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y * Real.log y - (1 + Real.eulerMascheroniConstant) * y)
      - (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x) ≤ (y - x) * Real.log y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hγ : 0 ≤ Real.eulerMascheroniConstant :=
    le_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant.le
  have hq : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hq
  have hq' : x * (Real.log y - Real.log x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hq hx.le
    have e : x * (y / x - 1) = y - x := by field_simp
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) hγ]

/-- For `0 < x ≤ y`, `Gz x ≤ Gz y + (y − x) log y`. On the proof path it moves the Guinand–Weil sum from a node `y ≥ x` to
`x`. -/
theorem Gz_le_Gz_add {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Gz x ≤ Gz y + (y - x) * Real.log y := by
  have h1 := Sz_mono hx.le hxy
  have h2 := main_sub_le hx hxy
  unfold Gz
  linarith

/-- For `x ≥ 0`, `log (x + 1) ≤ 2 √x`. On the proof path it bounds the cost of moving nodes in `[x, x + 1]` to `x` by the
door's square root. -/
theorem log_add_one_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (x + 1) ≤ 2 * Real.sqrt x := by
  have hx1 : 0 < x + 1 := by linarith
  have hs : Real.log (Real.sqrt (x + 1)) = Real.log (x + 1) / 2 := Real.log_sqrt hx1.le
  have hspos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 hx1
  have hl := Real.log_le_sub_one_of_pos hspos
  have hsq : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hx
    nlinarith [Real.sqrt_nonneg x]
  linarith

/-- An auxiliary integer over the nodes `y : ι → ℝ` with weights `c : ι → ℝ` and excess `E`: a nonzero integer `N`, divisible by
`p^{mult p}` for the primes `p ∈ S`, the divisibility dominating `Σ_j c_j Sz(y_j)`, and
`log |N| ≤ Σ_j c_j (y_j log y_j − (1 + γ) y_j) + E`. On the proof path it is the object the rank bound supplies: the count over
all nodes with the excess paid once. -/
structure RankAux {ι : Type} [Fintype ι] (y c : ι → ℝ) (E : ℝ) where
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  N : ℤ
  ne_zero : N ≠ 0
  dvd : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ N
  count : ∑ j, c j * Sz (y j) ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p
  size : Real.log |(N : ℝ)| ≤
    ∑ j, c j * (y j * Real.log (y j) - (1 + Real.eulerMascheroniConstant) * y j) + E

/-- An auxiliary integer over nodes `y` with weights `c` and excess `E` gives `Σ_j c_j Gz(y_j) ≤ E`. On the proof path it is the
Stepanov count over all nodes at once: the total of the `Gz` values is bounded by one excess. -/
theorem sum_Gz_le {ι : Type} [Fintype ι] {y c : ι → ℝ} {E : ℝ} (A : RankAux y c E) :
    ∑ j, c j * Gz (y j) ≤ E := by
  have h := RH.StepanovM5.sum_mult_log_le_log_abs A.prime A.mult A.ne_zero A.dvd
  have h1 := A.count
  have h2 := A.size
  have hG : ∑ j, c j * Gz (y j) = ∑ j, c j * Sz (y j)
      - ∑ j, c j * (y j * Real.log (y j) - (1 + Real.eulerMascheroniConstant) * y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Gz; ring
  linarith

/-- For `x ≥ 1`, nodes `y_j ∈ [x, x + 1]`, weights `c_j ≥ 0` of positive total `W`, an auxiliary integer over them with excess
`E` gives `Gz x ≤ E / W + log (x + 1)`. On the proof path it turns the count over the nodes into the bound at `x` that the
`Gz` door asks for. -/
theorem Gz_le_of_rankAux {ι : Type} [Fintype ι] {x E : ℝ} {y c : ι → ℝ} (hx : 1 ≤ x)
    (hy : ∀ j, x ≤ y j ∧ y j ≤ x + 1) (hc : ∀ j, 0 ≤ c j) (hW : 0 < ∑ j, c j)
    (A : RankAux y c E) : Gz x ≤ E / (∑ j, c j) + Real.log (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hS := sum_Gz_le A
  have hj : ∀ j, c j * Gz x ≤ c j * Gz (y j) + c j * Real.log (x + 1) := by
    intro j
    have h1 := Gz_le_Gz_add hx0 (hy j).1
    have hy0 : 0 < y j := lt_of_lt_of_le hx0 (hy j).1
    have hly : 0 ≤ Real.log (y j) := Real.log_nonneg (le_trans hx (hy j).1)
    have hl : Real.log (y j) ≤ Real.log (x + 1) := Real.log_le_log hy0 (hy j).2
    have h2 : (y j - x) * Real.log (y j) ≤ Real.log (x + 1) := by
      have hd0 : 0 ≤ y j - x := sub_nonneg.2 (hy j).1
      have hd1 : y j - x ≤ 1 := by linarith [(hy j).2]
      nlinarith
    have h3 : Gz x ≤ Gz (y j) + Real.log (x + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h3 (hc j)
    linarith [this, show c j * (Gz (y j) + Real.log (x + 1)) = c j * Gz (y j) + c j * Real.log (x + 1)
      from by ring]
  have hsum : (∑ j, c j) * Gz x ≤ E + (∑ j, c j) * Real.log (x + 1) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at this
    linarith
  rw [div_add' _ _ _ hW.ne', le_div_iff₀ hW]
  linarith

/-- **The rank bound on our objects.** For every `ε > 0` there are `C, X0` such that at every `x ≥ X0` there are finitely many
nodes `y_j ∈ [x, x + 1]` with weights `c_j ≥ 0` of total at least `x^{1/2−ε}` and an auxiliary integer over them with excess
`C x^{1+ε}`. On the proof path it is the outside tree's per-unit bound (the counts of all `m` nodes against their main terms,
one error) read on `Sz`: the input that feeds the `Gz` door from above. -/
def RankBoundHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    ∃ (n : ℕ) (y c : Fin n → ℝ), (∀ j, x ≤ y j ∧ y j ≤ x + 1) ∧ (∀ j, 0 ≤ c j) ∧
      x ^ (1 / 2 - ε) ≤ ∑ j, c j ∧ Nonempty (RankAux y c (C * x ^ (1 + ε)))

/-- **Door: the rank bound gives the Riemann hypothesis.** On the proof path it is the Stepanov count over many nodes feeding
the `Gz` door from above, the excess of order `x^{1+ε}` paid once against a total weight `x^{1/2−ε}`. -/
theorem riemannHypothesis_of_rankBound (h : RankBoundHyp) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_Gz_bound 1 (Or.inl rfl) fun ε hε => ?_
  obtain ⟨C, X0, hX⟩ := h (ε / 2) (by linarith)
  refine ⟨max C 0 + 2, max X0 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  obtain ⟨n, y, c, hy, hc, hW, ⟨A⟩⟩ := hX x (le_trans (le_max_left _ _) hx)
  have hapos : 0 < x ^ (1 / 2 - ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hWpos : 0 < ∑ j, c j := lt_of_lt_of_le hapos hW
  have hG := Gz_le_of_rankAux hx1 hy hc hWpos A
  have hbpos : 0 < x ^ (1 + ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hC : C * x ^ (1 + ε / 2) ≤ max C 0 * x ^ (1 + ε / 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hbpos.le
  have hnum : 0 ≤ max C 0 * x ^ (1 + ε / 2) := mul_nonneg (le_max_right _ _) hbpos.le
  have hpow : x ^ (1 + ε / 2) / x ^ (1 / 2 - ε / 2) = x ^ (1 / 2 + ε) := by
    rw [← Real.rpow_sub hxpos]; ring_nf
  have hE : C * x ^ (1 + ε / 2) / (∑ j, c j) ≤ max C 0 * x ^ (1 / 2 + ε) :=
    calc C * x ^ (1 + ε / 2) / (∑ j, c j) ≤ max C 0 * x ^ (1 + ε / 2) / (∑ j, c j) :=
          div_le_div_of_nonneg_right hC hWpos.le
      _ ≤ max C 0 * x ^ (1 + ε / 2) / x ^ (1 / 2 - ε / 2) := div_le_div_of_nonneg_left hnum hapos hW
      _ = max C 0 * x ^ (1 / 2 + ε) := by rw [mul_div_assoc, hpow]
  have hlog : Real.log (x + 1) ≤ 2 * x ^ (1 / 2 + ε) := by
    have h1 := log_add_one_le_two_sqrt hxpos.le
    have h2 : Real.sqrt x ≤ x ^ (1 / 2 + ε) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  calc 1 * Gz x = Gz x := one_mul _
    _ ≤ C * x ^ (1 + ε / 2) / (∑ j, c j) + Real.log (x + 1) := hG
    _ ≤ max C 0 * x ^ (1 / 2 + ε) + 2 * x ^ (1 / 2 + ε) := add_le_add hE hlog
    _ = (max C 0 + 2) * x ^ (1 / 2 + ε) := by ring

/-- An auxiliary integer of multiplicity `m` at `x` with excess `E` is an auxiliary integer over the `m` nodes all at `x`, each
of weight one, with excess `E`. On the proof path it places the multiplicity door inside the rank bound: equal nodes are the
case where the `m` counts are the same count. -/
def toRankAux {x E : ℝ} {m : ℕ} (A : GzAuxM x m E) :
    RankAux (fun _ : Fin m => x) (fun _ => (1 : ℝ)) E where
  S := A.S
  prime := A.prime
  mult := A.mult
  N := A.N
  ne_zero := A.ne_zero
  dvd := A.dvd
  count := by simpa using A.count
  size := by
    have h := A.size
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    exact h

/-- The multiplicity door's hypothesis implies the rank bound. On the proof path it shows the rank bound is the weaker input:
every supply of multiplicity auxiliaries is a supply of node auxiliaries. -/
theorem rankBound_of_gzAuxM
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      ∃ m : ℕ, x ^ (1 / 2 - ε) ≤ m ∧ Nonempty (GzAuxM x m (C * x ^ (1 + ε)))) : RankBoundHyp := by
  intro ε hε
  obtain ⟨C, X0, hX⟩ := h ε hε
  refine ⟨C, X0, fun x hx => ?_⟩
  obtain ⟨m, hm, ⟨A⟩⟩ := hX x hx
  refine ⟨m, fun _ => x, fun _ => 1, fun _ => ⟨le_refl _, by linarith⟩, fun _ => zero_le_one, ?_, ⟨toRankAux A⟩⟩
  simpa using hm

end RH.RankBound
