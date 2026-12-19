import Vendor.Whole.Nov18.TwoSheets
import Vendor.Whole.Dec18.TurokCmHartnollMp.SpinHalf

/-!
# The code is the glue: the zeta of the Hamming and Golay codes is over-extremal holes at `q = 2`

The Hamming code glues `E₈`, and the Golay code glues the Leech lattice, its twisted sheet (`RH.TwoSheets`). Duursma
attaches to a binary code of length `n` and minimum distances `d = d⊥` a zeta polynomial `P(T)`, of degree
`n + 2 − 2d`, through his defining relation: the `T^{n−d}` coefficient of
`P(T)/((1 − T)(1 − 2T)) · (xT + y(1 − T))^n` is `W(x, y) − xⁿ`, where `W` is the weight enumerator. In coefficient form
(`cf`, `duursma`) this is a finite identity, one row per monomial `x^j y^{n−j}`.

**The two codes.** The weight counts come from the record's kernel enumeration of the actual codewords
(`RH.TwoSheets.qr7_enumerator`, `golay_enumerator`).
* **Hamming** `[8, 4, 4]`: `P = (1 + 2T + 2T²)/5` (`hamming_duursma`).
* **Golay** `[24, 12, 8]`: `P = (13 + 78T + 260T² + 624T³ + 1182T⁴ + 1836T⁵ + 2364T⁶ + 2496T⁷ + 2080T⁸ + 1248T⁹ +
  416T¹⁰)/12597` (`golay_duursma`).

**The functional equation is self-duality** (`hamming_functional`, `golay_functional`): `P(T) = 2^g T^{2g} P(1/(2T))`
with `g = 1, 5`. This is the code's sheet swap.

**RH for the codes.** Every zero has `‖T‖² = ½`, i.e. `T = 2^{−s}` with `Re s = ½`.
* Hamming (`hamming_rh`): one hole at `q = 2`, trace `−2`, horizons `−1 ± i`, the Gaussian prime over 2
  (`hamming_hole`).
* Golay: `P = (13/12597) ∏ (1 − aᵢT + 2T²)` over five real traces `aᵢ`, each `aᵢ² < 8` (`golay_factor`), so every zero
  has `‖T‖² = ½` (`golay_rh`) and every hole is over-extremal (`golay_holes`).
-/

set_option autoImplicit false

namespace RH.CodeZeta

open Finset Polynomial

/-! ## 1. Duursma's relation in coefficient form -/

/-- `bin m e = C(m, e)`, computed as `m(m − 1)⋯(m − e + 1)/e!`. -/
def bin (m e : ℕ) : ℕ := m.descFactorial e / e.factorial

theorem bin_eq_choose (m e : ℕ) : bin m e = m.choose e := (Nat.choose_eq_descFactorial_div_factorial m e).symm

/-- The coefficient of `x^j y^{n−j} T^m` in `(xT + y(1 − T))ⁿ`: `C(n, j)·C(n − j, m − j)·(−1)^{m−j}`. -/
def cf (n j m : ℕ) : ℤ :=
  if j ≤ m ∧ m ≤ n then ((bin n j * bin (n - j) (m - j) : ℕ) : ℤ) * (-1) ^ (m - j) else 0

/-- **Duursma's relation, coefficient of `x^j y^{n−j}`**: the `T^N` coefficient of
`P(T)·∑ₖ (2^{k+1} − 1)Tᵏ·(xT + y(1 − T))ⁿ`, where `∑ (2^{k+1} − 1)Tᵏ = 1/((1 − T)(1 − 2T))`. -/
def duursma (n N : ℕ) (P : List ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range P.length, P.getD i 0 * ∑ k ∈ range (N + 1 - i), ((2 : ℤ) ^ (k + 1) - 1) * cf n j (N - i - k)

/-- `(1 − T)(1 − 2T)·∑_{k<K} (2^{k+1} − 1)Tᵏ = 1 − (2^{K+1} − 1)T^K + (2^{K+1} − 2)T^{K+1}`: the series is
`1/((1 − T)(1 − 2T))`. -/
theorem series_inverse (T : ℚ) (K : ℕ) :
    (1 - T) * (1 - 2 * T) * ∑ k ∈ range K, ((2 : ℚ) ^ (k + 1) - 1) * T ^ k =
      1 - (2 ^ (K + 1) - 1) * T ^ K + (2 ^ (K + 1) - 2) * T ^ (K + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-! ## 2. The Hamming code -/

/-- The Hamming weight distribution, counted from the record's codewords. -/
def hamA (w : ℕ) : ℤ := ((RH.TwoSheets.qr7Words.map (RH.TwoSheets.wt 8)).count w : ℤ)

/-- `5P = 1 + 2T + 2T²`. -/
def hamPz : List ℤ := [1, 2, 2]

/-- **Hamming's zeta polynomial**: `P = (1 + 2T + 2T²)/5` satisfies Duursma's relation with the code's enumerator
`x⁸ + 14x⁴y⁴ + y⁸`. -/
theorem hamming_duursma : ∀ j : Fin 9, duursma 8 4 hamPz j = 5 * (hamA (8 - j) - if (j : ℕ) = 8 then 1 else 0) := by
  decide +kernel

/-- **The functional equation**: `1 + 2T + 2T² = 2T²(1 + 2/(2T) + 2/(2T)²)`. -/
theorem hamming_functional {T : ℂ} (hT : T ≠ 0) :
    1 + 2 * T + 2 * T ^ 2 = 2 * T ^ 2 * (1 + 2 * (1 / (2 * T)) + 2 * (1 / (2 * T)) ^ 2) := by
  field_simp
  ring

/-- **RH for the Hamming code**: every zero of `1 + 2T + 2T²` has `‖T‖² = ½`. -/
theorem hamming_rh {T : ℂ} (h : 1 + 2 * T + 2 * T ^ 2 = 0) : ‖T‖ ^ 2 = 1 / 2 := by
  have h' : T ^ 2 - ((-1 : ℝ) : ℂ) * T + ((1 / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination (1 / 2 : ℂ) * h
  exact RH.SpinHalf.root_norm_sq (by norm_num) h'

/-- **The Hamming hole**: in `α = 1/T` the zeta is `α² + 2α + 2`, the hole of trace `−2` at `q = 2`: over-extremal, with
horizons `−1 ± i`, the Gaussian prime over 2. -/
theorem hamming_hole :
    (-2 : ℝ) ^ 2 < 4 * 2 ∧ (∀ r : ℝ, RH.HeckeHoles.kerrDelta (-2 / 4) (√2 / 2) r ≠ 0) ∧
      (-1 + Complex.I) ^ 2 + 2 * (-1 + Complex.I) + 2 = 0 ∧ (-1 - Complex.I) ^ 2 + 2 * (-1 - Complex.I) + 2 = 0 := by
  refine ⟨by norm_num, (RH.HeckeHoles.hole_no_horizon_iff (by norm_num) _).2 (by norm_num), ?_, ?_⟩ <;>
    linear_combination Complex.I_sq

/-! ## 3. The Golay code -/

/-- The Golay weight distribution, counted from the record's codewords. -/
def golayA (w : ℕ) : ℤ := ((RH.TwoSheets.golayWords.map (RH.TwoSheets.wt 24)).count w : ℤ)

/-- `12597P`. -/
def golayPz : List ℤ := [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416]

/-- **Golay's zeta polynomial** satisfies Duursma's relation with the code's enumerator
`x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴`. -/
theorem golay_duursma :
    ∀ j : Fin 25, duursma 24 16 golayPz j = 12597 * (golayA (24 - j) - if (j : ℕ) = 24 then 1 else 0) := by
  decide +kernel

/-- `12597·P(T)`. -/
def pz (T : ℂ) : ℂ :=
  13 + 78 * T + 260 * T ^ 2 + 624 * T ^ 3 + 1182 * T ^ 4 + 1836 * T ^ 5 + 2364 * T ^ 6 + 2496 * T ^ 7 + 2080 * T ^ 8 +
    1248 * T ^ 9 + 416 * T ^ 10

theorem pz_eq_list (T : ℂ) : pz T = ∑ i ∈ range golayPz.length, (golayPz.getD i 0 : ℂ) * T ^ i := by
  simp [pz, golayPz, sum_range_succ]

/-- **The functional equation**: `P(T) = 2⁵T¹⁰P(1/(2T))`. -/
theorem golay_functional {T : ℂ} (hT : T ≠ 0) : pz T = 2 ^ 5 * T ^ 10 * pz (1 / (2 * T)) := by
  unfold pz
  field_simp
  ring

/-- `13·Q(z)`, `Q = ∏ (z − aᵢ)` over the five hole traces. -/
def q13 (z : ℂ) : ℂ := 13 * z ^ 5 + 78 * z ^ 4 + 130 * z ^ 3 - 118 * z - 36

/-- **Five holes**: `P(T) = T⁵·Q(1/T + 2T)`, since `1 − aT + 2T² = T(1/T + 2T − a)`. -/
theorem pz_eq_q13 {T : ℂ} (hT : T ≠ 0) : pz T = T ^ 5 * q13 (1 / T + 2 * T) := by
  unfold pz q13
  field_simp
  ring

/-- `Q` on the reals. -/
def q13R (z : ℝ) : ℝ := 13 * z ^ 5 + 78 * z ^ 4 + 130 * z ^ 3 - 118 * z - 36

theorem q13R_continuous : Continuous q13R := by unfold q13R; fun_prop

/-- A sign change of `Q` on `[a, b]` gives a root inside. -/
theorem root_of_sign {a b : ℝ} (hab : a ≤ b) (h : q13R a * q13R b < 0) : ∃ r ∈ Set.Ioo a b, q13R r = 0 := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo' hab q13R_continuous.continuousOn ⟨hb, ha⟩
    exact ⟨r, hr, h0⟩
  · obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo hab q13R_continuous.continuousOn ⟨ha, hb⟩
    exact ⟨r, hr, h0⟩

/-- **The five traces**: `Q` has five real roots in `(−2.8, −2.7)`, `(−2.4, −2.3)`, `(−1.5, −1.4)`, `(−0.4, −0.3)`,
`(0.8, 0.9)`. -/
theorem five_traces :
    ∃ a₁ a₂ a₃ a₄ a₅ : ℝ, a₁ ∈ Set.Ioo (-14 / 5) (-27 / 10) ∧ a₂ ∈ Set.Ioo (-12 / 5) (-23 / 10) ∧
      a₃ ∈ Set.Ioo (-3 / 2) (-7 / 5) ∧ a₄ ∈ Set.Ioo (-2 / 5) (-3 / 10) ∧ a₅ ∈ Set.Ioo (4 / 5) (9 / 10) ∧
      q13R a₁ = 0 ∧ q13R a₂ = 0 ∧ q13R a₃ = 0 ∧ q13R a₄ = 0 ∧ q13R a₅ = 0 := by
  obtain ⟨a₁, h₁, e₁⟩ := root_of_sign (a := -14 / 5) (b := -27 / 10) (by norm_num) (by unfold q13R; norm_num)
  obtain ⟨a₂, h₂, e₂⟩ := root_of_sign (a := -12 / 5) (b := -23 / 10) (by norm_num) (by unfold q13R; norm_num)
  obtain ⟨a₃, h₃, e₃⟩ := root_of_sign (a := -3 / 2) (b := -7 / 5) (by norm_num) (by unfold q13R; norm_num)
  obtain ⟨a₄, h₄, e₄⟩ := root_of_sign (a := -2 / 5) (b := -3 / 10) (by norm_num) (by unfold q13R; norm_num)
  obtain ⟨a₅, h₅, e₅⟩ := root_of_sign (a := 4 / 5) (b := 9 / 10) (by norm_num) (by unfold q13R; norm_num)
  exact ⟨a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅, e₁, e₂, e₃, e₄, e₅⟩

/-- `Q/13` as a monic polynomial over `ℂ`. -/
noncomputable def qPoly : ℂ[X] :=
  X ^ 5 + C 6 * X ^ 4 + C 10 * X ^ 3 - C (118 / 13) * X - C (36 / 13)

theorem qPoly_eval (z : ℂ) : qPoly.eval z = q13 z / 13 := by
  simp [qPoly, q13]
  ring

theorem qPoly_monic : qPoly.Monic := by
  unfold qPoly
  monicity!

theorem qPoly_natDegree : qPoly.natDegree = 5 := by
  unfold qPoly
  compute_degree!

/-- **`Q` is the product over the five traces**: `Q(z) = 13 ∏ (z − aᵢ)`. -/
theorem q13_factor : ∃ a₁ a₂ a₃ a₄ a₅ : ℝ, a₁ ^ 2 < 8 ∧ a₂ ^ 2 < 8 ∧ a₃ ^ 2 < 8 ∧ a₄ ^ 2 < 8 ∧ a₅ ^ 2 < 8 ∧
    ∀ z : ℂ, q13 z = 13 * ((z - a₁) * (z - a₂) * (z - a₃) * (z - a₄) * (z - a₅)) := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅, e₁, e₂, e₃, e₄, e₅⟩ := five_traces
  have hroot : ∀ a : ℝ, q13R a = 0 → (a : ℂ) ∈ qPoly.roots := by
    intro a ha
    rw [mem_roots qPoly_monic.ne_zero, IsRoot, qPoly_eval]
    have : q13 (a : ℂ) = ((q13R a : ℝ) : ℂ) := by unfold q13 q13R; push_cast; ring
    rw [this, ha]
    simp
  have hnodupR : [a₁, a₂, a₃, a₄, a₅].Nodup := by
    obtain ⟨l₁, u₁⟩ := h₁; obtain ⟨l₂, u₂⟩ := h₂; obtain ⟨l₃, u₃⟩ := h₃; obtain ⟨l₄, u₄⟩ := h₄; obtain ⟨l₅, u₅⟩ := h₅
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    and_intros
    all_goals (intro h; linarith)
  set S : Multiset ℂ := (([a₁, a₂, a₃, a₄, a₅].map (fun a : ℝ => (a : ℂ)) : List ℂ) : Multiset ℂ) with hS
  have hnodup : S.Nodup := Multiset.coe_nodup.2 (hnodupR.map Complex.ofReal_injective)
  have hle : S ≤ qPoly.roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro z hz
    simp only [hS, Multiset.mem_coe, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rcases ha with rfl | rfl | rfl | rfl | rfl
    exacts [hroot _ e₁, hroot _ e₂, hroot _ e₃, hroot _ e₄, hroot _ e₅]
  have hcard : Multiset.card qPoly.roots ≤ Multiset.card S := by
    have := card_roots' qPoly
    rw [qPoly_natDegree] at this
    simpa [hS] using this
  have heq : S = qPoly.roots := Multiset.eq_of_le_of_card_le hle hcard
  have hsplit : (qPoly.roots.map fun a => X - C a).prod = qPoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq qPoly_monic (by rw [← heq, qPoly_natDegree]; simp [hS])
  have sq8 : ∀ {a l u : ℝ}, l < a → a < u → -14 / 5 ≤ l → u ≤ 9 / 10 → a ^ 2 < 8 := by
    intro a l u hl hu hl' hu'
    nlinarith
  refine ⟨a₁, a₂, a₃, a₄, a₅, sq8 h₁.1 h₁.2 (by norm_num) (by norm_num), sq8 h₂.1 h₂.2 (by norm_num) (by norm_num),
    sq8 h₃.1 h₃.2 (by norm_num) (by norm_num), sq8 h₄.1 h₄.2 (by norm_num) (by norm_num),
    sq8 h₅.1 h₅.2 (by norm_num) (by norm_num), fun z => ?_⟩
  have hz := congrArg (eval z) hsplit
  rw [← heq, qPoly_eval] at hz
  simp only [hS, Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    eval_mul, eval_sub, eval_X, eval_C, mul_one] at hz
  have : q13 z = 13 * (q13 z / 13) := by ring
  rw [this, ← hz]
  ring

/-- **Golay's zeta is five holes**: `12597·P(T) = 13 ∏ (1 − aᵢT + 2T²)` with every `aᵢ² < 8`. -/
theorem golay_factor : ∃ a₁ a₂ a₃ a₄ a₅ : ℝ, a₁ ^ 2 < 8 ∧ a₂ ^ 2 < 8 ∧ a₃ ^ 2 < 8 ∧ a₄ ^ 2 < 8 ∧ a₅ ^ 2 < 8 ∧
    ∀ T : ℂ, pz T = 13 * ((1 - a₁ * T + 2 * T ^ 2) * (1 - a₂ * T + 2 * T ^ 2) * (1 - a₃ * T + 2 * T ^ 2) *
      (1 - a₄ * T + 2 * T ^ 2) * (1 - a₅ * T + 2 * T ^ 2)) := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, s₁, s₂, s₃, s₄, s₅, hq⟩ := q13_factor
  refine ⟨a₁, a₂, a₃, a₄, a₅, s₁, s₂, s₃, s₄, s₅, fun T => ?_⟩
  by_cases hT : T = 0
  · subst hT
    simp [pz]
  · rw [pz_eq_q13 hT, hq]
    field_simp
    ring

/-- **RH for the Golay code**: every zero of its zeta polynomial has `‖T‖² = ½`, i.e. `T = 2^{−s}` with `Re s = ½`. -/
theorem golay_rh {T : ℂ} (h : pz T = 0) : ‖T‖ ^ 2 = 1 / 2 := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, s₁, s₂, s₃, s₄, s₅, hf⟩ := golay_factor
  rw [hf] at h
  have key : ∀ a : ℝ, a ^ 2 < 8 → 1 - a * T + 2 * T ^ 2 = 0 → ‖T‖ ^ 2 = 1 / 2 := by
    intro a ha h0
    have h' : T ^ 2 - ((a / 2 : ℝ) : ℂ) * T + ((1 / 2 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination (1 / 2 : ℂ) * h0
    exact RH.SpinHalf.root_norm_sq (by nlinarith) h'
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
  rcases h with (((h | h) | h) | h) | h
  exacts [key a₁ s₁ h, key a₂ s₂ h, key a₃ s₃ h, key a₄ s₄ h, key a₅ s₅ h]

/-- **Every Golay hole is over-extremal at `q = 2`**: the hole `M = aᵢ/4`, spin `√2/2` has no real horizon. -/
theorem golay_holes : ∃ a₁ a₂ a₃ a₄ a₅ : ℝ,
    (∀ a ∈ [a₁, a₂, a₃, a₄, a₅], ∀ r : ℝ, RH.HeckeHoles.kerrDelta (a / 4) (√2 / 2) r ≠ 0) ∧
    ∀ T : ℂ, pz T = 13 * ((1 - a₁ * T + 2 * T ^ 2) * (1 - a₂ * T + 2 * T ^ 2) * (1 - a₃ * T + 2 * T ^ 2) *
      (1 - a₄ * T + 2 * T ^ 2) * (1 - a₅ * T + 2 * T ^ 2)) := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, s₁, s₂, s₃, s₄, s₅, hf⟩ := golay_factor
  refine ⟨a₁, a₂, a₃, a₄, a₅, fun a ha => ?_, hf⟩
  have hs : a ^ 2 < 4 * 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> linarith
  exact (RH.HeckeHoles.hole_no_horizon_iff (by norm_num) a).2 hs

/-! ## 4. The seam -/

/-- **The code zeta.**
- Hamming: `P = (1 + 2T + 2T²)/5` satisfies Duursma's relation with the code's enumerator, satisfies the functional
  equation, and every zero has `‖T‖² = ½`. In `α = 1/T` it is one over-extremal hole at `q = 2` with horizons `−1 ± i`.
- Golay: `P = 12597⁻¹(13 + ⋯ + 416T¹⁰)` satisfies Duursma's relation, satisfies the functional equation, and is five
  over-extremal holes at `q = 2`, so every zero has `‖T‖² = ½`. -/
theorem code_zeta :
    (∀ j : Fin 9, duursma 8 4 hamPz j = 5 * (hamA (8 - j) - if (j : ℕ) = 8 then 1 else 0)) ∧
      (∀ {T : ℂ}, T ≠ 0 → 1 + 2 * T + 2 * T ^ 2 = 2 * T ^ 2 * (1 + 2 * (1 / (2 * T)) + 2 * (1 / (2 * T)) ^ 2)) ∧
      (∀ {T : ℂ}, 1 + 2 * T + 2 * T ^ 2 = 0 → ‖T‖ ^ 2 = 1 / 2) ∧
      (∀ j : Fin 25, duursma 24 16 golayPz j = 12597 * (golayA (24 - j) - if (j : ℕ) = 24 then 1 else 0)) ∧
      (∀ {T : ℂ}, T ≠ 0 → pz T = 2 ^ 5 * T ^ 10 * pz (1 / (2 * T))) ∧
      (∀ {T : ℂ}, pz T = 0 → ‖T‖ ^ 2 = 1 / 2) :=
  ⟨hamming_duursma, hamming_functional, hamming_rh, golay_duursma, golay_functional, golay_rh⟩

end RH.CodeZeta
