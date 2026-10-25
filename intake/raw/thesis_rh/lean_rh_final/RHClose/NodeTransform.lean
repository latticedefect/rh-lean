import RHClose.LegendreCosTransform
import RHClose.IntMatrixCheck

/-!
# Brick 4d: the Legendre–cosine series at a rational point, as integers the kernel evaluates

At `u = P/Q` the truncated series `2∑_{m<J} tₘ sᵢₘ`, `tₘ = (−1)^m u^{2m}/(2m)!`, `sᵢₘ = legMoment i m`, is computed by
integer arithmetic at scale `2^p`, with every rounding counted:

* `sTab q i m = ∑ⱼ ⌊2^q·2^{2i}cᵢⱼ / (2^{2i}(2j+2m+1))⌋` with `2^{2i}cᵢⱼ = (−1)^{i−j}C(2i,i−j)C(2i+2j,2i)` (binomials through
  factorials: `chooseF`, since Mathlib's Pascal-recursive `Nat.choose` is not kernel-evaluable at `n ≈ 180`);
  `|sᵢₘ − sTab/2^q| ≤ (i+1)/2^q` (`abs_legMoment_sub_sTab`).
* `tSeq`: `T₀ = 2^p`, `T_{m+1} = ⌊−TₘP²/(Q²(2m+1)(2m+2))⌋`, with the error count `E_{m+1} = ⌊EₘP²/D⌋ + 2`;
  `|tₘ − Tₘ/2^p| ≤ Eₘ/2^p` (`tSeq_encl`).
* `gVal`/`gErr`: `∑ₘ ⌊2Tₘsₘ/2^q⌋` and `∑ₘ (⌊2((|Tₘ|+Eₘ)(i+1) + |sₘ|Eₘ)/2^q⌋ + 2)` over lists;
  **`|2∑_{m<J} tₘ sᵢₘ − gVal/2^p| ≤ gErr/2^p`** (`abs_series_sub_gVal_le`), for any lists satisfying the entrywise
  enclosures — in particular the `tList` produced by the recurrence and a table checked once against `sTab`.

Reuse: `LegendreBlock.legEvenCoeff`, `LegendreCosTransform.legMoment`; Mathlib `Nat.choose_eq_factorial_div_factorial`,
`Int.ediv_mul_le`, `Int.lt_ediv_add_one_mul_self`, `Nat.lt_div_mul_add`.
-/

namespace RHClose.NodeTransform

open Finset RHClose.LegendreBlock RHClose.LegendreCosTransform
open scoped Nat

/-! ### Floor division, with real-valued bounds -/

theorem floor_div_le (N : ℤ) {D : ℕ} (hD : 0 < D) : ((N / (D : ℤ) : ℤ) : ℝ) ≤ (N : ℝ) / D := by
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have h := Int.ediv_mul_le N hD'.ne'
  rw [le_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem lt_floor_div_add_one (N : ℤ) {D : ℕ} (hD : 0 < D) : (N : ℝ) / D < ((N / (D : ℤ) : ℤ) : ℝ) + 1 := by
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have h := Int.lt_ediv_add_one_mul_self N hD'
  rw [div_lt_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem abs_div_sub_floor_div_le (N : ℤ) {D : ℕ} (hD : 0 < D) :
    |(N : ℝ) / D - ((N / (D : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [floor_div_le N hD, lt_floor_div_add_one N hD]

theorem div_le_nat_div_add_one (A : ℕ) {D : ℕ} (hD : 0 < D) : (A : ℝ) / D ≤ ((A / D + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := A) hD
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  have : A ≤ (A / D + 1) * D := by rw [add_mul, one_mul]; exact h.le
  exact_mod_cast this

/-! ### The moment table -/

/-- Binomial coefficient through factorials (kernel-evaluable). -/
def chooseF (n k : ℕ) : ℕ := n ! / (k ! * (n - k)!)

theorem chooseF_eq {n k : ℕ} (h : k ≤ n) : chooseF n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

/-- `2^{2i} cᵢⱼ` as an integer. -/
def legNum (i j : ℕ) : ℤ := (-1) ^ (i - j) * (chooseF (2 * i) (i - j) : ℤ) * (chooseF (2 * i + 2 * j) (2 * i) : ℤ)

theorem legEvenCoeff_eq (i j : ℕ) : legEvenCoeff i j = (legNum i j : ℝ) / 2 ^ (2 * i) := by
  unfold legEvenCoeff legNum
  rw [chooseF_eq (by omega), chooseF_eq (by omega)]
  push_cast
  ring

/-- `⌊2^q cᵢⱼ/(2j+2m+1)⌋`. -/
def sTerm (q i m j : ℕ) : ℤ := (legNum i j * 2 ^ q) / ((2 ^ (2 * i) * (2 * j + 2 * m + 1) : ℕ) : ℤ)

/-- A sum over `0, …, n−1` by recursion (kernel-friendly). -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- The table entry `sTab q i m ≈ 2^q sᵢₘ`. -/
def sTab (q i m : ℕ) : ℤ := sumTo (sTerm q i m) (i + 1)

theorem abs_sTerm_le (q i m j : ℕ) :
    |legEvenCoeff i j / (2 * ((j : ℝ) + m) + 1) - (sTerm q i m j : ℝ) / 2 ^ q| ≤ 1 / 2 ^ q := by
  have hD : 0 < 2 ^ (2 * i) * (2 * j + 2 * m + 1) := by positivity
  have h := abs_div_sub_floor_div_le (legNum i j * 2 ^ q) hD
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have hval : legEvenCoeff i j / (2 * ((j : ℝ) + m) + 1) =
      ((legNum i j * 2 ^ q : ℤ) : ℝ) / ((2 ^ (2 * i) * (2 * j + 2 * m + 1) : ℕ) : ℝ) / 2 ^ q := by
    rw [legEvenCoeff_eq]; push_cast; field_simp
  rw [hval, ← sub_div, abs_div, abs_of_pos hq]
  unfold sTerm
  exact div_le_div_of_nonneg_right h hq.le

/-- **The table: `|sᵢₘ − sTab q i m/2^q| ≤ (i+1)/2^q`.** -/
theorem abs_legMoment_sub_sTab (q i m : ℕ) :
    |legMoment i m - (sTab q i m : ℝ) / 2 ^ q| ≤ ((i : ℝ) + 1) / 2 ^ q := by
  unfold legMoment sTab
  rw [sumTo_eq]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => abs_sTerm_le q i m j).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

/-! ### The Taylor recurrence at `u = P/Q` -/

/-- `tₘ = (−1)^m (P/Q)^{2m}/(2m)!`. -/
noncomputable def tReal (P Q m : ℕ) : ℝ := (-1) ^ m * ((P : ℝ) / Q) ^ (2 * m) / ((2 * m)! : ℝ)

/-- The recurrence denominator `Q²(2m+1)(2m+2)`. -/
def tDen (Q m : ℕ) : ℕ := Q ^ 2 * ((2 * m + 1) * (2 * m + 2))

/-- One step: value `⌊−T P²/D⌋`, error count `⌊E P²/D⌋ + 2`. -/
def tStep (P Q m : ℕ) (x : ℤ × ℕ) : ℤ × ℕ :=
  match x with
  | (T, E) => (-(T * ((P ^ 2 : ℕ) : ℤ)) / (tDen Q m : ℤ), E * P ^ 2 / tDen Q m + 2)

def tSeq (p P Q : ℕ) : ℕ → ℤ × ℕ
  | 0 => (2 ^ p, 0)
  | m + 1 => tStep P Q m (tSeq p P Q m)

theorem tReal_zero (P Q : ℕ) : tReal P Q 0 = 1 := by simp [tReal]

theorem tReal_succ {P Q : ℕ} (hQ : 0 < Q) (m : ℕ) :
    tReal P Q (m + 1) = -(tReal P Q m * (P : ℝ) ^ 2 / (tDen Q m : ℝ)) := by
  unfold tReal tDen
  have hf : ((2 * (m + 1))! : ℝ) = (2 * m)! * ((2 * m + 1) * (2 * m + 2)) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hf]
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  push_cast
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ (-1 : ℝ) m, pow_add, div_pow, div_pow]
  field_simp

theorem tDen_pos {Q : ℕ} (hQ : 0 < Q) (m : ℕ) : 0 < tDen Q m := by unfold tDen; positivity

/-- One step of the recurrence keeps the enclosure. -/
theorem tStep_encl {P Q : ℕ} (hQ : 0 < Q) (p m : ℕ) {t : ℝ} {x : ℤ × ℕ}
    (h : |t - (x.1 : ℝ) / 2 ^ p| ≤ (x.2 : ℝ) / 2 ^ p) :
    |-(t * (P : ℝ) ^ 2 / (tDen Q m : ℝ)) - ((tStep P Q m x).1 : ℝ) / 2 ^ p| ≤
      ((tStep P Q m x).2 : ℝ) / 2 ^ p := by
  obtain ⟨T, E⟩ := x
  simp only [tStep] at h ⊢
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have hD := tDen_pos hQ m
  have hDr : (0 : ℝ) < tDen Q m := by exact_mod_cast hD
  set N : ℤ := -(T * ((P ^ 2 : ℕ) : ℤ)) with hN
  have hfl := abs_div_sub_floor_div_le N hD
  have hE := div_le_nat_div_add_one (E * P ^ 2) hD
  have hP : (0 : ℝ) ≤ (P : ℝ) ^ 2 / tDen Q m := by positivity
  have hsplit : -(t * (P : ℝ) ^ 2 / (tDen Q m : ℝ)) - ((N / (tDen Q m : ℤ) : ℤ) : ℝ) / 2 ^ p =
      -((P : ℝ) ^ 2 / tDen Q m * (t - (T : ℝ) / 2 ^ p)) +
        ((N : ℝ) / tDen Q m - ((N / (tDen Q m : ℤ) : ℤ) : ℝ)) / 2 ^ p := by
    rw [hN]; push_cast; field_simp; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hP, abs_div, abs_of_pos hS]
  have h1 : (P : ℝ) ^ 2 / tDen Q m * |t - (T : ℝ) / 2 ^ p| ≤ (P : ℝ) ^ 2 / tDen Q m * ((E : ℝ) / 2 ^ p) :=
    mul_le_mul_of_nonneg_left h hP
  have h2 : |(N : ℝ) / tDen Q m - ((N / (tDen Q m : ℤ) : ℤ) : ℝ)| / 2 ^ p ≤ 1 / 2 ^ p :=
    div_le_div_of_nonneg_right hfl hS.le
  have h3 : (P : ℝ) ^ 2 / tDen Q m * ((E : ℝ) / 2 ^ p) = ((E * P ^ 2 : ℕ) : ℝ) / tDen Q m / 2 ^ p := by
    push_cast; ring
  rw [h3] at h1
  have h4 : ((E * P ^ 2 : ℕ) : ℝ) / tDen Q m / 2 ^ p + 1 / 2 ^ p ≤
      ((E * P ^ 2 / tDen Q m + 2 : ℕ) : ℝ) / 2 ^ p := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hS.le
    push_cast at hE ⊢
    linarith
  linarith

/-- **The recurrence encloses `tₘ`.** -/
theorem tSeq_encl (p : ℕ) {P Q : ℕ} (hQ : 0 < Q) (m : ℕ) :
    |tReal P Q m - ((tSeq p P Q m).1 : ℝ) / 2 ^ p| ≤ ((tSeq p P Q m).2 : ℝ) / 2 ^ p := by
  induction m with
  | zero =>
    have hS : (2 : ℝ) ^ p ≠ 0 := by positivity
    simp [tSeq, tReal_zero, hS]
  | succ m ih =>
    rw [tReal_succ hQ, tSeq]
    exact tStep_encl hQ p m ih

/-! ### One product term, and the list pipeline -/

/-- **One term.** From `|t − T/2^p| ≤ E/2^p` and `|σ − s/2^q| ≤ (i+1)/2^q`:
`|2tσ − ⌊2Ts/2^q⌋/2^p| ≤ (⌊2((|T|+E)(i+1) + |s|E)/2^q⌋ + 2)/2^p`. -/
theorem term_encl (p q i : ℕ) {t σ : ℝ} {T s : ℤ} {E : ℕ}
    (ht : |t - (T : ℝ) / 2 ^ p| ≤ (E : ℝ) / 2 ^ p) (hs : |σ - (s : ℝ) / 2 ^ q| ≤ ((i : ℝ) + 1) / 2 ^ q) :
    |2 * t * σ - ((2 * T * s / ((2 ^ q : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ p| ≤
      (((2 * ((T.natAbs + E) * (i + 1) + s.natAbs * E)) / 2 ^ q + 2 : ℕ) : ℝ) / 2 ^ p := by
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have hq : 0 < 2 ^ q := by positivity
  have hT : |t| ≤ (|(T : ℝ)| + E) / 2 ^ p := by
    have := abs_sub_abs_le_abs_sub t ((T : ℝ) / 2 ^ p)
    rw [abs_div, abs_of_pos hP] at this
    rw [add_div]; linarith
  have hprod : |t * σ - (T : ℝ) * s / (2 ^ q * 2 ^ p)| ≤
      ((|(T : ℝ)| + E) * ((i : ℝ) + 1) + |(s : ℝ)| * E) / (2 ^ q * 2 ^ p) := by
    have hsplit : t * σ - (T : ℝ) * s / (2 ^ q * 2 ^ p) =
        t * (σ - (s : ℝ) / 2 ^ q) + (s : ℝ) / 2 ^ q * (t - (T : ℝ) / 2 ^ p) := by
      field_simp; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hQ]
    have h1 : |t| * |σ - (s : ℝ) / 2 ^ q| ≤ (|(T : ℝ)| + E) / 2 ^ p * (((i : ℝ) + 1) / 2 ^ q) :=
      mul_le_mul hT hs (abs_nonneg _) (by positivity)
    have h2 : |(s : ℝ)| / 2 ^ q * |t - (T : ℝ) / 2 ^ p| ≤ |(s : ℝ)| / 2 ^ q * ((E : ℝ) / 2 ^ p) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have he : (|(T : ℝ)| + E) / 2 ^ p * (((i : ℝ) + 1) / 2 ^ q) + |(s : ℝ)| / 2 ^ q * ((E : ℝ) / 2 ^ p) =
        ((|(T : ℝ)| + E) * ((i : ℝ) + 1) + |(s : ℝ)| * E) / (2 ^ q * 2 ^ p) := by
      field_simp
    linarith
  set N : ℤ := 2 * T * s
  have hfl := abs_div_sub_floor_div_le N hq
  have hA := div_le_nat_div_add_one (2 * ((T.natAbs + E) * (i + 1) + s.natAbs * E)) hq
  have hsplit : 2 * t * σ - ((N / ((2 ^ q : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ p =
      2 * (t * σ - (T : ℝ) * s / (2 ^ q * 2 ^ p)) +
        ((N : ℝ) / ((2 ^ q : ℕ) : ℝ) - ((N / ((2 ^ q : ℕ) : ℤ) : ℤ) : ℝ)) / 2 ^ p := by
    simp only [N]; push_cast; field_simp; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two, abs_div, abs_of_pos hP]
  have hc1 : ((((T.natAbs + E) * (i + 1) + s.natAbs * E : ℕ)) : ℝ) =
      (|(T : ℝ)| + E) * ((i : ℝ) + 1) + |(s : ℝ)| * E := by
    push_cast [Nat.cast_natAbs]; rfl
  have hA' : 2 * (((|(T : ℝ)| + E) * ((i : ℝ) + 1) + |(s : ℝ)| * E) / (2 ^ q * 2 ^ p)) ≤
      (((2 * ((T.natAbs + E) * (i + 1) + s.natAbs * E)) / 2 ^ q + 1 : ℕ) : ℝ) / 2 ^ p := by
    rw [← hc1]
    have : 2 * ((((T.natAbs + E) * (i + 1) + s.natAbs * E : ℕ) : ℝ) / (2 ^ q * 2 ^ p)) =
        (((2 * ((T.natAbs + E) * (i + 1) + s.natAbs * E) : ℕ) : ℝ) / ((2 ^ q : ℕ) : ℝ)) / 2 ^ p := by
      push_cast; field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hA hP.le
  have hB : |(N : ℝ) / ((2 ^ q : ℕ) : ℝ) - ((N / ((2 ^ q : ℕ) : ℤ) : ℤ) : ℝ)| / 2 ^ p ≤ 1 / 2 ^ p :=
    div_le_div_of_nonneg_right hfl hP.le
  have hfin : (((2 * ((T.natAbs + E) * (i + 1) + s.natAbs * E)) / 2 ^ q + 1 : ℕ) : ℝ) / 2 ^ p + 1 / 2 ^ p =
      (((2 * ((T.natAbs + E) * (i + 1) + s.natAbs * E)) / 2 ^ q + 2 : ℕ) : ℝ) / 2 ^ p := by
    push_cast; ring
  linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)]

/-- The pipeline's value: `∑ₘ ⌊2Tₘsₘ/2^q⌋`. -/
def gVal (q : ℕ) : List (ℤ × ℕ) → List ℤ → ℤ
  | x :: xs, s :: ss => 2 * x.1 * s / ((2 ^ q : ℕ) : ℤ) + gVal q xs ss
  | _, _ => 0

/-- The pipeline's error count. -/
def gErr (q i : ℕ) : List (ℤ × ℕ) → List ℤ → ℕ
  | x :: xs, s :: ss =>
      (2 * ((x.1.natAbs + x.2) * (i + 1) + s.natAbs * x.2)) / 2 ^ q + 2 + gErr q i xs ss
  | _, _ => 0

/-- **The list pipeline encloses `2∑ₖ tₖσₖ`**, for any lists satisfying the entrywise enclosures. -/
theorem gVal_encl (p q i : ℕ) (t σ : ℕ → ℝ) :
    ∀ (n m₀ : ℕ) (tl : List (ℤ × ℕ)) (sl : List ℤ), tl.length = n → sl.length = n →
      (∀ k < n, |t (m₀ + k) - ((tl.getD k (0, 0)).1 : ℝ) / 2 ^ p| ≤ ((tl.getD k (0, 0)).2 : ℝ) / 2 ^ p) →
      (∀ k < n, |σ (m₀ + k) - (sl.getD k 0 : ℝ) / 2 ^ q| ≤ ((i : ℝ) + 1) / 2 ^ q) →
      |2 * ∑ k ∈ range n, t (m₀ + k) * σ (m₀ + k) - (gVal q tl sl : ℝ) / 2 ^ p| ≤
        (gErr q i tl sl : ℝ) / 2 ^ p
  | 0, m₀, [], [], _, _, _, _ => by simp [gVal, gErr]
  | n + 1, m₀, x :: xs, s :: ss, htl, hsl, ht, hs => by
    have hxs : xs.length = n := by simpa using htl
    have hss : ss.length = n := by simpa using hsl
    have ih := gVal_encl p q i t σ n (m₀ + 1) xs ss hxs hss
      (fun k hk => by
        have := ht (k + 1) (by omega)
        simpa [show m₀ + (k + 1) = m₀ + 1 + k by ring] using this)
      (fun k hk => by
        have := hs (k + 1) (by omega)
        simpa [show m₀ + (k + 1) = m₀ + 1 + k by ring] using this)
    have h0 := term_encl p q i (ht 0 (by omega)) (hs 0 (by omega))
    simp only [List.getD_cons_zero, add_zero] at h0
    have hsum : 2 * ∑ k ∈ range (n + 1), t (m₀ + k) * σ (m₀ + k) =
        2 * t m₀ * σ m₀ + 2 * ∑ k ∈ range n, t (m₀ + 1 + k) * σ (m₀ + 1 + k) := by
      rw [sum_range_succ']
      have hc : ∑ k ∈ range n, t (m₀ + (k + 1)) * σ (m₀ + (k + 1)) =
          ∑ k ∈ range n, t (m₀ + 1 + k) * σ (m₀ + 1 + k) :=
        Finset.sum_congr rfl fun k _ => by rw [show m₀ + (k + 1) = m₀ + 1 + k by ring]
      rw [hc, add_zero]
      ring
    rw [hsum]
    simp only [gVal, gErr]
    rw [Int.cast_add, Nat.cast_add, add_div, add_div]
    set A := ((2 * x.1 * s / ((2 ^ q : ℕ) : ℤ) : ℤ) : ℝ)
    set B := (gVal q xs ss : ℝ)
    set S := ∑ k ∈ range n, t (m₀ + 1 + k) * σ (m₀ + 1 + k)
    have key : 2 * t m₀ * σ m₀ + 2 * S - (A / 2 ^ p + B / 2 ^ p) =
        (2 * t m₀ * σ m₀ - A / 2 ^ p) + (2 * S - B / 2 ^ p) := by ring
    rw [key]
    exact (abs_add_le _ _).trans (add_le_add h0 ih)
  | 0, _, _ :: _, _, htl, _, _, _ => by simp at htl
  | 0, _, [], _ :: _, _, hsl, _, _ => by simp at hsl
  | _ + 1, _, [], _, htl, _, _, _ => by simp at htl
  | _ + 1, _, _ :: _, [], _, hsl, _, _ => by simp at hsl

/-- The recurrence as a list: `k` states starting at step `m`. -/
def tListFrom (P Q : ℕ) : ℕ → ℕ → ℤ × ℕ → List (ℤ × ℕ)
  | 0, _, _ => []
  | k + 1, m, x => x :: tListFrom P Q k (m + 1) (tStep P Q m x)

theorem tListFrom_length (P Q : ℕ) : ∀ (k m : ℕ) (x : ℤ × ℕ), (tListFrom P Q k m x).length = k
  | 0, _, _ => rfl
  | k + 1, m, x => by simp [tListFrom, tListFrom_length P Q k]

theorem tListFrom_getD (p P Q : ℕ) : ∀ (k m r : ℕ), r < k →
    (tListFrom P Q k m (tSeq p P Q m)).getD r (0, 0) = tSeq p P Q (m + r)
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, m, 0, _ => by simp [tListFrom]
  | k + 1, m, r + 1, hr => by
    simp only [tListFrom, List.getD_cons_succ]
    have := tListFrom_getD p P Q k (m + 1) r (by omega)
    rw [show tStep P Q m (tSeq p P Q m) = tSeq p P Q (m + 1) from rfl, this]
    congr 1; ring

/-- The `J` recurrence states from `m = 0`. -/
def tList (p P Q J : ℕ) : List (ℤ × ℕ) := tListFrom P Q J 0 (tSeq p P Q 0)

/-- **The series at `u = P/Q`, enclosed by the pipeline.** For any table row `sl` checked against `sTab`. -/
theorem abs_series_sub_gVal_le (p q : ℕ) {P Q : ℕ} (hQ : 0 < Q) (i J : ℕ) (sl : List ℤ)
    (hsl : sl.length = J) (hs : ∀ k < J, sl.getD k 0 = sTab q i k) :
    |2 * ∑ m ∈ range J, tReal P Q m * legMoment i m - (gVal q (tList p P Q J) sl : ℝ) / 2 ^ p| ≤
      (gErr q i (tList p P Q J) sl : ℝ) / 2 ^ p := by
  have h := gVal_encl p q i (tReal P Q) (legMoment i) J 0 (tList p P Q J) sl
    (tListFrom_length P Q J 0 _) hsl
    (fun k hk => by
      rw [tList, tListFrom_getD p P Q J 0 k hk]
      simpa using tSeq_encl p hQ k)
    (fun k hk => by rw [hs k hk]; simpa using abs_legMoment_sub_sTab q i k)
  simpa using h

end RHClose.NodeTransform

#print axioms RHClose.NodeTransform.abs_legMoment_sub_sTab
#print axioms RHClose.NodeTransform.tSeq_encl
#print axioms RHClose.NodeTransform.term_encl
#print axioms RHClose.NodeTransform.gVal_encl
#print axioms RHClose.NodeTransform.abs_series_sub_gVal_le
