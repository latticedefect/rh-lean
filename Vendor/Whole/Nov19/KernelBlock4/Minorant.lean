-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/Minorant.lean@1f8fab275 (whole file, sealed as it is; source sha256 ec98d093b7d74d65c9130952e7039fe35d19d9320f3033351b2133a98febd39f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov19.KernelBlock4.MinorantData
import Vendor.Nov08.Lvl3Series
import Vendor.Nov08.Lvl3Collapse
import Vendor.Nov08.Lvl3StabilityBand
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Theorems.Thm_RH_ArchEnclosure_tail_enclosure
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat

/-!
# Minorant — `ℓ ≤ m − μ` on `(0, 130]` for the level-4 block (ported from the level-3 `Minorant`)

The level-4 block's form keeps the multiplier `m − μ = collapsedMultiplier 4 τ − farFloor 4 130` on `(0, 130]` only through a
pointwise minorant `ℓ ≤ m − μ`, and its entries are computed from the moments `∫ τ^{2s} ℓ`, which are exact finite rational sums
because `ℓ` is a polynomial with dyadic coefficients on each piece. This file defines `ℓ = ell` from the data `minorantGlob`,
`minorantPieces` and proves `ell_le`: `ℓ τ ≤ m − μ` for `τ ∈ (0, 130]`, together with the shape facts of the pieces
(`minorantPieces_chained`, `minorantPieces_ends`, `minorantPieces_cw`) that the moment computation reads.

The proof. At `x = 4`, `m − μ = −E(τ) + 2 Σ_{n=2,3,4} w_n (1 − cos(τ log n))` with `w_n = Λ(n)/√n` (`w₄ = log 2/2 = (log 4)/4`) and
`E(τ) = k(130) − k(τ) = Σₙ eTerm(4225, τ²/4, n)` (`hasSum_termK`). With `fₙ(τ) = b/(b² + τ²/4)`, `b = n + 1/4`:
* `E ≤ Σ_{n<8000} fₙ − C_U + tailHi(8000 − 19/4, 4225, τ²/4)` (`tail_enclosure`), `C_U = Σ_{n<8000} b/(b² + 4225)`;
* for `n < 200`, on each piece (centre `c`, half-width `w`, `η = (τ − c)/w`), the exact recurrence
  `(4b² + τ²) Σ_{m<M} g_m η^m = 4b + η^M X + η^{M+1} Y` bounds `fₙ` by a polynomial in `η` plus `(|X| + |Y|)/(4b² + t₀²)`;
* for `200 ≤ n < 8000`, `1/(1 + x) ≤ Σ_{k ≤ 24} (−x)^k` bounds `fₙ` by a polynomial in `s = (τ/130)²`;
* `1 − cos(τ log n) ≥ 1 − cos(τ L) − 130δ` (cosine is 1-Lipschitz, `L ≤ log n ≤ L + δ`), then the cosine Taylor bound of degree 600
  in `τ`.
The kernel computes every per-term coefficient exactly in `ℕ`, rounds it outward to the grid `2^{-384}`, and sums
(`headCheck`, `globCheck`, decided by `decide +kernel`); the rounding lemmas turn those integer sums into the real bounds.
-/

set_option exponentiation.threshold 700

namespace RH.LevelFour.KernelBlock.MinorantProof

open Finset MinorantData
open RH.LevelThree.KernelBlock (abs_cos_sub_taylor_le)

/-! ## The kernel's computations -/

/-- The grid `2^384`. -/
def gridS : ℕ := 2 ^ 384

/-- `⌈a/d⌉` for `d > 0`. -/
def ceilN (a d : ℕ) : ℕ := (a + d - 1) / d

/-- `⌊(p − q) · 2^384 / d⌋`. -/
def flQ (p q d : ℕ) : ℤ :=
  if q ≤ p then Int.ofNat ((p - q) * gridS / d) else Int.negOfNat (ceilN ((q - p) * gridS) d)

/-- `⌈(p − q) · 2^384 / d⌉`. -/
def clQ (p q d : ℕ) : ℤ :=
  if q ≤ p then Int.ofNat (ceilN ((p - q) * gridS) d) else Int.negOfNat ((q - p) * gridS / d)

/-- `|p − q|` in `ℕ`. -/
def absN (p q : ℕ) : ℕ := (p - q) + (q - p)

/-- `(p_m, q_m, p_{m−1}, q_{m−1})` with `G_m = p_m − q_m` solving `G_{m+1} = −4(A G_m + B' G_{m−1})`, `G_0 = G0`, `G_{−1} = 0`:
the numerators of the Taylor coefficients of `fₙ` on a piece, kept in `ℕ` for the kernel. -/
def gNat (A Bc G0 : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (G0, 0, 0, 0)
  | m + 1 =>
    let s := gNat A Bc G0 m
    (4 * (A * s.2.1 + Bc * s.2.2.2), 4 * (A * s.1 + Bc * s.2.2.1), s.1, s.2.1)

/-- `B = 4n + 1 = 4b`. -/
def Bn (n : ℕ) : ℕ := 4 * n + 1

/-- `Δ = B² · 128² + 4C² = 4 · 128² · (4b² + c²)` for the centre `c = C/128`. -/
def Dl (C n : ℕ) : ℕ := Bn n ^ 2 * 16384 + 4 * C ^ 2

/-- The recurrence of term `n` on the piece with centre `C/128` and half-width `W/128`. -/
def gs (C W n m : ℕ) : ℕ × ℕ × ℕ × ℕ := gNat (2 * C * W) (W ^ 2 * Dl C n) (4 * Bn n * 16384) m

/-- `Σ_{n<200} ⌊2^384 g_{n,m}⌋`, `g_{n,m} = G_m/Δ^{m+1}` the coefficient of `η^m` in the expansion of `fₙ`. -/
def headLo (C W m : ℕ) : ℤ := ∑ n ∈ range 200, flQ (gs C W n m).1 (gs C W n m).2.1 (Dl C n ^ (m + 1))

/-- `Σ_{n<200} ⌈2^384 g_{n,m}⌉`. -/
def headHi (C W m : ℕ) : ℤ := ∑ n ∈ range 200, clQ (gs C W n m).1 (gs C W n m).2.1 (Dl C n ^ (m + 1))

/-- `Σ_{n<200} ⌈2^384 (|G_30| + 4W²|G_29|)/(Δ^30 (B² 128² + 4T₀²))⌉`: the remainders after 30 coefficients. -/
def headRem (C W T0 : ℕ) : ℕ := ∑ n ∈ range 200,
  ceilN ((absN (gs C W n 30).1 (gs C W n 30).2.1 + 4 * W ^ 2 * absN (gs C W n 30).2.2.1 (gs C W n 30).2.2.2) * gridS)
    (Dl C n ^ 30 * (Bn n ^ 2 * 16384 + 4 * T0 ^ 2))

/-- `Σ_{1 ≤ m < 30} max(hi_m − Π_m, Π_m − lo_m)`: the cost of replacing the coefficient sums by the data `Π`. -/
def headSlack (C W : ℕ) (Pi : List ℤ) : ℤ :=
  ∑ m ∈ Ico 1 30, max (headHi C W m - Pi.getD m 0) (Pi.getD m 0 - headLo C W m)

/-- The kernel's check of one piece `(T₀/128, (T₀ + 2W)/128]` with coefficient numerators `Π`: the constant `Π₀` covers the
constant coefficient, the remainders and the slack of the other coefficients. -/
def headCheck (T0 W : ℕ) (Pi : List ℤ) : Prop :=
  0 < W ∧ Pi.length = 30 ∧
    headHi (T0 + W) W 0 + (headRem (T0 + W) W T0 : ℤ) + headSlack (T0 + W) W Pi ≤ Pi.getD 0 0

instance (T0 W : ℕ) (Pi : List ℤ) : Decidable (headCheck T0 W Pi) := by unfold headCheck; infer_instance

/-- `Σ_{n<8000} ⌊2^384 · 4B/(B² + 67600)⌋ ≤ 2^384 C_U`. -/
def cuLo : ℕ := ∑ n ∈ range 8000, 4 * Bn n * gridS / (Bn n ^ 2 + 67600)

/-- `⌈2^384 Σ_{200 ≤ n < 8000} (−1)^k 4 · 67600^k / B^{2k+1}⌉` (termwise), the coefficient of `s^k` in the geometric part. -/
def geoHi (k : ℕ) : ℤ :=
  if k ≤ 24 then
    if k % 2 = 0 then Int.ofNat (∑ n ∈ Ico 200 8000, ceilN (4 * 67600 ^ k * gridS) (Bn n ^ (2 * k + 1)))
    else Int.negOfNat (∑ n ∈ Ico 200 8000, 4 * 67600 ^ k * gridS / Bn n ^ (2 * k + 1))
  else 0

/-- `s₀ = 8000 − 19/4`. -/
def s0Q : ℚ := 8000 - 19 / 4
/-- `Q₁(s₀)`. -/
def Q1Q : ℚ := 1 / ((4 + s0Q) * (5 + s0Q))
/-- `Q₂(s₀)`. -/
def Q2Q : ℚ := 1 / ((3 + s0Q) * (4 + s0Q) * (5 + s0Q) * (6 + s0Q))
/-- `Q₃(s₀)`. -/
def Q3Q : ℚ := 1 / ((2 + s0Q) * (3 + s0Q) * (4 + s0Q) * (5 + s0Q) * (6 + s0Q) * (7 + s0Q))
/-- `Q₄(s₀)`. -/
def Q4Q : ℚ := 1 / ((1 + s0Q) * (2 + s0Q) * (3 + s0Q) * (4 + s0Q) * (5 + s0Q) * (6 + s0Q) * (7 + s0Q) * (8 + s0Q))
/-- `tailHi = (u − v) A₁ − (u² − v²) A₂ + (u³ − v³) A₃ + v⁴ A₄`: the coefficient `A₁`. -/
def tA1 : ℚ := Q1Q / 2 - Q2Q / 4 + 5 * (Q3Q / 6)
/-- The coefficient `A₂` of `tailHi`. -/
def tA2 : ℚ := Q2Q / 4 - 5 * (Q3Q / 6)
/-- The coefficient `A₃` of `tailHi`. -/
def tA3 : ℚ := Q3Q / 6
/-- The coefficient `A₄` of `tailHi`. -/
def tA4 : ℚ := Q4Q / 8

/-- The coefficient of `s^k` in `−tailHi(s₀, 4225, 4225 s)`. -/
def tailQ (k : ℕ) : ℚ :=
  if k = 0 then -(4225 * tA1 - 4225 ^ 2 * tA2 + 4225 ^ 3 * tA3)
  else if k = 1 then 4225 * tA1
  else if k = 2 then -(4225 ^ 2 * tA2)
  else if k = 3 then 4225 ^ 3 * tA3
  else if k = 4 then -(4225 ^ 4 * tA4)
  else 0

/-- `⌊2^384 · tailQ k⌋`. -/
def tailFl (k : ℕ) : ℤ := ⌊tailQ k * (gridS : ℚ)⌋

/-- The numerator `2 Lₙ rₙ (130 Lₙ)^{2k} 2^384` of `2^384 · 2 wlo (130L)^{2k}/(2k)!`, `L = Lₙ/2^96`, `wlo = L r`, `r = rₙ/2^96`. -/
def primeX (Ln rn k : ℕ) : ℕ := 2 * Ln * rn * (130 * Ln) ^ (2 * k) * gridS

/-- Its denominator `2^{192(k+1)} (2k)!`. -/
def primeDen (k : ℕ) : ℕ := 2 ^ (192 * (k + 1)) * (2 * k).factorial

/-- The `2^{-384}`-floor of the coefficient of `s^k` in
`2 wlo (1 − 130δ − Σ_{j ≤ 300} (−1)^j (130L)^{2j} s^j/(2j)! − (130L)^{602} s^{301}/602!)`, `δ = dₙ/2^96`. -/
def primeFl (Ln rn dn k : ℕ) : ℤ :=
  if k = 0 then Int.negOfNat (ceilN (260 * Ln * rn * dn * gridS) (2 ^ 288))
  else if k ≤ 300 then
    if k % 2 = 1 then Int.ofNat (primeX Ln rn k / primeDen k) else Int.negOfNat (ceilN (primeX Ln rn k) (primeDen k))
  else if k = 301 then Int.negOfNat (ceilN (primeX Ln rn k) (primeDen k))
  else 0

/-- The `2^{-384}`-lower bound of the coefficient of `s^k` of the whole global part. -/
def globFl (k : ℕ) : ℤ :=
  (if k = 0 then (cuLo : ℤ) else 0) + tailFl k + primeFl L2num r2num d2num k + primeFl L3num r3num d3num k
    + primeFl L4num r4num d4num k - geoHi k

/-- The kernel's check of the global part: each data coefficient is at most the bound. -/
def globCheck : Prop := globNum.length = 302 ∧ ∀ k < 302, globNum.getD k 0 ≤ globFl k

instance : Decidable globCheck := by unfold globCheck; infer_instance

/-! ## Rounding -/

theorem ceilN_ge (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ (ceilN a d : ℝ) := by
  unfold ceilN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have h1 := Nat.lt_div_mul_add (a := a + d - 1) hd
  have h2 : a ≤ (a + d - 1) / d * d := by
    generalize (a + d - 1) / d * d = P at h1
    omega
  exact_mod_cast h2

theorem div_le' (a d : ℕ) : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d := Nat.cast_div_le

theorem flQ_le (p q d : ℕ) (hd : 0 < d) : (flQ p q d : ℝ) ≤ ((p : ℝ) - q) * gridS / d := by
  unfold flQ
  split_ifs with h
  · rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    refine (div_le' _ _).trans (le_of_eq ?_)
    push_cast [Nat.cast_sub h]
    ring
  · rw [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
    have := ceilN_ge ((q - p) * gridS) d hd
    have hqp : p ≤ q := by omega
    push_cast [Nat.cast_sub hqp] at this
    have e : ((p : ℝ) - q) * gridS / d = -(((q : ℝ) - p) * gridS / d) := by ring
    rw [e]
    linarith

theorem le_clQ (p q d : ℕ) (hd : 0 < d) : ((p : ℝ) - q) * gridS / d ≤ (clQ p q d : ℝ) := by
  unfold clQ
  split_ifs with h
  · rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    have := ceilN_ge ((p - q) * gridS) d hd
    push_cast [Nat.cast_sub h] at this
    exact this
  · rw [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
    have hqp : p ≤ q := by omega
    have := div_le' ((q - p) * gridS) d
    push_cast [Nat.cast_sub hqp] at this
    have e : ((p : ℝ) - q) * gridS / d = -(((q : ℝ) - p) * gridS / d) := by ring
    rw [e]
    linarith

theorem absN_cast (p q : ℕ) : (absN p q : ℝ) = |(p : ℝ) - q| := by
  unfold absN
  rcases le_total q p with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 h])]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith [(Nat.cast_le (α := ℝ)).2 h])]
    ring

theorem gridS_pos : (0 : ℝ) < gridS := by unfold gridS; positivity

/-! ## Polynomials -/

theorem polyEval_nil (x : ℝ) : polyEval [] x = 0 := by simp [polyEval]

theorem polyEval_cons (a : ℚ) (l : List ℚ) (x : ℝ) : polyEval (a :: l) x = a + x * polyEval l x := by
  unfold polyEval
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
  rw [add_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

theorem polyEval_interleave (l : List ℚ) (x : ℝ) : polyEval (interleave l) x = polyEval l (x ^ 2) := by
  induction l with
  | nil => simp [interleave, polyEval]
  | cons a l ih =>
    rw [interleave, polyEval_cons, polyEval_cons, polyEval_cons, ih]
    push_cast
    ring

theorem dy_cast (k : ℤ) : ((dy k : ℚ) : ℝ) = (k : ℝ) / gridS := by
  unfold dy gridS
  push_cast
  ring

theorem polyEval_map_dy (l : List ℤ) (x : ℝ) :
    polyEval (l.map dy) x = ∑ r ∈ range l.length, (l.getD r 0 : ℝ) / gridS * x ^ r := by
  unfold polyEval
  rw [List.length_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h0 : dy 0 = 0 := by simp [dy]
  rw [← h0, List.getD_map, dy_cast]

/-! ## The head on one piece -/

/-- The exact recurrence identity behind the piece expansion: with `D₀ g₀ = a`, `g'₀ = 0`, `g'_{m+1} = g_m` and
`D₀ g_{m+1} = −(α g_m + β g'_m)`, `(D₀ + αη + βη²) Σ_{m ≤ M} g_m η^m = a + η^{M+1}(α g_M + β g'_M) + η^{M+2} β g_M`. -/
theorem rec_identity (D0 α β a η : ℝ) (g g' : ℕ → ℝ) (h0 : D0 * g 0 = a) (h0' : g' 0 = 0)
    (hs : ∀ m, g' (m + 1) = g m) (hr : ∀ m, D0 * g (m + 1) = -(α * g m + β * g' m)) (M : ℕ) :
    (D0 + α * η + β * η ^ 2) * ∑ m ∈ range (M + 1), g m * η ^ m
      = a + η ^ (M + 1) * (α * g M + β * g' M) + η ^ (M + 2) * (β * g M) := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, h0', mul_zero, add_zero, pow_one]
    rw [← h0]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hs M]
    linear_combination η ^ (M + 1) * hr M

theorem gNat_succ (A Bc G0 m : ℕ) : gNat A Bc G0 (m + 1) =
    (4 * (A * (gNat A Bc G0 m).2.1 + Bc * (gNat A Bc G0 m).2.2.2),
      4 * (A * (gNat A Bc G0 m).1 + Bc * (gNat A Bc G0 m).2.2.1), (gNat A Bc G0 m).1, (gNat A Bc G0 m).2.1) := rfl

/-- `fₙ(τ) = b/(b² + (τ/2)²)`, `b = n + 1/4`: the summand of the archimedean kernel's series. -/
noncomputable def fT (n : ℕ) (τ : ℝ) : ℝ := ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)

theorem fT_eq (n : ℕ) (τ : ℝ) : fT n τ = (Bn n : ℝ) / ((Bn n : ℝ) ^ 2 / 4 + τ ^ 2) := by
  unfold fT Bn
  push_cast
  have h1 : (0 : ℝ) < ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 := by positivity
  have h2 : (0 : ℝ) < (4 * (n : ℝ) + 1) ^ 2 / 4 + τ ^ 2 := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne']
  ring

/-- **One term on one piece.** For `B = 4n + 1`, a piece with centre `C/128`, half-width `W/128` and left end `T₀/128 ≤ τ`, and
`η = (τ − C/128)/(W/128) ∈ [−1, 1]`: `fₙ(τ) ≤ Σ_{m ≤ M} (G_m/Δ^{m+1}) η^m + (|G_{M+1}| + 4W²|G_M|)/(Δ^{M+1}(B² 128² + 4T₀²))`. -/
theorem head_term (C W T0 n : ℕ) (hW : 0 < W) (τ : ℝ) (hτ0 : (T0 : ℝ) / 128 ≤ τ)
    (hτ : |τ - (C : ℝ) / 128| ≤ (W : ℝ) / 128) (M : ℕ) :
    fT n τ ≤
      ∑ m ∈ range (M + 1), (((gs C W n m).1 : ℝ) - (gs C W n m).2.1) / (Dl C n : ℝ) ^ (m + 1)
          * ((τ - (C : ℝ) / 128) / ((W : ℝ) / 128)) ^ m
        + ((absN (gs C W n (M + 1)).1 (gs C W n (M + 1)).2.1 : ℝ)
            + 4 * (W : ℝ) ^ 2 * absN (gs C W n (M + 1)).2.2.1 (gs C W n (M + 1)).2.2.2)
          / ((Dl C n : ℝ) ^ (M + 1) * ((Bn n : ℝ) ^ 2 * 16384 + 4 * (T0 : ℝ) ^ 2)) := by
  set B : ℝ := (Bn n : ℝ) with hBdef
  have hB : 0 < B := by rw [hBdef]; unfold Bn; positivity
  set c : ℝ := (C : ℝ) / 128 with hc
  set w : ℝ := (W : ℝ) / 128 with hw
  have hw0 : 0 < w := by rw [hw]; have : (0 : ℝ) < W := by exact_mod_cast hW
                         positivity
  set η : ℝ := (τ - c) / w with hη
  have hτη : τ = c + w * η := by rw [hη]; field_simp; ring
  have hη1 : |η| ≤ 1 := by
    rw [hη, abs_div, abs_of_pos hw0, div_le_one hw0]; exact hτ
  set Δ : ℝ := (Dl C n : ℝ) with hΔ
  have hΔeq : Δ = B ^ 2 * 16384 + 4 * (C : ℝ) ^ 2 := by rw [hΔ, hBdef]; unfold Dl; push_cast; ring
  have hΔ0 : 0 < Δ := by rw [hΔeq]; positivity
  set st := gs C W n with hst
  set G : ℕ → ℝ := fun m => ((st m).1 : ℝ) - (st m).2.1 with hG
  set G' : ℕ → ℝ := fun m => ((st m).2.2.1 : ℝ) - (st m).2.2.2 with hG'
  have hGs : ∀ m, G (m + 1) = -4 * (2 * C * W * G m + W ^ 2 * Δ * G' m) := by
    intro m
    simp only [hG, hG', hst, gs, gNat_succ]
    rw [hΔ]
    push_cast
    ring
  have hG's : ∀ m, G' (m + 1) = G m := by
    intro m
    simp only [hG, hG', hst, gs, gNat_succ]
  have hG0 : G 0 = 4 * B * 16384 := by simp only [hG, hst, gs, gNat, hBdef]; push_cast; ring
  have hG'0 : G' 0 = 0 := by simp only [hG', hst, gs, gNat]; push_cast; ring
  -- the real sequences of the recurrence
  set g : ℕ → ℝ := fun m => G m / Δ ^ (m + 1) with hg
  set g' : ℕ → ℝ := fun m => G' m / Δ ^ m with hg'
  set D0 : ℝ := B ^ 2 / 4 + c ^ 2 with hD0
  have hD0Δ : D0 = Δ / (4 * 16384) := by rw [hD0, hΔeq, hc]; ring
  have hD0pos : 0 < D0 := by rw [hD0]; positivity
  have h0 : D0 * g 0 = B := by
    simp only [hg, hG0, zero_add, pow_one]; rw [hD0Δ]; field_simp
  have h0' : g' 0 = 0 := by simp only [hg', hG'0, zero_div]
  have hs : ∀ m, g' (m + 1) = g m := by intro m; simp only [hg', hg, hG's]
  have hr : ∀ m, D0 * g (m + 1) = -((2 * c * w) * g m + w ^ 2 * g' m) := by
    intro m
    simp only [hg, hg', hGs, hD0Δ, hc, hw]
    field_simp
    ring
  have hid := rec_identity D0 (2 * c * w) (w ^ 2) B η g g' h0 h0' hs hr M
  have hQ : D0 + 2 * c * w * η + w ^ 2 * η ^ 2 = B ^ 2 / 4 + τ ^ 2 := by rw [hτη, hD0]; ring
  rw [hQ] at hid
  set Ssum := ∑ m ∈ range (M + 1), g m * η ^ m with hSsum
  set X := 2 * c * w * g M + w ^ 2 * g' M with hX
  set Y := w ^ 2 * g M with hY
  have hQpos : 0 < B ^ 2 / 4 + τ ^ 2 := by positivity
  have ht0 : 0 ≤ (T0 : ℝ) / 128 := by positivity
  have hQ0 : 0 < B ^ 2 / 4 + ((T0 : ℝ) / 128) ^ 2 := by positivity
  have hQle : B ^ 2 / 4 + ((T0 : ℝ) / 128) ^ 2 ≤ B ^ 2 / 4 + τ ^ 2 := by
    have : ((T0 : ℝ) / 128) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht0 hτ0 2
    linarith
  -- `fₙ = B/Q = S − (η^{M+1} X + η^{M+2} Y)/Q`
  have hf : fT n τ = Ssum - (η ^ (M + 1) * X + η ^ (M + 2) * Y) / (B ^ 2 / 4 + τ ^ 2) := by
    rw [fT_eq, ← hBdef, eq_sub_iff_add_eq, ← add_div, div_eq_iff hQpos.ne']
    linear_combination -hid
  have hE : -(η ^ (M + 1) * X + η ^ (M + 2) * Y) ≤ |X| + |Y| := by
    have e1 : |η ^ (M + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hη1
    have e2 : |η ^ (M + 2)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hη1
    have a1 : |η ^ (M + 1) * X| ≤ |X| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) e1
    have a2 : |η ^ (M + 2) * Y| ≤ |Y| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) e2
    have := neg_abs_le (η ^ (M + 1) * X + η ^ (M + 2) * Y)
    have := abs_add_le (η ^ (M + 1) * X) (η ^ (M + 2) * Y)
    have := abs_le.1 (abs_add_le (η ^ (M + 1) * X) (η ^ (M + 2) * Y) |>.trans (add_le_add a1 a2))
    linarith [this.1]
  have hrem : fT n τ ≤ Ssum + (|X| + |Y|) / (B ^ 2 / 4 + ((T0 : ℝ) / 128) ^ 2) := by
    rw [hf, sub_eq_add_neg, ← neg_div]
    gcongr ?_ + ?_
    · exact le_refl _
    · calc -(η ^ (M + 1) * X + η ^ (M + 2) * Y) / (B ^ 2 / 4 + τ ^ 2)
          ≤ (|X| + |Y|) / (B ^ 2 / 4 + τ ^ 2) := div_le_div_of_nonneg_right hE hQpos.le
        _ ≤ (|X| + |Y|) / (B ^ 2 / 4 + ((T0 : ℝ) / 128) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hQ0 hQle
  -- the remainder in the kernel's terms
  have hX2 : X = -(G (M + 1) / (4 * 16384 * Δ ^ (M + 1))) := by
    have hX' : X = -(D0 * g (M + 1)) := by rw [hr M]; ring
    rw [hX', hD0Δ]
    simp only [hg]
    field_simp
    ring
  have hXabs : |X| = |G (M + 1)| / (4 * 16384 * Δ ^ (M + 1)) := by
    rw [hX2, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * 16384 * Δ ^ (M + 1))]
  have hY2 : Y = (W : ℝ) ^ 2 * G' (M + 1) / (16384 * Δ ^ (M + 1)) := by
    rw [hY, hG's]
    simp only [hg, hw]
    field_simp
    ring
  have hYabs : |Y| = (W : ℝ) ^ 2 * |G' (M + 1)| / (16384 * Δ ^ (M + 1)) := by
    rw [hY2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16384 * Δ ^ (M + 1)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)]
  have hrem_eq : (|X| + |Y|) / (B ^ 2 / 4 + ((T0 : ℝ) / 128) ^ 2)
      = (|G (M + 1)| + 4 * (W : ℝ) ^ 2 * |G' (M + 1)|) / (Δ ^ (M + 1) * (B ^ 2 * 16384 + 4 * (T0 : ℝ) ^ 2)) := by
    rw [hXabs, hYabs]
    have : 0 < B ^ 2 * 16384 + 4 * (T0 : ℝ) ^ 2 := by positivity
    field_simp
    ring
  refine hrem.trans (le_of_eq ?_)
  rw [hrem_eq, hSsum]
  simp only [hg, hG, hG', absN_cast]


theorem Dl_pos (C n : ℕ) : 0 < Dl C n := by unfold Dl Bn; positivity

/-- `|σ − π| ≤ max(hi − Π, Π − lo)/2^384` when `lo/2^384 ≤ σ ≤ hi/2^384` and `π = Π/2^384`. -/
theorem abs_sub_le_max (σ : ℝ) (lo hi P : ℤ) (hlo : (lo : ℝ) / gridS ≤ σ) (hhi : σ ≤ (hi : ℝ) / gridS) :
    |σ - (P : ℝ) / gridS| ≤ ((max (hi - P) (P - lo) : ℤ) : ℝ) / gridS := by
  have hS := gridS_pos
  rw [Int.cast_max, Int.cast_sub, Int.cast_sub, abs_le]
  constructor
  · have : ((P : ℝ) - lo) / gridS ≤ max ((hi : ℝ) - P) ((P : ℝ) - lo) / gridS :=
      div_le_div_of_nonneg_right (le_max_right _ _) hS.le
    rw [sub_div] at this
    linarith
  · have : ((hi : ℝ) - P) / gridS ≤ max ((hi : ℝ) - P) ((P : ℝ) - lo) / gridS :=
      div_le_div_of_nonneg_right (le_max_left _ _) hS.le
    rw [sub_div] at this
    linarith

/-- **One piece.** If the kernel's `headCheck` holds for `(T₀, W, Π)`, then on the closed piece `[t₀, t₁]` the head
`Σ_{n<200} fₙ(τ)` is at most the piece polynomial `P((τ − c)/w)` with coefficients `Π/2^384`. -/
theorem head_piece (T0 W : ℕ) (Pi : List ℤ) (h : headCheck T0 W Pi) (τ : ℝ)
    (hτ : τ ∈ Set.Icc ((mkPiece T0 W Pi).t₀ : ℝ) ((mkPiece T0 W Pi).t₁ : ℝ)) :
    ∑ n ∈ range 200, fT n τ ≤
      polyEval (mkPiece T0 W Pi).coeffs ((τ - ((mkPiece T0 W Pi).c : ℝ)) / ((mkPiece T0 W Pi).w : ℝ)) := by
  obtain ⟨hW, hlen, hchk⟩ := h
  have ht0 : ((mkPiece T0 W Pi).t₀ : ℝ) = (T0 : ℝ) / 128 := by simp [mkPiece]
  have ht1 : ((mkPiece T0 W Pi).t₁ : ℝ) = ((T0 : ℝ) + 2 * W) / 128 := by simp [mkPiece]
  have hc : ((mkPiece T0 W Pi).c : ℝ) = ((T0 + W : ℕ) : ℝ) / 128 := by simp [mkPiece]
  have hw : ((mkPiece T0 W Pi).w : ℝ) = (W : ℝ) / 128 := by simp [mkPiece]
  have hco : (mkPiece T0 W Pi).coeffs = Pi.map dy := rfl
  rw [ht0, ht1] at hτ
  rw [hc, hw, hco, polyEval_map_dy, hlen]
  set C := T0 + W with hC
  have hS := gridS_pos
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hdist : |τ - (C : ℝ) / 128| ≤ (W : ℝ) / 128 := by
    rw [abs_le, hC]; push_cast; constructor <;> linarith [hτ.1, hτ.2]
  set η := (τ - (C : ℝ) / 128) / ((W : ℝ) / 128) with hη
  have hη1 : |η| ≤ 1 := by
    rw [hη, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (W : ℝ) / 128), div_le_one (by positivity)]
    exact hdist
  set g : ℕ → ℕ → ℝ := fun n m => (((gs C W n m).1 : ℝ) - (gs C W n m).2.1) / (Dl C n : ℝ) ^ (m + 1) with hg
  set rem : ℕ → ℝ := fun n => ((absN (gs C W n 30).1 (gs C W n 30).2.1 : ℝ)
      + 4 * (W : ℝ) ^ 2 * absN (gs C W n 30).2.2.1 (gs C W n 30).2.2.2)
      / ((Dl C n : ℝ) ^ 30 * ((Bn n : ℝ) ^ 2 * 16384 + 4 * (T0 : ℝ) ^ 2)) with hrem
  have hterm : ∀ n, fT n τ ≤ ∑ m ∈ range 30, g n m * η ^ m + rem n := fun n =>
    head_term C W T0 n hW τ hτ.1 hdist 29
  have hsum : ∑ n ∈ range 200, fT n τ ≤
      ∑ m ∈ range 30, (∑ n ∈ range 200, g n m) * η ^ m + ∑ n ∈ range 200, rem n := by
    calc ∑ n ∈ range 200, fT n τ ≤ ∑ n ∈ range 200, (∑ m ∈ range 30, g n m * η ^ m + rem n) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
  -- the kernel's sums bound the coefficient sums
  have hlo : ∀ m, (headLo C W m : ℝ) / gridS ≤ ∑ n ∈ range 200, g n m := by
    intro m
    unfold headLo
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    have hd : 0 < Dl C n ^ (m + 1) := pow_pos (Dl_pos C n) _
    have := flQ_le (gs C W n m).1 (gs C W n m).2.1 _ hd
    rw [div_le_iff₀ hS]
    simp only [hg]
    push_cast at this
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have hhi : ∀ m, ∑ n ∈ range 200, g n m ≤ (headHi C W m : ℝ) / gridS := by
    intro m
    unfold headHi
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    have hd : 0 < Dl C n ^ (m + 1) := pow_pos (Dl_pos C n) _
    have := le_clQ (gs C W n m).1 (gs C W n m).2.1 _ hd
    rw [le_div_iff₀ hS]
    simp only [hg]
    push_cast at this
    calc _ = _ := by field_simp
      _ ≤ _ := this
  have hR : ∑ n ∈ range 200, rem n ≤ (headRem C W T0 : ℝ) / gridS := by
    unfold headRem
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    have hd : 0 < Dl C n ^ 30 * (Bn n ^ 2 * 16384 + 4 * T0 ^ 2) :=
      Nat.mul_pos (pow_pos (Dl_pos C n) _) (by unfold Bn; positivity)
    have := ceilN_ge ((absN (gs C W n 30).1 (gs C W n 30).2.1 + 4 * W ^ 2 * absN (gs C W n 30).2.2.1
      (gs C W n 30).2.2.2) * gridS) _ hd
    rw [le_div_iff₀ hS]
    simp only [hrem]
    generalize gs C W n 30 = st at this ⊢
    generalize Dl C n = Δ at this ⊢
    generalize Bn n = B at this ⊢
    push_cast at this
    calc _ = _ := by field_simp
      _ ≤ _ := this
  -- compare with the data
  have hsplit : ∀ f : ℕ → ℝ, ∑ m ∈ range 30, f m = f 0 + ∑ m ∈ Ico 1 30, f m := fun f => by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 30)]
  have hmid : ∀ m ∈ Ico 1 30, (∑ n ∈ range 200, g n m) * η ^ m
      ≤ (Pi.getD m 0 : ℝ) / gridS * η ^ m + ((max (headHi C W m - Pi.getD m 0) (Pi.getD m 0 - headLo C W m) : ℤ) : ℝ) / gridS := by
    intro m _
    have hab := abs_sub_le_max (∑ n ∈ range 200, g n m) (headLo C W m) (headHi C W m) (Pi.getD m 0) (hlo m) (hhi m)
    have hpow : |η ^ m| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hη1
    have h1 : ((∑ n ∈ range 200, g n m) - (Pi.getD m 0 : ℝ) / gridS) * η ^ m
        ≤ |(∑ n ∈ range 200, g n m) - (Pi.getD m 0 : ℝ) / gridS| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hpow
    calc (∑ n ∈ range 200, g n m) * η ^ m
        = (Pi.getD m 0 : ℝ) / gridS * η ^ m + ((∑ n ∈ range 200, g n m) - (Pi.getD m 0 : ℝ) / gridS) * η ^ m := by ring
      _ ≤ _ := by have := h1.trans hab; linarith
  have hchkR : ((headHi C W 0 : ℤ) : ℝ) / gridS + (headRem C W T0 : ℝ) / gridS
      + ∑ m ∈ Ico 1 30, ((max (headHi C W m - Pi.getD m 0) (Pi.getD m 0 - headLo C W m) : ℤ) : ℝ) / gridS
      ≤ (Pi.getD 0 0 : ℝ) / gridS := by
    have := (Int.cast_le (R := ℝ)).2 hchk
    rw [← Finset.sum_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hS.le
    simp only [headSlack, Int.cast_add, Int.cast_sum, Int.cast_natCast] at this
    exact this
  have hsumP := Finset.sum_le_sum hmid
  rw [Finset.sum_add_distrib] at hsumP
  have h0 := hhi 0
  rw [hsplit]
  rw [hsplit] at hsum
  simp only [pow_zero, mul_one] at hsum ⊢
  linarith


/-! ## The global part -/

/-- `1/(1 + x) ≤ Σ_{k ≤ 2j} (−x)^k` for `x ≥ 0` (the alternating geometric sum stopped at an even power). -/
theorem inv_le_geom (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : 1 / (1 + x) ≤ ∑ k ∈ range (2 * j + 1), (-x) ^ k := by
  have h := geom_sum_mul_neg (-x) (2 * j + 1)
  have hodd : (-x) ^ (2 * j + 1) = -(x ^ (2 * j + 1)) := Odd.neg_pow ⟨j, rfl⟩ x
  rw [hodd, sub_neg_eq_add, sub_neg_eq_add] at h
  have h1 : 0 < 1 + x := by linarith
  rw [div_le_iff₀ h1, h]
  have : 0 ≤ x ^ (2 * j + 1) := pow_nonneg hx _
  linarith

/-- `(−1)^k 4 · 67600^k / B^{2k+1}`: the coefficient of `s^k = (τ/130)^{2k}` in the geometric bound of `fₙ`. -/
noncomputable def geoTerm (n k : ℕ) : ℝ := (-1) ^ k * 4 * 67600 ^ k / (Bn n : ℝ) ^ (2 * k + 1)

/-- `fₙ(τ) ≤ Σ_{k ≤ 24} geoTerm n k · s^k`, `s = (τ/130)²`. -/
theorem fT_le_geo (n : ℕ) (τ : ℝ) : fT n τ ≤ ∑ k ∈ range 25, geoTerm n k * ((τ / 130) ^ 2) ^ k := by
  rw [fT_eq]
  have hB : (0 : ℝ) < Bn n := by unfold Bn; positivity
  set B : ℝ := (Bn n : ℝ) with hBdef
  set s : ℝ := (τ / 130) ^ 2 with hs
  have hx : 0 ≤ 67600 * s / B ^ 2 := by positivity
  have hτs : τ ^ 2 = 16900 * s := by rw [hs]; ring
  have e : B / (B ^ 2 / 4 + τ ^ 2) = 4 / B * (1 / (1 + 67600 * s / B ^ 2)) := by
    rw [hτs]; field_simp; ring
  rw [e]
  calc 4 / B * (1 / (1 + 67600 * s / B ^ 2))
      ≤ 4 / B * ∑ k ∈ range (2 * 12 + 1), (-(67600 * s / B ^ 2)) ^ k :=
        mul_le_mul_of_nonneg_left (inv_le_geom _ hx 12) (by positivity)
    _ = ∑ k ∈ range 25, geoTerm n k * s ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold geoTerm
        rw [← hBdef, neg_pow, div_pow, mul_pow, ← pow_mul]
        field_simp
        ring

/-- `C_U = Σ_{n<8000} b/(b² + 4225)`, the constant of `E(τ) = k(130) − k(τ)`'s head. -/
noncomputable def cU : ℝ := ∑ n ∈ range 8000, ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + 4225)

theorem cuLo_le : (cuLo : ℝ) / gridS ≤ cU := by
  unfold cuLo cU
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have := div_le' (4 * Bn n * gridS) (Bn n ^ 2 + 67600)
  rw [div_le_iff₀ gridS_pos]
  unfold Bn at this
  push_cast at this
  have h1 : (0 : ℝ) < (4 * (n : ℝ) + 1) ^ 2 + 67600 := by positivity
  have h2 : (0 : ℝ) < ((n : ℝ) + 1 / 4) ^ 2 + 4225 := by positivity
  calc _ ≤ _ := this
    _ = _ := by field_simp; ring

theorem geo_le (k : ℕ) (hk : k ≤ 24) : ∑ n ∈ Ico 200 8000, geoTerm n k ≤ (geoHi k : ℝ) / gridS := by
  have hS := gridS_pos
  unfold geoHi
  rw [if_pos hk]
  split_ifs with hpar
  · rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    have hd : 0 < Bn n ^ (2 * k + 1) := pow_pos (by unfold Bn; omega) _
    have := ceilN_ge (4 * 67600 ^ k * gridS) _ hd
    rw [le_div_iff₀ hS]
    unfold geoTerm
    rw [Even.neg_one_pow (Nat.even_iff.2 hpar)]
    push_cast at this
    calc _ = _ := by field_simp
      _ ≤ _ := this
  · rw [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, Nat.cast_sum, neg_div,
      Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have := div_le' (4 * 67600 ^ k * gridS) (Bn n ^ (2 * k + 1))
    unfold geoTerm
    rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    push_cast at this
    have e : (-1 : ℝ) * 4 * 67600 ^ k / (Bn n : ℝ) ^ (2 * k + 1)
        = -((4 * 67600 ^ k * (gridS : ℝ)) / (Bn n : ℝ) ^ (2 * k + 1) / gridS) := by field_simp
    rw [e, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right this hS.le

theorem Q1_eq : RH.ArchEnclosure.Q1 (((8000 : ℕ) : ℝ) - 19 / 4) = (Q1Q : ℝ) := by
  unfold RH.ArchEnclosure.Q1 Q1Q s0Q; push_cast; ring
theorem Q2_eq : RH.ArchEnclosure.Q2 (((8000 : ℕ) : ℝ) - 19 / 4) = (Q2Q : ℝ) := by
  unfold RH.ArchEnclosure.Q2 Q2Q s0Q; push_cast; ring
theorem Q3_eq : RH.ArchEnclosure.Q3 (((8000 : ℕ) : ℝ) - 19 / 4) = (Q3Q : ℝ) := by
  unfold RH.ArchEnclosure.Q3 Q3Q s0Q; push_cast; ring
theorem Q4_eq : RH.ArchEnclosure.Q4 (((8000 : ℕ) : ℝ) - 19 / 4) = (Q4Q : ℝ) := by
  unfold RH.ArchEnclosure.Q4 Q4Q s0Q; push_cast; ring

/-- `−tailHi(8000 − 19/4, 4225, 4225 s) = Σ_{k<5} tailQ k · s^k`. -/
theorem tail_eq (s : ℝ) : -RH.ArchEnclosure.tailHi (((8000 : ℕ) : ℝ) - 19 / 4) 4225 (4225 * s)
    = ∑ k ∈ range 5, (tailQ k : ℝ) * s ^ k := by
  unfold RH.ArchEnclosure.tailHi
  rw [Q1_eq, Q2_eq, Q3_eq, Q4_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tailQ, tA1, tA2, tA3, tA4]
  norm_num
  ring

theorem tailQ_zero (k : ℕ) (hk : 5 ≤ k) : tailQ k = 0 := by
  unfold tailQ
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem tailFl_le (k : ℕ) : (tailFl k : ℝ) / gridS ≤ (tailQ k : ℝ) := by
  unfold tailFl
  have h := Int.floor_le (tailQ k * (gridS : ℚ))
  have h' : ((⌊tailQ k * (gridS : ℚ)⌋ : ℚ) : ℝ) ≤ ((tailQ k * (gridS : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [div_le_iff₀ gridS_pos]
  exact h'

/-- `Σ_{k<R} (if k < m then f k else 0) = Σ_{k<m} f k` for `m ≤ R`. -/
theorem sum_ite_lt (f : ℕ → ℝ) (m R : ℕ) (h : m ≤ R) :
    ∑ k ∈ range R, (if k < m then f k else 0) = ∑ k ∈ range m, f k := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have h1 : ∑ k ∈ range m, (if k < m then f k else 0) = ∑ k ∈ range m, f k :=
    Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)
  have h2 : ∑ k ∈ Ico m R, (if k < m then f k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => if_neg (by simp at hk; omega)
  rw [h1, h2, add_zero]

/-- The coefficient of `s^k` in `1 − 130δ − Σ_{j ≤ 300} (−1)^j (130L)^{2j} s^j/(2j)! − (130L)^{602} s^{301}/602!`. -/
noncomputable def primeR (L δ : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 - 130 * δ else 0) - (if k < 301 then (-1) ^ k * (130 * L) ^ (2 * k) / ((2 * k).factorial : ℝ) else 0)
    - (if k = 301 then (130 * L) ^ 602 / ((602 : ℕ).factorial : ℝ) else 0)

theorem prime_sum (L δ s : ℝ) :
    ∑ k ∈ range 302, primeR L δ k * s ^ k
      = 1 - 130 * δ - ∑ j ∈ range 301, (-1) ^ j * (130 * L) ^ (2 * j) * s ^ j / ((2 * j).factorial : ℝ)
        - (130 * L) ^ 602 * s ^ 301 / ((602 : ℕ).factorial : ℝ) := by
  unfold primeR
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' (range 302) 0, Finset.sum_ite_eq' (range 302) 301,
    sum_ite_lt (fun k => (-1) ^ k * (130 * L) ^ (2 * k) / ((2 * k).factorial : ℝ) * s ^ k) 301 302 (by norm_num)]
  simp only [Finset.mem_range, show 0 < 302 by norm_num, show 301 < 302 by norm_num, if_true, pow_zero, mul_one]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- **The prime part.** For `L ≤ log p ≤ L + δ`, `0 ≤ wlo ≤ w` and `0 ≤ τ ≤ 130`, with `s = (τ/130)²`:
`2 wlo (1 − 130δ − Σ_{j ≤ 300} (−1)^j (130L)^{2j} s^j/(2j)! − (130L)^{602} s^{301}/602!) ≤ 2 w (1 − cos(τ log p))`. -/
theorem prime_lower (lp L δ wlo w τ : ℝ) (hL : L ≤ lp) (hδ : lp - L ≤ δ) (hw : wlo ≤ w) (hwlo : 0 ≤ wlo)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 130) :
    2 * wlo * (1 - 130 * δ - ∑ j ∈ range 301, (-1) ^ j * (130 * L) ^ (2 * j) * ((τ / 130) ^ 2) ^ j / ((2 * j).factorial : ℝ)
      - (130 * L) ^ 602 * ((τ / 130) ^ 2) ^ 301 / ((602 : ℕ).factorial : ℝ))
    ≤ 2 * w * (1 - Real.cos (τ * lp)) := by
  have hLip : Real.cos (τ * lp) ≤ Real.cos (τ * L) + 130 * δ := by
    have h1 := Real.abs_cos_sub_cos_le (τ * lp) (τ * L)
    have h2 : |τ * lp - τ * L| ≤ 130 * δ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hτ0, abs_of_nonneg (by linarith)]
      have hd0 : 0 ≤ lp - L := by linarith
      calc τ * (lp - L) ≤ 130 * (lp - L) := mul_le_mul_of_nonneg_right hτ1 hd0
        _ ≤ 130 * δ := by linarith
    have := (abs_le.1 (h1.trans h2)).2
    linarith
  have hT := abs_cos_sub_taylor_le (τ * L) 301
  have hpow : ∀ j : ℕ, (τ * L) ^ (2 * j) = (130 * L) ^ (2 * j) * ((τ / 130) ^ 2) ^ j := by
    intro j
    rw [← pow_mul, show τ * L = 130 * L * (τ / 130) by ring, mul_pow]
  have hrem : |τ * L| ^ (2 * 301) = (130 * L) ^ 602 * ((τ / 130) ^ 2) ^ 301 := by
    rw [pow_abs_two_mul, hpow]
  rw [hrem] at hT
  have hcos : Real.cos (τ * L) ≤ ∑ j ∈ range 301, (-1) ^ j * (130 * L) ^ (2 * j) * ((τ / 130) ^ 2) ^ j / ((2 * j).factorial : ℝ)
      + (130 * L) ^ 602 * ((τ / 130) ^ 2) ^ 301 / ((602 : ℕ).factorial : ℝ) := by
    have := (abs_le.1 hT).2
    have e : ∑ n ∈ range 301, (-1 : ℝ) ^ n * (τ * L) ^ (2 * n) / ((2 * n).factorial : ℝ)
        = ∑ j ∈ range 301, (-1) ^ j * (130 * L) ^ (2 * j) * ((τ / 130) ^ 2) ^ j / ((2 * j).factorial : ℝ) :=
      Finset.sum_congr rfl fun j _ => by rw [hpow]; ring
    rw [e] at this
    have e2 : ((2 * 301).factorial : ℝ) = ((602 : ℕ).factorial : ℝ) := rfl
    rw [e2] at this
    linarith
  have h1c : 0 ≤ 1 - Real.cos (τ * lp) := by linarith [Real.cos_le_one (τ * lp)]
  calc 2 * wlo * (1 - 130 * δ - _ - _) ≤ 2 * wlo * (1 - Real.cos (τ * lp)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ ≤ 2 * w * (1 - Real.cos (τ * lp)) := by
        apply mul_le_mul_of_nonneg_right _ h1c
        linarith

/-- `primeX/primeDen/2^384 = 2 wlo (130L)^{2k}/(2k)!` for `L = Lₙ/2^96`, `wlo = L · rₙ/2^96`. -/
theorem primeX_eq (Ln rn k : ℕ) :
    (primeX Ln rn k : ℝ) / (primeDen k : ℝ) / gridS
      = 2 * ((Ln : ℝ) / 2 ^ 96 * ((rn : ℝ) / 2 ^ 96)) * ((130 * ((Ln : ℝ) / 2 ^ 96)) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  unfold primeX primeDen
  have hS := gridS_pos
  have hf : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  rw [show (130 * ((Ln : ℝ) / 2 ^ 96)) = 130 * (Ln : ℝ) / 2 ^ 96 by ring, div_pow,
    show 192 * (k + 1) = 96 * (2 * k) + 192 by ring, pow_add, pow_mul (2 : ℝ) 96 (2 * k)]
  have hP : (0 : ℝ) < ((2 : ℝ) ^ 96) ^ (2 * k) := by positivity
  generalize ((2 : ℝ) ^ 96) ^ (2 * k) = Pk at hP ⊢
  generalize (130 * (Ln : ℝ)) ^ (2 * k) = A
  field_simp

theorem primeFl_le (Ln rn dn k : ℕ) (hk : k < 302) :
    (primeFl Ln rn dn k : ℝ) / gridS
      ≤ 2 * ((Ln : ℝ) / 2 ^ 96 * ((rn : ℝ) / 2 ^ 96)) * primeR ((Ln : ℝ) / 2 ^ 96) ((dn : ℝ) / 2 ^ 96) k := by
  have hS := gridS_pos
  have hD : 0 < primeDen k := Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  have hDr : (0 : ℝ) < primeDen k := by exact_mod_cast hD
  have hX := primeX_eq Ln rn k
  unfold primeFl primeR
  by_cases h0 : k = 0
  · subst h0
    simp only [if_true, show (0 : ℕ) < 301 by norm_num, Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, show (0 : ℕ) ≠ 301 by norm_num, if_false, sub_zero]
    rw [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
    have := ceilN_ge (260 * Ln * rn * dn * gridS) (2 ^ 288) (by positivity)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
    have e : 2 * ((Ln : ℝ) / 2 ^ 96 * ((rn : ℝ) / 2 ^ 96)) * (1 - 130 * ((dn : ℝ) / 2 ^ 96) - 1)
        = -(260 * (Ln : ℝ) * rn * dn * gridS / 2 ^ 288 / gridS) := by field_simp; ring
    rw [e, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right this hS.le
  rw [if_neg h0, if_neg h0]
  by_cases h130 : k ≤ 300
  · rw [if_pos h130, if_pos (by omega : k < 301), if_neg (by omega : k ≠ 301)]
    split_ifs with hpar
    · rw [Int.ofNat_eq_natCast, Int.cast_natCast, Odd.neg_one_pow (Nat.odd_iff.2 hpar)]
      have := div_le' (primeX Ln rn k) (primeDen k)
      have e : 2 * ((Ln : ℝ) / 2 ^ 96 * ((rn : ℝ) / 2 ^ 96)) * (0 - -1 * (130 * ((Ln : ℝ) / 2 ^ 96)) ^ (2 * k)
          / ((2 * k).factorial : ℝ) - 0) = (primeX Ln rn k : ℝ) / (primeDen k : ℝ) / gridS := by rw [hX]; ring
      rw [e]
      exact div_le_div_of_nonneg_right this hS.le
    · rw [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast,
        Even.neg_one_pow (Nat.even_iff.2 (by omega))]
      have := ceilN_ge (primeX Ln rn k) (primeDen k) hD
      have e : 2 * ((Ln : ℝ) / 2 ^ 96 * ((rn : ℝ) / 2 ^ 96)) * (0 - 1 * (130 * ((Ln : ℝ) / 2 ^ 96)) ^ (2 * k)
          / ((2 * k).factorial : ℝ) - 0) = -((primeX Ln rn k : ℝ) / (primeDen k : ℝ) / gridS) := by rw [hX]; ring
      rw [e, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right this hS.le
  · have hk131 : k = 301 := by omega
    rw [if_neg h130, if_neg (by omega : ¬ k < 301), if_pos hk131, if_pos hk131]
    rw [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
    have := ceilN_ge (primeX Ln rn k) (primeDen k) hD
    subst hk131
    have e : 2 * ((Ln : ℝ) / 2 ^ 96 * ((rn : ℝ) / 2 ^ 96)) * (0 - 0 - (130 * ((Ln : ℝ) / 2 ^ 96)) ^ 602
        / ((602 : ℕ).factorial : ℝ)) = -((primeX Ln rn 301 : ℝ) / (primeDen 301 : ℝ) / gridS) := by
      rw [hX]; norm_num
    rw [e, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right this hS.le


/-! ## The constants `log 2`, `log 3`, `log 4`, `1/√2`, `1/√3` -/

theorem exp_le_of_q (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (c : ℚ)
    (h : ∑ m ∈ range 40, x ^ m / (m.factorial : ℚ) + x ^ 40 * 41 / ((Nat.factorial 40 : ℚ) * 40) ≤ c) :
    Real.exp (x : ℝ) ≤ c := by
  have hb := Real.exp_bound' (x := (x : ℝ)) (by exact_mod_cast hx0) (by exact_mod_cast hx1) (n := 40) (by norm_num)
  have h' : ((∑ m ∈ range 40, x ^ m / (m.factorial : ℚ) + x ^ 40 * 41 / ((Nat.factorial 40 : ℚ) * 40) : ℚ) : ℝ)
      ≤ (c : ℝ) := by exact_mod_cast h
  refine hb.trans (le_of_eq_of_le ?_ h')
  push_cast
  norm_num

/-- The series bound for `exp(L₃/2)`. -/
def expU3 : ℚ := ∑ m ∈ range 40, ((L3num : ℚ) / 2 ^ 97) ^ m / (m.factorial : ℚ)
  + ((L3num : ℚ) / 2 ^ 97) ^ 40 * 41 / ((Nat.factorial 40 : ℚ) * 40)

/-- The series bound for `exp(L₄/2)`. -/
def expU4 : ℚ := ∑ m ∈ range 40, ((L4num : ℚ) / 2 ^ 97) ^ m / (m.factorial : ℚ)
  + ((L4num : ℚ) / 2 ^ 97) ^ 40 * 41 / ((Nat.factorial 40 : ℚ) * 40)

theorem log2_lo : (L2num : ℝ) / 2 ^ 96 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_of_q ((L2num : ℚ) / 2 ^ 96) (by positivity) (by decide +kernel) 2 (by decide +kernel)
  push_cast at h
  exact h

theorem log2_hi : Real.log 2 - (L2num : ℝ) / 2 ^ 96 ≤ (d2num : ℝ) / 2 ^ 96 := by
  have hq : (2 : ℚ) ≤ ∑ i ∈ range 40, ((L2num : ℚ) / 2 ^ 96 + (d2num : ℚ) / 2 ^ 96) ^ i / (i.factorial : ℚ) := by
    decide +kernel
  have hr : (2 : ℝ) ≤ ∑ i ∈ range 40, ((L2num : ℝ) / 2 ^ 96 + (d2num : ℝ) / 2 ^ 96) ^ i / (i.factorial : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    exact this
  have he := Real.sum_le_exp_of_nonneg (x := (L2num : ℝ) / 2 ^ 96 + (d2num : ℝ) / 2 ^ 96) (by positivity) 40
  have : Real.log 2 ≤ (L2num : ℝ) / 2 ^ 96 + (d2num : ℝ) / 2 ^ 96 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  linarith

theorem log3_lo : (L3num : ℝ) / 2 ^ 96 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_of_q ((L3num : ℚ) / 2 ^ 97) (by positivity) (by decide +kernel) expU3 le_rfl
  have hU : expU3 * expU3 ≤ 3 := by decide +kernel
  have hU' : (expU3 : ℝ) * expU3 ≤ 3 := by exact_mod_cast hU
  have e : (L3num : ℝ) / 2 ^ 96 = (((L3num : ℚ) / 2 ^ 97 : ℚ) : ℝ) + (((L3num : ℚ) / 2 ^ 97 : ℚ) : ℝ) := by
    push_cast; ring
  rw [e, Real.exp_add]
  have h0 : 0 ≤ Real.exp ((((L3num : ℚ) / 2 ^ 97 : ℚ) : ℝ)) := (Real.exp_pos _).le
  calc Real.exp ((((L3num : ℚ) / 2 ^ 97 : ℚ) : ℝ)) * Real.exp ((((L3num : ℚ) / 2 ^ 97 : ℚ) : ℝ))
      ≤ (expU3 : ℝ) * expU3 := mul_le_mul h h h0 (h0.trans h)
    _ ≤ 3 := hU'

theorem log3_hi : Real.log 3 - (L3num : ℝ) / 2 ^ 96 ≤ (d3num : ℝ) / 2 ^ 96 := by
  have hq : (3 : ℚ) ≤ ∑ i ∈ range 40, ((L3num : ℚ) / 2 ^ 96 + (d3num : ℚ) / 2 ^ 96) ^ i / (i.factorial : ℚ) := by
    decide +kernel
  have hr : (3 : ℝ) ≤ ∑ i ∈ range 40, ((L3num : ℝ) / 2 ^ 96 + (d3num : ℝ) / 2 ^ 96) ^ i / (i.factorial : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    exact this
  have he := Real.sum_le_exp_of_nonneg (x := (L3num : ℝ) / 2 ^ 96 + (d3num : ℝ) / 2 ^ 96) (by positivity) 40
  have : Real.log 3 ≤ (L3num : ℝ) / 2 ^ 96 + (d3num : ℝ) / 2 ^ 96 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  linarith

theorem log4_lo : (L4num : ℝ) / 2 ^ 96 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := exp_le_of_q ((L4num : ℚ) / 2 ^ 97) (by positivity) (by decide +kernel) expU4 le_rfl
  have hU : expU4 * expU4 ≤ 4 := by decide +kernel
  have hU' : (expU4 : ℝ) * expU4 ≤ 4 := by exact_mod_cast hU
  have e : (L4num : ℝ) / 2 ^ 96 = (((L4num : ℚ) / 2 ^ 97 : ℚ) : ℝ) + (((L4num : ℚ) / 2 ^ 97 : ℚ) : ℝ) := by
    push_cast; ring
  rw [e, Real.exp_add]
  have h0 : 0 ≤ Real.exp ((((L4num : ℚ) / 2 ^ 97 : ℚ) : ℝ)) := (Real.exp_pos _).le
  calc Real.exp ((((L4num : ℚ) / 2 ^ 97 : ℚ) : ℝ)) * Real.exp ((((L4num : ℚ) / 2 ^ 97 : ℚ) : ℝ))
      ≤ (expU4 : ℝ) * expU4 := mul_le_mul h h h0 (h0.trans h)
    _ ≤ 4 := hU'

theorem log4_hi : Real.log 4 - (L4num : ℝ) / 2 ^ 96 ≤ (d4num : ℝ) / 2 ^ 96 := by
  have hq : (4 : ℚ) ≤ ∑ i ∈ range 40, ((L4num : ℚ) / 2 ^ 96 + (d4num : ℚ) / 2 ^ 96) ^ i / (i.factorial : ℚ) := by
    decide +kernel
  have hr : (4 : ℝ) ≤ ∑ i ∈ range 40, ((L4num : ℝ) / 2 ^ 96 + (d4num : ℝ) / 2 ^ 96) ^ i / (i.factorial : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    exact this
  have he := Real.sum_le_exp_of_nonneg (x := (L4num : ℝ) / 2 ^ 96 + (d4num : ℝ) / 2 ^ 96) (by positivity) 40
  have : Real.log 4 ≤ (L4num : ℝ) / 2 ^ 96 + (d4num : ℝ) / 2 ^ 96 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  linarith

theorem r2_le : (r2num : ℝ) / 2 ^ 96 ≤ (Real.sqrt 2)⁻¹ := by
  rw [← Real.sqrt_inv]
  apply Real.le_sqrt_of_sq_le
  have hq : ((r2num : ℚ) / 2 ^ 96) ^ 2 ≤ (2 : ℚ)⁻¹ := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this ⊢
  exact this

theorem r3_le : (r3num : ℝ) / 2 ^ 96 ≤ (Real.sqrt 3)⁻¹ := by
  rw [← Real.sqrt_inv]
  apply Real.le_sqrt_of_sq_le
  have hq : ((r3num : ℚ) / 2 ^ 96) ^ 2 ≤ (3 : ℚ)⁻¹ := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this ⊢
  exact this

theorem w2_le : (L2num : ℝ) / 2 ^ 96 * ((r2num : ℝ) / 2 ^ 96) ≤ Real.log 2 * (Real.sqrt 2)⁻¹ :=
  mul_le_mul log2_lo r2_le (by positivity) (Real.log_nonneg (by norm_num))

theorem w3_le : (L3num : ℝ) / 2 ^ 96 * ((r3num : ℝ) / 2 ^ 96) ≤ Real.log 3 * (Real.sqrt 3)⁻¹ :=
  mul_le_mul log3_lo r3_le (by positivity) (Real.log_nonneg (by norm_num))

/-- `w₄ = Λ(4)/√4 = log 2 · (1/2) = (log 4)/4`, and `r₄ = 1/4` exactly. -/
theorem w4_le : (L4num : ℝ) / 2 ^ 96 * ((r4num : ℝ) / 2 ^ 96) ≤ Real.log 2 * (1 / 2) := by
  have hr : (r4num : ℝ) / 2 ^ 96 = 1 / 4 := by norm_num [r4num]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := log4_lo
  rw [hr]
  linarith

/-! ## The global bound -/

/-- The real coefficient of `s^k` of the global lower bound: the constant `C_U`, `−tailHi`, the two prime parts and minus the
geometric part of `200 ≤ n < 8000`. -/
noncomputable def globF (k : ℕ) : ℝ :=
  (if k = 0 then cU else 0) + (tailQ k : ℝ)
    + 2 * ((L2num : ℝ) / 2 ^ 96 * ((r2num : ℝ) / 2 ^ 96)) * primeR ((L2num : ℝ) / 2 ^ 96) ((d2num : ℝ) / 2 ^ 96) k
    + 2 * ((L3num : ℝ) / 2 ^ 96 * ((r3num : ℝ) / 2 ^ 96)) * primeR ((L3num : ℝ) / 2 ^ 96) ((d3num : ℝ) / 2 ^ 96) k
    + 2 * ((L4num : ℝ) / 2 ^ 96 * ((r4num : ℝ) / 2 ^ 96)) * primeR ((L4num : ℝ) / 2 ^ 96) ((d4num : ℝ) / 2 ^ 96) k
    - (if k < 25 then ∑ n ∈ Ico 200 8000, geoTerm n k else 0)

theorem globFl_le (k : ℕ) (hk : k < 302) : (globFl k : ℝ) / gridS ≤ globF k := by
  have hS := gridS_pos
  unfold globFl globF
  rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add, sub_div, add_div, add_div, add_div, add_div]
  have hc : ((if k = 0 then (cuLo : ℤ) else 0 : ℤ) : ℝ) / gridS ≤ (if k = 0 then cU else 0) := by
    split_ifs
    · rw [Int.cast_natCast]; exact cuLo_le
    · simp
  have ht := tailFl_le k
  have hp2 := primeFl_le L2num r2num d2num k hk
  have hp3 := primeFl_le L3num r3num d3num k hk
  have hp4 := primeFl_le L4num r4num d4num k hk
  have hg : (if k < 25 then ∑ n ∈ Ico 200 8000, geoTerm n k else 0) ≤ (geoHi k : ℝ) / gridS := by
    split_ifs with h19
    · exact geo_le k (by omega)
    · unfold geoHi; rw [if_neg (by omega)]; simp
  linarith

/-- **The global part.** If the kernel's `globCheck` holds, then for `0 ≤ τ ≤ 130`
`G(τ/130) ≤ C_U − tailHi − Σ_{200 ≤ n < 8000} fₙ(τ) + 2 Σ_{n=2,3,4} w_n (1 − cos(τ log n))`. -/
theorem glob_le (hc : globCheck) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 130) :
    polyEval minorantGlob (τ / 130) ≤
      cU - RH.ArchEnclosure.tailHi (((8000 : ℕ) : ℝ) - 19 / 4) 4225 ((τ / 2) ^ 2) - ∑ n ∈ Ico 200 8000, fT n τ
        + 2 * (Real.log 2 * (Real.sqrt 2)⁻¹) * (1 - Real.cos (τ * Real.log 2))
        + 2 * (Real.log 3 * (Real.sqrt 3)⁻¹) * (1 - Real.cos (τ * Real.log 3))
        + 2 * (Real.log 2 * (1 / 2)) * (1 - Real.cos (τ * Real.log 4)) := by
  obtain ⟨hlen, hk⟩ := hc
  have hS := gridS_pos
  rw [minorantGlob, polyEval_interleave, polyEval_map_dy, hlen]
  set s := (τ / 130) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hcoef : ∑ r ∈ range 302, (globNum.getD r 0 : ℝ) / gridS * s ^ r ≤ ∑ r ∈ range 302, globF r * s ^ r := by
    refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs0 r)
    have hr' := Finset.mem_range.1 hr
    have := (Int.cast_le (R := ℝ)).2 (hk r hr')
    calc (globNum.getD r 0 : ℝ) / gridS ≤ (globFl r : ℝ) / gridS := div_le_div_of_nonneg_right this hS.le
      _ ≤ globF r := globFl_le r hr'
  refine hcoef.trans ?_
  -- the six parts of `Σ globF r s^r`
  have e1 : ∑ r ∈ range 302, (if r = 0 then cU else 0) * s ^ r = cU := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range 302) 0]
    simp
  have e2 : ∑ r ∈ range 302, (tailQ r : ℝ) * s ^ r
      = -RH.ArchEnclosure.tailHi (((8000 : ℕ) : ℝ) - 19 / 4) 4225 ((τ / 2) ^ 2) := by
    rw [show (τ / 2) ^ 2 = 4225 * s by rw [hs]; ring, tail_eq]
    rw [← Finset.sum_range_add_sum_Ico _ (by norm_num : 5 ≤ 302)]
    have : ∑ r ∈ Ico 5 302, (tailQ r : ℝ) * s ^ r = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [tailQ_zero r (by simp at hr; omega)]; simp
    rw [this, add_zero]
  have e3 : ∀ (L δ w : ℝ), ∑ r ∈ range 302, 2 * w * primeR L δ r * s ^ r
      = 2 * w * (1 - 130 * δ - ∑ j ∈ range 301, (-1) ^ j * (130 * L) ^ (2 * j) * s ^ j / ((2 * j).factorial : ℝ)
        - (130 * L) ^ 602 * s ^ 301 / ((602 : ℕ).factorial : ℝ)) := by
    intro L δ w
    rw [← prime_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have e4 : ∑ r ∈ range 302, (if r < 25 then ∑ n ∈ Ico 200 8000, geoTerm n r else 0) * s ^ r
      = ∑ n ∈ Ico 200 8000, ∑ r ∈ range 25, geoTerm n r * s ^ r := by
    simp only [ite_mul, zero_mul]
    rw [sum_ite_lt (fun r => (∑ n ∈ Ico 200 8000, geoTerm n r) * s ^ r) 25 302 (by norm_num), Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  have esum : ∑ r ∈ range 302, globF r * s ^ r
      = ∑ r ∈ range 302, (if r = 0 then cU else 0) * s ^ r + ∑ r ∈ range 302, (tailQ r : ℝ) * s ^ r
        + ∑ r ∈ range 302, 2 * ((L2num : ℝ) / 2 ^ 96 * ((r2num : ℝ) / 2 ^ 96))
            * primeR ((L2num : ℝ) / 2 ^ 96) ((d2num : ℝ) / 2 ^ 96) r * s ^ r
        + ∑ r ∈ range 302, 2 * ((L3num : ℝ) / 2 ^ 96 * ((r3num : ℝ) / 2 ^ 96))
            * primeR ((L3num : ℝ) / 2 ^ 96) ((d3num : ℝ) / 2 ^ 96) r * s ^ r
        + ∑ r ∈ range 302, 2 * ((L4num : ℝ) / 2 ^ 96 * ((r4num : ℝ) / 2 ^ 96))
            * primeR ((L4num : ℝ) / 2 ^ 96) ((d4num : ℝ) / 2 ^ 96) r * s ^ r
        - ∑ r ∈ range 302, (if r < 25 then ∑ n ∈ Ico 200 8000, geoTerm n r else 0) * s ^ r := by
    unfold globF
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [esum, e1, e2, e3, e3, e3, e4]
  have hp2 := prime_lower (Real.log 2) ((L2num : ℝ) / 2 ^ 96) ((d2num : ℝ) / 2 ^ 96) _ _ τ log2_lo log2_hi w2_le
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    h0 h1
  have hp3 := prime_lower (Real.log 3) ((L3num : ℝ) / 2 ^ 96) ((d3num : ℝ) / 2 ^ 96) _ _ τ log3_lo log3_hi w3_le
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    h0 h1
  have hp4 := prime_lower (Real.log 4) ((L4num : ℝ) / 2 ^ 96) ((d4num : ℝ) / 2 ^ 96) _ _ τ log4_lo log4_hi w4_le
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    h0 h1
  have hgeo : ∑ n ∈ Ico 200 8000, fT n τ ≤ ∑ n ∈ Ico 200 8000, ∑ r ∈ range 25, geoTerm n r * s ^ r :=
    Finset.sum_le_sum fun n _ => fT_le_geo n τ
  rw [← hs] at hp2 hp3 hp4
  linarith

/-! ## The multiplier and the archimedean kernel -/

theorem floor_four : ⌊(4 : ℝ)⌋₊ = 4 := by
  rw [Nat.floor_eq_iff (by norm_num)]; norm_num

theorem vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

theorem rpow_four : ((4 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem dirichlet_eq (τ : ℝ) : RiemannHypothesis.Collapse.dirichletKernel 4 τ
    = Real.log 2 * (Real.sqrt 2)⁻¹ * Real.cos (τ * Real.log 2)
      + Real.log 3 * (Real.sqrt 3)⁻¹ * Real.cos (τ * Real.log 3)
      + Real.log 2 * (1 / 2) * Real.cos (τ * Real.log 4) := by
  unfold RiemannHypothesis.Collapse.dirichletKernel
  rw [floor_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [rpow_four, vonMangoldt_four]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

theorem combMass_eq : RiemannHypothesis.StabilityBand.combMass 4
    = Real.log 2 * (Real.sqrt 2)⁻¹ + Real.log 3 * (Real.sqrt 3)⁻¹ + Real.log 2 * (1 / 2) := by
  unfold RiemannHypothesis.StabilityBand.combMass
  rw [floor_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [rpow_four, vonMangoldt_four]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- `m − μ = −(k(130) − k(τ)) + 2 Σ_{n=2,3,4} w_n (1 − cos(τ log n))`, `w_n = Λ(n)/√n`, at `x = 4`, `T = 130`. -/
theorem multiplier_eq (τ : ℝ) :
    RiemannHypothesis.Collapse.collapsedMultiplier 4 τ - RiemannHypothesis.StabilityBand.farFloor 4 130
      = -(RH.Thesis.archKernel 130 - RH.Thesis.archKernel τ)
        + 2 * (Real.log 2 * (Real.sqrt 2)⁻¹) * (1 - Real.cos (τ * Real.log 2))
        + 2 * (Real.log 3 * (Real.sqrt 3)⁻¹) * (1 - Real.cos (τ * Real.log 3))
        + 2 * (Real.log 2 * (1 / 2)) * (1 - Real.cos (τ * Real.log 4)) := by
  have hk : ∀ t, RiemannHypothesis.archKernel t = RH.Thesis.archKernel t := fun t => rfl
  unfold RiemannHypothesis.Collapse.collapsedMultiplier RiemannHypothesis.StabilityBand.farFloor
  rw [dirichlet_eq, combMass_eq, hk, hk]
  ring

/-- `k(130) − k(τ) ≤ Σ_{n<8000} fₙ(τ) − C_U + tailHi(8000 − 19/4, 4225, (τ/2)²)` for `0 ≤ τ ≤ 130` (`hasSum_termK`,
`tail_enclosure`). -/
theorem archKernel_diff_le (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 130) :
    RH.Thesis.archKernel 130 - RH.Thesis.archKernel τ
      ≤ ∑ n ∈ range 8000, fT n τ - cU + RH.ArchEnclosure.tailHi (((8000 : ℕ) : ℝ) - 19 / 4) 4225 ((τ / 2) ^ 2) := by
  have e : ∀ n, RH.Thesis.CC.termK n 130 - RH.Thesis.CC.termK n τ = RH.ArchEnclosure.eTerm 4225 ((τ / 2) ^ 2) n := by
    intro n
    unfold RH.Thesis.CC.termK RH.ArchEnclosure.eTerm
    rw [show ((130 : ℝ) / 2) ^ 2 = 4225 by norm_num]
    ring
  have hsum : HasSum (fun n => RH.ArchEnclosure.eTerm 4225 ((τ / 2) ^ 2) n)
      (RH.Thesis.archKernel 130 - RH.Thesis.archKernel τ) := by
    have h := (RH.Thesis.CC.hasSum_termK 130).sub (RH.Thesis.CC.hasSum_termK τ)
    have e2 : RH.Thesis.archKernel 130 - RH.Thesis.archKernel 0 - (RH.Thesis.archKernel τ - RH.Thesis.archKernel 0)
        = RH.Thesis.archKernel 130 - RH.Thesis.archKernel τ := by ring
    rw [e2] at h
    simp only [e] at h
    exact h
  have hv : 0 ≤ (τ / 2) ^ 2 := by positivity
  have hvu : (τ / 2) ^ 2 ≤ 4225 := by nlinarith
  obtain ⟨_, _, hhi⟩ := RH.ArchEnclosure.tail_enclosure 8000 (by norm_num) 4225 ((τ / 2) ^ 2) hv hvu
  have hsplit := ((hasSum_nat_add_iff' 8000).mpr hsum).tsum_eq
  have hhead : ∑ i ∈ range 8000, RH.ArchEnclosure.eTerm 4225 ((τ / 2) ^ 2) i = ∑ n ∈ range 8000, fT n τ - cU := by
    unfold cU
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by unfold RH.ArchEnclosure.eTerm fT; ring
  linarith

/-! ## Locating the piece -/

theorem exists_piece : ∀ (ps : List Piece), chained ps = true → ps ≠ [] → ∀ τ : ℝ,
    ((ps.getD 0 default).t₀ : ℝ) < τ → τ ≤ ((ps.getD (ps.length - 1) default).t₁ : ℝ) →
    ∃ q < ps.length, τ ∈ Set.Ioc ((ps.getD q default).t₀ : ℝ) ((ps.getD q default).t₁ : ℝ) := by
  intro ps
  induction ps with
  | nil => intro _ h; exact absurd rfl h
  | cons P rest ih =>
    intro hc _ τ h0 h1
    by_cases hP : τ ≤ (P.t₁ : ℝ)
    · exact ⟨0, by simp, by simpa using h0, by simpa using hP⟩
    · rw [not_le] at hP
      cases rest with
      | nil => simp at h1; exact absurd h1 (not_le.2 hP)
      | cons Q rest' =>
        have hc' := chained_tail hc
        have hPQ : P.t₁ = Q.t₀ := by
          simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
        have h0' : (((Q :: rest').getD 0 default).t₀ : ℝ) < τ := by simpa [← hPQ] using hP
        have h1' : τ ≤ (((Q :: rest').getD ((Q :: rest').length - 1) default).t₁ : ℝ) := by simpa using h1
        obtain ⟨q, hq, hτq⟩ := ih hc' (List.cons_ne_nil _ _) τ h0' h1'
        exact ⟨q + 1, by simpa using hq, by simpa using hτq⟩

end RH.LevelFour.KernelBlock.MinorantProof

namespace RH.LevelFour.KernelBlock

open MinorantProof MinorantData

/-- The kernel's check of the eleven pieces' coefficient data against the per-term expansions of the head `n < 200`. -/
theorem minorant_headChecks :
    ∀ q < 11, headCheck (pieceT0.getD q 0) (pieceW.getD q 0) (pieceNums.getD q []) := by
  decide +kernel

/-- The kernel's check of the global coefficient data against `C_U`, the tail, the primes and the geometric part. -/
theorem minorant_globCheck : globCheck := by
  decide +kernel

theorem minorantPieces_length : minorantPieces.length = 11 := by simp [minorantPieces]

theorem minorantPieces_getD (q : ℕ) (hq : q < 11) :
    minorantPieces.getD q default = mkPiece (pieceT0.getD q 0) (pieceW.getD q 0) (pieceNums.getD q []) := by
  unfold minorantPieces
  rw [List.getD_eq_getElem _ _ (by simpa using hq)]
  simp

/-- The minorant `ℓ` of `m − μ` on `(0, 130]`: on each piece `(t₀, t₁]`, `G(τ/130) − P((τ − c)/w)`. -/
noncomputable def ell (τ : ℝ) : ℝ := evalList minorantGlob minorantPieces τ

/-- The pieces are consecutive and nonempty, so `ell` is read off piece by piece. -/
theorem minorantPieces_chained : chained minorantPieces = true := by decide +kernel

/-- The pieces cover `(0, 130]`. -/
theorem minorantPieces_ends : (minorantPieces.getD 0 default).t₀ = 0 ∧
    (minorantPieces.getD (minorantPieces.length - 1) default).t₁ = 130 := by decide +kernel

/-- Each piece's centre and half-width are those of its interval, so `η = (τ − c)/w` runs over `[−1, 1]`. -/
theorem minorantPieces_cw : ∀ q < minorantPieces.length,
    (minorantPieces.getD q default).c = ((minorantPieces.getD q default).t₀ + (minorantPieces.getD q default).t₁) / 2 ∧
    (minorantPieces.getD q default).w = ((minorantPieces.getD q default).t₁ - (minorantPieces.getD q default).t₀) / 2 := by
  intro q hq
  rw [minorantPieces_length] at hq
  rw [minorantPieces_getD q hq]
  simp only [mkPiece]
  push_cast
  constructor <;> ring

/-- **`ℓ ≤ m − μ` on `(0, 130]`.** The level-3 block's form keeps the multiplier `m − μ` only through this pointwise minorant, and
`ℓ` is piecewise polynomial with dyadic coefficients, so the block's entries are its exact moments. -/
theorem ell_le : ∀ τ ∈ Set.Ioc (0 : ℝ) 130,
    ell τ ≤ RiemannHypothesis.Collapse.collapsedMultiplier 4 τ - RiemannHypothesis.StabilityBand.farFloor 4 130 := by
  intro τ hτ
  have hc := minorantPieces_chained
  have hends := minorantPieces_ends
  obtain ⟨q, hq, hτq⟩ := exists_piece minorantPieces hc (by simp [minorantPieces]) τ
    (by rw [hends.1, Rat.cast_zero]; exact hτ.1) (by rw [hends.2]; push_cast; exact hτ.2)
  rw [ell, evalList_eq_of_mem _ _ hc q hq τ hτq]
  have hq11 : q < 11 := by rwa [minorantPieces_length] at hq
  rw [minorantPieces_getD q hq11] at hτq ⊢
  have hH := head_piece _ _ _ (minorant_headChecks q hq11) τ ⟨hτq.1.le, hτq.2⟩
  have hG := glob_le minorant_globCheck τ hτ.1.le hτ.2
  have hE := archKernel_diff_le τ hτ.1.le hτ.2
  rw [multiplier_eq]
  unfold Piece.eval
  have hsplit := Finset.sum_range_add_sum_Ico (fun n => fT n τ) (by norm_num : 200 ≤ 8000)
  linarith

end RH.LevelFour.KernelBlock
