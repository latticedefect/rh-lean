-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/Moments.lean@68e2d3ac (whole file; commit 68e2d3ac, the kernel check of the 70 x 70 block, module Moments): the module laid out at Gate A as Plans.Nov08.Lvl3Moments, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3Poly
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moments — the exact moments of the piecewise-polynomial minorant

The level-3 block's τ-part is built from the moments `μ_s = ∫₀^{70} τ^{2s} ℓ(τ) dτ` of the minorant `ℓ = evalList glob ps`
(`KernelBlock.Poly`), so the block's entries are exact rationals only if these moments are. This file gives the moments as a
list the kernel computes (`momentsQ`) and proves that its entries are the integrals (`momentsQ_spec`), for any chained pieces
from `0` to `70` with centre and half-width (`GoodPieces`, checkable by `decide` through `goodPiecesB`); it also proves that `ℓ`
is integrable on `(0, 70]` (`integrableOn_evalList`) and bounds `|ℓ|` there by a rational read off the data (`abs_evalList_le`).

The computation: on a piece `(t₀, t₁]` with `d` the common denominator of `t₀, t₁` and `u = dτ`, the piece part becomes a
polynomial `q` in `u` (`pieceQ`, a change of variable by Horner steps), and `∫ τⁿ q(dτ) dτ = d^{−(n+1)} Σ_k q_k (B^{n+k+1} −
A^{n+k+1})/(n+k+1)` with the integers `A = dt₀`, `B = dt₁`; the global part gives `70^{n+1} Σ_r g_r/(n+r+1)`. Both sums are
integer dot products against tables scaled by `E = lcm(1, …, K)` (`aGo`, `lcmUpTo`), with one rational division per piece and
moment.
-/

open MeasureTheory Set

namespace RH.LevelThree.KernelBlock

/-! ### The computation -/

/-- Add `p` to the constant coefficient. -/
def addC (p : ℚ) : List ℚ → List ℚ
  | [] => [p]
  | a :: l => (p + a) :: l

/-- The coefficients of `(α + βx) · l(x)`. -/
def mulLin (α β : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: l => (α * a) :: addC (β * a) (mulLin α β l)

/-- The coefficients of `l(α + βx)` (Horner steps). -/
def compose (α β : ℚ) : List ℚ → List ℚ
  | [] => []
  | p :: ps => addC p (mulLin α β (compose α β ps))

/-- `Σ_k x_k y_k` over the common length (rationals). -/
def dot : List ℚ → List ℚ → ℚ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: l, d :: ds => a * d + dot l ds

/-- `Σ_k x_k y_k` over the common length (integers). -/
def dotZ : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: l, b :: m => a * b + dotZ l m

/-- A common denominator of the entries: the lcm of their denominators. -/
def denL (l : List ℚ) : ℕ := l.foldr (fun x d => Nat.lcm x.den d) 1

/-- The entries times `d`, as integers (exact when every denominator divides `d`). -/
def scaled (d : ℕ) (l : List ℚ) : List ℤ := l.map fun x => x.num * ((d / x.den : ℕ) : ℤ)

/-- `lcm(1, …, K)`. -/
def lcmUpTo : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (k + 1) (lcmUpTo k)

/-- `[(B^{j+1} − A^{j+1}) · (E/(j+1)), …]` (`k` entries from index `j`), the powers carried as `pa = A^{j+1}`,
`pb = B^{j+1}`. -/
def aGo (A B : ℤ) (E : ℕ) : ℕ → ℤ → ℤ → ℕ → List ℤ
  | _, _, _, 0 => []
  | j, pa, pb, k + 1 => (pb - pa) * ((E / (j + 1) : ℕ) : ℤ) :: aGo A B E (j + 1) (pa * A) (pb * B) k

/-- The fixed data of one piece: the scaled coefficients `q` of the piece part in `u = dτ`, their total scale `σ`, and `d`. -/
structure PTab where
  q : List ℤ
  σ : ℕ
  d : ℕ

/-- `Σ_pieces (Σ_k q_k a_k) / σ / d^m`. -/
def psumT : List PTab → List (List ℤ) → ℕ → ℚ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | t :: ts, a :: as, m => (dotZ t.q a : ℚ) / (t.σ : ℚ) / ((t.d ^ m : ℕ) : ℚ) + psumT ts as m

/-- The moments from index `s` on (`k` of them), the global and piece tables advanced by two at each step. -/
def momGo (G : List ℤ) (σg : ℕ) (tabs : List PTab) : List ℤ → List (List ℤ) → ℕ → ℕ → List ℚ
  | _, _, _, 0 => []
  | E, as, s, k + 1 =>
      (((70 ^ (2 * s + 1) : ℕ) : ℚ) * ((dotZ G E : ℚ) / (σg : ℚ)) - psumT tabs as (2 * s + 1)) ::
        momGo G σg tabs (E.drop 2) (as.map (List.drop 2)) (s + 1) k

/-- The longest coefficient list. -/
def maxLen (glob : List ℚ) (ps : List Piece) : ℕ := ps.foldr (fun P m => max P.coeffs.length m) glob.length

/-- The common denominator `d` of a piece's ends. -/
def pieceD (P : Piece) : ℕ := Nat.lcm P.t₀.den P.t₁.den

/-- The piece part in `u = dτ`, scaled to integral input: `σ_c · P((u/d − c)/w)` as coefficients in `u`. -/
def pieceQ (P : Piece) : List ℚ :=
  compose (-P.c / P.w) (1 / (P.w * (pieceD P : ℚ))) (P.coeffs.map fun x => x * (denL P.coeffs : ℚ))

/-- A piece's fixed table. -/
def pieceTab (E : ℕ) (P : Piece) : PTab :=
  ⟨scaled (denL (pieceQ P)) (pieceQ P), denL P.coeffs * denL (pieceQ P) * E, pieceD P⟩

/-- The integer left end `A = d t₀`. -/
def pieceA0 (P : Piece) : ℤ := P.t₀.num * ((pieceD P / P.t₀.den : ℕ) : ℤ)

/-- The integer right end `B = d t₁`. -/
def pieceB0 (P : Piece) : ℤ := P.t₁.num * ((pieceD P / P.t₁.den : ℕ) : ℤ)

/-- A piece's power table `[(B^{j+1} − A^{j+1}) · E/(j+1)]_{j<K}`. -/
def pieceA (E K : ℕ) (P : Piece) : List ℤ := aGo (pieceA0 P) (pieceB0 P) E 0 (pieceA0 P) (pieceB0 P) K

/-- The global table `[E/(k+1)]_{k<K}`. -/
def eTab (E K : ℕ) : List ℤ := (List.range K).map fun k => ((E / (k + 1) : ℕ) : ℤ)

/-- **The moments** `[μ_0, …, μ_{S−1}]` of `evalList glob ps`, `μ_s = ∫₀^{70} τ^{2s} ℓ`. -/
def momentsQ (glob : List ℚ) (ps : List Piece) (S : ℕ) : List ℚ :=
  momGo (scaled (denL glob) glob) (denL glob * lcmUpTo (2 * S + maxLen glob ps))
    (ps.map (pieceTab (lcmUpTo (2 * S + maxLen glob ps))))
    (eTab (lcmUpTo (2 * S + maxLen glob ps)) (2 * S + maxLen glob ps))
    (ps.map (pieceA (lcmUpTo (2 * S + maxLen glob ps)) (2 * S + maxLen glob ps))) 0 S

/-- The hypotheses on the pieces: chained, from `0` to `70`, centre and half-width (positive width follows from chained). -/
structure GoodPieces (ps : List Piece) : Prop where
  chained : chained ps = true
  ne : ps ≠ []
  start : (ps.getD 0 default).t₀ = 0
  stop : (ps.getD (ps.length - 1) default).t₁ = 70
  cw : ∀ q < ps.length, (ps.getD q default).c = ((ps.getD q default).t₀ + (ps.getD q default).t₁) / 2 ∧
    (ps.getD q default).w = ((ps.getD q default).t₁ - (ps.getD q default).t₀) / 2

/-- `GoodPieces` as a boolean, for `decide`. -/
def goodPiecesB (ps : List Piece) : Bool :=
  chained ps && !ps.isEmpty && decide ((ps.getD 0 default).t₀ = 0) &&
    decide ((ps.getD (ps.length - 1) default).t₁ = 70) &&
    ps.all fun P => decide (P.c = (P.t₀ + P.t₁) / 2) && decide (P.w = (P.t₁ - P.t₀) / 2)

/-- `Σ |a_k|`. -/
def absSum : List ℚ → ℚ
  | [] => 0
  | a :: l => |a| + absSum l

/-- The largest `Σ_k |coeffs_k|` over the pieces. -/
def maxAbs : List Piece → ℚ
  | [] => 0
  | P :: rest => max (absSum P.coeffs) (maxAbs rest)

/-- A sup bound from the data: `Σ|glob| + max over pieces of Σ|coeffs|`. -/
def supQ (glob : List ℚ) (ps : List Piece) : ℚ := absSum glob + maxAbs ps

/-! ### Horner form and the change of variable -/

/-- `a₀ + x(a₁ + x(a₂ + ⋯))`. -/
noncomputable def hornerR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => (a : ℝ) + x * hornerR l x

theorem hornerR_cons (a : ℚ) (l : List ℚ) (x : ℝ) : hornerR (a :: l) x = a + x * hornerR l x := rfl

theorem polyEval_nil (x : ℝ) : polyEval [] x = 0 := by simp [polyEval]

theorem polyEval_eq_hornerR : ∀ (cs : List ℚ) (x : ℝ), polyEval cs x = hornerR cs x
  | [], x => by simp [polyEval, hornerR]
  | a :: l, x => by
    rw [hornerR_cons, ← polyEval_eq_hornerR l x]
    unfold polyEval
    rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring

theorem continuous_hornerR : ∀ l : List ℚ, Continuous (hornerR l)
  | [] => by
    have : hornerR [] = fun _ => 0 := funext fun _ => rfl
    rw [this]; exact continuous_const
  | a :: l => by
    have : hornerR (a :: l) = fun x => (a : ℝ) + x * hornerR l x := funext fun _ => rfl
    rw [this]; exact continuous_const.add (continuous_id.mul (continuous_hornerR l))

theorem abs_hornerR_le : ∀ (l : List ℚ) {x : ℝ}, |x| ≤ 1 → |hornerR l x| ≤ (absSum l : ℝ)
  | [], x, _ => by simp [hornerR, absSum]
  | a :: l, x, hx => by
    rw [hornerR_cons]
    have ih := abs_hornerR_le l hx
    have h1 : |x * hornerR l x| ≤ |hornerR l x| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
    have h2 : (((|a| + absSum l : ℚ)) : ℝ) = |(a : ℝ)| + (absSum l : ℝ) := by push_cast; ring
    simp only [absSum, h2]
    linarith [abs_add_le (a : ℝ) (x * hornerR l x)]

theorem hornerR_map_mul (s : ℚ) : ∀ (l : List ℚ) (x : ℝ), hornerR (l.map fun y => y * s) x = s * hornerR l x
  | [], x => by simp [hornerR]
  | a :: l, x => by
    simp only [List.map_cons, hornerR_cons, hornerR_map_mul s l x]; push_cast; ring

theorem hornerR_addC (p : ℚ) : ∀ (l : List ℚ) (x : ℝ), hornerR (addC p l) x = p + hornerR l x
  | [], x => by simp [addC, hornerR]
  | a :: l, x => by simp only [addC, hornerR_cons]; push_cast; ring

theorem hornerR_mulLin (α β : ℚ) :
    ∀ (l : List ℚ) (x : ℝ), hornerR (mulLin α β l) x = ((α : ℝ) + β * x) * hornerR l x
  | [], x => by simp [mulLin, hornerR]
  | a :: l, x => by
    simp only [mulLin, hornerR_cons, hornerR_addC, hornerR_mulLin α β l x]; push_cast; ring

/-- `compose α β l` is `l(α + βx)`. -/
theorem hornerR_compose (α β : ℚ) :
    ∀ (l : List ℚ) (x : ℝ), hornerR (compose α β l) x = hornerR l ((α : ℝ) + β * x)
  | [], x => by simp [compose, hornerR]
  | p :: l, x => by
    simp only [compose, hornerR_addC, hornerR_mulLin, hornerR_compose α β l x, hornerR_cons]

theorem length_addC (p : ℚ) (l : List ℚ) : (addC p l).length = max 1 l.length := by
  cases l <;> simp [addC]

theorem length_mulLin_le (α β : ℚ) : ∀ l : List ℚ, (mulLin α β l).length ≤ l.length + 1
  | [] => by simp [mulLin]
  | a :: l => by
    simp only [mulLin, List.length_cons, length_addC]
    have := length_mulLin_le α β l
    exact Nat.succ_le_succ (max_le (by omega) (by omega))

theorem length_compose_le (α β : ℚ) : ∀ l : List ℚ, (compose α β l).length ≤ l.length
  | [] => by simp [compose]
  | p :: l => by
    simp only [compose, length_addC, List.length_cons]
    have h1 := length_mulLin_le α β (compose α β l)
    have h2 := length_compose_le α β l
    exact max_le (by omega) (by omega)

/-! ### Integer dot products -/

theorem cast_dotZ : ∀ (X Y : List ℤ),
    ((dotZ X Y : ℤ) : ℚ) = dot (X.map fun z : ℤ => (z : ℚ)) (Y.map fun z : ℤ => (z : ℚ))
  | [], _ => by simp [dotZ, dot]
  | _ :: _, [] => by simp [dotZ, dot]
  | a :: l, b :: m => by simp [dotZ, dot, cast_dotZ l m]

theorem dot_map_mul (α β : ℚ) : ∀ (x y : List ℚ),
    dot (x.map fun v => v * α) (y.map fun v => v * β) = α * β * dot x y
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: l, b :: m => by simp only [List.map_cons, dot, dot_map_mul α β l m]; ring

/-- An integer dot product of scaled lists is the rational one times the scales. -/
theorem dot_eq_dotZ {x y : List ℚ} {X Y : List ℤ} {α β : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hX : X.map (fun z : ℤ => (z : ℚ)) = x.map fun v => v * α)
    (hY : Y.map (fun z : ℤ => (z : ℚ)) = y.map fun v => v * β) :
    dot x y = (dotZ X Y : ℚ) / (α * β) := by
  rw [cast_dotZ, hX, hY, dot_map_mul]
  field_simp

theorem denL_cons (y : ℚ) (l : List ℚ) : denL (y :: l) = Nat.lcm y.den (denL l) := rfl

theorem dvd_denL : ∀ {l : List ℚ} {x : ℚ}, x ∈ l → x.den ∣ denL l
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: l, x, hx => by
    rw [denL_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (dvd_denL h).trans (Nat.dvd_lcm_right _ _)

theorem denL_ne_zero : ∀ l : List ℚ, denL l ≠ 0
  | [] => by simp [denL]
  | y :: l => by rw [denL_cons]; exact Nat.lcm_ne_zero y.den_nz (denL_ne_zero l)

theorem cast_scaled_entry {x : ℚ} {d : ℕ} (h : x.den ∣ d) :
    ((x.num * ((d / x.den : ℕ) : ℤ) : ℤ) : ℚ) = x * d := by
  obtain ⟨k, rfl⟩ := h
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  rw [Nat.mul_div_cancel_left k x.den_pos]
  have h1 : (x.num : ℚ) = x * x.den := (div_eq_iff hd).1 (Rat.num_div_den x)
  push_cast
  rw [h1]; ring

theorem map_cast_scaled {d : ℕ} {l : List ℚ} (h : ∀ x ∈ l, x.den ∣ d) :
    (scaled d l).map (fun z : ℤ => (z : ℚ)) = l.map fun v => v * (d : ℚ) := by
  unfold scaled
  rw [List.map_map]
  exact List.map_congr_left fun x hx => cast_scaled_entry (h x hx)

theorem dvd_lcmUpTo : ∀ {K i : ℕ}, 0 < i → i ≤ K → i ∣ lcmUpTo K
  | 0, i, hi, hK => by omega
  | K + 1, i, hi, hK => by
    rw [lcmUpTo]
    rcases Nat.lt_or_ge i (K + 1) with h | h
    · exact (dvd_lcmUpTo hi (by omega)).trans (Nat.dvd_lcm_right _ _)
    · rw [show i = K + 1 by omega]; exact Nat.dvd_lcm_left _ _

theorem lcmUpTo_ne_zero : ∀ K : ℕ, lcmUpTo K ≠ 0
  | 0 => by simp [lcmUpTo]
  | K + 1 => by rw [lcmUpTo]; exact Nat.lcm_ne_zero (by omega) (lcmUpTo_ne_zero K)

theorem aGo_eq (A B : ℤ) (E : ℕ) : ∀ (k j : ℕ) (pa pb : ℤ), pa = A ^ (j + 1) → pb = B ^ (j + 1) →
    aGo A B E j pa pb k =
      (List.range k).map fun i => (B ^ (j + i + 1) - A ^ (j + i + 1)) * ((E / (j + i + 1) : ℕ) : ℤ)
  | 0, _, _, _, _, _ => rfl
  | k + 1, j, pa, pb, ha, hb => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, aGo,
      aGo_eq A B E k (j + 1) (pa * A) (pb * B) (by rw [ha]; ring) (by rw [hb]; ring), ha, hb]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one, show j + 1 + i + 1 = j + (i + 1) + 1 by omega]

theorem getD_map_drop_range {β : Type*} (f : ℕ → β) (g : β → ℚ) {K n j : ℕ} (h : n + j < K) :
    ((((List.range K).map f).drop n).map g).getD j 0 = g (f (n + j)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop, List.getElem?_map,
    List.getElem?_range h]
  rfl

theorem length_map_drop_range {β : Type*} (f : ℕ → β) (g : β → ℚ) (K n : ℕ) :
    ((((List.range K).map f).drop n).map g).length = K - n := by simp

/-! ### The moment integrals -/

/-- `∫_a^b τⁿ q(τ) dτ = Σ_k q_k (b^{n+k+1} − a^{n+k+1})/(n+k+1)`, read off a list `Ds`. -/
theorem integral_pow_mul_hornerR (a b : ℚ) : ∀ (q : List ℚ) (n : ℕ) (Ds : List ℚ), q.length ≤ Ds.length →
    (∀ j < q.length, Ds.getD j 0 = (b ^ (n + j + 1) - a ^ (n + j + 1)) / ((n + j + 1 : ℕ) : ℚ)) →
    ∫ τ in (a : ℝ)..(b : ℝ), τ ^ n * hornerR q τ = (dot q Ds : ℝ)
  | [], n, Ds, _, _ => by simp [hornerR, dot]
  | c :: l, n, [], hlen, _ => by simp at hlen
  | c :: l, n, d :: ds, hlen, hD => by
    have hd : d = (b ^ (n + 1) - a ^ (n + 1)) / ((n + 1 : ℕ) : ℚ) := by simpa using hD 0 (by simp)
    have ih := integral_pow_mul_hornerR a b l (n + 1) ds (by simpa using hlen) (fun j hj => by
      have := hD (j + 1) (by simpa using hj)
      simp only [List.getD_cons_succ] at this
      rw [this, show n + (j + 1) = n + 1 + j by omega])
    have h1 : (fun τ : ℝ => τ ^ n * hornerR (c :: l) τ)
        = fun τ => (c : ℝ) * τ ^ n + τ ^ (n + 1) * hornerR l τ := by
      funext τ; rw [hornerR_cons]; ring
    rw [h1, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, ih]
    · simp only [dot, hd]; push_cast; ring
    · exact (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
    · exact ((continuous_pow (n + 1)).mul (continuous_hornerR l)).intervalIntegrable _ _

/-- `∫_0^{70} τⁿ G(τ/70) dτ = 70^{n+1} Σ_r g_r/(n+r+1)`, read off a list `Rs`. -/
theorem integral_pow_mul_hornerR_div : ∀ (g : List ℚ) (n : ℕ) (Rs : List ℚ), g.length ≤ Rs.length →
    (∀ j < g.length, Rs.getD j 0 = 1 / ((n + j + 1 : ℕ) : ℚ)) →
    ∫ τ in (0 : ℝ)..70, τ ^ n * hornerR g (τ / 70) = 70 ^ (n + 1) * (dot g Rs : ℝ)
  | [], n, Rs, _, _ => by simp [hornerR, dot]
  | c :: l, n, [], hlen, _ => by simp at hlen
  | c :: l, n, d :: ds, hlen, hD => by
    have hd : d = 1 / ((n + 1 : ℕ) : ℚ) := by simpa using hD 0 (by simp)
    have ih := integral_pow_mul_hornerR_div l (n + 1) ds (by simpa using hlen) (fun j hj => by
      have := hD (j + 1) (by simpa using hj)
      simp only [List.getD_cons_succ] at this
      rw [this, show n + (j + 1) = n + 1 + j by omega])
    have h1 : (fun τ : ℝ => τ ^ n * hornerR (c :: l) (τ / 70))
        = fun τ => (c : ℝ) * τ ^ n + (1 / 70) * (τ ^ (n + 1) * hornerR l (τ / 70)) := by
      funext τ; rw [hornerR_cons]; ring
    have hc : Continuous fun τ : ℝ => hornerR l (τ / 70) :=
      (continuous_hornerR l).comp (continuous_id.div_const 70)
    rw [h1, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, ih]
    · simp only [dot, hd]; push_cast; field_simp; ring
    · exact (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
    · exact (continuous_const.mul ((continuous_pow (n + 1)).mul hc)).intervalIntegrable _ _

theorem pieceD_pos (P : Piece) : 0 < pieceD P := Nat.pos_of_ne_zero (Nat.lcm_ne_zero P.t₀.den_nz P.t₁.den_nz)

theorem cast_pieceA0 (P : Piece) : ((pieceA0 P : ℤ) : ℚ) = P.t₀ * (pieceD P : ℚ) :=
  cast_scaled_entry (Nat.dvd_lcm_left _ _)

theorem cast_pieceB0 (P : Piece) : ((pieceB0 P : ℤ) : ℚ) = P.t₁ * (pieceD P : ℚ) :=
  cast_scaled_entry (Nat.dvd_lcm_right _ _)

/-- **The change of variable `u = dτ`.** The piece part's moment is `d^{−(n+1)} σ_c^{−1}` times the moment of `pieceQ` between
the integer ends. -/
theorem integral_piece (P : Piece) (n : ℕ) (hw : (P.w : ℝ) ≠ 0) :
    ∫ τ in (P.t₀ : ℝ)..(P.t₁ : ℝ), τ ^ n * polyEval P.coeffs ((τ - (P.c : ℝ)) / (P.w : ℝ))
      = (∫ u in ((pieceA0 P : ℚ) : ℝ)..((pieceB0 P : ℚ) : ℝ), u ^ n * hornerR (pieceQ P) u) /
          ((denL P.coeffs : ℝ) * (pieceD P : ℝ) ^ (n + 1)) := by
  set d : ℝ := (pieceD P : ℝ) with hd
  have hd0 : d ≠ 0 := by rw [hd]; exact_mod_cast (pieceD_pos P).ne'
  have hσ : (denL P.coeffs : ℝ) ≠ 0 := by exact_mod_cast denL_ne_zero P.coeffs
  have hg : ∀ τ : ℝ, (d * τ) ^ n * hornerR (pieceQ P) (d * τ)
      = (denL P.coeffs : ℝ) * d ^ n * (τ ^ n * polyEval P.coeffs ((τ - (P.c : ℝ)) / (P.w : ℝ))) := by
    intro τ
    rw [pieceQ, hornerR_compose, hornerR_map_mul, polyEval_eq_hornerR]
    have harg : ((-P.c / P.w : ℚ) : ℝ) + ((1 / (P.w * (pieceD P : ℚ)) : ℚ) : ℝ) * (d * τ)
        = (τ - (P.c : ℝ)) / (P.w : ℝ) := by
      push_cast; rw [← hd]; field_simp; ring
    rw [harg]; push_cast; ring
  have hA : ((pieceA0 P : ℚ) : ℝ) = d * P.t₀ := by rw [cast_pieceA0]; push_cast; ring
  have hB : ((pieceB0 P : ℚ) : ℝ) = d * P.t₁ := by rw [cast_pieceB0]; push_cast; ring
  rw [hA, hB, ← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul]
  simp_rw [hg]
  rw [intervalIntegral.integral_const_mul]
  field_simp
  ring

/-- **A piece's moment, as the kernel computes it.** -/
theorem integral_piece_moment (P : Piece) (E K n : ℕ) (hw : (P.w : ℝ) ≠ 0) (hE : E = lcmUpTo K)
    (hK : n + P.coeffs.length ≤ K) :
    ∫ τ in (P.t₀ : ℝ)..(P.t₁ : ℝ), τ ^ n * polyEval P.coeffs ((τ - (P.c : ℝ)) / (P.w : ℝ))
      = ((((dotZ (pieceTab E P).q ((pieceA E K P).drop n) : ℚ) / ((pieceTab E P).σ : ℚ) /
          ((pieceD P ^ (n + 1) : ℕ) : ℚ) : ℚ)) : ℝ) := by
  have hE0 : (E : ℚ) ≠ 0 := by rw [hE]; exact_mod_cast lcmUpTo_ne_zero K
  have hpA : pieceA E K P = (List.range K).map fun i =>
      (pieceB0 P ^ (0 + i + 1) - pieceA0 P ^ (0 + i + 1)) * ((E / (0 + i + 1) : ℕ) : ℤ) :=
    aGo_eq _ _ E K 0 _ _ (by ring) (by ring)
  set Ds : List ℚ := ((pieceA E K P).drop n).map fun z : ℤ => (z : ℚ) / E with hDs
  have hqlen : (pieceQ P).length ≤ P.coeffs.length := by
    have := length_compose_le (-P.c / P.w) (1 / (P.w * (pieceD P : ℚ)))
      (P.coeffs.map fun x => x * (denL P.coeffs : ℚ))
    simpa [pieceQ] using this
  have hlen : (pieceQ P).length ≤ Ds.length := by
    rw [hDs, hpA, length_map_drop_range]; omega
  have hget : ∀ j < (pieceQ P).length, Ds.getD j 0 =
      ((pieceB0 P : ℚ) ^ (n + j + 1) - (pieceA0 P : ℚ) ^ (n + j + 1)) / ((n + j + 1 : ℕ) : ℚ) := by
    intro j hj
    rw [hDs, hpA, getD_map_drop_range _ _ (by omega)]
    have hdvd : (n + j + 1) ∣ E := by rw [hE]; exact dvd_lcmUpTo (by omega) (by omega)
    have hne : ((n + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [zero_add]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hne, Int.cast_sub, Int.cast_pow, Int.cast_pow]
    field_simp
  have hint := integral_pow_mul_hornerR (pieceA0 P) (pieceB0 P) (pieceQ P) n Ds hlen hget
  have hdot : dot (pieceQ P) Ds = (dotZ (pieceTab E P).q ((pieceA E K P).drop n) : ℚ) /
      ((denL (pieceQ P) : ℚ) * E) := by
    apply dot_eq_dotZ (by exact_mod_cast denL_ne_zero _) hE0
    · exact map_cast_scaled fun x hx => dvd_denL hx
    · rw [hDs, List.map_map]
      exact List.map_congr_left fun z _ => by simp [hE0]
  rw [integral_piece P n hw, hint, hdot]
  simp only [pieceTab]
  push_cast
  field_simp

/-- **The global part's moment, as the kernel computes it.** -/
theorem integral_glob_moment (glob : List ℚ) (E K n : ℕ) (hE : E = lcmUpTo K) (hK : n + glob.length ≤ K) :
    ∫ τ in (0 : ℝ)..70, τ ^ n * polyEval glob (τ / 70)
      = (((((70 ^ (n + 1) : ℕ) : ℚ) * ((dotZ (scaled (denL glob) glob) ((eTab E K).drop n) : ℚ) /
          ((denL glob * E : ℕ) : ℚ)) : ℚ)) : ℝ) := by
  have hE0 : (E : ℚ) ≠ 0 := by rw [hE]; exact_mod_cast lcmUpTo_ne_zero K
  set Rs : List ℚ := ((eTab E K).drop n).map fun z : ℤ => (z : ℚ) / E with hRs
  have hlen : glob.length ≤ Rs.length := by
    rw [hRs, eTab, length_map_drop_range]; omega
  have hget : ∀ j < glob.length, Rs.getD j 0 = 1 / ((n + j + 1 : ℕ) : ℚ) := by
    intro j hj
    rw [hRs, eTab, getD_map_drop_range _ _ (by omega)]
    have hdvd : (n + j + 1) ∣ E := by rw [hE]; exact dvd_lcmUpTo (by omega) (by omega)
    have hne : ((n + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Int.cast_natCast, Nat.cast_div hdvd hne]
    field_simp
  have hdot : dot glob Rs = (dotZ (scaled (denL glob) glob) ((eTab E K).drop n) : ℚ) /
      ((denL glob : ℚ) * E) := by
    apply dot_eq_dotZ (by exact_mod_cast denL_ne_zero _) hE0
    · exact map_cast_scaled fun x hx => dvd_denL hx
    · rw [hRs, List.map_map]
      exact List.map_congr_left fun z _ => by simp [hE0]
  have hfun : (fun τ : ℝ => τ ^ n * polyEval glob (τ / 70)) = fun τ => τ ^ n * hornerR glob (τ / 70) := by
    funext τ; rw [polyEval_eq_hornerR]
  rw [hfun, integral_pow_mul_hornerR_div glob n Rs hlen hget, hdot]
  push_cast
  ring

/-! ### Splitting the integral at the pieces -/

/-- The right end of the last piece of `P :: rest`. -/
def lastT : Piece → List Piece → ℚ
  | P, [] => P.t₁
  | _, Q :: rest => lastT Q rest

theorem lastT_eq_getD : ∀ (P : Piece) (rest : List Piece),
    ((P :: rest).getD ((P :: rest).length - 1) default).t₁ = lastT P rest
  | P, [] => by simp [lastT]
  | P, Q :: rest => by
    have := lastT_eq_getD Q rest
    simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
    rw [List.getD_cons_succ]
    simpa [lastT] using this

theorem exists_mem_lastT : ∀ (P : Piece) (rest : List Piece), ∃ Q ∈ P :: rest, Q.t₁ = lastT P rest
  | P, [] => ⟨P, List.mem_cons_self .., rfl⟩
  | _, Q :: rest => by
    obtain ⟨R, hR, h⟩ := exists_mem_lastT Q rest
    exact ⟨R, List.mem_cons_of_mem _ hR, h⟩

theorem lastT_bounds : ∀ (P : Piece) (rest : List Piece), chained (P :: rest) = true →
    P.t₀ < lastT P rest ∧ P.t₁ ≤ lastT P rest
  | P, [], h => ⟨chained_head_lt h, le_rfl⟩
  | P, Q :: rest, h => by
    have h' := h
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hPlt, hPQ⟩, hQ⟩ := h'
    obtain ⟨h1, _⟩ := lastT_bounds Q rest hQ
    simp only [lastT]
    constructor <;> linarith

theorem lt_of_mem_chained : ∀ {ps : List Piece}, chained ps = true → ∀ Q ∈ ps, Q.t₀ < Q.t₁
  | [], _, Q, hQ => absurd hQ List.not_mem_nil
  | P :: rest, h, Q, hQ => by
    rcases List.mem_cons.1 hQ with rfl | hQ'
    · exact chained_head_lt h
    · exact lt_of_mem_chained (chained_tail h) Q hQ'

theorem integral_eq_of_eqOn_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Ioc a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun x hx => h ?_
  rwa [uIoc_of_le hab] at hx

theorem intervalIntegrable_of_eqOn_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : EqOn f g (Ioc a b)) : IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_congr ?_).mp hf
  rwa [uIoc_of_le hab]

theorem continuous_pieceEval (glob : List ℚ) (P : Piece) : Continuous (Piece.eval glob P) := by
  have : Piece.eval glob P = fun τ => polyEval glob (τ / 70) - polyEval P.coeffs ((τ - (P.c : ℝ)) / (P.w : ℝ)) :=
    funext fun _ => rfl
  rw [this]
  unfold polyEval
  fun_prop

/-- On a chained list, `τⁿ · evalList` is interval integrable from the first left end to the last right end, and its integral
is the sum over the pieces of the integral of `τⁿ` times the piece's value. -/
theorem integral_evalList_pieces (glob : List ℚ) (n : ℕ) : ∀ (P : Piece) (rest : List Piece), chained (P :: rest) = true →
    IntervalIntegrable (fun τ : ℝ => τ ^ n * evalList glob (P :: rest) τ) volume (P.t₀ : ℝ) (lastT P rest) ∧
    ∫ τ in (P.t₀ : ℝ)..(lastT P rest : ℝ), τ ^ n * evalList glob (P :: rest) τ =
      ((P :: rest).map fun Q => ∫ τ in (Q.t₀ : ℝ)..(Q.t₁ : ℝ), τ ^ n * Q.eval glob τ).sum := by
  intro P rest hc
  have hlt : (P.t₀ : ℝ) < P.t₁ := by exact_mod_cast chained_head_lt hc
  have hcont : Continuous fun τ : ℝ => τ ^ n * P.eval glob τ := (continuous_pow n).mul (continuous_pieceEval glob P)
  have heq1 : EqOn (fun τ : ℝ => τ ^ n * P.eval glob τ) (fun τ => τ ^ n * evalList glob (P :: rest) τ)
      (Ioc (P.t₀ : ℝ) P.t₁) := by
    intro τ hτ
    simp only [evalList, if_pos hτ.2]
  have hI1 : IntervalIntegrable (fun τ : ℝ => τ ^ n * evalList glob (P :: rest) τ) volume (P.t₀ : ℝ) P.t₁ :=
    intervalIntegrable_of_eqOn_Ioc hlt.le (hcont.intervalIntegrable _ _) heq1
  have hJ1 : ∫ τ in (P.t₀ : ℝ)..(P.t₁ : ℝ), τ ^ n * evalList glob (P :: rest) τ
      = ∫ τ in (P.t₀ : ℝ)..(P.t₁ : ℝ), τ ^ n * P.eval glob τ :=
    (integral_eq_of_eqOn_Ioc hlt.le heq1).symm
  cases rest with
  | nil =>
    refine ⟨hI1, ?_⟩
    simp only [lastT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact hJ1
  | cons Q r =>
    have h' := hc
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨_, hPQ⟩, hQ⟩ := h'
    obtain ⟨hI2, hJ2⟩ := integral_evalList_pieces glob n Q r hQ
    have hle : (P.t₁ : ℝ) ≤ lastT Q r := by exact_mod_cast (lastT_bounds Q r hQ).1.le.trans' (le_of_eq hPQ)
    have heq2 : EqOn (fun τ : ℝ => τ ^ n * evalList glob (Q :: r) τ)
        (fun τ => τ ^ n * evalList glob (P :: Q :: r) τ) (Ioc (P.t₁ : ℝ) (lastT Q r)) := by
      intro τ hτ
      simp only [evalList, if_neg (not_le.mpr hτ.1)]
    have hPQ' : (P.t₁ : ℝ) = Q.t₀ := by exact_mod_cast hPQ
    rw [← hPQ'] at hI2 hJ2
    have hI2' := intervalIntegrable_of_eqOn_Ioc hle hI2 heq2
    refine ⟨hI1.trans hI2', ?_⟩
    simp only [lastT]
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2', hJ1,
      ← integral_eq_of_eqOn_Ioc hle heq2, hJ2]
    simp only [List.map_cons, List.sum_cons]
  termination_by _ rest => rest.length

/-- Below the last right end, `evalList` is the global part plus the piece parts (`evalList` with no global part). -/
theorem evalList_eq_add (glob : List ℚ) : ∀ (ps : List Piece) (τ : ℝ), (∃ P ∈ ps, τ ≤ (P.t₁ : ℝ)) →
    evalList glob ps τ = polyEval glob (τ / 70) + evalList [] ps τ
  | [], τ, ⟨_, hP, _⟩ => absurd hP List.not_mem_nil
  | P :: rest, τ, hex => by
    by_cases h : τ ≤ (P.t₁ : ℝ)
    · simp only [evalList, if_pos h, Piece.eval, polyEval_nil]; ring
    · simp only [evalList, if_neg h]
      apply evalList_eq_add glob rest τ
      obtain ⟨Q, hQ, hτ⟩ := hex
      rcases List.mem_cons.1 hQ with rfl | hQ'
      · exact absurd hτ h
      · exact ⟨Q, hQ', hτ⟩

theorem getD_of_lt {l : List Piece} {q : ℕ} (hq : q < l.length) : l.getD q default = l[q] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]

theorem cw_of_mem {ps : List Piece} (h : GoodPieces ps) {Q : Piece} (hQ : Q ∈ ps) :
    Q.c = (Q.t₀ + Q.t₁) / 2 ∧ Q.w = (Q.t₁ - Q.t₀) / 2 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hQ
  have := h.cw q hq
  rwa [getD_of_lt hq] at this

theorem w_pos_of_mem {ps : List Piece} (h : GoodPieces ps) {Q : Piece} (hQ : Q ∈ ps) : 0 < Q.w := by
  rw [(cw_of_mem h hQ).2]
  linarith [lt_of_mem_chained h.chained Q hQ]

/-- **The split on `[0, 70]`.** Under `GoodPieces`, `τⁿ · evalList` is interval integrable on `[0, 70]` and its integral is the
global part's moment minus the piece parts' moments. -/
theorem integral_evalList_split (glob : List ℚ) (ps : List Piece) (h : GoodPieces ps) (n : ℕ) :
    IntervalIntegrable (fun τ : ℝ => τ ^ n * evalList glob ps τ) volume 0 70 ∧
    ∫ τ in (0 : ℝ)..70, τ ^ n * evalList glob ps τ =
      (∫ τ in (0 : ℝ)..70, τ ^ n * polyEval glob (τ / 70)) -
        (ps.map fun Q => ∫ τ in (Q.t₀ : ℝ)..(Q.t₁ : ℝ),
          τ ^ n * polyEval Q.coeffs ((τ - (Q.c : ℝ)) / (Q.w : ℝ))).sum := by
  cases ps with
  | nil => exact absurd rfl h.ne
  | cons P rest =>
    have hstart : P.t₀ = 0 := by simpa using h.start
    have hstop : lastT P rest = 70 := by rw [← lastT_eq_getD]; exact h.stop
    obtain ⟨hI, hJ⟩ := integral_evalList_pieces [] n P rest h.chained
    rw [hstart, hstop] at hI hJ
    simp only [Rat.cast_zero, Rat.cast_ofNat] at hI hJ
    obtain ⟨Q, hQ, hQt⟩ := exists_mem_lastT P rest
    have heq : EqOn (fun τ : ℝ => τ ^ n * evalList glob (P :: rest) τ)
        (fun τ => τ ^ n * polyEval glob (τ / 70) + τ ^ n * evalList [] (P :: rest) τ) (uIcc 0 70) := by
      intro τ hτ
      rw [uIcc_of_le (by norm_num)] at hτ
      have hex : ∃ R ∈ P :: rest, τ ≤ (R.t₁ : ℝ) := ⟨Q, hQ, by rw [hQt, hstop]; push_cast; exact hτ.2⟩
      simp only
      rw [evalList_eq_add glob _ τ hex]; ring
    have hG : Continuous fun τ : ℝ => τ ^ n * polyEval glob (τ / 70) := by
      have : (fun τ : ℝ => τ ^ n * polyEval glob (τ / 70)) = fun τ => τ ^ n * hornerR glob (τ / 70) := by
        funext τ; rw [polyEval_eq_hornerR]
      rw [this]
      exact (continuous_pow n).mul ((continuous_hornerR glob).comp (continuous_id.div_const 70))
    have hIs := (hG.intervalIntegrable 0 70).add hI
    have hneg : ∀ R : Piece, ∫ τ in (R.t₀ : ℝ)..(R.t₁ : ℝ), τ ^ n * R.eval [] τ
        = -∫ τ in (R.t₀ : ℝ)..(R.t₁ : ℝ), τ ^ n * polyEval R.coeffs ((τ - (R.c : ℝ)) / (R.w : ℝ)) := by
      intro R
      rw [← intervalIntegral.integral_neg]
      congr 1; funext τ
      simp only [Piece.eval, polyEval_nil]; ring
    have hsum : ∀ l : List Piece, (l.map fun R => ∫ τ in (R.t₀ : ℝ)..(R.t₁ : ℝ), τ ^ n * R.eval [] τ).sum
        = -(l.map fun R => ∫ τ in (R.t₀ : ℝ)..(R.t₁ : ℝ),
            τ ^ n * polyEval R.coeffs ((τ - (R.c : ℝ)) / (R.w : ℝ))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons R l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, hneg]; ring
    refine ⟨(intervalIntegrable_congr ?_).mpr hIs, ?_⟩
    · intro τ hτ
      exact heq (uIoc_subset_uIcc hτ)
    · rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add (hG.intervalIntegrable 0 70) hI, hJ,
        hsum]
      ring

/-! ### The moments -/

theorem length_momGo (G : List ℤ) (σg : ℕ) (tabs : List PTab) :
    ∀ (k : ℕ) (E : List ℤ) (as : List (List ℤ)) (s : ℕ), (momGo G σg tabs E as s k).length = k
  | 0, _, _, _ => rfl
  | k + 1, E, as, s => by simp [momGo, length_momGo G σg tabs k]

theorem getD_momGo (G : List ℤ) (σg : ℕ) (tabs : List PTab) :
    ∀ (k : ℕ) (E : List ℤ) (as : List (List ℤ)) (s i : ℕ), i < k →
      (momGo G σg tabs E as s k).getD i 0 =
        ((70 ^ (2 * (s + i) + 1) : ℕ) : ℚ) * ((dotZ G (E.drop (2 * i)) : ℚ) / (σg : ℚ)) -
          psumT tabs (as.map (List.drop (2 * i))) (2 * (s + i) + 1)
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, E, as, s, 0, _ => by
    simp [momGo, show (List.drop 0 : List ℤ → List ℤ) = id from funext fun _ => List.drop_zero]
  | k + 1, E, as, s, i + 1, hi => by
    rw [momGo, List.getD_cons_succ, getD_momGo G σg tabs k (E.drop 2) (as.map (List.drop 2)) (s + 1) i (by omega),
      List.drop_drop, List.map_map]
    have hc : (List.drop (2 * i) ∘ List.drop 2 : List ℤ → List ℤ) = List.drop (2 * (i + 1)) := by
      funext l; simp only [Function.comp, List.drop_drop]; congr 1; omega
    rw [hc, show s + 1 + i = s + (i + 1) by omega, show 2 + 2 * i = 2 * (i + 1) by omega]

theorem psumT_map (E K m n : ℕ) : ∀ ps : List Piece,
    psumT (ps.map (pieceTab E)) ((ps.map (pieceA E K)).map (List.drop n)) m =
      (ps.map fun P => (dotZ (pieceTab E P).q ((pieceA E K P).drop n) : ℚ) / ((pieceTab E P).σ : ℚ) /
        ((pieceD P ^ m : ℕ) : ℚ)).sum
  | [] => by simp [psumT]
  | P :: rest => by simp only [List.map_cons, psumT, List.sum_cons, psumT_map E K m n rest]; rfl

theorem length_le_maxLen_glob (glob : List ℚ) : ∀ ps : List Piece, glob.length ≤ maxLen glob ps
  | [] => le_rfl
  | P :: rest => by
    simp only [maxLen, List.foldr_cons] at *
    exact (length_le_maxLen_glob glob rest).trans (le_max_right _ _)

theorem length_le_maxLen_piece (glob : List ℚ) : ∀ {ps : List Piece} {P : Piece}, P ∈ ps →
    P.coeffs.length ≤ maxLen glob ps
  | [], _, hP => absurd hP List.not_mem_nil
  | Q :: rest, P, hP => by
    simp only [maxLen, List.foldr_cons] at *
    rcases List.mem_cons.1 hP with rfl | hP'
    · exact le_max_left _ _
    · exact (length_le_maxLen_piece glob hP').trans (le_max_right _ _)

/-- `momentsQ glob ps S` has `S` entries. -/
theorem momentsQ_length (glob : List ℚ) (ps : List Piece) (S : ℕ) : (momentsQ glob ps S).length = S :=
  length_momGo _ _ _ S _ _ 0

/-- The pieces' moments add up to the kernel's piece sum. -/
theorem sum_piece_moments (glob : List ℚ) (ps : List Piece) (h : GoodPieces ps) (E K n : ℕ) (hE : E = lcmUpTo K)
    (hK : n + maxLen glob ps ≤ K) :
    (ps.map fun Q => ∫ τ in (Q.t₀ : ℝ)..(Q.t₁ : ℝ), τ ^ n * polyEval Q.coeffs ((τ - (Q.c : ℝ)) / (Q.w : ℝ))).sum
      = ((psumT (ps.map (pieceTab E)) ((ps.map (pieceA E K)).map (List.drop n)) (n + 1) : ℚ) : ℝ) := by
  rw [psumT_map, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun Q hQ => ?_
  simp only [Function.comp]
  exact integral_piece_moment Q E K n (by exact_mod_cast (w_pos_of_mem h hQ).ne') hE
    ((Nat.add_le_add_left (length_le_maxLen_piece glob hQ) n).trans hK)

/-- **The moments are the integrals.** For good pieces, the `s`-th entry of `momentsQ glob ps S` (`s < S`) is
`∫₀^{70} τ^{2s} ℓ(τ) dτ`, `ℓ = evalList glob ps`. -/
theorem momentsQ_spec (glob : List ℚ) (ps : List Piece) (h : GoodPieces ps) (S : ℕ) :
    ∀ s < S, ∫ τ in (0 : ℝ)..70, τ ^ (2 * s) * evalList glob ps τ = (((momentsQ glob ps S).getD s 0 : ℚ) : ℝ) := by
  intro s hs
  set K := 2 * S + maxLen glob ps with hK
  set E := lcmUpTo K with hE
  have hK' : 2 * s + maxLen glob ps ≤ K := by omega
  rw [(integral_evalList_split glob ps h (2 * s)).2,
    integral_glob_moment glob E K (2 * s) hE ((Nat.add_le_add_left (length_le_maxLen_glob glob ps) _).trans hK'),
    sum_piece_moments glob ps h E K (2 * s) hE hK']
  have hm : momentsQ glob ps S = momGo (scaled (denL glob) glob) (denL glob * E) (ps.map (pieceTab E))
      (eTab E K) (ps.map (pieceA E K)) 0 S := rfl
  rw [hm, getD_momGo _ _ _ S _ _ 0 s hs, zero_add]
  push_cast
  ring

/-- **`ℓ` is integrable on `(0, 70]`** for good pieces. -/
theorem integrableOn_evalList (glob : List ℚ) (ps : List Piece) (h : GoodPieces ps) :
    MeasureTheory.IntegrableOn (evalList glob ps) (Set.Ioc (0 : ℝ) 70) := by
  have hI := (integral_evalList_split glob ps h 0).1
  have : (fun τ : ℝ => τ ^ 0 * evalList glob ps τ) = evalList glob ps := by funext τ; simp
  rw [this] at hI
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hI

/-! ### The sup bound -/

theorem absSum_le_maxAbs : ∀ {ps : List Piece} {P : Piece}, P ∈ ps → absSum P.coeffs ≤ maxAbs ps
  | [], _, hP => absurd hP List.not_mem_nil
  | Q :: rest, P, hP => by
    rcases List.mem_cons.1 hP with rfl | hP'
    · exact le_max_left _ _
    · exact (absSum_le_maxAbs hP').trans (le_max_right _ _)

/-- A point of `(t₀ of the first, t₁ of the last]` lies in some piece, where `evalList` takes that piece's value. -/
theorem exists_piece (glob : List ℚ) : ∀ (P : Piece) (rest : List Piece), chained (P :: rest) = true →
    ∀ τ : ℝ, (P.t₀ : ℝ) < τ → τ ≤ lastT P rest →
      ∃ Q ∈ P :: rest, (Q.t₀ : ℝ) < τ ∧ τ ≤ Q.t₁ ∧ evalList glob (P :: rest) τ = Q.eval glob τ
  | P, rest, hc, τ, h0, h1 => by
    by_cases hP : τ ≤ (P.t₁ : ℝ)
    · exact ⟨P, List.mem_cons_self .., h0, hP, by simp only [evalList, if_pos hP]⟩
    · cases rest with
      | nil => exact absurd (by simpa [lastT] using h1) hP
      | cons Q r =>
        have h' := hc
        simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨⟨_, hPQ⟩, hQ⟩ := h'
        have hQ0 : (Q.t₀ : ℝ) < τ := by
          rw [← show ((P.t₁ : ℚ) : ℝ) = Q.t₀ by exact_mod_cast hPQ]; exact not_le.mp hP
        obtain ⟨R, hR, hR0, hR1, hRe⟩ := exists_piece glob Q r hQ τ hQ0 (by simpa [lastT] using h1)
        exact ⟨R, List.mem_cons_of_mem _ hR, hR0, hR1, by simp only [evalList, if_neg hP]; exact hRe⟩
  termination_by _ rest => rest.length

/-- **The sup bound.** For good pieces, on `(0, 70]`, `|ℓ| ≤ Σ|glob| + max over pieces of Σ|coeffs|`. -/
theorem abs_evalList_le (glob : List ℚ) (ps : List Piece) (h : GoodPieces ps) :
    ∀ τ ∈ Set.Ioc (0 : ℝ) 70, |evalList glob ps τ| ≤ (supQ glob ps : ℝ) := by
  intro τ hτ
  cases ps with
  | nil => exact absurd rfl h.ne
  | cons P rest =>
    have hstart : P.t₀ = 0 := by simpa using h.start
    have hstop : lastT P rest = 70 := by rw [← lastT_eq_getD]; exact h.stop
    obtain ⟨Q, hQ, hQ0, hQ1, hQe⟩ := exists_piece glob P rest h.chained τ
      (by rw [hstart]; push_cast; exact hτ.1) (by rw [hstop]; push_cast; exact hτ.2)
    obtain ⟨hc, hw⟩ := cw_of_mem h hQ
    have hwpos : (0 : ℝ) < Q.w := by exact_mod_cast w_pos_of_mem h hQ
    have hx1 : |τ / 70| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : 0 ≤ τ / 70 := div_nonneg hτ.1.le (by norm_num)
        linarith
      · rw [div_le_one (by norm_num)]; exact hτ.2
    have hx2 : |(τ - (Q.c : ℝ)) / (Q.w : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hwpos, div_le_one hwpos, abs_le]
      have hc' : (Q.c : ℝ) = ((Q.t₀ : ℝ) + Q.t₁) / 2 := by rw [hc]; push_cast; ring
      have hw' : (Q.w : ℝ) = ((Q.t₁ : ℝ) - Q.t₀) / 2 := by rw [hw]; push_cast; ring
      rw [hc', hw']; constructor <;> linarith
    rw [hQe, Piece.eval, polyEval_eq_hornerR, polyEval_eq_hornerR]
    have h1 := abs_hornerR_le glob hx1
    have h2 := abs_hornerR_le Q.coeffs hx2
    have h3 : (absSum Q.coeffs : ℝ) ≤ (maxAbs (P :: rest) : ℝ) := by exact_mod_cast absSum_le_maxAbs hQ
    have h4 : ((supQ glob (P :: rest) : ℚ) : ℝ) = (absSum glob : ℝ) + (maxAbs (P :: rest) : ℝ) := by
      simp [supQ]
    rw [h4]
    calc |hornerR glob (τ / 70) - hornerR Q.coeffs ((τ - (Q.c : ℝ)) / (Q.w : ℝ))|
        ≤ |hornerR glob (τ / 70)| + |hornerR Q.coeffs ((τ - (Q.c : ℝ)) / (Q.w : ℝ))| := abs_sub _ _
      _ ≤ _ := by linarith

/-! ### Checking `GoodPieces` by `decide` -/

/-- `goodPiecesB ps = true` gives `GoodPieces ps`. -/
theorem goodPieces_of_check {ps : List Piece} (h : goodPiecesB ps = true) : GoodPieces ps := by
  simp only [goodPiecesB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hne⟩, h0⟩, h1⟩, hall⟩ := h
  refine ⟨hc, hne, h0, h1, fun q hq => ?_⟩
  rw [getD_of_lt hq]
  exact hall _ (List.getElem_mem hq)

end RH.LevelThree.KernelBlock
