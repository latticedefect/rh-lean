import Vendor.Whole.Dec18.TurokCmHartnollMp.Rank24Holes

/-!
# The 24 eigen-systems of the Niemeier genus as holes

Chenevier–Lannes (arXiv:1409.7616, Theorem E and Table C.5) give the standard parameters `ψ₁, …, ψ₂₄` of the 24
eigen-systems of the Niemeier genus. Each is a sum of blocks `π[d]`, where `π` is one of:
* the trivial form;
* `Δ_w`, the cusp form of weight `w + 1` for `w = 11, 15, 17, 19, 21`;
* `Sym² Δ₁₁`;
* one of the four Siegel forms `Δ₁₉,₇, Δ₂₁,₅, Δ₂₁,₉, Δ₂₁,₁₃` of genus 2.

At a prime `p`, a block of Hecke eigenvalue `t` and motivic weight `w` adds `t·pᵉ(1 + p + ⋯ + p^{d−1})` to the
eigenvalue of the `p`-neighbour gluing, with `e = 11 − (w + d − 1)/2` (`blk`). `psi i E p` is the sum for `ψ_{i+1}`,
at every `p`.

**At `p = 2`.** The forms' eigenvalues are:
* `τ(2) = −24` and `a_w(2) = 216, −528, 456, −288`, the `q²`-coefficients of Mathlib's `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ`
  (`forms_at_two`);
* the Siegel forms' `τ_{j,k}(2) = 0, −1680, 1344, −240` (Chenevier–Lannes, Corollary IX.1.14, cited).

With these, the 24 parameters give exactly the 24 eigenvalues of the genus's 2-neighbour matrix, in Nebe–Venkov's order
(`psi_two`). So that matrix's characteristic polynomial is `∏ (X − ψᵢ(2))` (`charpoly_params`). Seven of the
parameters are the modes of `RH.Rank24Ladder` (`psi_modes`); the other 17 are new here.

**The holes.**
* Each block is a sum of hole traces `t·p^{e+i}` (`blk_holes`). The cusp holes and the `Sym²` hole are those of
  `RH.Rank24Holes`.
* The trivial block `[2m + 1]` is the extremal centre `p¹¹` plus `m` sub-extremal pairs (`triv_holes`).
* A Siegel form's degree-4 Hecke polynomial `t⁴ − λt³ + μt² − λqt + q²` (`q = p^w`, `μ = (λ² − λ₂)/2`, from
  `τ(p) = λ`, `τ(p²) = λ₂`) is the product of two Hecke quadratics `t² − at + q`, `t² − bt + q`, with `a + b = λ` and
  `ab = μ − 2q` (`siegel_split`).
* Both holes of such a pair are over-extremal iff `(4q + ab)² > 4q(a + b)²` and `a² + b² < 8q` (`pair_over_iff`).
* At `p = 2`, with `τ_{j,k}(4) = 409600, −700160, 348160, 4276480` (Chenevier–Lannes, Remark IX.1.15, cited), all
  eight Siegel holes are over-extremal (`siegel_holes_two`). So every non-trivial hole of the 24 eigen-systems at
  `p = 2` is over-extremal.
-/

set_option autoImplicit false

namespace RH.Rank24Params

open Finset Matrix Polynomial RH.Rank24Ladder
open UpperHalfPlane (qExpansion)

/-! ## 1. Blocks and the 24 parameters, at every `p` -/

section Params

variable {R : Type*}

/-- **A block `π[d]`** with Hecke eigenvalue `t` and motivic weight `w`: `t·pᵉ(1 + ⋯ + p^{d−1})`,
`e = 11 − (w + d − 1)/2`. -/
def blk [CommSemiring R] (t : R) (w d : ℕ) (x : R) : R := t * x ^ (11 - (w + d - 1) / 2) * bracket d x

/-- The trivial block `[d]`. -/
def triv [CommSemiring R] (d : ℕ) (x : R) : R := blk 1 0 d x

/-- `Sym² Δ₁₁`, eigenvalue `τ(p)² − p¹¹`, weight 22. -/
def sym2 [CommRing R] (t x : R) : R := blk (t ^ 2 - x ^ 11) 22 1 x

/-- The Hecke eigenvalues at `p` of the forms the parameters are built from. The first five are `a_w(p)` of the cusp
forms of weight `w + 1`: `d11` is `τ(p)`, and `d15`, `d17`, `d19`, `d21` follow. The last four are `τ_{j,k}(p)` of the
Siegel forms `Δ_{w,v}`, `(w, v) = (j + 2k − 3, j + 1)`: `(j, k) = (6, 8), (4, 10), (8, 8), (12, 6)`. -/
structure Eig (R : Type*) where
  d11 : R
  d15 : R
  d17 : R
  d19 : R
  d21 : R
  s19_7 : R
  s21_5 : R
  s21_9 : R
  s21_13 : R

/-- **The 24 parameters** (`psi i` is Chenevier–Lannes' `ψ_{i+1}`), as `p`-neighbour eigenvalues at `x = p`. -/
def psi [CommRing R] (E : Eig R) (x : R) : Fin 24 → R :=
  ![triv 23 x + triv 1 x,                                                            -- [23] ⊕ [1]
    sym2 E.d11 x + triv 21 x,                                                        -- Sym²Δ₁₁ ⊕ [21]
    blk E.d21 21 2 x + triv 1 x + triv 19 x,                                         -- Δ₂₁[2] ⊕ [1] ⊕ [19]
    sym2 E.d11 x + blk E.d19 19 2 x + triv 17 x,                                     -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ [17]
    blk E.d19 19 4 x + triv 1 x + triv 15 x,                                         -- Δ₁₉[4] ⊕ [1] ⊕ [15]
    blk E.d21 21 2 x + blk E.d17 17 2 x + triv 1 x + triv 15 x,                      -- Δ₂₁[2] ⊕ Δ₁₇[2] ⊕ [1] ⊕ [15]
    sym2 E.d11 x + blk E.d19 19 2 x + blk E.d15 15 2 x + triv 13 x,                  -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ Δ₁₅[2] ⊕ [13]
    sym2 E.d11 x + blk E.d17 17 4 x + triv 13 x,                                     -- Sym²Δ₁₁ ⊕ Δ₁₇[4] ⊕ [13]
    blk E.d21 21 2 x + blk E.d15 15 4 x + triv 1 x + triv 11 x,                      -- Δ₂₁[2] ⊕ Δ₁₅[4] ⊕ [1] ⊕ [11]
    blk E.s21_13 21 2 x + blk E.d17 17 2 x + triv 1 x + triv 11 x,                   -- Δ₂₁,₁₃[2] ⊕ Δ₁₇[2] ⊕ [1] ⊕ [11]
    blk E.d17 17 6 x + triv 1 x + triv 11 x,                                         -- Δ₁₇[6] ⊕ [1] ⊕ [11]
    sym2 E.d11 x + blk E.d15 15 6 x + triv 9 x,                                      -- Sym²Δ₁₁ ⊕ Δ₁₅[6] ⊕ [9]
    blk E.d15 15 8 x + triv 1 x + triv 7 x,                                          -- Δ₁₅[8] ⊕ [1] ⊕ [7]
    sym2 E.d11 x + blk E.d19 19 2 x + blk E.d15 15 2 x + blk E.d11 11 2 x + triv 9 x, -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ Δ₁₅[2] ⊕ Δ₁₁[2] ⊕ [9]
    blk E.s21_9 21 2 x + blk E.d15 15 4 x + triv 1 x + triv 7 x,                     -- Δ₂₁,₉[2] ⊕ Δ₁₅[4] ⊕ [1] ⊕ [7]
    sym2 E.d11 x + blk E.d17 17 4 x + blk E.d11 11 2 x + triv 9 x,                   -- Sym²Δ₁₁ ⊕ Δ₁₇[4] ⊕ Δ₁₁[2] ⊕ [9]
    blk E.d19 19 4 x + blk E.d11 11 4 x + triv 1 x + triv 7 x,                       -- Δ₁₉[4] ⊕ Δ₁₁[4] ⊕ [1] ⊕ [7]
    blk E.d21 21 2 x + blk E.d17 17 2 x + blk E.d11 11 4 x + triv 1 x + triv 7 x,    -- Δ₂₁[2] ⊕ Δ₁₇[2] ⊕ Δ₁₁[4] ⊕ [1] ⊕ [7]
    sym2 E.d11 x + blk E.s19_7 19 2 x + blk E.d15 15 2 x + blk E.d11 11 2 x + triv 5 x,
                                                                   -- Sym²Δ₁₁ ⊕ Δ₁₉,₇[2] ⊕ Δ₁₅[2] ⊕ Δ₁₁[2] ⊕ [5]
    sym2 E.d11 x + blk E.d19 19 2 x + blk E.d11 11 6 x + triv 5 x,                   -- Sym²Δ₁₁ ⊕ Δ₁₉[2] ⊕ Δ₁₁[6] ⊕ [5]
    blk E.s21_5 21 2 x + blk E.d17 17 2 x + blk E.d11 11 4 x + triv 1 x + triv 3 x,  -- Δ₂₁,₅[2] ⊕ Δ₁₇[2] ⊕ Δ₁₁[4] ⊕ [1] ⊕ [3]
    blk E.d21 21 2 x + blk E.d11 11 8 x + triv 1 x + triv 3 x,                       -- Δ₂₁[2] ⊕ Δ₁₁[8] ⊕ [1] ⊕ [3]
    sym2 E.d11 x + blk E.d11 11 10 x + triv 1 x,                                     -- Sym²Δ₁₁ ⊕ Δ₁₁[10] ⊕ [1]
    blk E.d11 11 12 x]                                                               -- Δ₁₁[12]

/-- **Each block is a sum of hole traces** `t·p^{e+i}`, `i < d`. -/
theorem blk_holes [CommSemiring R] (t : R) (w d : ℕ) (x : R) :
    blk t w d x = ∑ i ∈ range d, t * x ^ (11 - (w + d - 1) / 2 + i) := by
  rw [blk, bracket, mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

/-- **The trivial block `[2m + 1]` is the centre `p¹¹` and `m` pairs** `(p^{10−j}, p^{12+j})` of product `p²²`,
sub-extremal by `RH.LadderHoles.pair_sub`. -/
theorem triv_holes [CommSemiring R] {m : ℕ} (hm : m ≤ 11) (x : R) :
    triv (2 * m + 1) x = x ^ 11 + ∑ j ∈ range m, (x ^ (10 - j) + x ^ (12 + j)) := by
  interval_cases m <;> simp only [triv, blk, bracket, sum_range_succ, sum_range_zero] <;> norm_num <;> ring

/-- **Seven parameters are the modes of `RH.Rank24Ladder`**: `ψ₁` the photon, `ψ₂₄ = Δ₁₁[12]`, `ψ₂ = Sym² Δ₁₁ ⊕ [21]`,
and `ψ₃, ψ₅, ψ₁₁, ψ₁₃` the modes of the cusp forms of weight 22, 20, 18, 16. -/
theorem psi_modes [CommRing R] (E : Eig R) (x : R) :
    psi E x 0 = RH.ShtukaFamily.photonPoly 24 x ∧ psi E x 23 = deltaMode E.d11 x ∧ psi E x 1 = sym2Mode E.d11 x ∧
      psi E x 2 = ikedaMode 2 E.d21 x ∧ psi E x 4 = ikedaMode 4 E.d19 x ∧ psi E x 10 = ikedaMode 6 E.d17 x ∧
      psi E x 12 = ikedaMode 8 E.d15 x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show triv 23 x + triv 1 x = _
    rw [photonPoly_24]
    simp only [triv, blk, bracket, sum_range_succ, sum_range_zero]
    norm_num
    ring
  · show blk E.d11 11 12 x = _
    simp only [blk, deltaMode, bracket, sum_range_succ, sum_range_zero]
    norm_num
  · show sym2 E.d11 x + triv 21 x = _
    simp only [triv, sym2, blk, sym2Mode, bracket, sum_range_succ, sum_range_zero]
    norm_num
    ring
  · show blk E.d21 21 2 x + triv 1 x + triv 19 x = _
    simp only [triv, blk, ikedaMode, bracket, sum_range_succ, sum_range_zero]
    norm_num
    ring
  · show blk E.d19 19 4 x + triv 1 x + triv 15 x = _
    simp only [triv, blk, ikedaMode, bracket, sum_range_succ, sum_range_zero]
    norm_num
    ring
  · show blk E.d17 17 6 x + triv 1 x + triv 11 x = _
    simp only [triv, blk, ikedaMode, bracket, sum_range_succ, sum_range_zero]
    norm_num
    ring
  · show blk E.d15 15 8 x + triv 1 x + triv 7 x = _
    simp only [triv, blk, ikedaMode, bracket, sum_range_succ, sum_range_zero]
    norm_num
    ring

end Params

/-! ## 2. At `p = 2`: the whole spectrum of the 2-neighbour matrix -/

/-- The eigenvalues at `p = 2`. The cusp forms' are `τ(2) = −24` and `a_w(2) = 216, −528, 456, −288`, from Mathlib
(`forms_at_two`). The Siegel forms' are `τ_{j,k}(2) = 0, −1680, 1344, −240` (cited). -/
def eigTwo : Eig ℤ := ⟨-24, 216, -528, 456, -288, 0, -1680, 1344, -240⟩

/-- **The cusp forms' eigenvalues at 2 are the `q²`-coefficients of Mathlib's `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ`.** -/
theorem forms_at_two :
    RH.LeechLock.tau 2 = (eigTwo.d11 : ℂ) ∧ (qExpansion 1 RH.LeechLock.f16).coeff 2 = (eigTwo.d15 : ℂ) ∧
      (qExpansion 1 f18).coeff 2 = (eigTwo.d17 : ℂ) ∧ (qExpansion 1 f20).coeff 2 = (eigTwo.d19 : ℂ) ∧
      (qExpansion 1 f22).coeff 2 = (eigTwo.d21 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [RH.LeechLock.tau_two]; simp [eigTwo]
  · rw [f16_coeff_two]; simp [eigTwo]
  · rw [f18_coeff_two]; simp [eigTwo]
  · rw [f20_coeff_two]; simp [eigTwo]
  · rw [f22_coeff_two]; simp [eigTwo]

/-- **The 24 parameters at `p = 2` are Nebe–Venkov's 24 eigenvalues**, in order. -/
theorem psi_two : ∀ i, psi eigTwo (2 : ℤ) i = RH.ShtukaThree.nvVal i := by
  decide +kernel

/-- **Each parameter at 2 is an eigenvalue of the genus's 2-neighbour matrix**, with Nebe–Venkov's eigenvector. -/
theorem psi_eigen (i : Fin 24) :
    RH.ShtukaThree.B2 *ᵥ RH.ShtukaThree.nvVec i = psi eigTwo (2 : ℤ) i • RH.ShtukaThree.nvVec i := by
  rw [psi_two]
  exact RH.ShtukaThree.nv_eigen i

/-- **The 24 parameters are the whole spectrum at 2**: the characteristic polynomial of the 2-neighbour matrix is
`∏ (X − ψᵢ(2))`. -/
theorem charpoly_params : RH.ShtukaThree.B2.charpoly = ∏ i, (X - C (psi eigTwo (2 : ℤ) i)) := by
  simp only [psi_two]
  exact RH.ShtukaThree.charpoly_two

/-! ## 3. A Siegel form is two holes -/

/-- **A Siegel form's Hecke polynomial splits into two Hecke quadratics**: if `a + b = λ` and `ab = μ − 2q`, then
`t⁴ − λt³ + μt² − λqt + q² = (t² − at + q)(t² − bt + q)`. -/
theorem siegel_split {R : Type*} [CommRing R] {lam mu q a b : R} (h1 : a + b = lam) (h2 : a * b = mu - 2 * q) (t : R) :
    t ^ 4 - lam * t ^ 3 + mu * t ^ 2 - lam * q * t + q ^ 2 = (t ^ 2 - a * t + q) * (t ^ 2 - b * t + q) := by
  rw [show mu = a * b + 2 * q by rw [h2]; ring, ← h1]
  ring

/-- **Both holes of a pair are over-extremal** iff `(4q + ab)² > 4q(a + b)²` and `a² + b² < 8q`. The first is
`(4q − a²)(4q − b²) > 0`. -/
theorem pair_over_iff {a b q : ℝ} :
    (a ^ 2 < 4 * q ∧ b ^ 2 < 4 * q) ↔ 4 * q * (a + b) ^ 2 < (4 * q + a * b) ^ 2 ∧ a ^ 2 + b ^ 2 < 8 * q := by
  have e : (4 * q + a * b) ^ 2 - 4 * q * (a + b) ^ 2 = (4 * q - a ^ 2) * (4 * q - b ^ 2) := by ring
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, by linarith⟩
    have : 0 < (4 * q - a ^ 2) * (4 * q - b ^ 2) := mul_pos (by linarith) (by linarith)
    linarith
  · rintro ⟨h1, h2⟩
    have hp : 0 < (4 * q - a ^ 2) * (4 * q - b ^ 2) := by linarith
    rcases mul_pos_iff.1 hp with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨by linarith, by linarith⟩
    · exact absurd h2 (by linarith)

/-- **A twisted hole is over-extremal iff the hole is**: `a·xⁱ` at `q·x^{2i}` (`x > 0`) against `a` at `q`. -/
theorem twist_iff {a q x : ℝ} (hq : 0 ≤ q) (hx : 0 < x) (i : ℕ) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta (a * x ^ i / 4) (√(q * x ^ (2 * i)) / 2) r ≠ 0) ↔
      ∀ r : ℝ, RH.HeckeHoles.kerrDelta (a / 4) (√q / 2) r ≠ 0 := by
  have hx2 : (0 : ℝ) < x ^ (2 * i) := by positivity
  rw [RH.HeckeHoles.hole_no_horizon_iff (by positivity), RH.HeckeHoles.hole_no_horizon_iff hq]
  rw [show (a * x ^ i) ^ 2 = a ^ 2 * x ^ (2 * i) by ring, show 4 * (q * x ^ (2 * i)) = 4 * q * x ^ (2 * i) by ring]
  exact mul_lt_mul_iff_of_pos_right hx2

/-- **The Siegel form with `τ(p) = λ`, `τ(p²) = λ₂`, `q = p^w` is two over-extremal holes**: there are real `a`, `b`
with `a + b = λ`, `ab = μ − 2q` (`μ = (λ² − λ₂)/2`), its Hecke polynomial the product of their quadratics, and neither
hole `M = a/4`, `M = b/4` of spin `√q/2` has a horizon. -/
def SiegelOver (p w : ℕ) (lam lam2 : ℤ) : Prop :=
  ∃ a b : ℝ, a + b = lam ∧ a * b = ((lam : ℝ) ^ 2 - lam2) / 2 - 2 * (p : ℝ) ^ w ∧
    (∀ t : ℝ, t ^ 4 - lam * t ^ 3 + ((lam : ℝ) ^ 2 - lam2) / 2 * t ^ 2 - lam * (p : ℝ) ^ w * t + ((p : ℝ) ^ w) ^ 2 =
      (t ^ 2 - a * t + (p : ℝ) ^ w) * (t ^ 2 - b * t + (p : ℝ) ^ w)) ∧
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta (a / 4) (√((p : ℝ) ^ w) / 2) r ≠ 0) ∧
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta (b / 4) (√((p : ℝ) ^ w) / 2) r ≠ 0)

/-- **The criterion**: with `q = p^w` and `c = μ − 2q`, the Siegel form is two over-extremal holes when `λ² ≥ 4c`
(`a`, `b` real), `4qλ² < (4q + c)²` and `λ² − 2c < 8q`. -/
theorem siegelOver_of {p w : ℕ} {lam lam2 : ℤ}
    (hD : 0 ≤ (lam : ℝ) ^ 2 - 4 * (((lam : ℝ) ^ 2 - lam2) / 2 - 2 * (p : ℝ) ^ w))
    (h1 : 4 * (p : ℝ) ^ w * (lam : ℝ) ^ 2 < (4 * (p : ℝ) ^ w + (((lam : ℝ) ^ 2 - lam2) / 2 - 2 * (p : ℝ) ^ w)) ^ 2)
    (h2 : (lam : ℝ) ^ 2 - 2 * (((lam : ℝ) ^ 2 - lam2) / 2 - 2 * (p : ℝ) ^ w) < 8 * (p : ℝ) ^ w) :
    SiegelOver p w lam lam2 := by
  set q : ℝ := (p : ℝ) ^ w with hq
  set c : ℝ := ((lam : ℝ) ^ 2 - lam2) / 2 - 2 * q with hc
  have hq0 : 0 ≤ q := by positivity
  set s := √((lam : ℝ) ^ 2 - 4 * c) with hs
  have hs2 : s ^ 2 = (lam : ℝ) ^ 2 - 4 * c := Real.sq_sqrt hD
  have hsum : ((lam : ℝ) + s) / 2 + ((lam : ℝ) - s) / 2 = lam := by ring
  have hprod : ((lam : ℝ) + s) / 2 * (((lam : ℝ) - s) / 2) = c := by
    have : ((lam : ℝ) + s) / 2 * (((lam : ℝ) - s) / 2) = ((lam : ℝ) ^ 2 - s ^ 2) / 4 := by ring
    rw [this, hs2]
    ring
  refine ⟨((lam : ℝ) + s) / 2, ((lam : ℝ) - s) / 2, hsum, hprod, ?_, ?_⟩
  · intro t
    exact siegel_split hsum (by rw [hprod]) t
  · have hab := (pair_over_iff (a := ((lam : ℝ) + s) / 2) (b := ((lam : ℝ) - s) / 2) (q := q)).2
      ⟨by rw [hsum, hprod]; exact h1,
        by
          have : (((lam : ℝ) + s) / 2) ^ 2 + (((lam : ℝ) - s) / 2) ^ 2 =
              (((lam : ℝ) + s) / 2 + ((lam : ℝ) - s) / 2) ^ 2 - 2 * (((lam : ℝ) + s) / 2 * (((lam : ℝ) - s) / 2)) := by
            ring
          rw [this, hsum, hprod]
          exact h2⟩
    exact ⟨(RH.HeckeHoles.hole_no_horizon_iff hq0 _).2 hab.1, (RH.HeckeHoles.hole_no_horizon_iff hq0 _).2 hab.2⟩

/-- **At `p = 2` the four Siegel forms `Δ₁₉,₇, Δ₂₁,₅, Δ₂₁,₉, Δ₂₁,₁₃` are eight over-extremal holes**, from
`τ_{j,k}(2)` and `τ_{j,k}(4) = 409600, −700160, 348160, 4276480` (cited). -/
theorem siegel_holes_two :
    SiegelOver 2 19 eigTwo.s19_7 409600 ∧ SiegelOver 2 21 eigTwo.s21_5 (-700160) ∧
      SiegelOver 2 21 eigTwo.s21_9 348160 ∧ SiegelOver 2 21 eigTwo.s21_13 4276480 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply siegelOver_of <;> norm_num [eigTwo]

/-! ## 4. The seam -/

/-- **The 24 rank-24 eigen-systems as holes.**
- Every block of every parameter is a sum of hole traces, at every `p`.
- Seven parameters are the modes already in the tree.
- At `p = 2` the 24 parameters are the whole spectrum of the genus's 2-neighbour matrix, each an eigenvalue with
  Nebe–Venkov's eigenvector.
- The cusp holes of the five forms and the `Sym²` hole are over-extremal at 2, by `RH.Rank24Holes`.
- The four Siegel forms are eight over-extremal holes at 2. -/
theorem rank24_params :
    (∀ (t : ℝ) (w d : ℕ) (x : ℝ), blk t w d x = ∑ i ∈ range d, t * x ^ (11 - (w + d - 1) / 2 + i)) ∧
      (∀ (E : Eig ℝ) (x : ℝ), psi E x 0 = RH.ShtukaFamily.photonPoly 24 x ∧ psi E x 23 = deltaMode E.d11 x ∧
        psi E x 1 = sym2Mode E.d11 x ∧ psi E x 2 = ikedaMode 2 E.d21 x ∧ psi E x 4 = ikedaMode 4 E.d19 x ∧
        psi E x 10 = ikedaMode 6 E.d17 x ∧ psi E x 12 = ikedaMode 8 E.d15 x) ∧
      (∀ i, psi eigTwo (2 : ℤ) i = RH.ShtukaThree.nvVal i) ∧
      (∀ i, RH.ShtukaThree.B2 *ᵥ RH.ShtukaThree.nvVec i = psi eigTwo (2 : ℤ) i • RH.ShtukaThree.nvVec i) ∧
      RH.ShtukaThree.B2.charpoly = ∏ i, (X - C (psi eigTwo (2 : ℤ) i)) ∧
      (((-24 : ℝ) ^ 2 - 2 * (2 : ℝ) ^ 11) ^ 2 < 4 * ((2 : ℝ) ^ 11) ^ 2) ∧
      (SiegelOver 2 19 eigTwo.s19_7 409600 ∧ SiegelOver 2 21 eigTwo.s21_5 (-700160) ∧
        SiegelOver 2 21 eigTwo.s21_9 348160 ∧ SiegelOver 2 21 eigTwo.s21_13 4276480) :=
  ⟨blk_holes, psi_modes, psi_two, psi_eigen, charpoly_params, RH.Rank24Holes.sym2_hole_two, siegel_holes_two⟩

end RH.Rank24Params
