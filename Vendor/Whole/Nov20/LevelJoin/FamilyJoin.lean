-- MOVED from intake/raw/plans_2026-11-20/level_join/FamilyJoin.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.FamilyDoor.FamilyDoor
import Vendor.Whole.Nov20.LevelJoin.HeckeTwoTrace
import Vendor.Whole.Nov16.ChiL
import Vendor.Whole.Nov16.ChiNeg3

/-!
# FamilyJoin — the Brandt level count on the family Landau door

The levels' dimension minus mass is `(1 − χ₋₄(p))/4 + (1 − χ₋₃(p))/3` at every prime `p`, so the Riesz sum of the
levels is a quarter of the `χ₋₄` tails plus a third of the `χ₋₃` tails, less the proper prime powers. In the family sum
with weights `3` on `χ₋₄` and `4` on `χ₋₃` the two tails come in as `24 · levelTails`, so
`Gm = (a₀ + 14) · Gz − 24 · levelFluct`, and a one-sided bound on that comparison is the family door's hypothesis. The
Hecke-2 trace `½(1 − χ₋₈) + (1 − χ₋₇) + ½(1 − χ₋₄)` gives the same with weights `1, 2, 1`: `Gm = (a₀ + 8) · Gz − 4 · traceFluct`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.LevelJoin.Family

open RH.LevelJoin.HeckeTwo RH.FamilyDoor RH.GzDoor DirichletCharacter
open scoped ArithmeticFunction

/-! ## §1 The characters -/

/-- `χ₋₄` as a Dirichlet character mod 4. On the proof path it is the `ℤ[i]` character of the level count. -/
def χ4D : DirichletCharacter ℂ 4 := RH.QiCriterion.chiL

/-- `χ₋₃` as a Dirichlet character mod 3. On the proof path it is the `ℤ[ω]` character of the level count. -/
def χ3D : DirichletCharacter ℂ 3 := RH.PhotonSector.chiNeg3

theorem χ4D_ne_one : χ4D ≠ 1 := RH.QiCriterion.chiL_ne_one

theorem χ3D_ne_one : χ3D ≠ 1 := RH.PhotonSector.chiNeg3_ne_one

/-- `χ4D n = chi4R n`. On the proof path it identifies the family door's character with the level weight's `χ₋₄`. -/
theorem χ4D_apply (n : ℕ) : χ4D n = (chi4R n : ℂ) := by
  rw [χ4D, RH.QiCriterion.chiL_natCast]
  unfold chi4R chi4Z
  split_ifs <;> simp

/-- `χ3D n = chi3R n`. On the proof path it identifies the family door's character with the level weight's `χ₋₃`. -/
theorem χ3D_apply (n : ℕ) : χ3D n = (chi3R n : ℂ) := by
  rw [χ3D, ← RH.EisCriterion.chi3_ofReal]
  unfold RH.EisChain.chi3 chi3R chi3Z
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [h]

/-- `L(t, χ₋₄) ≠ 0` at real `t > 0`. On the proof path it is the family door's real-axis input for `χ₋₄`. -/
theorem χ4D_real_ne_zero {t : ℝ} (ht : 0 < t) : LFunction χ4D (t : ℂ) ≠ 0 :=
  RH.QiCriterion.LFunction_chiL_ne_zero_of_real ht

/-- `L(t, χ₋₃) ≠ 0` at real `t > 0`. On the proof path it is the family door's real-axis input for `χ₋₃`. -/
theorem χ3D_real_ne_zero {t : ℝ} (ht : 0 < t) : LFunction χ3D (t : ℂ) ≠ 0 :=
  RH.EisCriterion.LFunction_chiNeg3_ne_zero_of_real ht

/-! ## §2 The tails and the level count -/

/-- The Riesz tails `Σ_{n≤x} Λ(n)(1 − c(n))(x/n − 1)` of a real sequence `c`. -/
def tailsRiesz (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - c n) * (x / n - 1)

/-- A quarter of the `χ₋₄` tails plus a third of the `χ₋₃` tails. On the proof path it is the Riesz-weighted Brandt
level count, prime powers included. -/
def levelTails (x : ℝ) : ℝ := (1 / 4) * tailsRiesz chi4R x + (1 / 3) * tailsRiesz chi3R x

/-- The proper prime powers' part of `levelTails`. -/
def powersTails (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
    (Λ n : ℝ) * ((1 - chi4R n) / 4 + (1 - chi3R n) / 3) * (x / n - 1)

theorem levelTails_eq_sum (x : ℝ) : levelTails x
    = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * ((1 - chi4R n) / 4 + (1 - chi3R n) / 3) * (x / n - 1) := by
  unfold levelTails tailsRiesz
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- `levelTails x` is the Riesz-weighted sum over the prime levels `p ≤ x` of the Brandt level's dimension minus mass,
plus the proper prime powers. On the proof path it reads the two characters' tails as the level count. -/
theorem levelTails_eq (x : ℝ) : levelTails x = levelSum x (rieszW x) dimSubMass + powersTails x := by
  rw [levelTails_eq_sum, ← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  unfold levelSum powersTails
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := (Finset.mem_filter.1 hp).2
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpp, dimSubMass_eq_prime p hpp, rieszW]
  ring

/-! ## §3 The family sum as the level count -/

/-- `Re L′(1, ψ)/L(1, ψ)`. -/
def ell {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) : ℝ := (deriv (LFunction ψ) 1 / LFunction ψ 1).re

/-- For a character with real values `c`, `Re gChi(ψ, x) = Sz(x) − tails(c, x) + x · Re L′/L(1, ψ)`. On the proof path it
turns each character's term of the family sum into its tails. -/
theorem re_gChi_of_real {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) (c : ℕ → ℝ)
    (hc : ∀ k : ℕ, ψ k = (c k : ℂ)) (x : ℝ) :
    (gChi ψ x).re = Sz x - tailsRiesz c x + x * ell ψ := by
  rw [re_gChi]
  unfold Sz tailsRiesz ell
  rw [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k, Complex.ofReal_re]
  ring

/-- The levels' count less its main term `(7/12)(x log x − (1 + γ)x)` and its linear term `(ℓ₄/4 + ℓ₃/3) x`. On the
proof path it is the comparison between `ζ`'s sum and the Brandt level count whose one-sided growth the door asks. -/
def levelFluct (x : ℝ) : ℝ :=
  levelTails x - (7 / 12) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)
    - (ell χ4D / 4 + ell χ3D / 3) * x

/-- The moduli of the two-character family: `4` for `χ₋₄`, `3` for `χ₋₃`. -/
def N2 : Bool → ℕ := fun b => cond b 4 3

instance (b : Bool) : NeZero (N2 b) := ⟨by cases b <;> simp [N2]⟩

/-- The two-character family `χ₋₄`, `χ₋₃`. -/
def chi2 : (b : Bool) → DirichletCharacter ℂ (N2 b)
  | true => χ4D
  | false => χ3D

/-- The weights `3` on `χ₋₄` and `4` on `χ₋₃`. -/
def w2 : Bool → ℕ := fun b => cond b 3 4

theorem chi2_ne_one : ∀ b, chi2 b ≠ 1
  | true => χ4D_ne_one
  | false => χ3D_ne_one

theorem Gm_chi2 (a0 : ℕ) (x : ℝ) :
    Gm chi2 a0 w2 x = a0 * Gz x + 3 * (2 * (gChi χ4D x).re) + 4 * (2 * (gChi χ3D x).re) := by
  simp only [Gm, Fintype.sum_bool]
  simp only [w2, chi2, cond_true, cond_false, Nat.cast_ofNat, ← add_assoc]
  rfl

/-- **The family sum is `ζ`'s sum against the level count.** With weights `3` on `χ₋₄` and `4` on `χ₋₃`,
`Gm(x) = (a₀ + 14) Gz(x) − 24 levelFluct(x)`. On the proof path it is the identity by which a bound on the Brandt level
count's comparison with `Gz` is the family door's hypothesis. -/
theorem Gm_eq_level (a0 : ℕ) (x : ℝ) :
    Gm chi2 a0 w2 x = ((a0 : ℝ) + 14) * Gz x - 24 * levelFluct x := by
  rw [Gm_chi2, re_gChi_of_real χ4D chi4R χ4D_apply, re_gChi_of_real χ3D chi3R χ3D_apply]
  unfold levelFluct levelTails Gz
  ring

/-- `levelFluct` with the level count written out over the prime levels. -/
theorem levelFluct_eq (x : ℝ) : levelFluct x
    = levelSum x (rieszW x) dimSubMass + powersTails x
      - (7 / 12) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x) - (ell χ4D / 4 + ell χ3D / 3) * x := by
  rw [levelFluct, levelTails_eq]

/-! ## §4 The doors -/

/-- **Door: a one-sided bound on `ζ`'s sum against the level count gives RH and `L(χ₋₄)`, `L(χ₋₃)` zero-free right
of `½`.** For `a₀ ≥ 1` and one sign `σ`, if for every `ε > 0`, `σ((a₀ + 14) Gz(x) − 24 levelFluct(x)) ≤ C x^{1/2+ε}` for
all large `x`, then RH holds and neither `L(χ₋₄)` nor `L(χ₋₃)` vanishes on `Re s > ½`. On the proof path it is the family
door read on the Brandt levels; the real-axis inputs are the real non-vanishing of the two L-functions. -/
theorem zeroFree_of_level_bound (a0 : ℕ) (ha0 : 1 ≤ a0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * (((a0 : ℝ) + 14) * Gz x - 24 * levelFluct x) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ4D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ3D s ≠ 0) := by
  have hreal : ∀ b, ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction (chi2 b) (t : ℂ) ≠ 0 := by
    intro b t ht _
    have ht0 : 0 < t := by linarith
    cases b
    · exact χ3D_real_ne_zero ht0
    · exact χ4D_real_ne_zero ht0
  obtain ⟨hRH, hL⟩ := riemannHypothesis_of_Gm_bound (χ := chi2) a0 w2 chi2_ne_one ha0 σ hσ
    (fun ε hε => by
      obtain ⟨C, X0, h⟩ := hbound ε hε
      exact ⟨C, X0, fun x hx => by rw [Gm_eq_level]; exact h x hx⟩) hreal
  exact ⟨hRH, hL true (by simp [w2]), hL false (by simp [w2])⟩

/-- **Door on the level sum.** As `zeroFree_of_level_bound`, with the hypothesis written through the Riesz-weighted sum
over the prime levels `p ≤ x` of the Brandt level's dimension minus mass. On the proof path it is the level door in the
coordinates of the levels themselves. -/
theorem zeroFree_of_levelSum_bound (a0 : ℕ) (ha0 : 1 ≤ a0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * (((a0 : ℝ) + 14) * Gz x - 24 * (levelSum x (rieszW x) dimSubMass + powersTails x
        - (7 / 12) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)
        - (ell χ4D / 4 + ell χ3D / 3) * x)) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ4D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ3D s ≠ 0) :=
  zeroFree_of_level_bound a0 ha0 σ hσ fun ε hε => by
    obtain ⟨C, X0, h⟩ := hbound ε hε
    exact ⟨C, X0, fun x hx => by rw [levelFluct_eq]; exact h x hx⟩

/-! ## §5 The Hecke-2 twin -/

/-- `χ₋₈` as a Dirichlet character mod 8. On the proof path it is the `ℤ[√−2]` character of the trace of `T₂`. -/
def χ8D : DirichletCharacter ℂ 8 := ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `χ₋₇` as a Dirichlet character mod 7. On the proof path it is the `ℤ[(1+√−7)/2]` character of the trace of `T₂`. -/
def χ7D : DirichletCharacter ℂ 7 := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)

/-- `χ8D n = chi8m n`. On the proof path it identifies the family door's character with the trace weight's `χ₋₈`. -/
theorem χ8D_apply (n : ℕ) : χ8D n = (chi8m n : ℂ) := by
  simp only [χ8D, MulChar.ringHomComp_apply, ZMod.χ₈'_nat_eq_if_mod_eight]
  unfold chi8m chi8mZ
  split_ifs <;> simp

theorem quadraticChar_seven (r : ℕ) (hr : r < 7) :
    (quadraticChar (ZMod 7) (r : ZMod 7) : ℤ) = chi7mZ r := by
  interval_cases r <;> decide

/-- `χ7D n = chi7m n`. On the proof path it identifies the family door's character with the trace weight's `χ₋₇`. -/
theorem χ7D_apply (n : ℕ) : χ7D n = (chi7m n : ℂ) := by
  have hmod : (n : ZMod 7) = ((n % 7 : ℕ) : ZMod 7) := (ZMod.natCast_mod n 7).symm
  have hc : chi7mZ n = chi7mZ (n % 7) := by unfold chi7mZ; rw [Nat.mod_mod]
  simp only [χ7D, MulChar.ringHomComp_apply, chi7m]
  rw [hmod, quadraticChar_seven _ (Nat.mod_lt _ (by norm_num)), hc]
  simp

theorem χ8D_ne_one : χ8D ≠ 1 := by
  intro h
  have h3 : χ8D ((5 : ℕ) : ZMod 8) = (1 : DirichletCharacter ℂ 8) ((5 : ℕ) : ZMod 8) := by rw [h]
  rw [χ8D_apply, MulChar.one_apply (by decide)] at h3
  norm_num [chi8m, chi8mZ] at h3

theorem χ7D_ne_one : χ7D ≠ 1 := by
  intro h
  have h3 : χ7D ((3 : ℕ) : ZMod 7) = (1 : DirichletCharacter ℂ 7) ((3 : ℕ) : ZMod 7) := by rw [h]
  rw [χ7D_apply, MulChar.one_apply (by decide)] at h3
  norm_num [chi7m, chi7mZ] at h3

/-- The partial sums of `χ₋₈`: `0, 1, 1, 2, 2, 1, 1, 0` by `n mod 8`. -/
def part8 (r : ℕ) : ℝ := if r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 6 then 1 else if r = 3 ∨ r = 4 then 2 else 0

theorem sum_chi8m_eq (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, chi8m k = part8 (n % 8) := by
  induction n with
  | zero => simp [part8]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi8m chi8mZ part8
    have h8 : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have e1 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    have e2 : (n + 1) % 2 = (n % 8 + 1) % 2 := by omega
    rw [e1, e2]
    generalize n % 8 = r at h8 ⊢
    interval_cases r <;> norm_num

/-- The partial sums of `χ₋₇`: `0, 1, 2, 1, 2, 1, 0` by `n mod 7`. -/
def part7 (r : ℕ) : ℝ := if r = 2 ∨ r = 4 then 2 else if r = 1 ∨ r = 3 ∨ r = 5 then 1 else 0

theorem sum_chi7m_eq (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, chi7m k = part7 (n % 7) := by
  induction n with
  | zero => simp [part7]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi7m chi7mZ part7
    have h7 : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have e1 : (n + 1) % 7 = (n % 7 + 1) % 7 := by omega
    rw [e1]
    generalize n % 7 = r at h7 ⊢
    interval_cases r <;> norm_num

/-- `L(t, χ₋₈) ≠ 0` at real `t > 0`. On the proof path it is the twin door's real-axis input for `χ₋₈`. -/
theorem χ8D_real_ne_zero {t : ℝ} (ht : 0 < t) : LFunction χ8D (t : ℂ) ≠ 0 :=
  RH.ChiGen.LFunction_ne_zero_of_real χ8D χ8D_ne_one chi8m (fun n => (χ8D_apply n).symm) (B := 2)
    (fun n => by rw [sum_chi8m_eq]; unfold part8; split_ifs <;> norm_num)
    (fun n => by rw [sum_chi8m_eq]; unfold part8; split_ifs <;> norm_num)
    (by norm_num [chi8m, chi8mZ]) ht

/-- `L(t, χ₋₇) ≠ 0` at real `t > 0`. On the proof path it is the twin door's real-axis input for `χ₋₇`. -/
theorem χ7D_real_ne_zero {t : ℝ} (ht : 0 < t) : LFunction χ7D (t : ℂ) ≠ 0 :=
  RH.ChiGen.LFunction_ne_zero_of_real χ7D χ7D_ne_one chi7m (fun n => (χ7D_apply n).symm) (B := 2)
    (fun n => by rw [sum_chi7m_eq]; unfold part7; split_ifs <;> norm_num)
    (fun n => by rw [sum_chi7m_eq]; unfold part7; split_ifs <;> norm_num)
    (by norm_num [chi7m, chi7mZ]) ht

/-- Half the `χ₋₈` tails plus the `χ₋₇` tails plus half the `χ₋₄` tails. On the proof path it is the Riesz-weighted
Hecke-2 trace of the Brandt levels, prime powers included. -/
def traceTails (x : ℝ) : ℝ :=
  (1 / 2) * tailsRiesz chi8m x + tailsRiesz chi7m x + (1 / 2) * tailsRiesz chi4R x

/-- The proper prime powers' part of `traceTails`. -/
def tracePowers (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), (Λ n : ℝ) * traceTwo n * (x / n - 1)

/-- `traceTails x` is the Riesz-weighted sum over the prime levels `p ≤ x` of the trace of `T₂`, plus the proper prime
powers. On the proof path it reads the three characters' tails as the level-summed Hecke-2 trace. -/
theorem traceTails_eq (x : ℝ) : traceTails x = levelSum x (rieszW x) traceTwo + tracePowers x := by
  have hs : traceTails x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * traceTwo n * (x / n - 1) := by
    unfold traceTails tailsRiesz
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold traceTwo traceTwoZ chi8m chi7m chi4R
    push_cast
    ring
  rw [hs, ← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  unfold levelSum tracePowers
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2, rieszW]
  ring

/-- The level-summed trace less its main term `2(x log x − (1 + γ)x)` and its linear term `(ℓ₈/2 + ℓ₇ + ℓ₄/2) x`. On the
proof path it is the comparison between `ζ`'s sum and the Hecke-2 trace of the levels. -/
def traceFluct (x : ℝ) : ℝ :=
  traceTails x - 2 * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)
    - (ell χ8D / 2 + ell χ7D + ell χ4D / 2) * x

/-- The moduli of the three-character family: `8`, `7`, `4`. -/
def N3 : Option Bool → ℕ
  | none => 8
  | some true => 7
  | some false => 4

instance (i : Option Bool) : NeZero (N3 i) := ⟨by rcases i with _ | _ | _ <;> simp [N3]⟩

/-- The three-character family `χ₋₈`, `χ₋₇`, `χ₋₄`. -/
def chi3fam : (i : Option Bool) → DirichletCharacter ℂ (N3 i)
  | none => χ8D
  | some true => χ7D
  | some false => χ4D

/-- The weights `1, 2, 1` of the trace of `T₂`. -/
def w3 : Option Bool → ℕ
  | none => 1
  | some true => 2
  | some false => 1

theorem chi3fam_ne_one : ∀ i, chi3fam i ≠ 1
  | none => χ8D_ne_one
  | some true => χ7D_ne_one
  | some false => χ4D_ne_one

theorem Gm_chi3fam (a0 : ℕ) (x : ℝ) :
    Gm chi3fam a0 w3 x = a0 * Gz x + 1 * (2 * (gChi χ8D x).re) + 2 * (2 * (gChi χ7D x).re)
      + 1 * (2 * (gChi χ4D x).re) := by
  simp only [Gm, Fintype.sum_option, Fintype.sum_bool]
  simp only [w3, chi3fam, Nat.cast_one, Nat.cast_ofNat, ← add_assoc]
  rfl

/-- **The trace family sum is `ζ`'s sum against the Hecke-2 trace.** With weights `1, 2, 1` on `χ₋₈`, `χ₋₇`, `χ₋₄`,
`Gm(x) = (a₀ + 8) Gz(x) − 4 traceFluct(x)`. On the proof path it is the identity by which a bound on the level-summed
trace's comparison with `Gz` is the family door's hypothesis. -/
theorem Gm_eq_trace (a0 : ℕ) (x : ℝ) :
    Gm chi3fam a0 w3 x = ((a0 : ℝ) + 8) * Gz x - 4 * traceFluct x := by
  rw [Gm_chi3fam, re_gChi_of_real χ8D chi8m χ8D_apply, re_gChi_of_real χ7D chi7m χ7D_apply,
    re_gChi_of_real χ4D chi4R χ4D_apply]
  unfold traceFluct traceTails Gz
  ring

/-- `traceFluct` with the trace written out over the prime levels. -/
theorem traceFluct_eq (x : ℝ) : traceFluct x
    = levelSum x (rieszW x) traceTwo + tracePowers x
      - 2 * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)
      - (ell χ8D / 2 + ell χ7D + ell χ4D / 2) * x := by
  rw [traceFluct, traceTails_eq]

/-- **Door: a one-sided bound on `ζ`'s sum against the Hecke-2 trace gives RH and `L(χ₋₈)`, `L(χ₋₇)`, `L(χ₋₄)`
zero-free right of `½`.** For `a₀ ≥ 1` and one sign `σ`, if for every `ε > 0`, `σ((a₀ + 8) Gz(x) − 4 traceFluct(x)) ≤
C x^{1/2+ε}` for all large `x`, then RH holds and none of the three L-functions vanishes on `Re s > ½`. On the proof
path it is the family door read on the level-summed trace of `T₂`. -/
theorem zeroFree_of_trace_bound (a0 : ℕ) (ha0 : 1 ≤ a0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * (((a0 : ℝ) + 8) * Gz x - 4 * traceFluct x) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ8D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ7D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ4D s ≠ 0) := by
  have hreal : ∀ i, ∀ t : ℝ, 1 / 2 < t → t < 1 → LFunction (chi3fam i) (t : ℂ) ≠ 0 := by
    intro i t ht _
    have ht0 : 0 < t := by linarith
    rcases i with _ | _ | _
    · exact χ8D_real_ne_zero ht0
    · exact χ4D_real_ne_zero ht0
    · exact χ7D_real_ne_zero ht0
  obtain ⟨hRH, hL⟩ := riemannHypothesis_of_Gm_bound (χ := chi3fam) a0 w3 chi3fam_ne_one ha0 σ hσ
    (fun ε hε => by
      obtain ⟨C, X0, h⟩ := hbound ε hε
      exact ⟨C, X0, fun x hx => by rw [Gm_eq_trace]; exact h x hx⟩) hreal
  exact ⟨hRH, hL none (by simp [w3]), hL (some true) (by simp [w3]), hL (some false) (by simp [w3])⟩

/-- **Door on the level-summed trace.** As `zeroFree_of_trace_bound`, with the hypothesis written through the
Riesz-weighted sum over the prime levels `p ≤ x` of the trace of `T₂`. On the proof path it is the trace door in the
coordinates of the levels themselves. -/
theorem zeroFree_of_traceSum_bound (a0 : ℕ) (ha0 : 1 ≤ a0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * (((a0 : ℝ) + 8) * Gz x - 4 * (levelSum x (rieszW x) traceTwo + tracePowers x
        - 2 * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)
        - (ell χ8D / 2 + ell χ7D + ell χ4D / 2) * x)) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ8D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ7D s ≠ 0)
      ∧ (∀ s : ℂ, 1 / 2 < s.re → LFunction χ4D s ≠ 0) :=
  zeroFree_of_trace_bound a0 ha0 σ hσ fun ε hε => by
    obtain ⟨C, X0, h⟩ := hbound ε hε
    exact ⟨C, X0, fun x hx => by rw [traceFluct_eq]; exact h x hx⟩

end RH.LevelJoin.Family

#print axioms RH.LevelJoin.Family.Gm_eq_level
#print axioms RH.LevelJoin.Family.zeroFree_of_level_bound
#print axioms RH.LevelJoin.Family.zeroFree_of_levelSum_bound
#print axioms RH.LevelJoin.Family.Gm_eq_trace
#print axioms RH.LevelJoin.Family.zeroFree_of_trace_bound
#print axioms RH.LevelJoin.Family.zeroFree_of_traceSum_bound
