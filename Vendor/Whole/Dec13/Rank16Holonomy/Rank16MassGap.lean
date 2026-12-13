import Mathlib
import Definitions.Def_U64_Rank16Defs
import Theorems.Thm_RH_Rank16Holonomy_N16_two
import Theorems.Thm_RH_Rank16Holonomy_mu16_two
import Theorems.Thm_RH_Rank16Holonomy_N16_sub_mu16
import Theorems.Thm_RH_GluedGenus_hecke_rank16_two_const
import Theorems.Thm_RH_GluedGenus_hecke_rank16_two_cusp

/-!
# The mass gap of the rank-16 gluing walk

The YM dictionary's finite mass gap (`RH.YMDictionary.finite_massGap`, on a Brandt level) read on the rank-16 genus. The
Hamiltonian of the gluing walk at a prime `p` is `H_p = N16 p − T_p` (`ham16`), with `N16 p` the number of neighbours of
each class. With the Chenevier–Lannes spectrum (`CLSpectrum`; at `p = 2` it is the record's measured `T₂`):
* the constants are the vacuum, `H_p (1, 1) = 0`, and it is unique (`ham16_kernel`);
* `(405, −286)` carries the gap `gap16 p = N16 p − mu16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`, and the spectrum is
  `{0, gap16 p}` (`ham16_spectrum`);
* `691 ∣ gap16 p` at every prime, from the integrality of the neighbour counts alone (`691 b = 405 · gap`,
  `691 c = 286 · gap`, and `gcd(405, 286) = 1`): Ramanujan's `691` in the gap (the same fact as
  `RH.GluedGenus.cuspEigen_rank16`, there from row sums and reciprocity). At `p = 2`, `gap16 2 = 31095 = 45 · 691`;
* the gap is positive at every prime under Deligne's bound `|τ(p)| ≤ 2 p^{11/2}` (`DeligneBound`, a node), since then
  `1 + p¹¹ − τ(p) ≥ (p^{11/2} − 1)² > 0`.
The mass gap of the rank-16 walk is downstream of the same input as its global holonomy: Deligne's work on `Δ`.
-/

set_option autoImplicit false

namespace RH.Rank16Holonomy

open RH.GluedGenus

/-- The Hamiltonian of the rank-16 gluing walk at `p`: `H_p = N16 p − T_p`. -/
noncomputable def ham16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  N16 p • (1 : Matrix (Fin 2) (Fin 2) ℚ) - heckeAt (rank16 nbrOdd) p

/-- The gap `N16 p − mu16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))` (`N16_sub_mu16`). -/
def gap16 (p : ℕ) : ℚ := N16 p - mu16 p

/-- **Node (Deligne 1974).** `|τ(p)| ≤ 2 p^{11/2}` at every prime. -/
def DeligneBound : Prop := ∀ p : ℕ, p.Prime → |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)

theorem gap16_two : gap16 2 = 31095 := by
  rw [gap16, N16_two, mu16_two]
  norm_num

/-- A `2 × 2` matrix applied to a vector, coordinatewise. -/
theorem mulVec_fin2 (M : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ) (i : Fin 2) :
    M.mulVec w i = M i 0 * w 0 + M i 1 * w 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- With the spectrum, the two eigen-relations hold at every prime (at `2` from the record's measured `T₂`). -/
theorem hecke_eigs (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    (heckeAt (rank16 nbrOdd) p).mulVec ![1, 1] = N16 p • ![1, 1] ∧
    (heckeAt (rank16 nbrOdd) p).mulVec ![405, -286] = mu16 p • ![405, -286] := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨by rw [hecke_rank16_two_const, N16_two], by rw [hecke_rank16_two_cusp, mu16_two]⟩
  · exact hCL p hp h2

/-- The vacuum: `H_p (1, 1) = 0`. -/
theorem ham16_vacuum (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 := by
  rw [ham16, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, (hecke_eigs nbrOdd hCL p hp).1,
    sub_self]

/-- The gap eigenvector: `H_p (405, −286) = gap16 p · (405, −286)`. -/
theorem ham16_gap (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    (ham16 nbrOdd p).mulVec ![405, -286] = gap16 p • ![405, -286] := by
  rw [ham16, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, (hecke_eigs nbrOdd hCL p hp).2, gap16,
    sub_smul]

/-- The entries of `H_p`: `H_p = (gap16 p / 691) · [[405, −405], [−286, 286]]`. -/
theorem ham16_entries (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    ham16 nbrOdd p 0 0 = 405 * gap16 p / 691 ∧ ham16 nbrOdd p 0 1 = -(405 * gap16 p / 691) ∧
    ham16 nbrOdd p 1 0 = -(286 * gap16 p / 691) ∧ ham16 nbrOdd p 1 1 = 286 * gap16 p / 691 := by
  have hv := ham16_vacuum nbrOdd hCL p hp
  have hg := ham16_gap nbrOdd hCL p hp
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have f0 := congrFun hg 0
  have f1 := congrFun hg 1
  rw [mulVec_fin2] at e0 e1 f0 f1
  simp at e0 e1 f0 f1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The spectrum of `H_p` is `{0, gap16 p}`. -/
theorem ham16_spectrum (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime)
    (w : Fin 2 → ℚ) (hw : w ≠ 0) (E : ℚ) (hE : (ham16 nbrOdd p).mulVec w = E • w) : E = 0 ∨ E = gap16 p := by
  obtain ⟨h00, h01, h10, h11⟩ := ham16_entries nbrOdd hCL p hp
  have e0 := congrFun hE 0
  have e1 := congrFun hE 1
  rw [mulVec_fin2, Pi.smul_apply, smul_eq_mul, h00, h01] at e0
  rw [mulVec_fin2, Pi.smul_apply, smul_eq_mul, h10, h11] at e1
  by_cases hd : w 0 = w 1
  · left
    have h0 : w 0 ≠ 0 := by
      intro h0
      apply hw
      funext i
      fin_cases i
      · simpa using h0
      · simpa [← hd] using h0
    have : E * w 0 = 0 := by linear_combination -e0 + (405 * gap16 p / 691) * hd
    exact (mul_eq_zero.mp this).resolve_right h0
  · right
    have : (E - gap16 p) * (w 0 - w 1) = 0 := by linear_combination -e0 + e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hd))

/-- The vacuum is unique when the gap is nonzero. -/
theorem ham16_kernel (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime)
    (hgap : gap16 p ≠ 0) (w : Fin 2 → ℚ) : (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1] := by
  constructor
  · intro hH
    obtain ⟨h00, h01, -, -⟩ := ham16_entries nbrOdd hCL p hp
    have e0 := congrFun hH 0
    rw [mulVec_fin2, Pi.zero_apply, h00, h01] at e0
    have : gap16 p * (w 0 - w 1) = 0 := by linear_combination (691 / 405 : ℚ) * e0
    have hd : w 0 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hgap)
    refine ⟨w 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp [hd]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, ham16_vacuum nbrOdd hCL p hp, smul_zero]

/-- **691 divides the gap**, from the integrality of the neighbour counts. -/
theorem dvd691_gap16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    ∃ k : ℤ, gap16 p = 691 * k := by
  obtain ⟨hc, hm⟩ := hecke_eigs nbrOdd hCL p hp
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have f0 := congrFun hm 0
  have f1 := congrFun hm 1
  rw [mulVec_fin2] at e0 e1 f0 f1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1 f0 f1
  have hb : heckeAt (rank16 nbrOdd) p 0 1 = ((rank16 nbrOdd).nbr p 0 1 : ℚ) := rfl
  have hc' : heckeAt (rank16 nbrOdd) p 1 0 = ((rank16 nbrOdd).nbr p 1 0 : ℚ) := rfl
  refine ⟨137 * ((rank16 nbrOdd).nbr p 0 1 : ℤ) - 194 * ((rank16 nbrOdd).nbr p 1 0 : ℤ), ?_⟩
  push_cast
  rw [← hb, ← hc', gap16]
  linear_combination (-137 * 405 : ℚ) * e0 + 137 * f0 + 194 * f1 + (194 * 286 : ℚ) * e1

/-- The gap is positive under Deligne's bound. -/
theorem gap16_pos (hDB : DeligneBound) (p : ℕ) (hp : p.Prime) : 0 < gap16 p := by
  have h := hDB p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs1 : 1 < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hs2 : ((p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = (p : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have htau : (tau p : ℝ) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := le_trans (le_abs_self _) h
  have hsq := pow_pos (sub_pos.mpr hs1) 2
  have hpos : (0 : ℝ) < 1 + (p : ℝ) ^ 11 - tau p := by nlinarith
  have hposQ : (0 : ℚ) < 1 + (p : ℚ) ^ 11 - tau p := by exact_mod_cast hpos
  rw [gap16, N16_sub_mu16]
  exact mul_pos (by positivity) hposQ

/-- **The mass gap of the rank-16 gluing walk.** At every prime: the constants are the unique vacuum, the spectrum is
`{0, gap16 p}` with `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`, `691 ∣ gap16 p`, and `gap16 p > 0` under Deligne's
bound. -/
theorem massGap_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (hDB : DeligneBound)
    (p : ℕ) (hp : p.Prime) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
    (∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧
    gap16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) ∧
    (∃ k : ℤ, gap16 p = 691 * k) ∧ 0 < gap16 p := by
  have hpos := gap16_pos hDB p hp
  exact ⟨ham16_vacuum nbrOdd hCL p hp, ham16_kernel nbrOdd hCL p hp hpos.ne', ham16_spectrum nbrOdd hCL p hp,
    N16_sub_mu16 p, dvd691_gap16 nbrOdd hCL p hp, hpos⟩

/-! ## The gap from the lattice alone (Perron–Frobenius), no Deligne -/

/-- **The gap is the sum of the two off-diagonal neighbour counts**: `gap16 p = b + c`, with `b` the `p`-neighbours of
`E8 ⊕ E8` in the class of `D16⁺` and `c` the reverse. -/
theorem gap16_eq_offdiag (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    gap16 p = ((rank16 nbrOdd).nbr p 0 1 : ℚ) + ((rank16 nbrOdd).nbr p 1 0 : ℚ) := by
  obtain ⟨-, h01, h10, -⟩ := ham16_entries nbrOdd hCL p hp
  have e01 : ham16 nbrOdd p 0 1 = -((rank16 nbrOdd).nbr p 0 1 : ℚ) := by
    simp [ham16, heckeAt, Matrix.sub_apply, Matrix.smul_apply]
  have e10 : ham16 nbrOdd p 1 0 = -((rank16 nbrOdd).nbr p 1 0 : ℚ) := by
    simp [ham16, heckeAt, Matrix.sub_apply, Matrix.smul_apply]
  rw [e01] at h01
  rw [e10] at h10
  linarith

/-- **The gap is nonnegative, unconditionally** (Perron–Frobenius: the counts are natural numbers). -/
theorem gap16_nonneg (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    0 ≤ gap16 p := by
  rw [gap16_eq_offdiag nbrOdd hCL p hp]
  positivity

/-- **The gap is positive exactly when the two classes are `p`-neighbours** (Kneser's connectivity of the genus). -/
theorem gap16_pos_iff (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    0 < gap16 p ↔ 0 < (rank16 nbrOdd).nbr p 0 1 := by
  obtain ⟨-, h01, -, -⟩ := ham16_entries nbrOdd hCL p hp
  have e01 : ham16 nbrOdd p 0 1 = -((rank16 nbrOdd).nbr p 0 1 : ℚ) := by
    simp [ham16, heckeAt, Matrix.sub_apply, Matrix.smul_apply]
  rw [e01] at h01
  have hb : ((rank16 nbrOdd).nbr p 0 1 : ℚ) = 405 * gap16 p / 691 := by linarith
  constructor
  · intro h
    have : (0 : ℚ) < (rank16 nbrOdd).nbr p 0 1 := by rw [hb]; positivity
    exact_mod_cast this
  · intro h
    have h' : (0 : ℚ) < (rank16 nbrOdd).nbr p 0 1 := by exact_mod_cast h
    rw [hb] at h'
    linarith

/-- **`τ(p) ≤ 1 + p¹¹` from the lattice**: with the spectrum, the nonnegative gap gives the weak Ramanujan bound. -/
theorem tau_le_of_spectrum (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (p : ℕ) (hp : p.Prime) :
    (tau p : ℚ) ≤ 1 + (p : ℚ) ^ 11 := by
  have h := gap16_nonneg nbrOdd hCL p hp
  rw [gap16, N16_sub_mu16] at h
  have hf : (0 : ℚ) < 1 + p + p ^ 2 + p ^ 3 := by positivity
  have := nonneg_of_mul_nonneg_right (by linarith [h] : 0 ≤ (1 + (p : ℚ) + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p)) hf
  linarith

/-- **The rank-16 mass gap from the lattice, no Deligne**: with the spectrum and `E8 ⊕ E8` having a `p`-neighbour in the
class of `D16⁺`, the constants are the unique vacuum, the spectrum is `{0, gap16 p}`, `691 ∣ gap16 p` and `gap16 p > 0`. -/
theorem massGap_rank16_lattice (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd)
    (p : ℕ) (hp : p.Prime) (hb : 0 < (rank16 nbrOdd).nbr p 0 1) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
    (∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧
    (∃ k : ℤ, gap16 p = 691 * k) ∧ 0 < gap16 p := by
  have hpos := (gap16_pos_iff nbrOdd hCL p hp).2 hb
  exact ⟨ham16_vacuum nbrOdd hCL p hp, ham16_kernel nbrOdd hCL p hp hpos.ne', ham16_spectrum nbrOdd hCL p hp,
    dvd691_gap16 nbrOdd hCL p hp, hpos⟩

end RH.Rank16Holonomy
