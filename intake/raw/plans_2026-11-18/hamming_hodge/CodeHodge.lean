import Mathlib
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Connections_allLevels_iff_rh
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_two
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three

/-!
# The code-basis Hodge door

The extended Hamming code is the first-order Reed–Muller code `RM(1, m)` at `m = 3`. Its words, written as `±1`
vectors, are the characters `x ↦ (−1)^{a·x}` of the cube `Fin m → Fin 2`. The squarefree divisors of a product of `m`
primes are the points of that cube, through their exponent vectors, and the character `a` is the sign twist
`p ↦ (−1)^{a_p}` at those primes. The Weil form of a cell of windows indexed by the cube is checked in the basis of
these characters (the code's decoder): if the Gram matrix with a payment on the photon direction is diagonally dominant
there, the form is nonnegative on the photon-free span of the cell.

* `quad_nonneg_of_dominant`: a real matrix whose diagonal dominates the off-diagonal entries of its row and column
  gives a nonnegative quadratic form.
* `codeMat m`: the `±1` character matrix of the cube; `codeMat_transpose`, `codeMat_mul_self` (`K K = 2^m · 1`).
* `CodeDominant X`: diagonal dominance of `K X K`. `quad_nonneg_of_codeDominant`: it makes `X` nonnegative.
* `pfMat_of_codeDominant`: dominance of the Gram matrix plus any multiple of the photon square `c c^T` gives the
  photon-free positivity `PFMat` of the cell.
* `widenCore_of_code_cells`: cells of level `n + 1` windows indexed by cubes, each code-dominant after a payment,
  whose photon-free combinations approximate the Weil form of every photon-free window of level `n + 1`, give the
  widening step at `n`.
* `riemannHypothesis_of_code_cells`: such cells at every `n ≥ 2` give Mathlib's `RiemannHypothesis`, through the sealed
  `RH.Stitch.riemannHypothesis_of_widen_core`.
* `widenCore_iff_code_cells`: the cube cells are a complete coordinate system for the widening step: it holds at `n`
  iff every cube cell of level-`(n + 1)` windows is photon-free positive (a single window is a cell of the 0-cube).
* `riemannHypothesis_iff_code_cells`: Mathlib's `RiemannHypothesis` iff every cube cell at every level `n ≥ 2` is
  photon-free positive, through the sealed `widen_core_iff_riemannHypothesis` and `allLevels_iff_rh`.
* `code_cells_two`: every cube cell of level-3 windows is photon-free positive at level 2 (the sealed
  `widen_core_two`): the base of the cells needs no certificate.
* `widen_core_ge_three_iff_code_cells`: the statement of the frozen open `RH.Stitch.TransferStep.widen_core_ge_three`
  holds iff, at every `n ≥ 3` with positivity at level `n`, every cube cell of level-`(n + 1)` windows is photon-free
  positive: the live path's open statement in code-cell coordinates.
* `riemannHypothesis_of_code_cells_ge_three`, `riemannHypothesis_of_codeDominant_ge_three`: the cells above level 3
  (photon-free positive, or code-dominant after a payment and dense), given positivity at level `n` as the live path
  gives it, yield Mathlib's `RiemannHypothesis`, through the sealed `widen_core_of_ge_three` and
  `riemannHypothesis_of_widen_core`.

The open input is the cells themselves at every level: code-basis dominance after the payment, and density. On the
widening step it is of the strength of RH.
-/

open Matrix Finset RH.Thesis RH.ConnectWeil

namespace RH.CodeHodge

/-- A real matrix whose diagonal entry dominates half the sum of the absolute off-diagonal entries of its row and
column gives a nonnegative quadratic form. -/
theorem quad_nonneg_of_dominant {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (h : ∀ a, ∑ b ∈ univ.erase a, (|M a b| + |M b a|) ≤ 2 * M a a) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  set c : n → n → ℝ := fun a b => if a = b then 0 else |M a b| + |M b a| with hcdef
  have hcsymm : ∀ a b, c a b = c b a := by
    intro a b; simp only [hcdef]; by_cases hab : a = b
    · subst hab; rfl
    · rw [if_neg hab, if_neg (Ne.symm hab)]; ring
  have hrow : ∀ a, ∑ b, c a b = ∑ b ∈ univ.erase a, (|M a b| + |M b a|) := by
    intro a
    rw [← Finset.add_sum_erase _ _ (mem_univ a)]
    simp only [hcdef, if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))]
  have hpair : ∀ a b, (if a = b then 2 * M a a * v a ^ 2 else 0) - c a b * (v a ^ 2 + v b ^ 2) / 2 ≤
      v a * (M a b * v b) + v b * (M b a * v a) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [hcdef, if_pos rfl]; ring_nf; rfl
    · simp only [hcdef, if_neg hab]
      have h1 : |v a * v b| ≤ (v a ^ 2 + v b ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
      have h2 : -(|M a b| * |v a * v b|) ≤ M a b * (v a * v b) := by
        have := neg_abs_le (M a b * (v a * v b)); rw [abs_mul] at this; linarith
      have h3 : -(|M b a| * |v a * v b|) ≤ M b a * (v a * v b) := by
        have := neg_abs_le (M b a * (v a * v b)); rw [abs_mul] at this; linarith
      have ha := abs_nonneg (M a b); have hb := abs_nonneg (M b a)
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1 hb]
  have hS : v ⬝ᵥ (M *ᵥ v) = ∑ a, ∑ b, v a * (M a b * v b) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  have hS' : v ⬝ᵥ (M *ᵥ v) = ∑ a, ∑ b, v b * (M b a * v a) := by
    rw [hS, Finset.sum_comm]
  have hAB : 2 * (v ⬝ᵥ (M *ᵥ v)) = (∑ a, ∑ b, v a * (M a b * v b)) + ∑ a, ∑ b, v b * (M b a * v a) := by
    linarith [hS, hS']
  have h2S : 2 * (v ⬝ᵥ (M *ᵥ v)) = ∑ a, ∑ b, (v a * (M a b * v b) + v b * (M b a * v a)) := by
    rw [hAB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib.symm
  have hlow : ∑ a, ∑ b, ((if a = b then 2 * M a a * v a ^ 2 else 0) - c a b * (v a ^ 2 + v b ^ 2) / 2)
      = ∑ a, v a ^ 2 * (2 * M a a - ∑ b, c a b) := by
    have e1 : ∀ a, ∑ b, (if a = b then 2 * M a a * v a ^ 2 else (0:ℝ)) = 2 * M a a * v a ^ 2 := by
      intro a; simp
    have e2 : ∑ a, ∑ b, c a b * v b ^ 2 = ∑ a, ∑ b, c a b * v a ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hcsymm]
    have e3 : ∀ a, ∑ b, ((if a = b then 2 * M a a * v a ^ 2 else 0) - c a b * (v a ^ 2 + v b ^ 2) / 2)
        = 2 * M a a * v a ^ 2 - (∑ b, c a b * v a ^ 2) / 2 - (∑ b, c a b * v b ^ 2) / 2 := by
      intro a; rw [Finset.sum_sub_distrib, e1, Finset.sum_div, Finset.sum_div, sub_sub, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_; ring
    have e4 : ∑ a, v a ^ 2 * (2 * M a a - ∑ b, c a b)
        = ∑ a, 2 * M a a * v a ^ 2 - ∑ a, ∑ b, c a b * v a ^ 2 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_sub, Finset.mul_sum]
      have : ∑ i, v a ^ 2 * c a i = ∑ b, c a b * v a ^ 2 := Finset.sum_congr rfl fun b _ => by ring
      rw [this]; ring
    simp_rw [e3]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, e2, e4]
    ring
  have hfin : 0 ≤ ∑ a, v a ^ 2 * (2 * M a a - ∑ b, c a b) := by
    refine Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) ?_
    rw [hrow]; linarith [h a]
  have : 0 ≤ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
    rw [h2S]; rw [← hlow] at hfin
    exact hfin.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b)
  linarith

/-- The cube `Fin m → Fin 2`: the points of the code, the squarefree divisors of a product of `m` primes. -/
abbrev Cube (m : ℕ) := Fin m → Fin 2

/-- The `±1` character matrix of the cube, `K a x = (−1)^{a·x}`: its rows are the words of `RM(1, m)` as `±1`
vectors (for `m = 3`, the extended Hamming code), the sign twists at the cell's primes. -/
def codeMat (m : ℕ) : Matrix (Cube m) (Cube m) ℝ :=
  fun a x => (-1 : ℝ) ^ (∑ p, (a p).val * (x p).val)

theorem codeMat_transpose (m : ℕ) : (codeMat m)ᵀ = codeMat m := by
  ext a x; simp only [transpose_apply, codeMat]; congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem factor_two (s t : Fin 2) :
    ∑ u : Fin 2, (-1 : ℝ) ^ (s.val * u.val) * (-1 : ℝ) ^ (u.val * t.val) = if s = t then 2 else 0 := by
  fin_cases s <;> fin_cases t <;> simp [Fin.sum_univ_two] <;> norm_num

/-- The characters are orthogonal: `K K = 2^m · 1`. -/
theorem codeMat_mul_self (m : ℕ) :
    codeMat m * codeMat m = (2 ^ m : ℝ) • (1 : Matrix (Cube m) (Cube m) ℝ) := by
  ext a b
  rw [Matrix.smul_apply, one_apply, smul_eq_mul, mul_apply]
  simp only [codeMat]
  have hx : ∀ x : Cube m, (-1 : ℝ) ^ (∑ p, (a p).val * (x p).val) * (-1 : ℝ) ^ (∑ p, (x p).val * (b p).val)
      = ∏ p, ((-1 : ℝ) ^ ((a p).val * (x p).val) * (-1 : ℝ) ^ ((x p).val * (b p).val)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp_rw [hx]
  have hps : (∑ x : Cube m, ∏ p, ((-1 : ℝ) ^ ((a p).val * (x p).val) * (-1 : ℝ) ^ ((x p).val * (b p).val)))
      = ∏ p, ∑ u : Fin 2, ((-1 : ℝ) ^ ((a p).val * u.val) * (-1 : ℝ) ^ (u.val * (b p).val)) :=
    (Fintype.prod_sum (fun p (u : Fin 2) => (-1 : ℝ) ^ ((a p).val * u.val) * (-1 : ℝ) ^ (u.val * (b p).val))).symm
  rw [hps]
  simp_rw [factor_two]
  by_cases hab : a = b
  · subst hab; simp [Finset.prod_const, Finset.card_univ]
  · obtain ⟨p, hp⟩ : ∃ p, a p ≠ b p := by
      by_contra hcon; push_neg at hcon; exact hab (funext hcon)
    rw [if_neg hab, mul_zero]
    exact Finset.prod_eq_zero (mem_univ p) (if_neg hp)

/-- Diagonal dominance in the code basis: the matrix `K X K` (the form `X` read on the characters) has each diagonal
entry at least half the sum of the absolute off-diagonal entries of its row and column. -/
def CodeDominant {m : ℕ} (X : Matrix (Cube m) (Cube m) ℝ) : Prop :=
  ∀ a, ∑ b ∈ univ.erase a, (|(codeMat m * X * codeMat m) a b| + |(codeMat m * X * codeMat m) b a|)
    ≤ 2 * (codeMat m * X * codeMat m) a a

/-- Code-basis dominance makes the quadratic form nonnegative. -/
theorem quad_nonneg_of_codeDominant {m : ℕ} {X : Matrix (Cube m) (Cube m) ℝ} (h : CodeDominant X)
    (v : Cube m → ℝ) : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
  set K := codeMat m with hK
  have hM := quad_nonneg_of_dominant (K * X * K) h (K *ᵥ v)
  have hKK : K * K = (2 ^ m : ℝ) • (1 : Matrix (Cube m) (Cube m) ℝ) := codeMat_mul_self m
  have hKMK : K * (K * X * K) * K = ((2 : ℝ) ^ m * 2 ^ m) • X := by
    have : K * (K * X * K) * K = (K * K) * X * (K * K) := by simp only [Matrix.mul_assoc]
    rw [this, hKK]; simp [smul_smul]
  have hcongr : (K *ᵥ v) ⬝ᵥ ((K * X * K) *ᵥ (K *ᵥ v)) = ((2 : ℝ) ^ m * 2 ^ m) * (v ⬝ᵥ (X *ᵥ v)) := by
    have hv : K *ᵥ v = v ᵥ* K := by
      rw [← Matrix.vecMul_transpose, hK, codeMat_transpose]
    rw [hv, ← Matrix.dotProduct_mulVec, ← hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hKMK,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hpos : (0 : ℝ) < 2 ^ m * 2 ^ m := by positivity
  rw [hcongr] at hM
  exact (mul_nonneg_iff_of_pos_left hpos).1 hM

/-- A cell of windows indexed by the cube, code-dominant after a payment `c` on the photon direction, is photon-free
positive: the payment vanishes on the photon-free vectors. -/
theorem pfMat_of_codeDominant {m : ℕ} {x : ℝ} {ψ : Cube m → ℝ → ℝ} (c : ℝ)
    (h : CodeDominant (gram x ψ + c • vecMulVec (poleVec ψ) (poleVec ψ))) : PFMat x ψ := by
  intro w hw
  have hq := quad_nonneg_of_codeDominant h w
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec,
    hw] at hq
  simpa using hq

/-- **The code-basis door to the widening step.** Cells of level-`(n + 1)` windows indexed by cubes, each code-dominant
after a payment on the photon direction, whose photon-free combinations approximate the Weil form at level `n` of every
photon-free window of level `n + 1`, give the widening step at `n`. -/
theorem widenCore_of_code_cells {n : ℕ} (m : ℕ → ℕ) (ψ : ∀ k, Cube (m k) → ℝ → ℝ)
    (hψ : ∀ k a, IsWindow ((n : ℝ) + 1) (ψ k a)) (c : ℕ → ℝ)
    (hdom : ∀ k, CodeDominant (gram (n : ℝ) (ψ k) + c k • vecMulVec (poleVec (ψ k)) (poleVec (ψ k))))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (kk : ℕ → ℕ) (v : ∀ j, Cube (m (kk j)) → ℝ),
        (∀ j, poleMoment (combo (ψ (kk j)) (v j)) = 0) ∧
        Filter.Tendsto (fun j => weilForm (n : ℝ) (combo (ψ (kk j)) (v j))) Filter.atTop
          (nhds (weilForm (n : ℝ) g))) :
    WidenCore n := by
  intro g hg hM
  obtain ⟨kk, v, hp, ht⟩ := hdense g hg hM
  refine ge_of_tendsto' ht fun j => ?_
  have hpf : PFSpan (n : ℝ) (ψ (kk j)) :=
    (pfSpan_iff_pfMat_vendored (hψ (kk j)) (archInt_all (hψ (kk j))) _).2
      (pfMat_of_codeDominant (c (kk j)) (hdom (kk j)))
  exact hpf (v j) (hp j)

/-- **The code-basis Hodge door.** At every `n ≥ 2`, cells of level-`(n + 1)` windows indexed by cubes, code-dominant
after a payment on the photon direction and dense in the sense of `widenCore_of_code_cells`, give Mathlib's Riemann
Hypothesis. -/
theorem riemannHypothesis_of_code_cells (m : ℕ → ℕ → ℕ) (ψ : ∀ n k, Cube (m n k) → ℝ → ℝ)
    (hψ : ∀ n : ℕ, 2 ≤ n → ∀ k a, IsWindow ((n : ℝ) + 1) (ψ n k a)) (c : ℕ → ℕ → ℝ)
    (hdom : ∀ n : ℕ, 2 ≤ n → ∀ k,
      CodeDominant (gram (n : ℝ) (ψ n k) + c n k • vecMulVec (poleVec (ψ n k)) (poleVec (ψ n k))))
    (hdense : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (kk : ℕ → ℕ) (v : ∀ j, Cube (m n (kk j)) → ℝ),
        (∀ j, poleMoment (combo (ψ n (kk j)) (v j)) = 0) ∧
        Filter.Tendsto (fun j => weilForm (n : ℝ) (combo (ψ n (kk j)) (v j))) Filter.atTop
          (nhds (weilForm (n : ℝ) g))) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ =>
    widenCore_of_code_cells (m n) (ψ n) (hψ n hn) (c n) (hdom n hn) (hdense n hn)

/-- **The cube cells are complete for the widening step.** It holds at `n` iff every cell of level-`(n + 1)` windows
indexed by a cube is photon-free positive; a single window is a cell of the 0-cube. -/
theorem widenCore_iff_code_cells (n : ℕ) :
    WidenCore n ↔ ∀ (m : ℕ) (ψ : Cube m → ℝ → ℝ), (∀ a, IsWindow ((n : ℝ) + 1) (ψ a)) → PFMat (n : ℝ) ψ := by
  constructor
  · intro hW m ψ hψ
    refine (pfSpan_iff_pfMat_vendored hψ (archInt_all hψ) _).1 fun v hv => ?_
    exact hW _ (isWindow_combo hψ v) hv
  · intro hC g hg hM
    have hψ : ∀ a : Cube 0, IsWindow ((n : ℝ) + 1) ((fun _ => g) a) := fun _ => hg
    have hpf := (pfSpan_iff_pfMat_vendored hψ (archInt_all hψ) _).2 (hC 0 (fun _ => g) hψ)
    have hc : combo (fun _ : Cube 0 => g) (fun _ => 1) = g := by
      funext w; simp [combo]
    have h1 := hpf (fun _ => 1) (by rw [hc]; exact hM)
    rwa [hc] at h1

/-- **Mathlib's Riemann Hypothesis iff every cube cell is photon-free positive** at every level `n ≥ 2`. -/
theorem riemannHypothesis_iff_code_cells :
    _root_.RiemannHypothesis ↔ ∀ n : ℕ, 2 ≤ n → ∀ (m : ℕ) (ψ : Cube m → ℝ → ℝ),
      (∀ a, IsWindow ((n : ℝ) + 1) (ψ a)) → PFMat (n : ℝ) ψ := by
  constructor
  · intro hRH n hn
    have hPF := RH.Connections.allLevels_iff_rh.2 hRH n hn
    exact (widenCore_iff_code_cells n).1 (RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.2 hRH n hn hPF)
  · intro hC
    exact RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ => (widenCore_iff_code_cells n).2 (hC n hn)

/-- **The base of the cells is proved**: every cube cell of level-3 windows is photon-free positive at level 2. -/
theorem code_cells_two (m : ℕ) (ψ : Cube m → ℝ → ℝ) (hψ : ∀ a, IsWindow 3 (ψ a)) : PFMat 2 ψ := by
  have hψ' : ∀ a, IsWindow (((2 : ℕ) : ℝ) + 1) (ψ a) := by
    intro a; have h3 : (((2 : ℕ) : ℝ) + 1) = 3 := by norm_num
    rw [h3]; exact hψ a
  have h := (widenCore_iff_code_cells 2).1 (fun g hg hM => RH.Stitch.TransferStep.widen_core_two g hg hM) m ψ hψ'
  simpa using h

/-- **The live path's open statement in code-cell coordinates.** The statement of the frozen
`RH.Stitch.TransferStep.widen_core_ge_three` holds iff, at every `n ≥ 3` with positivity at level `n`, every cube cell
of level-`(n + 1)` windows is photon-free positive. -/
theorem widen_core_ge_three_iff_code_cells :
    (∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
    (∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ (m : ℕ) (ψ : Cube m → ℝ → ℝ), (∀ a, IsWindow ((n : ℝ) + 1) (ψ a)) → PFMat (n : ℝ) ψ) :=
  ⟨fun h n hn hP => (widenCore_iff_code_cells n).1 (h n hn hP),
   fun h n hn hP => (widenCore_iff_code_cells n).2 (h n hn hP)⟩

/-- **Mathlib's Riemann Hypothesis from the cube cells above level 3**, in the live path's shape: at every `n ≥ 3`,
given positivity at level `n`, every cube cell of level-`(n + 1)` windows is photon-free positive. Level 3 is
`code_cells_two`, inside the sealed `widen_core_of_ge_three`. -/
theorem riemannHypothesis_of_code_cells_ge_three
    (hC : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ (m : ℕ) (ψ : Cube m → ℝ → ℝ), (∀ a, IsWindow ((n : ℝ) + 1) (ψ a)) → PFMat (n : ℝ) ψ) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core
    (RH.Stitch.TransferStep.widen_core_of_ge_three (widen_core_ge_three_iff_code_cells.2 hC))

/-- **The certified form above level 3.** At every `n ≥ 3`, given positivity at level `n`: cube cells of
level-`(n + 1)` windows, code-dominant after a payment on the photon direction and dense in the sense of
`widenCore_of_code_cells`, give Mathlib's Riemann Hypothesis. -/
theorem riemannHypothesis_of_codeDominant_ge_three (m : ℕ → ℕ → ℕ) (ψ : ∀ n k, Cube (m n k) → ℝ → ℝ)
    (hψ : ∀ n : ℕ, 3 ≤ n → ∀ k a, IsWindow ((n : ℝ) + 1) (ψ n k a)) (c : ℕ → ℕ → ℝ)
    (hdom : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → ∀ k,
      CodeDominant (gram (n : ℝ) (ψ n k) + c n k • vecMulVec (poleVec (ψ n k)) (poleVec (ψ n k))))
    (hdense : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → ∀ g : ℝ → ℝ,
      IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (kk : ℕ → ℕ) (v : ∀ j, Cube (m n (kk j)) → ℝ),
        (∀ j, poleMoment (combo (ψ n (kk j)) (v j)) = 0) ∧
        Filter.Tendsto (fun j => weilForm (n : ℝ) (combo (ψ n (kk j)) (v j))) Filter.atTop
          (nhds (weilForm (n : ℝ) g))) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core
    (RH.Stitch.TransferStep.widen_core_of_ge_three fun n hn hP =>
      widenCore_of_code_cells (m n) (ψ n) (hψ n hn) (c n) (hdom n hn hP) (hdense n hn hP))

end RH.CodeHodge

#print axioms RH.CodeHodge.quad_nonneg_of_dominant
#print axioms RH.CodeHodge.codeMat_mul_self
#print axioms RH.CodeHodge.quad_nonneg_of_codeDominant
#print axioms RH.CodeHodge.pfMat_of_codeDominant
#print axioms RH.CodeHodge.widenCore_of_code_cells
#print axioms RH.CodeHodge.riemannHypothesis_of_code_cells
#print axioms RH.CodeHodge.widenCore_iff_code_cells
#print axioms RH.CodeHodge.riemannHypothesis_iff_code_cells
#print axioms RH.CodeHodge.code_cells_two
#print axioms RH.CodeHodge.widen_core_ge_three_iff_code_cells
#print axioms RH.CodeHodge.riemannHypothesis_of_code_cells_ge_three
#print axioms RH.CodeHodge.riemannHypothesis_of_codeDominant_ge_three
