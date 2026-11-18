-- VENDORED from intake/raw/plans_2026-11-18/hamming_hodge/CodeHodge.lean@a4f7fcff3 (whole file, sealed as it is; source sha256 550cebd2be91421dbe0c3d7056db7c0f8655662d6c4543fa26fc9f85f25ee846): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three
import Theorems.Thm_RH_FillM8_qform_ldl_nonneg

/-!
# The code-basis Hodge certificate on the Galerkin door

The extended Hamming code is the first-order Reed–Muller code `RM(1, m)` at `m = 3`. Its words, written as `±1`
vectors, are the characters `x ↦ (−1)^{a·x}` of the cube `Fin m → Fin 2`; on the squarefree divisors of a product of
`m` primes (the points of the cube through their exponent vectors) the character `a` is the sign twist
`p ↦ (−1)^{a_p}`. A cell of windows indexed by the cube is certified photon-free positive by its Gram matrix read in the
basis of these characters (the code's decoder), after a payment on the photon direction: by diagonal dominance there, or
by an `L D Lᵀ` factorization there with `D ≥ 0` (the form of `RH.FillM8.qform_ldl_nonneg`).

* `quad_nonneg_of_dominant`: a real matrix whose diagonal dominates the off-diagonal entries of its row and column
  gives a nonnegative quadratic form.
* `codeMat m`: the `±1` character matrix of the cube; `codeMat_transpose`, `codeMat_mul_self` (`K K = 2^m · 1`).
* `quad_nonneg_of_codeBasis`: a form nonnegative in the code basis (`K X K`) is nonnegative.
* `CodeDominant`, `CodeLDL`: the two certificates on `K X K`; `pfMat_of_codeDominant`, `pfMat_of_codeLDL` (through
  `RH.FillM8.qform_ldl_nonneg`): either one on `gram x ψ + c · poleVec poleVecᵀ` gives `PFMat x ψ`.
* `pfMat_comp_injective`: photon-free positivity passes to sub-families (extension by zero along an injection).
* `widenCore_of_code_cells`: cube cells taken as the dyadic blocks of one family `φ : ℕ → ℝ → ℝ` (the block of size `2^m`
  indexed by binary digits, `finFunctionFinEquiv`), each certified, with the family dense in the sense of
  `RH.ConnectWeil.widenCore_of_galerkin_all`, give the widening step at `n`, through that door.
* `riemannHypothesis_of_code_cells`, `riemannHypothesis_of_code_cells_ge_three`: such families at every `n ≥ 2`, or at
  every `n ≥ 3` given positivity at level `n` as the live path gives it, yield Mathlib's `RiemannHypothesis`, through
  `riemannHypothesis_of_widen_core` and `widen_core_of_ge_three`.

The equivalence of the widening step with photon-free positivity of all finite families is
`RH.ConnectWeil.widenCore_iff_allSpans_all` (and RH from all of them, `RH.ConnectWeil.riemannHypothesis_of_matrices`);
cube indexing adds nothing to it and it is not restated. The open input here is the certified, dense family at every
level, of the strength of RH; what the code supplies is the certificate's basis.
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

/-- A form that is nonnegative in the code basis (`K X K`) is nonnegative. -/
theorem quad_nonneg_of_codeBasis {m : ℕ} {X : Matrix (Cube m) (Cube m) ℝ}
    (h : ∀ u : Cube m → ℝ, 0 ≤ u ⬝ᵥ ((codeMat m * X * codeMat m) *ᵥ u)) (v : Cube m → ℝ) :
    0 ≤ v ⬝ᵥ (X *ᵥ v) := by
  set K := codeMat m with hK
  have hM := h (K *ᵥ v)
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

/-- Diagonal dominance in the code basis: the matrix `K X K` (the form `X` read on the characters) has each diagonal
entry at least half the sum of the absolute off-diagonal entries of its row and column. -/
def CodeDominant {m : ℕ} (X : Matrix (Cube m) (Cube m) ℝ) : Prop :=
  ∀ a, ∑ b ∈ univ.erase a, (|(codeMat m * X * codeMat m) a b| + |(codeMat m * X * codeMat m) b a|)
    ≤ 2 * (codeMat m * X * codeMat m) a a

/-- An `L D Lᵀ` factorization in the code basis with nonnegative `D`. -/
def CodeLDL {m : ℕ} (X : Matrix (Cube m) (Cube m) ℝ) : Prop :=
  ∃ (L : Matrix (Cube m) (Cube m) ℝ) (D : Cube m → ℝ), (∀ a, 0 ≤ D a) ∧
    codeMat m * X * codeMat m = L * Matrix.diagonal D * Lᵀ

/-- Code-basis dominance makes the quadratic form nonnegative. -/
theorem quad_nonneg_of_codeDominant {m : ℕ} {X : Matrix (Cube m) (Cube m) ℝ} (h : CodeDominant X)
    (v : Cube m → ℝ) : 0 ≤ v ⬝ᵥ (X *ᵥ v) :=
  quad_nonneg_of_codeBasis (fun u => quad_nonneg_of_dominant _ h u) v

/-- A code-basis `L D Lᵀ` factorization makes the quadratic form nonnegative (`RH.FillM8.qform_ldl_nonneg`). -/
theorem quad_nonneg_of_codeLDL {m : ℕ} {X : Matrix (Cube m) (Cube m) ℝ} (h : CodeLDL X)
    (v : Cube m → ℝ) : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
  obtain ⟨L, D, hD, hX⟩ := h
  exact quad_nonneg_of_codeBasis (fun u => by rw [hX]; exact RH.FillM8.qform_ldl_nonneg L D hD u) v

/-- A cell whose Gram matrix with any payment `c` on the photon direction is nonnegative is photon-free positive: the
payment vanishes on the photon-free vectors. -/
theorem pfMat_of_paid {ι : Type*} [Fintype ι] {x : ℝ} {ψ : ι → ℝ → ℝ} (c : ℝ)
    (h : ∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ ((gram x ψ + c • vecMulVec (poleVec ψ) (poleVec ψ)) *ᵥ w)) : PFMat x ψ := by
  intro w hw
  have hq := h w
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec,
    hw] at hq
  simpa using hq

/-- A cube cell, code-dominant after a payment on the photon direction, is photon-free positive. -/
theorem pfMat_of_codeDominant {m : ℕ} {x : ℝ} {ψ : Cube m → ℝ → ℝ} (c : ℝ)
    (h : CodeDominant (gram x ψ + c • vecMulVec (poleVec ψ) (poleVec ψ))) : PFMat x ψ :=
  pfMat_of_paid c (quad_nonneg_of_codeDominant h)

/-- A cube cell with a code-basis `L D Lᵀ` factorization after a payment on the photon direction is photon-free
positive. -/
theorem pfMat_of_codeLDL {m : ℕ} {x : ℝ} {ψ : Cube m → ℝ → ℝ} (c : ℝ)
    (h : CodeLDL (gram x ψ + c • vecMulVec (poleVec ψ) (poleVec ψ))) : PFMat x ψ :=
  pfMat_of_paid c (quad_nonneg_of_codeLDL h)

theorem sum_mul_extend {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (g : κ → ℝ) (w : ι → ℝ) :
    ∑ k, g k * Function.extend f w 0 k = ∑ i, g (f i) * w i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    exact Finset.sum_congr rfl fun i _ => by rw [hf.extend_apply]
  · intro k _ hk
    have : ¬ ∃ i, f i = k := by
      rintro ⟨i, rfl⟩; exact hk (Finset.mem_image_of_mem f (Finset.mem_univ i))
    rw [Function.extend_apply' _ _ _ this]; simp

/-- Photon-free positivity passes to sub-families: along an injection, extend by zero. -/
theorem pfMat_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ℝ} {ψ : κ → ℝ → ℝ} {f : ι → κ}
    (hf : Function.Injective f) (h : PFMat x ψ) : PFMat x (fun i => ψ (f i)) := by
  classical
  intro w hw
  set w' : κ → ℝ := Function.extend f w 0
  have hp : poleVec ψ ⬝ᵥ w' = 0 := by
    have := sum_mul_extend hf (fun k => poleVec ψ k) w
    simp only [dotProduct]; rw [this]; simpa [dotProduct, poleVec] using hw
  have hq := h w' hp
  have hin : ∀ k, (gram x ψ *ᵥ w') k = ∑ j, gram x ψ k (f j) * w j := by
    intro k; simp only [mulVec, dotProduct]; exact sum_mul_extend hf (fun l => gram x ψ k l) w
  have hout : w' ⬝ᵥ (gram x ψ *ᵥ w') = ∑ i, (gram x ψ *ᵥ w') (f i) * w i := by
    simp only [dotProduct]
    rw [← sum_mul_extend hf (fun k => (gram x ψ *ᵥ w') k) w]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hout] at hq
  simp only [hin] at hq
  have : w ⬝ᵥ (gram x (fun i => ψ (f i)) *ᵥ w) = ∑ i, (∑ j, gram x ψ (f i) (f j) * w j) * w i := by
    simp only [dotProduct, mulVec]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  rw [this]; exact hq

/-- The cube cell of size `2^m` of a family `φ : ℕ → ℝ → ℝ`: its first `2^m` windows, indexed by binary digits. -/
def cell (φ : ℕ → ℝ → ℝ) (m : ℕ) : Cube m → ℝ → ℝ := fun a => φ (finFunctionFinEquiv a : ℕ)

/-- Certified dyadic cells give photon-free positivity of every truncation of the family. -/
theorem pfMat_trunc_of_cells {x : ℝ} (φ : ℕ → ℝ → ℝ) (hcell : ∀ m, PFMat x (cell φ m)) (N : ℕ) :
    PFMat x (fun i : Fin N => φ i) := by
  let f : Fin N → Cube N := fun i => finFunctionFinEquiv.symm ⟨i, lt_of_lt_of_le i.isLt Nat.lt_two_pow_self.le⟩
  have hf : Function.Injective f := by
    intro i j h
    have := congrArg (fun a => (finFunctionFinEquiv a : ℕ)) h
    simp only [f, Equiv.apply_symm_apply] at this
    exact Fin.ext this
  have h := pfMat_comp_injective hf (hcell N)
  have hc : (fun i : Fin N => cell φ N (f i)) = fun i : Fin N => φ i := by
    funext i; simp [cell, f]
  rwa [hc] at h

/-- **The code-basis certificate on the Galerkin door.** A family of level-`(n + 1)` windows whose dyadic cube
cells are each photon-free positive (certified by `pfMat_of_codeDominant` or `pfMat_of_codeLDL`), dense in the sense of
`RH.ConnectWeil.widenCore_of_galerkin_all`, gives the widening step at `n`. -/
theorem widenCore_of_code_cells {n : ℕ} (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, IsWindow ((n : ℝ) + 1) (φ k))
    (hcell : ∀ m, PFMat (n : ℝ) (cell φ m))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => φ i) (v k)) = 0) ∧
        Filter.Tendsto (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => φ i) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    WidenCore n :=
  widenCore_of_galerkin_all φ hφ (pfMat_trunc_of_cells φ hcell) hdense

/-- **RH from certified dyadic cells at every level `n ≥ 2`**, through `RH.Stitch.riemannHypothesis_of_widen_core`. -/
theorem riemannHypothesis_of_code_cells (φ : ℕ → ℕ → ℝ → ℝ)
    (hφ : ∀ n : ℕ, 2 ≤ n → ∀ k, IsWindow ((n : ℝ) + 1) (φ n k))
    (hcell : ∀ n : ℕ, 2 ≤ n → ∀ m, PFMat (n : ℝ) (cell (φ n) m))
    (hdense : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => φ n i) (v k)) = 0) ∧
        Filter.Tendsto (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => φ n i) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ =>
    widenCore_of_code_cells (φ n) (hφ n hn) (hcell n hn) (hdense n hn)

/-- **RH from certified dyadic cells above level 3**, in the live path's shape: at every `n ≥ 3`, given positivity at
level `n`; level 3 is supplied by `RH.Stitch.TransferStep.widen_core_of_ge_three`. -/
theorem riemannHypothesis_of_code_cells_ge_three (φ : ℕ → ℕ → ℝ → ℝ)
    (hφ : ∀ n : ℕ, 3 ≤ n → ∀ k, IsWindow ((n : ℝ) + 1) (φ n k))
    (hcell : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → ∀ m, PFMat (n : ℝ) (cell (φ n) m))
    (hdense : ∀ n : ℕ, 3 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => φ n i) (v k)) = 0) ∧
        Filter.Tendsto (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => φ n i) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core
    (RH.Stitch.TransferStep.widen_core_of_ge_three fun n hn hP =>
      widenCore_of_code_cells (φ n) (hφ n hn) (hcell n hn hP) (hdense n hn))

end RH.CodeHodge

#print axioms RH.CodeHodge.quad_nonneg_of_dominant
#print axioms RH.CodeHodge.codeMat_mul_self
#print axioms RH.CodeHodge.quad_nonneg_of_codeBasis
#print axioms RH.CodeHodge.pfMat_of_codeDominant
#print axioms RH.CodeHodge.pfMat_of_codeLDL
#print axioms RH.CodeHodge.pfMat_comp_injective
#print axioms RH.CodeHodge.pfMat_trunc_of_cells
#print axioms RH.CodeHodge.widenCore_of_code_cells
#print axioms RH.CodeHodge.riemannHypothesis_of_code_cells
#print axioms RH.CodeHodge.riemannHypothesis_of_code_cells_ge_three
