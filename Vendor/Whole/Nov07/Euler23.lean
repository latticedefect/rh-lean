-- VENDORED from intake/raw/plans_2026-11-07/fold_rungs/Euler23.lean@ed83e6a3 (whole file, sealed as it is; source sha256 fe63ef045088e59a4f67f5a9816d556ef553d3e87ffc058134ae6860fa3d53a0): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Definitions.Def_RH_MaximalLam1

/-!
# The golden L-function at 23, read off the class group of `ℚ(√−23)`

At `p = 23` the three supersingular vertices have maximal orders `Lam1 5` (`j = 1728`), `O19` (`j = 19`) and `Lam0 7`
(`j = 0`). Their reduced norms are quaternary forms, and the first two split into binary forms of discriminant `−23`:

* `nrd` on `Lam1 5` is `P(a, c) + P(b, d)` with `P = x² + xy + 6y²` (`nrd_Lam1_five`);
* `nrd` on `O19 = ℤ⟨1, (1 + j)/2, (i + 5k)/4, 2k⟩` is `P(a, b) + (36c² + 115cd + 92d²)`, and the unimodular change
  `(c, d) = (−3x − 5y, 2x + 3y)` takes the second block to `C = 2x² − xy + 3y²` (`nrd_O19`, `O19_block_reduce`).

So `θ(Lam1 5) = θ_P²` and `θ(O19) = θ_P θ_C`, with `P` and `C` the principal and non-principal classes of `ℚ(√−23)`.

The golden newform of level 23 is `f = Σ aₙ qⁿ` with `4f = (θ_P² − θ_C²) + λ (θ_P − θ_C)²`, `λ² + λ − 1 = 0`.
Since `θ_P − θ_C = 2 η(z) η(23z)`, its `λ`-part is `η(z)² η(23z)²`. Here `aₙ = xₙ + yₙ λ` is computed from the binary
counts `r_P`, `r_C` (box counts, proved complete for norms `≤ 100`), and for `n ≤ 100`:

* `a₁ = 1`, `a₂ = λ` (the golden eigenvalue of `B₂(23)`), `a₂₃ = 1`;
* **the Euler product:** `a_{mn} = a_m a_n` for coprime `m, n` (`golden_multiplicative`), and
  `a_{q^e} = a_q a_{q^{e−1}} − q a_{q^{e−2}}` at primes `q ≠ 23` (`golden_hecke`);
* **Ramanujan:** for every prime `q ≤ 100`, `q ≠ 23`, both real embeddings satisfy `a_q² ≤ 4q` (`golden_ramanujan`).
  This is the statement that each Euler factor `1 − a_q X + q X²` has its roots on `|X| = 1/√q`.

Classically (Eichler, Shimura, Deligne; not in Lean): these hold for all `n`, `f` is the newform `23.2.a.a`, and the
golden weight-`3/2` coefficients `c(D)` of the Gross lattices compress the central values `L(f, χ₋D, ½)`.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra RH.Thesis.Ricci.CMOrders

namespace RH.Euler23

/-- The principal form of discriminant `−23`. -/
def P (x y : ℤ) : ℤ := x ^ 2 + x * y + 6 * y ^ 2

/-- The non-principal form of discriminant `−23`. -/
def C (x y : ℤ) : ℤ := 2 * x ^ 2 - x * y + 3 * y ^ 2

/-! ## The norm forms of the orders -/

/-- **The norm form of `Lam1 5` is `P ⊕ P`:** `nrd(a + bi + c(1 + j)/2 + d(i + k)/2) = P(a, c) + P(b, d)`.
Proof path: the theta series of the `j = 1728` vertex at 23 is `θ_P²`. -/
theorem nrd_Lam1_five (a b c d : ℤ) :
    RH.MaximalLam1.nrd 5 (a • f0 5 + b • f1 5 + c • f2 5 + d • f3 5) = ((P a c + P b d : ℤ) : ℚ) := by
  simp [RH.MaximalLam1.nrd, f0, f1, f2, f3, P]
  ring

/-- **The norm form of `O19`:** `nrd(a + b(1 + j)/2 + c(i + 5k)/4 + 2dk) = P(a, b) + 36c² + 115cd + 92d²`.
Proof path: the theta series of the `j = 19` vertex at 23. -/
theorem nrd_O19 (a b c d : ℤ) :
    RH.MaximalLam1.nrd 5 (⟨a + b / 2, c / 4, b / 2, 5 * c / 4 + 2 * d⟩ : BB 5) =
      ((P a b + (36 * c ^ 2 + 115 * c * d + 92 * d ^ 2) : ℤ) : ℚ) := by
  simp [RH.MaximalLam1.nrd, P]
  ring

/-- **The second block of `O19` is `C`:** under `(c, d) = (−3x − 5y, 2x + 3y)` (determinant `1`),
`36c² + 115cd + 92d² = C(x, y)`. So `θ(O19) = θ_P θ_C`.
Proof path: the `j = 19` vertex carries the non-principal class. -/
theorem O19_block_reduce (x y : ℤ) :
    36 * (-3 * x - 5 * y) ^ 2 + 115 * (-3 * x - 5 * y) * (2 * x + 3 * y) + 92 * (2 * x + 3 * y) ^ 2 = C x y ∧
      (!![-3, -5; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  refine ⟨by unfold C; ring, by simp [Matrix.det_fin_two]⟩

/-! ## Binary counts -/

/-- The number of `(x, y)` in `[−R₁, R₁] × [−R₂, R₂]` with `Q = n`. -/
def boxCount2 (Q : ℤ → ℤ → ℤ) (R₁ R₂ : ℕ) (n : ℤ) : ℕ :=
  ((Finset.range (2 * R₁ + 1) ×ˢ Finset.range (2 * R₂ + 1)).filter
    (fun v => Q ((v.1 : ℤ) - R₁) ((v.2 : ℤ) - R₂) = n)).card

/-- `r_P(n)`, `r_C(n)`: representation numbers of `P` and `C` (box counts). -/
def rP (n : ℤ) : ℕ := boxCount2 P 12 4 n
def rC (n : ℤ) : ℕ := boxCount2 C 8 5 n

theorem abs_le_of_sq_le {x n : ℤ} (h : x ^ 2 ≤ (n + 1) ^ 2 - 1) (hn : 0 ≤ n) : -n ≤ x ∧ x ≤ n := by
  constructor <;> nlinarith [sq_nonneg (x + n + 1), sq_nonneg (x - n - 1)]

/-- **The boxes contain every vector of norm at most 100**, so `rP`, `rC` are the full representation numbers there.
Proof path: the coefficient tables below are exact. -/
theorem boxes_complete :
    (∀ x y : ℤ, P x y ≤ 100 → (-12 ≤ x ∧ x ≤ 12) ∧ (-4 ≤ y ∧ y ≤ 4)) ∧
      (∀ x y : ℤ, C x y ≤ 100 → (-8 ≤ x ∧ x ≤ 8) ∧ (-5 ≤ y ∧ y ≤ 5)) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · unfold P at h
    have hy := abs_le_of_sq_le (x := y) (n := 4) (by nlinarith [sq_nonneg (2 * x + y)]) (by norm_num)
    have hxy := abs_le_of_sq_le (x := 2 * x + y) (n := 20) (by nlinarith [sq_nonneg y]) (by norm_num)
    exact ⟨⟨by omega, by omega⟩, hy⟩
  · unfold C at h
    have hy := abs_le_of_sq_le (x := y) (n := 5) (by nlinarith [sq_nonneg (4 * x - y)]) (by norm_num)
    have hxy := abs_le_of_sq_le (x := 4 * x - y) (n := 28) (by nlinarith [sq_nonneg y]) (by norm_num)
    exact ⟨⟨by omega, by omega⟩, hy⟩

/-- The table of `r_P(n)`, `n = 0, …, 100`. -/
def rPL : List ℤ :=
    [1, 2, 0, 0, 2, 0, 4, 0, 4, 2, 0, 0, 4, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 2, 4, 2, 4, 4, 0, 0, 0, 0, 4, 0, 0, 0, 6,
    0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 4, 0, 4, 0, 0, 0, 4, 4, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 0, 0, 8, 0,
    0, 0, 0, 0, 4, 0, 0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 4, 4, 0, 8, 0, 0, 0, 2]

/-- The table of `r_C(n)`, `n = 0, …, 100`. -/
def rCL : List ℤ :=
    [1, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 4, 2, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 6, 0, 2, 2, 0, 2, 0, 2, 4, 0, 0, 0, 6,
    0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 6, 0, 2, 0, 4, 0, 6, 0, 0, 0, 2, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 2, 0, 2, 8, 2,
    0, 2, 0, 0, 6, 0, 0, 4, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 8, 0, 2, 0, 2]

/-- **The `r_P` table.** -/
theorem rP_table : (List.range 101).map (fun n => (rP n : ℤ)) = rPL := by decide +kernel

/-- **The `r_C` table.** -/
theorem rC_table : (List.range 101).map (fun n => (rC n : ℤ)) = rCL := by decide +kernel

/-! ## The golden newform -/

/-- The `n`-th coefficient of the product of two truncated `q`-series. -/
def conv (l m : List ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), l.getD k 0 * m.getD (n - k) 0

/-- The golden coefficients `aₙ = xₙ + yₙ λ`, `n ≤ 100`, from `4f = (θ_P² − θ_C²) + λ (θ_P − θ_C)²`. -/
def goldenList : List (ℤ × ℤ) :=
  (List.range 101).map (fun n =>
    ((conv rPL rPL n - conv rCL rCL n) / 4, (conv rPL rPL n - 2 * conv rPL rCL n + conv rCL rCL n) / 4))

/-- The table of golden coefficients `(xₙ, yₙ)`, `aₙ = xₙ + yₙ λ`. -/
def goldenLit : List (ℤ × ℤ) :=
    [(0, 0), (1, 0), (0, 1), (-1, -2), (-1, -1), (0, 2), (-2, 1), (2, 2), (-1, -2), (2, 0), (2, -2), (-4, -2), (3,
    1), (3, 0), (2, 0), (-4, 2), (0, 3), (2, -2), (0, 2), (-2, 0), (-2, 0), (-6, -2), (-2, -2), (1, 0), (5, 0),
    (-1, -4), (0, 3), (1, 2), (-4, -2), (-3, 0), (2, -6), (3, 6), (5, 1), (8, 6), (-2, 4), (4, 0), (-2, -2), (0,
    -2), (0, -2), (-3, -6), (-4, 2), (-1, -4), (-2, -4), (0, 0), (6, 4), (0, 4), (0, 1), (-1, -2), (-6, 3), (1, 4),
    (-4, 3), (2, -6), (-3, -3), (-2, 4), (2, -1), (-4, -4), (-6, -2), (2, 4), (0, -3), (4, 4), (2, 4), (-2, -8),
    (6, -3), (4, 4), (1, -2), (0, 6), (6, 2), (-4, 2), (0, -2), (-1, -2), (0, 4), (11, 2), (-2, -4), (9, -4), (-2,
    2), (9, -2), (2, 2), (-12, -8), (-6, 3), (-6, -8), (6, -6), (-11, 0), (-4, 3), (-10, 2), (8, 6), (-4, 8), (0,
    0), (3, 6), (8, 6), (-8, -4), (4, -4), (6, 6), (-1, -1), (-15, 0), (-2, 1), (0, -4), (-7, -9), (14, 6), (4,
    -3), (-8, -4), (5, 1)]

/-- **The golden coefficients**, with the divisions by `4` exact.
Proof path: the golden L-function's Dirichlet coefficients as class-group lattice counts. -/
theorem golden_table :
    goldenList = goldenLit ∧ ∀ n ∈ Finset.range 101, 4 ∣ conv rPL rPL n - conv rCL rCL n ∧
      4 ∣ conv rPL rPL n - 2 * conv rPL rCL n + conv rCL rCL n := by
  decide +kernel

/-- Multiplication in `ℤ[λ]`, `λ² = 1 − λ`, on coordinates `x + yλ`. -/
def mulG (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

/-- `aₙ`, read from the table. -/
def a (n : ℕ) : ℤ × ℤ := goldenLit.getD n (0, 0)

/-- **`a₁ = 1`, `a₂ = λ`, `a₂₃ = 1`.**
Proof path: the golden newform is normalised and its `T₂` eigenvalue is the golden eigenvalue of `B₂(23)`. -/
theorem golden_first : a 1 = (1, 0) ∧ a 2 = (0, 1) ∧ a 23 = (1, 0) := by decide

/-- **The Euler product, multiplicativity:** `a_{mn} = a_m a_n` for coprime `m, n ≥ 1` with `mn ≤ 100`.
Proof path: the compressed lattice data is the coefficient sequence of an Euler product. -/
theorem golden_multiplicative :
    ∀ m ∈ Finset.range 101, ∀ n ∈ Finset.range 101, 1 ≤ m → 1 ≤ n → m * n ≤ 100 → Nat.Coprime m n →
      a (m * n) = mulG (a m) (a n) := by
  decide +kernel

/-- **The Euler product, prime powers:** `a_{q^e} = a_q a_{q^{e−1}} − q a_{q^{e−2}}` for primes `q ≠ 23`, `q^e ≤ 100`.
Proof path: each Euler factor is `(1 − a_q q^{−s} + q^{1−2s})^{−1}`. -/
theorem golden_hecke :
    ∀ q ∈ Finset.range 101, ∀ e ∈ Finset.range 8, q.Prime → q ≠ 23 → 2 ≤ e → q ^ e ≤ 100 →
      a (q ^ e) = ((mulG (a q) (a (q ^ (e - 1)))).1 - q * (a (q ^ (e - 2))).1,
        (mulG (a q) (a (q ^ (e - 1)))).2 - q * (a (q ^ (e - 2))).2) := by
  decide +kernel

/-- The integer test for `|x + yλ| ≤ 2√q` in both real embeddings: with `A = |2x − y|`, `B = |y|`,
`K = 16q − A² − 5B²`, it is `K ≥ 0 ∧ 20A²B² ≤ K²`. -/
def ramanujanOK (q : ℕ) (v : ℤ × ℤ) : Bool :=
  let A := |2 * v.1 - v.2|
  let B := |v.2|
  let K := 16 * (q : ℤ) - A ^ 2 - 5 * B ^ 2
  decide (0 ≤ K ∧ 20 * A ^ 2 * B ^ 2 ≤ K ^ 2)

/-- The integer test gives the real bound: for `s² = 5` (either `±√5`), `((2x − y + ys)/2)² ≤ 4q`. -/
theorem ramanujan_of_ok {q : ℕ} {v : ℤ × ℤ} (h : ramanujanOK q v = true) (s : ℝ) (hs : s ^ 2 = 5) :
    ((2 * v.1 - v.2 + v.2 * s) / 2 : ℝ) ^ 2 ≤ 4 * q := by
  simp only [ramanujanOK, decide_eq_true_eq] at h
  obtain ⟨hK, hAB⟩ := h
  set u : ℤ := 2 * v.1 - v.2
  set w : ℤ := v.2
  have hK' : (0 : ℝ) ≤ 16 * q - (u : ℝ) ^ 2 - 5 * (w : ℝ) ^ 2 := by
    have : ((0 : ℤ) : ℝ) ≤ ((16 * (q : ℤ) - |u| ^ 2 - 5 * |w| ^ 2 : ℤ) : ℝ) := by exact_mod_cast hK
    push_cast at this; rw [sq_abs, sq_abs] at this; linarith
  have hAB' : (2 * (u : ℝ) * w * s) ^ 2 ≤ (16 * q - (u : ℝ) ^ 2 - 5 * (w : ℝ) ^ 2) ^ 2 := by
    have h1 : ((20 * |u| ^ 2 * |w| ^ 2 : ℤ) : ℝ) ≤ (((16 * (q : ℤ) - |u| ^ 2 - 5 * |w| ^ 2) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hAB
    push_cast at h1; rw [sq_abs, sq_abs] at h1
    have : (2 * (u : ℝ) * w * s) ^ 2 = 20 * (u : ℝ) ^ 2 * (w : ℝ) ^ 2 := by
      have : (2 * (u : ℝ) * w * s) ^ 2 = 4 * (u : ℝ) ^ 2 * (w : ℝ) ^ 2 * s ^ 2 := by ring
      rw [this, hs]; ring
    rw [this]; exact h1
  have habs := abs_le_of_sq_le_sq hAB' hK'
  have hle : 2 * (u : ℝ) * w * s ≤ 16 * q - (u : ℝ) ^ 2 - 5 * (w : ℝ) ^ 2 := le_trans (le_abs_self _) habs
  have hexp : ((2 * v.1 - v.2 + v.2 * s) / 2 : ℝ) ^ 2 = ((u : ℝ) ^ 2 + 2 * u * w * s + w ^ 2 * s ^ 2) / 4 := by
    simp only [u, w]; push_cast; ring
  rw [hexp, hs]
  linarith

/-- **Ramanujan at 23, for every prime `q ≤ 100`:** both real embeddings of `a_q` satisfy `a_q² ≤ 4q`, i.e.
`|a_q| ≤ 2√q`. Equivalently each Euler factor `1 − a_q X + qX²` (`q ≠ 23`) has its roots on `|X| = 1/√q`.
Proof path: the local Riemann hypothesis for the golden L-function, read off the class-group lattices. -/
theorem golden_ramanujan :
    ∀ q ∈ Finset.range 101, q.Prime → ∀ s : ℝ, s ^ 2 = 5 →
      ((2 * (a q).1 - (a q).2 + (a q).2 * s) / 2 : ℝ) ^ 2 ≤ 4 * q := by
  have h : ∀ q ∈ Finset.range 101, q.Prime → ramanujanOK q (a q) = true := by decide +kernel
  intro q hq hp s hs
  exact ramanujan_of_ok (h q hq hp) s hs

end RH.Euler23
