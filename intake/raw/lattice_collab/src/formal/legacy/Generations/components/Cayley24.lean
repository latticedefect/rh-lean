import Mathlib

open Complex
open scoped ComplexConjugate

namespace Generations

/-!
# The Cayley form of twenty-four (2026-10-29 (63))

`K = ℚ(ζ₂₄)`, `K_∞ = ℝ ⊗ K = ℂ⁴` through the four places `σ_j`, `j = 1, 5, 7, 11` (the CM type of residues below 12).
On `ℂ⁴` the place-wise complex structure gives the Kähler form `ω(u, v) = Σ Im(ū_j v_j)` (`kahler`) and, with the places in
order, the holomorphic volume `Ω = det` (`holVol`); the Cayley 4-form is `Φ = ½ω² + Re Ω` (`cayley`) [prior art, one line:
`SU(4) ⊂ Spin(7)`, Joyce]. It is the octonion 4-form; with the unit `1` it gives the octonion product.

**Galois.** `σ_j(g_k α) = σ_{kj}(α)`: for `k = 5, 7, 11` the Galois element permutes the places by
the double transpositions `gal5, gal7, gal11` (`gal_places_24`), which are even (`gal_signs_24`); `k = 13, …, 23` add
complex conjugation (`gal_conj_places_24`).
* `kahler_perm`, `holVol_perm`, `cayley_perm`: `Φ` is invariant under even permutations of the places;
  `kahler_conj`, `holVol_conj`, `cayley_conj`: and under conjugation. Hence `cayley_galois_24`: **the Galois group of
  `ℚ(ζ₂₄)` preserves its Cayley form**, so it acts by octonion automorphisms.
* `cayley_not_invariant_16`: for `ℚ(ζ₁₆)` with the Galois-stable CM type `⟨3⟩ = {1, 3, 9, 11}`, multiplication by 3 is the
  4-cycle (`gal3_places_16`), odd, and flips `Re Ω`: the Cayley form is not Galois-invariant.
* `involutions_degree8`: `(ℤ/24)^×` consists of 8 involutions; for `n = 15, 16, 20, 30` only 4, and `−1` is among them.
  A Galois-invariant Cayley form needs a Galois-stable CM type acting on its own places by even permutations, i.e. an
  index-2 subgroup of involutions avoiding `−1`: only `24`. [Exhaustive exact check over all CM types of all five fields:
  `vision-V102-signrule/galois_check.py`: 8 invariant forms for `n = 24` (one per imaginary quadratic subfield, with
  its conjugate), none for 15, 16, 20, 30.]

**The octet basis** (`octVec`): `σ_j(√d)/√|d|` for `d = 1, 2, 3, 6, −1, −2, −3, −6` (the characters `χ_d` at `j`, times
`i` for `d < 0`; `places_sqrt2`, `places_sqrt3` in `Lock24.lean`).
* `octVec_gal5`, `octVec_gal7`, `octVec_conj`: each is a Galois eigenvector, eigenvalue the octet character
  (`charTab`); `cayley_scale`; `cayley_grading`: `Φ(1, √a, √b, √c) = 0` unless `abc` is a square (a Fano line).
* `cayley_lines`: on the seven lines `Φ(f₁, f_a, f_b, f_c) = 16·F(a, b)` with `F` the sign rule `octSign`
  (`SignRule.lean`). So the Galois-invariant Cayley form of `ℚ(ζ₂₄)` *is* the arithmetic sign rule.
-/

/-- The Kähler form of `ℂ⁴`. -/
def kahler (u v : Fin 4 → ℂ) : ℝ := ∑ j, (conj (u j) * v j).im

/-- The holomorphic volume (places in order). -/
def holVol (u v w x : Fin 4 → ℂ) : ℂ := (Matrix.of ![u, v, w, x]).det

/-- The Cayley 4-form `Φ = ½ω² + Re Ω`. -/
def cayley (u v w x : Fin 4 → ℂ) : ℝ :=
  kahler u v * kahler w x - kahler u w * kahler v x + kahler u x * kahler v w + (holVol u v w x).re

theorem kahler_perm (σ : Equiv.Perm (Fin 4)) (u v : Fin 4 → ℂ) : kahler (u ∘ σ) (v ∘ σ) = kahler u v := by
  simp only [kahler, Function.comp_apply]
  exact Equiv.sum_comp σ (fun j => (conj (u j) * v j).im)

theorem holVol_perm (σ : Equiv.Perm (Fin 4)) (u v w x : Fin 4 → ℂ) :
    holVol (u ∘ σ) (v ∘ σ) (w ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * holVol u v w x := by
  have e : Matrix.of ![u ∘ σ, v ∘ σ, w ∘ σ, x ∘ σ] = (Matrix.of ![u, v, w, x]).submatrix id σ := by
    ext i j; fin_cases i <;> rfl
  rw [holVol, e, Matrix.det_permute']; rfl

theorem cayley_perm (σ : Equiv.Perm (Fin 4)) (hσ : Equiv.Perm.sign σ = 1) (u v w x : Fin 4 → ℂ) :
    cayley (u ∘ σ) (v ∘ σ) (w ∘ σ) (x ∘ σ) = cayley u v w x := by
  simp only [cayley, kahler_perm, holVol_perm, hσ]; simp

theorem kahler_conj (u v : Fin 4 → ℂ) : kahler (fun j => conj (u j)) (fun j => conj (v j)) = -kahler u v := by
  simp only [kahler, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.conj_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem holVol_conj (u v w x : Fin 4 → ℂ) :
    holVol (fun j => conj (u j)) (fun j => conj (v j)) (fun j => conj (w j)) (fun j => conj (x j)) =
      conj (holVol u v w x) := by
  have e : Matrix.of ![fun j => conj (u j), fun j => conj (v j), fun j => conj (w j), fun j => conj (x j)] =
      (starRingEnd ℂ).mapMatrix (Matrix.of ![u, v, w, x]) := by
    ext i j; fin_cases i <;> rfl
  rw [holVol, holVol, e, ← RingHom.map_det]

theorem cayley_conj (u v w x : Fin 4 → ℂ) :
    cayley (fun j => conj (u j)) (fun j => conj (v j)) (fun j => conj (w j)) (fun j => conj (x j)) =
      cayley u v w x := by
  simp only [cayley, kahler_conj, holVol_conj, Complex.conj_re]; ring

/-- The places of `ℚ(ζ₂₄)` (the CM type of residues below 12). -/
def place24 : Fin 4 → ℕ := ![1, 5, 7, 11]

def gal5 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def gal7 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def gal11 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

/-- `g_k` sends the place `j` to the place `kj` (mod 24): the permutations `gal5, gal7, gal11`. -/
theorem gal_places_24 : (∀ j, place24 (gal5 j) = 5 * place24 j % 24) ∧ (∀ j, place24 (gal7 j) = 7 * place24 j % 24) ∧
    (∀ j, place24 (gal11 j) = 11 * place24 j % 24) := by decide

/-- `k = 24 − k'` for `k' = 1, 5, 7, 11`: `kj ≡ −k'j`, the conjugate of the place `k'j`. -/
theorem gal_conj_places_24 : (∀ j, 23 * place24 j % 24 = 24 - place24 j) ∧
    (∀ j, 19 * place24 j % 24 = 24 - place24 (gal5 j)) ∧ (∀ j, 17 * place24 j % 24 = 24 - place24 (gal7 j)) ∧
    (∀ j, 13 * place24 j % 24 = 24 - place24 (gal11 j)) := by decide

theorem gal_signs_24 : Equiv.Perm.sign gal5 = 1 ∧ Equiv.Perm.sign gal7 = 1 ∧ Equiv.Perm.sign gal11 = 1 := by decide

/-- The Galois group of `ℚ(ζ₂₄)` preserves the Cayley form of `K_∞`. -/
theorem cayley_galois_24 (u v w x : Fin 4 → ℂ) :
    cayley (u ∘ gal5) (v ∘ gal5) (w ∘ gal5) (x ∘ gal5) = cayley u v w x ∧
    cayley (u ∘ gal7) (v ∘ gal7) (w ∘ gal7) (x ∘ gal7) = cayley u v w x ∧
    cayley (u ∘ gal11) (v ∘ gal11) (w ∘ gal11) (x ∘ gal11) = cayley u v w x ∧
    cayley (fun j => conj (u j)) (fun j => conj (v j)) (fun j => conj (w j)) (fun j => conj (x j)) =
      cayley u v w x :=
  ⟨cayley_perm _ gal_signs_24.1 u v w x, cayley_perm _ gal_signs_24.2.1 u v w x,
    cayley_perm _ gal_signs_24.2.2 u v w x, cayley_conj u v w x⟩

/-- The places of `ℚ(ζ₁₆)` for the Galois-stable CM type `⟨3⟩`. -/
def place16 : Fin 4 → ℕ := ![1, 3, 9, 11]

theorem gal3_places_16 : ∀ j, place16 (finRotate 4 j) = 3 * place16 j % 16 := by decide

/-- For `ℚ(ζ₁₆)` the Galois element `3` is the 4-cycle, odd: the Cayley form is not invariant. -/
theorem cayley_not_invariant_16 :
    cayley (Pi.single 0 1 ∘ finRotate 4) (Pi.single 1 1 ∘ finRotate 4) (Pi.single 2 1 ∘ finRotate 4)
      (Pi.single 3 1 ∘ finRotate 4) ≠ cayley (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1) := by
  have hs : Equiv.Perm.sign (finRotate 4) = -1 := by decide
  have hk : ∀ i j : Fin 4, kahler (Pi.single i 1) (Pi.single j 1) = 0 := by
    intro i j; simp only [kahler]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have hd : holVol (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1) = 1 := by
    have : Matrix.of ![(Pi.single 0 1 : Fin 4 → ℂ), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [holVol, this, Matrix.det_one]
  simp only [cayley, kahler_perm, holVol_perm, hs, hk, hd]
  norm_num

/-- Involutions in `(ℤ/n)^×` for the cyclotomic fields of degree 8. -/
theorem involutions_degree8 :
    ((Finset.range 24).filter (fun k => Nat.Coprime k 24 ∧ k ^ 2 % 24 = 1)).card = 8 ∧
    ((Finset.range 15).filter (fun k => Nat.Coprime k 15 ∧ k ^ 2 % 15 = 1)) = {1, 4, 11, 14} ∧
    ((Finset.range 16).filter (fun k => Nat.Coprime k 16 ∧ k ^ 2 % 16 = 1)) = {1, 7, 9, 15} ∧
    ((Finset.range 20).filter (fun k => Nat.Coprime k 20 ∧ k ^ 2 % 20 = 1)) = {1, 9, 11, 19} ∧
    ((Finset.range 30).filter (fun k => Nat.Coprime k 30 ∧ k ^ 2 % 30 = 1)) = {1, 11, 19, 29} := by decide

/-- The octet basis of `K_∞` in the place coordinates (order `1, √2, √3, √6, √−1, √−2, √−3, √−6`, normalized). -/
def octVec : Fin 8 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, -1, -1],
    ![I, I, -I, -I], ![I, -I, -I, I], ![I, -I, I, -I], ![I, I, I, I]]

theorem octVec_gal5 (d : Fin 8) : octVec d ∘ gal5 = fun j => (charTab 3 d : ℂ) * octVec d j := by
  fin_cases d <;> funext j <;> fin_cases j <;> simp [octVec, gal5, charTab, Equiv.swap_apply_def]

theorem octVec_gal7 (d : Fin 8) : octVec d ∘ gal7 = fun j => (charTab 6 d : ℂ) * octVec d j := by
  fin_cases d <;> funext j <;> fin_cases j <;> simp [octVec, gal7, charTab, Equiv.swap_apply_def]

theorem octVec_conj (d : Fin 8) : (fun j => conj (octVec d j)) = fun j => (charTab 4 d : ℂ) * octVec d j := by
  fin_cases d <;> funext j <;> fin_cases j <;> simp [octVec, charTab]

theorem kahler_scale (p q : ℝ) (u v : Fin 4 → ℂ) :
    kahler (fun j => (p : ℂ) * u j) (fun j => (q : ℂ) * v j) = p * q * kahler u v := by
  simp only [kahler, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show conj ((p : ℂ) * u j) * ((q : ℂ) * v j) = ((p * q : ℝ) : ℂ) * (conj (u j) * v j) by
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring, Complex.im_ofReal_mul]

theorem holVol_scale (p q r s : ℝ) (u v w x : Fin 4 → ℂ) :
    holVol (fun j => (p : ℂ) * u j) (fun j => (q : ℂ) * v j) (fun j => (r : ℂ) * w j) (fun j => (s : ℂ) * x j) =
      ((p * q * r * s : ℝ) : ℂ) * holVol u v w x := by
  have e : Matrix.of ![fun j => (p : ℂ) * u j, fun j => (q : ℂ) * v j, fun j => (r : ℂ) * w j,
      fun j => (s : ℂ) * x j] = Matrix.diagonal ![(p : ℂ), q, r, s] * Matrix.of ![u, v, w, x] := by
    ext i j; fin_cases i <;> simp [Matrix.diagonal_mul]
  rw [holVol, holVol, e, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

theorem cayley_scale (p q r s : ℝ) (u v w x : Fin 4 → ℂ) :
    cayley (fun j => (p : ℂ) * u j) (fun j => (q : ℂ) * v j) (fun j => (r : ℂ) * w j) (fun j => (s : ℂ) * x j) =
      p * q * r * s * cayley u v w x := by
  simp only [cayley, kahler_scale, holVol_scale, Complex.re_ofReal_mul]; ring

/-- A non-line triple has a Galois generator with odd character product. -/
theorem nonline_witness : ∀ a b c : Fin 8, octIdx a + octIdx b + octIdx c ≠ 0 →
    charTab 3 a * charTab 3 b * charTab 3 c = -1 ∨ charTab 6 a * charTab 6 b * charTab 6 c = -1 ∨
      charTab 4 a * charTab 4 b * charTab 4 c = -1 := by decide

/-- `Φ(1, √a, √b, √c) = 0` off the Fano lines of the octet: the Cayley form is graded by the octet (because Galois
preserves it and acts on `√d` by the octet characters). -/
theorem cayley_grading (a b c : Fin 8) (h : octIdx a + octIdx b + octIdx c ≠ 0) :
    cayley (octVec 0) (octVec a) (octVec b) (octVec c) = 0 := by
  have h0 : ∀ r, charTab r 0 = 1 := by decide
  have k5 : cayley (octVec 0) (octVec a) (octVec b) (octVec c) =
      ((charTab 3 a : ℝ) * charTab 3 b * charTab 3 c) * cayley (octVec 0) (octVec a) (octVec b) (octVec c) := by
    have := cayley_perm gal5 gal_signs_24.1 (octVec 0) (octVec a) (octVec b) (octVec c)
    rw [octVec_gal5, octVec_gal5, octVec_gal5, octVec_gal5] at this
    have e := cayley_scale (charTab 3 0) (charTab 3 a) (charTab 3 b) (charTab 3 c) (octVec 0) (octVec a)
      (octVec b) (octVec c)
    push_cast at e this
    rw [e, h0] at this; push_cast at this; linarith
  have k7 : cayley (octVec 0) (octVec a) (octVec b) (octVec c) =
      ((charTab 6 a : ℝ) * charTab 6 b * charTab 6 c) * cayley (octVec 0) (octVec a) (octVec b) (octVec c) := by
    have := cayley_perm gal7 gal_signs_24.2.1 (octVec 0) (octVec a) (octVec b) (octVec c)
    rw [octVec_gal7, octVec_gal7, octVec_gal7, octVec_gal7] at this
    have e := cayley_scale (charTab 6 0) (charTab 6 a) (charTab 6 b) (charTab 6 c) (octVec 0) (octVec a)
      (octVec b) (octVec c)
    push_cast at e this
    rw [e, h0] at this; push_cast at this; linarith
  have kc : cayley (octVec 0) (octVec a) (octVec b) (octVec c) =
      ((charTab 4 a : ℝ) * charTab 4 b * charTab 4 c) * cayley (octVec 0) (octVec a) (octVec b) (octVec c) := by
    have := cayley_conj (octVec 0) (octVec a) (octVec b) (octVec c)
    rw [octVec_conj, octVec_conj, octVec_conj, octVec_conj] at this
    have e := cayley_scale (charTab 4 0) (charTab 4 a) (charTab 4 b) (charTab 4 c) (octVec 0) (octVec a)
      (octVec b) (octVec c)
    push_cast at e this
    rw [e, h0] at this; push_cast at this; linarith
  rcases nonline_witness a b c h with w | w | w
  · have w' : (charTab 3 a : ℝ) * charTab 3 b * charTab 3 c = -1 := by exact_mod_cast w
    rw [w'] at k5; linarith
  · have w' : (charTab 6 a : ℝ) * charTab 6 b * charTab 6 c = -1 := by exact_mod_cast w
    rw [w'] at k7; linarith
  · have w' : (charTab 4 a : ℝ) * charTab 4 b * charTab 4 c = -1 := by exact_mod_cast w
    rw [w'] at kc; linarith

/-- On the seven Fano lines the Galois-invariant Cayley form of `ℚ(ζ₂₄)` is the arithmetic sign rule:
`Φ(f₁, f_a, f_b, f_c) = 16·F(a, b)`. -/
theorem cayley_lines :
    cayley (octVec 0) (octVec 1) (octVec 2) (octVec 3) = 16 * octSign (octIdx 1) (octIdx 2) ∧
    cayley (octVec 0) (octVec 1) (octVec 4) (octVec 5) = 16 * octSign (octIdx 1) (octIdx 4) ∧
    cayley (octVec 0) (octVec 1) (octVec 6) (octVec 7) = 16 * octSign (octIdx 1) (octIdx 6) ∧
    cayley (octVec 0) (octVec 2) (octVec 4) (octVec 6) = 16 * octSign (octIdx 2) (octIdx 4) ∧
    cayley (octVec 0) (octVec 2) (octVec 5) (octVec 7) = 16 * octSign (octIdx 2) (octIdx 5) ∧
    cayley (octVec 0) (octVec 3) (octVec 4) (octVec 7) = 16 * octSign (octIdx 3) (octIdx 4) ∧
    cayley (octVec 0) (octVec 3) (octVec 5) (octVec 6) = 16 * octSign (octIdx 3) (octIdx 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show octSign (octIdx 1) (octIdx 2) = -1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [show octSign (octIdx 1) (octIdx 4) = -1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [show octSign (octIdx 1) (octIdx 6) = 1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [show octSign (octIdx 2) (octIdx 4) = 1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [show octSign (octIdx 2) (octIdx 5) = 1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [show octSign (octIdx 3) (octIdx 4) = 1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [show octSign (octIdx 3) (octIdx 5) = -1 by decide]
    simp [cayley, kahler, holVol, octVec, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num

end Generations
