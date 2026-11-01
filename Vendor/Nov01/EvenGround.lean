-- VENDORED from intake/raw/plans_2026-11-01/evenground/EvenGround.lean@5ee6789 (whole file; namespace RH.Thesis.EvenGround): the module laid out at Gate A as Plans.Nov01.EvenGround, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit20. Do not edit; regenerate.
import Mathlib

/-!
# A simple, even ground state: the Perron–Frobenius half of Connes's condition (2026-11-01)
Tom: "attack it", "with the FLT work and finite group", "okay do it". Connes's route (Connes–van Suijlekom Theorem 6.1,
then convergence, then Hurwitz) needs the Weil form restricted to a window to have a simple, even ground state. The
archimedean and prime parts of the Weil form have non-positive off-diagonal kernels (`−e^{−|u|/2}/(1 − e^{−2|u|})`, and
`−2Λ(n)/√n` at `u = ±log n`), so in a pointwise basis they form a Z-matrix with the reflection symmetry `w ↦ −w`. For such a
form this file proves: a ground state can be taken non-negative and even (`exists_even_nonneg_ground_vendored`); if the off-diagonal
graph is connected it is strictly positive (`ground_pos_vendored`) and unique up to scale (`ground_simple_vendored`); hence the ground state is
simple and even (`simple_even_ground_vendored`). What remains for the Weil form itself: the rank-one pole term (`+2|M⟩⟨M|` on even,
`−2|S⟩⟨S|` on odd), and the passage from finite truncations. Numerics: receipt `parity_gap` (even₀ < odd₀ < even₁ < odd₁
for x ∈ [1.05, 4.5] in the exploratory run). Finite-dimensional, Mathlib only, pure trio. Intake (not built).
-/

open Matrix BigOperators

namespace RH.Thesis.EvenGround

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem quadForm_abs_le_vendored (A : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (v : n → ℝ) :
    (fun i => |v i|) ⬝ᵥ (A *ᵥ fun i => |v i|) ≤ v ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
  by_cases hij : i = j
  · subst hij
    have h : |v i| * |v i| = v i * v i := abs_mul_abs_self (v i)
    have : |v i| * (A i i * |v i|) = A i i * (|v i| * |v i|) := by ring
    rw [this, h]; ring_nf; exact le_rfl
  · have hA := hoff i j hij
    have hle : v i * v j ≤ |v i| * |v j| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [hle, hA]

theorem quadForm_reflect_vendored (A : Matrix n n ℝ) (σ : Equiv.Perm n) (hA : ∀ i j, A (σ i) (σ j) = A i j) (v : n → ℝ) :
    (v ∘ σ) ⬝ᵥ (A *ᵥ (v ∘ σ)) = v ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, mulVec, Function.comp]
  rw [← Equiv.sum_comp σ (fun i => v i * ∑ j, A i j * v j)]
  apply Finset.sum_congr rfl; intro i _; congr 1
  rw [← Equiv.sum_comp σ (fun j => A (σ i) j * v j)]
  apply Finset.sum_congr rfl; intro j _; rw [hA]

theorem minimiser_orth_vendored (A : Matrix n n ℝ) (hsym : Aᵀ = A) (lam : ℝ)
    (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) {x : n → ℝ}
    (hx : x ⬝ᵥ (A *ᵥ x) = lam * (x ⬝ᵥ x)) (y : n → ℝ) :
    y ⬝ᵥ (A *ᵥ x) = lam * (x ⬝ᵥ y) := by
  have hs : ∀ u w : n → ℝ, u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
    intro u w; rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  set B := y ⬝ᵥ (A *ᵥ x) - lam * (x ⬝ᵥ y) with hBdef
  set q := y ⬝ᵥ (A *ᵥ y) - lam * (y ⬝ᵥ y) with hqdef
  have hq : 0 ≤ q := by have := hmin y; rw [hqdef]; linarith
  have e1 := hs x y
  have e2 : y ⬝ᵥ x = x ⬝ᵥ y := dotProduct_comm _ _
  have key : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * q := by
    intro t
    have h := hmin (x + t • y)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at h
    have expand : (x ⬝ᵥ (A *ᵥ x) + t * (y ⬝ᵥ (A *ᵥ x)) + t * (x ⬝ᵥ (A *ᵥ y) + t * (y ⬝ᵥ (A *ᵥ y))))
        - lam * (x ⬝ᵥ x + t * (y ⬝ᵥ x) + t * (x ⬝ᵥ y + t * (y ⬝ᵥ y))) = 2 * t * B + t ^ 2 * q := by
      rw [hBdef, hqdef, e1, e2, hx]; ring
    linarith
  have hq1 : 0 < q + 1 := by linarith
  have h := key (-B / (q + 1))
  have hrw : 2 * (-B / (q + 1)) * B + (-B / (q + 1)) ^ 2 * q = -(B ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
    field_simp; ring
  rw [hrw] at h
  have h3 : -(B ^ 2 * (q + 2)) / (q + 1) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg B]) (by positivity)
  have h0 : -(B ^ 2 * (q + 2)) / (q + 1) ^ 2 = 0 := le_antisymm h3 h
  rcases div_eq_zero_iff.mp h0 with h4 | h4
  · have : B ^ 2 = 0 := by nlinarith [sq_nonneg B]
    have hB : B = 0 := by simpa using this
    rw [hBdef] at hB; linarith
  · exfalso; have : (q + 1) ^ 2 > 0 := by positivity
    linarith

theorem minimiser_eigen_vendored (A : Matrix n n ℝ) (hsym : Aᵀ = A) (lam : ℝ)
    (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) {x : n → ℝ}
    (hx : x ⬝ᵥ (A *ᵥ x) = lam * (x ⬝ᵥ x)) : A *ᵥ x = lam • x := by
  funext i
  have h := minimiser_orth_vendored A hsym lam hmin hx (Pi.single i 1)
  simp only [single_dotProduct, dotProduct_single, one_mul, mul_one] at h
  simpa [Pi.smul_apply, smul_eq_mul] using h

/-- `|v|` of a minimiser is a minimiser. -/
theorem abs_minimiser_vendored (A : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (lam : ℝ)
    (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) {v : n → ℝ}
    (hv : v ⬝ᵥ (A *ᵥ v) = lam * (v ⬝ᵥ v)) :
    (fun i => |v i|) ⬝ᵥ (A *ᵥ fun i => |v i|) = lam * ((fun i => |v i|) ⬝ᵥ fun i => |v i|) := by
  have hww : ((fun i => |v i|) ⬝ᵥ fun i => |v i|) = v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_congr rfl (fun i _ => abs_mul_abs_self (v i))
  have h1 := quadForm_abs_le_vendored A hoff v
  have h2 := hmin (fun i => |v i|)
  rw [hww] at h2 ⊢; linarith

theorem exists_even_nonneg_ground_vendored (A : Matrix n n ℝ) (hsym : Aᵀ = A)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (σ : Equiv.Perm n) (hσ : ∀ i, σ (σ i) = i)
    (hA : ∀ i j, A (σ i) (σ j) = A i j) (lam : ℝ) (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w))
    {v : n → ℝ} (hv0 : v ≠ 0) (hv : v ⬝ᵥ (A *ᵥ v) = lam * (v ⬝ᵥ v)) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, u (σ i) = u i) ∧ u ⬝ᵥ (A *ᵥ u) = lam * (u ⬝ᵥ u) := by
  set w : n → ℝ := fun i => |v i| with hwdef
  have hw : w ⬝ᵥ (A *ᵥ w) = lam * (w ⬝ᵥ w) := abs_minimiser_vendored A hoff lam hmin hv
  set w' : n → ℝ := w ∘ σ with hw'def
  have hw'w' : w' ⬝ᵥ w' = w ⬝ᵥ w := by
    simp only [hw'def, dotProduct, Function.comp]; exact Equiv.sum_comp σ (fun i => w i * w i)
  have hw' : w' ⬝ᵥ (A *ᵥ w') = lam * (w' ⬝ᵥ w') := by
    rw [hw'def, quadForm_reflect_vendored A σ hA w, ← hw'def, hw'w']; exact hw
  have hs : ∀ a b : n → ℝ, a ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ a) := by
    intro a b; rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  refine ⟨w + w', ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push_neg at hc; exact hv0 (funext hc)
    have := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply, hw'def, hwdef, Function.comp] at this
    have : |v i| = 0 := by linarith [abs_nonneg (v (σ i)), abs_nonneg (v i)]
    exact hi (abs_eq_zero.mp this)
  · intro i; simp only [Pi.add_apply, hw'def, hwdef, Function.comp]; positivity
  · intro i; simp only [Pi.add_apply, hw'def, hwdef, Function.comp, hσ]; ring
  · have o1 := minimiser_orth_vendored A hsym lam hmin hw w'
    have o2 : w ⬝ᵥ (A *ᵥ w') = w' ⬝ᵥ (A *ᵥ w) := hs w w'
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    have c : w' ⬝ᵥ w = w ⬝ᵥ w' := dotProduct_comm _ _
    rw [hw, hw', o2, o1, c]; ring

/-- **Strict positivity (Perron–Frobenius).** -/
theorem ground_pos_vendored (A : Matrix n n ℝ) (hsym : Aᵀ = A) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hirr : ∀ S : Finset n, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, A i j < 0)
    (lam : ℝ) (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w))
    {u : n → ℝ} (hu0 : u ≠ 0) (hnn : ∀ i, 0 ≤ u i) (hu : u ⬝ᵥ (A *ᵥ u) = lam * (u ⬝ᵥ u)) :
    ∀ i, 0 < u i := by
  have heig := minimiser_eigen_vendored A hsym lam hmin hu
  by_contra hc; push_neg at hc
  obtain ⟨i0, hi0⟩ := hc
  set S := Finset.univ.filter (fun i => u i = 0) with hS
  have hSne : S.Nonempty := ⟨i0, by simp [hS]; exact le_antisymm hi0 (hnn i0)⟩
  have hSu : S ≠ Finset.univ := by
    intro h; apply hu0; funext k
    have : k ∈ S := h ▸ Finset.mem_univ k
    simpa [hS] using this
  obtain ⟨i, hiS, j, hjS, hij⟩ := hirr S hSne hSu
  have hui : u i = 0 := by simpa [hS] using hiS
  have huj : 0 < u j := lt_of_le_of_ne (hnn j) (fun h => hjS (by simp [hS, h.symm]))
  have hrow : (A *ᵥ u) i = 0 := by rw [heig]; simp [hui]
  simp only [mulVec, dotProduct] at hrow
  have hterms : ∀ k ∈ Finset.univ, A i k * u k ≤ 0 := by
    intro k _
    by_cases hk : k = i
    · subst hk; simp [hui]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k (Ne.symm hk)) (hnn k)
  have hj : A i j * u j < 0 := mul_neg_of_neg_of_pos hij huj
  have : ∑ k, A i k * u k < 0 := by
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun k => A i k * u k) (g := fun _ => (0:ℝ)) hterms
      ⟨j, Finset.mem_univ j, hj⟩
    simpa using this
  linarith

/-- **Simplicity.** Every minimiser is a multiple of a strictly positive one. -/
theorem ground_simple_vendored (A : Matrix n n ℝ) (hsym : Aᵀ = A) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hirr : ∀ S : Finset n, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, A i j < 0)
    (lam : ℝ) (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w))
    {u : n → ℝ} (hpos : ∀ i, 0 < u i) (hu : u ⬝ᵥ (A *ᵥ u) = lam * (u ⬝ᵥ u))
    {v : n → ℝ} (hv : v ⬝ᵥ (A *ᵥ v) = lam * (v ⬝ᵥ v)) : ∃ c : ℝ, v = c • u := by
  classical
  by_cases hn : IsEmpty n
  · exact ⟨0, funext fun i => (hn.false i).elim⟩
  obtain ⟨i0⟩ := not_isEmpty_iff.mp hn
  set c := v i0 / u i0
  refine ⟨c, ?_⟩
  set w := v - c • u with hwdef
  have hev := minimiser_eigen_vendored A hsym lam hmin hv
  have heu := minimiser_eigen_vendored A hsym lam hmin hu
  have hAw : A *ᵥ w = lam • w := by
    rw [hwdef, mulVec_sub, mulVec_smul, hev, heu, smul_sub, smul_comm]
  have hw : w ⬝ᵥ (A *ᵥ w) = lam * (w ⬝ᵥ w) := by rw [hAw, dotProduct_smul, smul_eq_mul]
  have hwi0 : w i0 = 0 := by
    simp only [hwdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp [(hpos i0).ne']; ring
  by_contra hne
  have hw0 : w ≠ 0 := by
    intro h; apply hne; funext k; have := congrFun h k
    simp only [hwdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have habs := abs_minimiser_vendored A hoff lam hmin hw
  have hpos' := ground_pos_vendored A hsym hoff hirr lam hmin (u := fun i => |w i|)
    (by intro h; apply hw0; funext k; have := congrFun h k; simpa using this)
    (fun i => abs_nonneg _) habs i0
  simp [hwi0] at hpos'

/-- **The ground state is simple and even.** -/
theorem simple_even_ground_vendored (A : Matrix n n ℝ) (hsym : Aᵀ = A)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hirr : ∀ S : Finset n, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, A i j < 0)
    (σ : Equiv.Perm n) (hσ : ∀ i, σ (σ i) = i) (hA : ∀ i j, A (σ i) (σ j) = A i j)
    (lam : ℝ) (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w))
    {v : n → ℝ} (hv0 : v ≠ 0) (hv : v ⬝ᵥ (A *ᵥ v) = lam * (v ⬝ᵥ v)) :
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, u (σ i) = u i) ∧ u ⬝ᵥ (A *ᵥ u) = lam * (u ⬝ᵥ u) ∧
      ∀ v' : n → ℝ, v' ⬝ᵥ (A *ᵥ v') = lam * (v' ⬝ᵥ v') → ∃ c : ℝ, v' = c • u := by
  obtain ⟨u, hu0, hnn, hσu, hu⟩ := exists_even_nonneg_ground_vendored A hsym hoff σ hσ hA lam hmin hv0 hv
  have hpos := ground_pos_vendored A hsym hoff hirr lam hmin hu0 hnn hu
  exact ⟨u, hpos, hσu, hu, fun v' hv' => ground_simple_vendored A hsym hoff hirr lam hmin hpos hu hv'⟩

end RH.Thesis.EvenGround
