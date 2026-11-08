import Definitions.Def_QuaternionAlgebra_Order
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The order `ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` in `ℍ[ℚ, −1, −167]` (2026-11-06)

Tom: "go for it". First step towards a `Bridge167` instance (`Definitions/Def_RH_Thesis_Bridge167.lean`, the unproved
link between FLT's class sets and `brandt167`). `B = ℍ[ℚ, −1, −167]` (`i² = −1`, `j² = −167`, `k = ij`, definite:
`definite`). `O = span_ℤ {1, i, (1 + j)/2, (i + k)/2}`; `basis_mul_mem` (the 16 basis products are integer combinations
of the basis; coefficients from Sage, every identity kernel-checked), **`isOrder_O`**: `O` is an order (FLT's
`IsOrder`: `1 ∈ O`, closed under products, spans `B` over `ℚ`, finitely generated). Sage (not kernel-checked): the
discriminant of `O` is 167, so `O` is maximal. Open for `Bridge167`: `IsMaximalOrder O` (`IsEichlerOrder O 1`),
`IsDefiniteRamifiedExactlyAt (−1) (−167) 167`, the class set `≃ Fin 15`, and FLT's `T₂` on it `= brandt167`.
Intake (not built). Pure trio.
-/

open scoped Quaternion
open QuaternionAlgebra

namespace RH.Order167

/-- The definite quaternion algebra `(−1, −167)`: `i² = −1`, `j² = −167`, `k = ij`. -/
abbrev B := ℍ[ℚ, -1, -167]

def e0 : B := ⟨1, 0, 0, 0⟩
def e1 : B := ⟨0, 1, 0, 0⟩
noncomputable def e2 : B := ⟨1 / 2, 0, 1 / 2, 0⟩
noncomputable def e3 : B := ⟨0, 1 / 2, 0, 1 / 2⟩

/-- The basis `1, i, (1 + j)/2, (i + k)/2`. -/
noncomputable def basisSet : Set B := {e0, e1, e2, e3}

/-- **The order `O = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩`.** -/
noncomputable def O : Submodule ℤ B := Submodule.span ℤ basisSet

theorem comb_mem (n0 n1 n2 n3 : ℤ) : n0 • e0 + n1 • e1 + n2 • e2 + n3 • e3 ∈ O := by
  have h : ∀ x ∈ basisSet, x ∈ O := fun x hx => Submodule.subset_span hx
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ (h _ ?_) <;> simp [basisSet]

theorem e0_eq_one : e0 = 1 := by ext <;> simp [e0]

theorem basis_mul_mem : ∀ s ∈ basisSet, ∀ t ∈ basisSet, s * t ∈ O := by
  intro s hs t ht
  simp only [basisSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  -- e0 row
  · convert comb_mem 1 0 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 1 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  -- e1 row
  · convert comb_mem 0 1 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-1) 0 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 0 (-1) 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  -- e2 row
  · convert comb_mem 0 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 1 0 (-1) using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-42) 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 42 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  -- e3 row
  · convert comb_mem 0 0 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-1) 0 1 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem 0 (-42) 0 1 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num
  · convert comb_mem (-42) 0 0 0 using 1; ext <;> simp [e0, e1, e2, e3] <;> norm_num


theorem mul_mem_O {x y : B} (hx : x ∈ O) (hy : y ∈ O) : x * y ∈ O := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    induction hy using Submodule.span_induction with
    | mem t ht => exact basis_mul_mem s hs t ht
    | zero => simp
    | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
    | smul n u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hu
  | zero => simp
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul n u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n hu

theorem spanTop_O : Submodule.span ℚ (O : Set B) = ⊤ := by
  refine top_unique fun x _ => ?_
  have hO : ∀ z ∈ basisSet, z ∈ Submodule.span ℚ (O : Set B) := fun z hz =>
    Submodule.subset_span (Submodule.subset_span hz)
  have h0 := hO e0 (by simp [basisSet])
  have h1 := hO e1 (by simp [basisSet])
  have h2 := hO e2 (by simp [basisSet])
  have h3 := hO e3 (by simp [basisSet])
  have hx : x = (x.re - x.imJ) • e0 + (x.imI - x.imK) • e1 + (2 * x.imJ) • e2 + (2 * x.imK) • e3 := by
    ext <;> simp [e0, e1, e2, e3] <;> ring
  rw [hx]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)

theorem fg_O : O.FG := Submodule.fg_span ((((Set.finite_singleton e3).insert e2).insert e1).insert e0)

/-- **`O` is an order** (FLT's `IsOrder`) in `ℍ[ℚ, −1, −167]`. -/
theorem isOrder_O : IsOrder O where
  one_mem := by rw [← e0_eq_one]; exact Submodule.subset_span (by simp [basisSet])
  mul_mem := fun _ _ hx hy => mul_mem_O hx hy
  spanTop := spanTop_O
  fg := fg_O

/-- The algebra is definite: both parameters are negative. -/
theorem definite : (-1 : ℚ) < 0 ∧ (-167 : ℚ) < 0 := by norm_num

end RH.Order167

#print axioms RH.Order167.isOrder_O
