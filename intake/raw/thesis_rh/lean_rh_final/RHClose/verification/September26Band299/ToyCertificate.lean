import RHClose.ListPSDCertificate

/-!
End-to-end test of Phase 3 brick 3 (2026-09-26): the 3×3 matrix `A = [[2,1,0],[1,2,1],[0,1,2]]` is positive
semidefinite by the integer-list certificate, every list fact checked by `decide +kernel`. `V = L⁻ᵀ` from
`A = L D Lᵀ` (`sV = 6`), left inverse `U = 6Lᵀ` (`s = 36`), `C = 36·D = diag(72, 54, 48)`, radii zero.
-/

namespace RHClose.Verification.September26Band299.ToyCertificate

open RHClose.IntMatrixCheck RHClose.ListPSDCertificate RHClose.PSDCertificate

def VT : List (List ℤ) := [[6, 0, 0], [-3, 6, 0], [2, -4, 6]]
def M : List (List ℤ) := [[2, 1, 0], [1, 2, 1], [0, 1, 2]]
def WT : List (List ℤ) := [[12, 6, 0], [0, 9, 6], [0, 0, 8]]
def C : List (List ℤ) := [[72, 0, 0], [0, 54, 0], [0, 0, 48]]
def U : List (List ℤ) := [[6, 3, 0], [0, 6, 4], [0, 0, 6]]
def R : List (List ℤ) := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
def WabsT : List (List ℤ) := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
def E : List (List ℤ) := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]

theorem sq_VT : Square 3 VT := ⟨rfl, by decide +kernel⟩
theorem sq_M : Square 3 M := ⟨rfl, by decide +kernel⟩
theorem sq_R : Square 3 R := ⟨rfl, by decide +kernel⟩
theorem sq_U : Square 3 U := ⟨rfl, by decide +kernel⟩
theorem sq_C : Square 3 C := ⟨rfl, by decide +kernel⟩
theorem sq_E : Square 3 E := ⟨rfl, by decide +kernel⟩

theorem wrow : ∀ j : Fin 3, WT.getD j [] = M.map (dot (VT.getD j [])) := by decide +kernel
theorem crow : ∀ i : Fin 3, C.getD i [] = WT.map (dot (VT.getD i [])) := by decide +kernel
theorem wabsrow : ∀ j : Fin 3, WabsT.getD j [] = R.map (dot ((absRows VT).getD j [])) := by
  decide +kernel
theorem erow : ∀ i : Fin 3, E.getD i [] = WabsT.map (dot ((absRows VT).getD i [])) := by
  decide +kernel
theorem inv : ∀ i j : Fin 3, dot (U.getD i []) (VT.getD j []) = if i = j then 36 else 0 := by
  decide +kernel
theorem dom : ∀ i : Fin 3, domRow C E i := by decide +kernel

/-- The test matrix, as reals. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 2, 1; 0, 1, 2]

theorem A_symm : ∀ i j, A i j = A j i := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [A]

theorem A_encl : ∀ k l, |A k l - (ent M k l : ℝ) / 1| ≤ (ent R k l : ℝ) / 1 := by
  intro k l; fin_cases k <;> fin_cases l <;> simp [A, ent, M, R]

theorem toy_psd (x : Fin 3 → ℝ) : 0 ≤ quadForm A x :=
  quadForm_nonneg_of_lists VT M WT C U R WabsT E 36 6 1 (by norm_num) (by norm_num) (by norm_num)
    sq_VT sq_M sq_R sq_U sq_C sq_E rfl rfl wrow crow wabsrow erow inv dom A A_symm A_encl x

end RHClose.Verification.September26Band299.ToyCertificate

#print axioms RHClose.Verification.September26Band299.ToyCertificate.toy_psd
