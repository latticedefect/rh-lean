import Mathlib
import Theorems.Thm_RH_Thesis_Ricci_LevelInv_levelHecke_isPerm
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam0
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam1

/-!
# The bridge: FLT's quaternionic class set at `q' = 167` to the explicit 15-vertex graph (2026-11-01)

Tom: "but the flt gives us the elliptic curves", "from there everything is possible to wire up".

This file imports the SEALED unit 18/19 theorems (`levelHecke_isPerm`, `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0/Lam1`)
and states, as an explicit Lean `structure`, the one thing that is not proved anywhere: that FLT's class set of a
maximal order in the definite quaternion algebra ramified exactly at `{167, ∞}` is the 15-vertex set of
`brandt167`, with FLT's 2-Hecke matrix `classSetHeckeMatrix U (primeHeckeSet S 2)` equal to `brandt167`
(`Bridge167.hT2`). Given that, the sealed theorems yield, on the explicit `Fin 15`:

* `Bridge167.level_perm`: FLT's level (= Atkin–Lehner = Frobenius) Hecke matrix at 167 is the permutation matrix of an
  involution `τ` of the 15 rows (from `levelHecke_isPerm`);
* `Bridge167.cm0_fixed` / `cm1_fixed`: if the class `[1]` of `Lam0 55` (resp. `Lam1 41`; `167 = 3·55+2 = 4·41+3`)
  is the row of `j = 0` (resp. `1728`) — Deuring's step, which unit 18 records as NOT proved — then `τ` fixes that row
  (from `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0/Lam1`);
* `aut_brandt167` (kernel-checked backtracking search, `aut_search`): a permutation matrix commuting with `brandt167` is the
  identity or `frob167` (so the weighted graph has exactly the automorphisms `{1, (4 6)(7 8)}`, agreeing with Sage);
* `Bridge167.level_eq_frob167`: if moreover the level Hecke matrix commutes with the 2-Hecke matrix and is not the
  identity, then the level involution is `frob167`.

What is NOT proved: the bridge itself (`hT2` and `e`), commutativity of FLT's Hecke matrices (FLT does not have it
vendored), and the Deuring identification.
-/

set_option autoImplicit false

namespace RH.Thesis.Bridge167

open scoped Quaternion TensorProduct NumberField Pointwise Matrix
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open RH.Thesis.Ricci.CMOrders

/-- `B₂(167)`, the literal of `RH.Thesis.Ramanujan167.brandt167`. -/
def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-- The involution exchanging the two non-`𝔽₁₆₇` supersingular pairs (copied from `Ramanujan167.lean`). -/
def frob167 : Equiv.Perm (Fin 15) := Equiv.swap 4 6 * Equiv.swap 7 8

theorem frob167_fixes_CM : frob167 0 = 0 ∧ frob167 11 = 11 := by decide +kernel

/-! ### Rigidity of the weighted graph `brandt167`
A kernel-checked backtracking search: `search` assigns images to the rows in `searchOrder`, pruning by
`consistent` (the images must preserve every entry `brandt167 u v` among the rows assigned so far, and be
distinct). `mem_search` shows that the assignment of any permutation commuting with `brandt167` survives the pruning,
and `search_result` (kernel) shows that only the identity and `frob167` do. -/

/-- The image `a` of row `v` is consistent with the assignment `acc` (a list of `(row, image)`). -/
def consistent (acc : List (Fin 15 × Fin 15)) (v a : Fin 15) : Prop :=
  brandt167 a a = brandt167 v v ∧
    ∀ p ∈ acc, a ≠ p.2 ∧ brandt167 a p.2 = brandt167 v p.1 ∧ brandt167 p.2 a = brandt167 p.1 v

instance (acc : List (Fin 15 × Fin 15)) (v a : Fin 15) : Decidable (consistent acc v a) := by
  unfold consistent; infer_instance

/-- All consistent extensions of `acc` over the remaining rows `vs`. -/
def search : List (Fin 15) → List (Fin 15 × Fin 15) → List (List (Fin 15 × Fin 15))
  | [], acc => [acc]
  | v :: vs, acc =>
    (List.finRange 15).flatMap fun a => if consistent acc v a then search vs ((v, a) :: acc) else []

/-- Breadth-first order from row 11 (the unique triple edge). -/
def searchOrder : List (Fin 15) := [11, 2, 1, 9, 0, 3, 10, 12, 4, 6, 5, 14, 8, 7, 13]

theorem search_result : ∀ r ∈ search searchOrder [],
    r = searchOrder.reverse.map (fun v => (v, v)) ∨ r = searchOrder.reverse.map (fun v => (v, frob167 v)) := by
  decide +kernel

theorem mem_search (σ : Equiv.Perm (Fin 15)) (hH : ∀ i j, brandt167 (σ i) (σ j) = brandt167 i j) :
    ∀ (vs : List (Fin 15)) (acc : List (Fin 15 × Fin 15)), (∀ p ∈ acc, σ p.1 = p.2) →
      (vs ++ acc.map Prod.fst).Nodup → ((vs.reverse.map fun v => (v, σ v)) ++ acc) ∈ search vs acc
  | [], acc, _, _ => by simp [search]
  | v :: vs, acc, hacc, hnd => by
    have hnd' : (v :: (vs ++ acc.map Prod.fst)).Nodup := hnd
    have hv : v ∉ vs ++ acc.map Prod.fst := (List.nodup_cons.mp hnd').1
    have hv' : ∀ p ∈ acc, v ≠ p.1 := fun p hp h =>
      hv (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, h.symm⟩))
    simp only [search, List.mem_flatMap]
    refine ⟨σ v, List.mem_finRange _, ?_⟩
    have hcons : consistent acc v (σ v) := by
      refine ⟨hH v v, fun p hp => ⟨?_, ?_, ?_⟩⟩
      · rw [← hacc p hp]; exact fun h => hv' p hp (σ.injective h)
      · rw [← hacc p hp]; exact hH v p.1
      · rw [← hacc p hp]; exact hH p.1 v
    rw [if_pos hcons]
    have ih := mem_search σ hH vs ((v, σ v) :: acc)
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hacc p hp)
      (by
        have : (vs ++ (v :: acc.map Prod.fst)).Nodup := List.nodup_middle.mpr hnd'
        simpa using this)
    simpa [List.reverse_cons, List.map_append] using ih

/-- A permutation commuting (as a permutation matrix) with `brandt167` preserves it entrywise. -/
theorem hH_of_comm (σ : Equiv.Perm (Fin 15))
    (h : σ.permMatrix ℤ * brandt167 = brandt167 * σ.permMatrix ℤ) (i j : Fin 15) :
    brandt167 (σ i) (σ j) = brandt167 i j := by
  have h1 : σ.permMatrix ℤ * brandt167 = brandt167.submatrix σ id :=
    PEquiv.toMatrix_toPEquiv_mul σ brandt167
  have h2 : brandt167 * σ.permMatrix ℤ = brandt167.submatrix id σ.symm :=
    PEquiv.mul_toMatrix_toPEquiv brandt167 σ
  have := congrFun (congrFun (h1.symm.trans (h.trans h2)) i) (σ j)
  simpa using this

/-- **Rigidity of the Hecke graph** (kernel-checked, replacing the Sage `automorphism_group` computation):
a permutation of the 15 rows whose permutation matrix commutes with `B₂(167)` is the identity or `frob167`. -/
theorem aut_brandt167 (σ : Equiv.Perm (Fin 15))
    (h : σ.permMatrix ℤ * brandt167 = brandt167 * σ.permMatrix ℤ) : σ = 1 ∨ σ = frob167 := by
  have hH := hH_of_comm σ h
  have hm := mem_search σ hH searchOrder [] (by simp) (by simp [searchOrder])
  have hr := search_result _ (by simpa using hm)
  simp only [List.map_reverse, List.reverse_inj] at hr
  have hmem : ∀ v : Fin 15, (v, σ v) ∈ searchOrder.map fun v => (v, σ v) := fun v =>
    List.mem_map.mpr ⟨v, by revert v; decide, rfl⟩
  rcases hr with hr | hr
  · left
    refine Equiv.ext fun v => ?_
    have := hmem v
    rw [hr] at this
    obtain ⟨w, -, hw⟩ := List.mem_map.mp this
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hw
    subst hw1
    exact hw2.symm
  · right
    refine Equiv.ext fun v => ?_
    have := hmem v
    rw [hr] at this
    obtain ⟨w, -, hw⟩ := List.mem_map.mp this
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hw
    subst hw1
    exact hw2.symm

/-- **The unproved bridge.** `S` is a maximal order (Eichler of level 1) in a definite quaternion algebra ramified
exactly at `167` (and `∞`); `e` labels FLT's class set by the 15 supersingular rows; FLT's 2-Hecke matrix is
`brandt167` (convention: entry `(e.symm i, e.symm j) = brandt167 i j`). -/
structure Bridge167 {a b : ℚ} (S : Submodule ℤ ℍ[ℚ, a, b]) where
  hdef : IsDefiniteRamifiedExactlyAt a b 167
  hS : IsEichlerOrder S 1
  e : ClassSet (Submodule.finiteIdeleStabilizer S) ≃ Fin 15
  hT2 : ∀ i j, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 2) (e.symm i) (e.symm j)
    = brandt167 i j

section
variable {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : Bridge167 S)

/-- FLT's level (ramified-prime) Hecke matrix at `167`. -/
noncomputable def levelMat : Matrix (ClassSet (Submodule.finiteIdeleStabilizer S))
    (ClassSet (Submodule.finiteIdeleStabilizer S)) ℤ :=
  classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 167)

/-- FLT's 2-Hecke matrix. -/
noncomputable def twoMat : Matrix (ClassSet (Submodule.finiteIdeleStabilizer S))
    (ClassSet (Submodule.finiteIdeleStabilizer S)) ℤ :=
  classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 2)

/-- **From the sealed `levelHecke_isPerm`**: the level Hecke matrix at 167, read on the 15 rows, is the permutation matrix
of an involution `τ`. -/
theorem Bridge167.level_perm :
    ∃ τ : Equiv.Perm (Fin 15), τ * τ = 1 ∧
      ∀ i j, levelMat (S := S) (br.e.symm i) (br.e.symm j) = τ.permMatrix ℤ i j := by
  classical
  obtain ⟨π, -, σ, -, hsq, hM⟩ := RH.Thesis.Ricci.LevelInv.levelHecke_isPerm (q' := 167) (by norm_num) br.hdef br.hS
  refine ⟨br.e.permCongr σ, ?_, ?_⟩
  · ext x
    have := congrArg (fun f : Equiv.Perm _ => f (br.e.symm x)) hsq
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this ⊢
    simp [Equiv.permCongr_apply, this]
  · intro i j
    unfold levelMat
    rw [hM]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.permCongr_apply, Equiv.toPEquiv_apply,
      Equiv.apply_eq_iff_eq_symm_apply]

end

/-- **CM flip at `j = 0`** (`167 = 3·55 + 2`, `Lam0 55`, the hexagonal order). Given the Deuring identification
`e [1] = 11`, the level involution fixes row 11, as the explicit `frob167` does. -/
theorem cm0_fixed
    (br : Bridge167 (a := -3) (b := -(3 * ((55 : ℤ) : ℚ) + 2)) (Lam0 55))
    (h1 : br.e (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 55)) 1) = 11) :
    ∃ τ : Equiv.Perm (Fin 15), τ * τ = 1 ∧
      (∀ i j, levelMat (S := Lam0 55) (br.e.symm i) (br.e.symm j) = τ.permMatrix ℤ i j) ∧ τ 11 = 11 := by
  classical
  obtain ⟨τ, hsq, hτ⟩ := br.level_perm
  refine ⟨τ, hsq, hτ, ?_⟩
  have h := RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0 (k := 55) (p := 167)
    (by norm_num) (by norm_num) (by norm_num) br.hdef br.hS
  have h11 := hτ (br.e (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 55)) 1))
    (br.e (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 55)) 1))
  simp only [Equiv.symm_apply_apply] at h11
  unfold levelMat at h11
  rw [h, h1] at h11
  by_contra hne
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne] at h11

/-- **CM flip at `j = 1728`** (`167 = 4·41 + 3`, `Lam1 41`). Given `e [1] = 0`, the level involution fixes row 0. -/
theorem cm1_fixed
    (br : Bridge167 (a := -1) (b := -(4 * ((41 : ℤ) : ℚ) + 3)) (Lam1 41))
    (h1 : br.e (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 41)) 1) = 0) :
    ∃ τ : Equiv.Perm (Fin 15), τ * τ = 1 ∧
      (∀ i j, levelMat (S := Lam1 41) (br.e.symm i) (br.e.symm j) = τ.permMatrix ℤ i j) ∧ τ 0 = 0 := by
  classical
  obtain ⟨τ, hsq, hτ⟩ := br.level_perm
  refine ⟨τ, hsq, hτ, ?_⟩
  have h := RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam1 (k := 41) (p := 167)
    (by norm_num) (by norm_num) br.hdef br.hS
  have h00 := hτ (br.e (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 41)) 1))
    (br.e (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 41)) 1))
  simp only [Equiv.symm_apply_apply] at h00
  unfold levelMat at h00
  rw [h, h1] at h00
  by_contra hne
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne] at h00

section
variable {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : Bridge167 S)

/-- **The level involution is `frob167`**, given (i) Hecke commutativity of the level matrix with the 2-Hecke matrix,
and (ii) that the level matrix is not the identity. (Rigidity of the weighted graph `brandt167` is `aut_brandt167`, kernel-checked.) -/
theorem Bridge167.level_eq_frob167
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))]
    (hcomm : levelMat (S := S) * twoMat (S := S) = twoMat (S := S) * levelMat (S := S))
    (hne : levelMat (S := S) ≠ 1) :
    ∀ i j, levelMat (S := S) (br.e.symm i) (br.e.symm j) = frob167.permMatrix ℤ i j := by
  classical
  obtain ⟨τ, -, hτ⟩ := br.level_perm
  -- the reindexed matrices
  have hB : (twoMat (S := S)).submatrix br.e.symm br.e.symm = brandt167 := by
    ext i j; exact br.hT2 i j
  have hP : (levelMat (S := S)).submatrix br.e.symm br.e.symm = τ.permMatrix ℤ := by
    ext i j; exact hτ i j
  have hc : τ.permMatrix ℤ * brandt167 = brandt167 * τ.permMatrix ℤ := by
    rw [← hB, ← hP, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcomm]
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    apply hne
    ext x y
    have := hτ (br.e x) (br.e y)
    simp only [Equiv.symm_apply_apply] at this
    rw [this]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.one_apply]
  have : τ = frob167 := ((aut_brandt167 τ hc).resolve_left hτ1)
  intro i j
  rw [hτ, this]

end

end RH.Thesis.Bridge167
