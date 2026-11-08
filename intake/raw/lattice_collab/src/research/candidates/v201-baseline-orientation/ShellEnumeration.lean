import ShellFrame
import Mathlib.Data.List.Nodup

/-! Complete computable enumeration of the actual V171 frame shells. The recursion
spends the exact sum-of-squares budget and keeps all ordered signed coordinates.
The original shell equivalence supplies coverage, without using its inherited
noncomputable Fintype as an enumerator. -/
namespace DesertOctavian.V201
open scoped BigOperators
open V171

def squareNat (z : ℤ) : ℕ := (z ^ 2).toNat

theorem squareNat_cast (z : ℤ) : (squareNat z : ℤ) = z ^ 2 := by
  exact Int.toNat_of_nonneg (sq_nonneg z)

def squareBudget {k : ℕ} (D : Fin k → ℤ) : ℕ := ∑ i, squareNat (D i)

theorem squareBudget_cast {k : ℕ} (D : Fin k → ℤ) :
    (squareBudget D : ℤ) = ∑ i, D i ^ 2 := by
  simp [squareBudget, squareNat_cast]

/-- All possible signed head coordinates at a fixed parity and exact remaining budget. -/
def headList (p : ℤ) (b : ℕ) : List ℤ :=
  ((List.range (2 * b + 1)).map (fun (j : ℕ) => (j : ℤ) - (b : ℤ))).filter
    (fun z => decide (squareNat z ≤ b ∧ z % 2 = p))

theorem mem_headList (p z : ℤ) (b : ℕ) :
    z ∈ headList p b ↔ squareNat z ≤ b ∧ z % 2 = p := by
  simp only [headList, List.mem_filter, decide_eq_true_eq, List.mem_map,
    List.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have hzsq : z ^ 2 ≤ (b : ℤ) := by
      rw [← squareNat_cast]
      exact_mod_cast h.1
    have hb : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    have hzlo : -(b : ℤ) ≤ z := by nlinarith [sq_nonneg (z + 1)]
    have hzhi : z ≤ (b : ℤ) := by nlinarith [sq_nonneg (z - 1)]
    refine ⟨⟨(z + b).toNat, ?_, ?_⟩, h⟩
    · have hj : ((z + b).toNat : ℤ) = z + b := Int.toNat_of_nonneg (by omega)
      omega
    · rw [Int.toNat_of_nonneg (by omega)]
      omega

/-- A duplicate-free recursion over dimension and the remaining squared norm. -/
def squareList (p : ℤ) : (k : ℕ) → ℕ → List (Fin k → ℤ)
  | 0, b => if b = 0 then [Fin.elim0] else []
  | k + 1, b => (headList p b).flatMap (fun z =>
      (squareList p k (b - squareNat z)).map (Fin.cons z))

theorem mem_squareList (p : ℤ) (k b : ℕ) (D : Fin k → ℤ) :
    D ∈ squareList p k b ↔ squareBudget D = b ∧ ∀ i, D i % 2 = p := by
  induction k generalizing b with
  | zero =>
    have hD : D = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [squareList, squareBudget, hD, eq_comm]
  | succ k ih =>
    simp only [squareList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨z, hz, t, ht, rfl⟩
      obtain ⟨hzsq, hzp⟩ := (mem_headList p z b).mp hz
      obtain ⟨htsq, htp⟩ := (ih (b - squareNat z) t).mp ht
      constructor
      · simp only [squareBudget, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        change squareNat z + squareBudget t = b
        omega
      · intro i
        refine Fin.cases hzp (fun j => ?_) i
        exact htp j
    · rintro ⟨hsq, hp⟩
      have hsum : squareNat (D 0) + squareBudget (Fin.tail D) = b := by
        simpa [squareBudget, Fin.sum_univ_succ, Fin.tail] using hsq
      refine ⟨D 0, (mem_headList p (D 0) b).mpr ⟨by omega, hp 0⟩,
        Fin.tail D, (ih (b - squareNat (D 0)) (Fin.tail D)).mpr
          ⟨by omega, fun i => hp i.succ⟩, ?_⟩
      exact Fin.cons_self_tail D

theorem nodup_headList (p : ℤ) (b : ℕ) : (headList p b).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map
  · intro i j h
    change (i : ℤ) - b = (j : ℤ) - b at h
    omega
  · exact List.nodup_range

theorem nodup_squareList (p : ℤ) (k b : ℕ) : (squareList p k b).Nodup := by
  induction k generalizing b with
  | zero => simp [squareList]; split <;> simp
  | succ k ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro z hz
      apply List.Nodup.map
      · intro t u h
        funext i
        exact congrFun h i.succ
      · exact ih _
    · apply (nodup_headList p b).imp
      intro z w hne
      apply List.disjoint_left.mpr
      intro D hz hw
      obtain ⟨t, ht, hzt⟩ := List.mem_map.mp hz
      obtain ⟨u, hu, hwu⟩ := List.mem_map.mp hw
      apply hne
      have h := congrFun (hzt.trans hwu.symm) 0
      simpa using h

instance decidableFrameAdmissible (D : VecZ) : Decidable (FrameAdmissible D) :=
  inferInstanceAs (Decidable (∀ t : Fin 8, (4 : ℤ) ∣ frameNumerator D t))

/-- Keep precisely the actual integral reconstruction image, with both parity classes. -/
def frameList (n : ℕ) : List VecZ :=
  (squareList 0 8 (8 * n) ++ squareList 1 8 (8 * n)).filter
    (fun D => decide (FrameAdmissible D))

theorem frameAdmissible_parity {D : VecZ} (hD : FrameAdmissible D) :
    (∀ i, D i % 2 = 0) ∨ (∀ i, D i % 2 = 1) := by
  obtain ⟨c, rfl⟩ := (frameAdmissible_iff_exists D).mp hD
  have hp : c 1 % 2 = 0 ∨ c 1 % 2 = 1 := by omega
  rcases hp with hp | hp
  · exact Or.inl fun i => (integerFrame_mod_two c i).trans hp
  · exact Or.inr fun i => (integerFrame_mod_two c i).trans hp

theorem mem_frameList (n : ℕ) (D : VecZ) :
    D ∈ frameList n ↔ FrameAdmissible D ∧ ∑ i : Fin 8, D i ^ 2 = 8 * (n : ℤ) := by
  simp only [frameList, List.mem_filter, List.mem_append, decide_eq_true_eq,
    mem_squareList]
  constructor
  · rintro ⟨h, hD⟩
    refine ⟨hD, ?_⟩
    have hs : squareBudget D = 8 * n := h.elim And.left And.left
    have := congrArg (fun k : ℕ => (k : ℤ)) hs
    simpa only [squareBudget_cast, Nat.cast_mul, Nat.cast_ofNat] using this
  · rintro ⟨hD, hsq⟩
    have hs : squareBudget D = 8 * n := by
      have h : (squareBudget D : ℤ) = ((8 * n : ℕ) : ℤ) := by
        simpa only [squareBudget_cast, Nat.cast_mul, Nat.cast_ofNat] using hsq
      exact_mod_cast h
    refine ⟨?_, hD⟩
    exact (frameAdmissible_parity hD).elim (fun h => Or.inl ⟨hs, h⟩)
      (fun h => Or.inr ⟨hs, h⟩)

theorem nodup_frameList (n : ℕ) : (frameList n).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_append.mpr
  refine ⟨nodup_squareList _ _ _, nodup_squareList _ _ _, ?_⟩
  intro D h0 E h1 heq
  subst E
  have h0 := ((mem_squareList 0 8 (8 * n) D).mp h0).2 0
  have h1 := ((mem_squareList 1 8 (8 * n) D).mp h1).2 0
  omega

/-- No deduplication is computed: the proof certifies the underlying list directly. -/
def frameFinset (n : ℕ) : Finset VecZ :=
  ⟨(frameList n : Multiset VecZ), nodup_frameList n⟩

@[simp] theorem mem_frameFinset (n : ℕ) (D : VecZ) :
    D ∈ frameFinset n ↔ FrameAdmissible D ∧ ∑ i : Fin 8, D i ^ 2 = 8 * (n : ℤ) :=
  mem_frameList n D

def frameFinsetEquiv (n : ℕ) : {D // D ∈ frameFinset n} ≃ FrameShell n where
  toFun D := ⟨D.val, (mem_frameFinset n D.val).mp D.property⟩
  invFun D := ⟨D.val, (mem_frameFinset n D.val).mpr D.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem shell_card_eq_frameList_length (n : ℕ) :
    Fintype.card (ShellIndex n) = (frameList n).length := by
  calc
    _ = Fintype.card {D // D ∈ frameFinset n} :=
      Fintype.card_congr ((shellFrameEquiv n).trans (frameFinsetEquiv n).symm)
    _ = (frameFinset n).card := Fintype.card_coe _
    _ = (frameList n).length := rfl

theorem shellCard_eq_frameList_length (n : ℕ) :
    V158.shellCard n = ((frameList n).length : ℝ) := by
  change (Fintype.card (ShellIndex n) : ℝ) = _
  exact_mod_cast shell_card_eq_frameList_length n

theorem shell_sum_eq_frameFinset_sum {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : VecZ → M) :
    ∑ i : ShellIndex n, f ((shellFrameEquiv n i).val) =
      ∑ D ∈ frameFinset n, f D := by
  classical
  calc
    _ = ∑ D : FrameShell n, f D.val :=
      Equiv.sum_comp (shellFrameEquiv n) (fun D => f D.val)
    _ = ∑ D : {D // D ∈ frameFinset n}, f D.val :=
      (Equiv.sum_comp (frameFinsetEquiv n) (fun D => f D.val)).symm
    _ = _ := Finset.sum_coe_sort (frameFinset n) f


/-- On the proved common-parity image, the full eight-column mod-four reconstruction
is equivalent to one sum congruence. -/
theorem frameAdmissible_iff_sum_four {D : VecZ}
    (hp : ∀ i, D i % 2 = D 0 % 2) :
    FrameAdmissible D ↔ (4 : ℤ) ∣ ∑ i : Fin 8, D i := by
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  simp only [Fin.sum_univ_eight]
  constructor
  · intro h
    have h := h 7
    simp only [frameNumerator, Fin.sum_univ_eight, frameAxisCoeff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    omega
  · intro h t
    fin_cases t <;>
      simp only [frameNumerator, Fin.sum_univ_eight, frameAxisCoeff,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> omega
/-- Scalar recursion, proved equal to the actual list count before evaluation. -/
def residueCount (p : ℤ) : ℕ → ℕ → ℤ → ℕ
  | 0, b, r => if b = 0 ∧ r % 4 = 0 then 1 else 0
  | k + 1, b, r => ((headList p b).map
      (fun z => residueCount p k (b - squareNat z) (r - z))).sum

theorem residueCount_eq_filter_length (p : ℤ) (k b : ℕ) (r : ℤ) :
    ((squareList p k b).filter
      (fun D => decide ((∑ i, D i) % 4 = r % 4))).length = residueCount p k b r := by
  induction k generalizing b r with
  | zero =>
    by_cases hb : b = 0
    · subst b
      by_cases hr : r % 4 = 0
      · simp [squareList, residueCount, hr]
      · have hr' : (0 : ℤ) ≠ r % 4 := Ne.symm hr
        simp [squareList, residueCount, hr, hr']
    · simp [squareList, residueCount, hb]
  | succ k ih =>
    simp only [squareList, List.filter_flatMap, List.length_flatMap, residueCount]
    congr 1
    apply List.map_congr_left
    intro z hz
    rw [List.filter_map, List.length_map]
    have hf : (fun D : Fin k → ℤ => decide ((∑ i, Fin.cons z D i) % 4 = r % 4)) =
        (fun D : Fin k → ℤ => decide ((∑ i, D i) % 4 = (r - z) % 4)) := by
      funext D
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      apply Bool.decide_congr
      omega
    simp only [Function.comp_def]
    rw [hf]
    exact ih _ _

theorem filter_admissible_squareList (p : ℤ) (n : ℕ) :
    (squareList p 8 (8*n)).filter (fun D => decide (FrameAdmissible D)) =
    (squareList p 8 (8*n)).filter (fun D => decide ((∑ i, D i) % 4 = 0)) := by
  apply List.filter_congr
  intro D hD
  have hp := ((mem_squareList p 8 (8*n) D).mp hD).2
  have h := frameAdmissible_iff_sum_four (D := D) (fun i => (hp i).trans (hp 0).symm)
  simp only [Int.dvd_iff_emod_eq_zero] at h
  exact Bool.decide_congr h

theorem frameList_length_eq_residueCount (n : ℕ) :
    (frameList n).length = residueCount 0 8 (8*n) 0 + residueCount 1 8 (8*n) 0 := by
  simp only [frameList, List.filter_append, List.length_append,
    filter_admissible_squareList]
  exact congrArg₂ (· + ·) (residueCount_eq_filter_length 0 8 (8*n) 0)
    (residueCount_eq_filter_length 1 8 (8*n) 0)


theorem shell_indicator_sum_eq_filter_length (n : ℕ) (P : VecZ → Prop)
    [DecidablePred P] :
    ∑ i : ShellIndex n, (if P ((shellFrameEquiv n i).val) then 1 else 0 : ℕ) =
      ((frameList n).filter (fun D => decide (P D))).length := by
  rw [shell_sum_eq_frameFinset_sum n (fun D => if P D then (1 : ℕ) else 0)]
  rw [Finset.sum_boole]
  rfl

theorem shell_indicator_real_sum_eq_filter_length (n : ℕ) (P : VecZ → Prop)
    [DecidablePred P] :
    ∑ i : ShellIndex n, (if P ((shellFrameEquiv n i).val) then 1 else 0 : ℝ) =
      (((frameList n).filter (fun D => decide (P D))).length : ℝ) := by
  exact_mod_cast shell_indicator_sum_eq_filter_length n P


/-- Exact kernel evaluation of the proved scalar count recursion at norm two. -/
theorem frameList_two_length : (frameList 2).length = 2160 := by
  rw [frameList_length_eq_residueCount]
  decide +kernel

/-- Exact kernel evaluation of the proved scalar count recursion at norm three. -/
theorem frameList_three_length : (frameList 3).length = 6720 := by
  rw [frameList_length_eq_residueCount]
  decide +kernel

theorem shell_card_two : Fintype.card (ShellIndex 2) = 2160 := by
  rw [shell_card_eq_frameList_length, frameList_two_length]

theorem shell_card_three : Fintype.card (ShellIndex 3) = 6720 := by
  rw [shell_card_eq_frameList_length, frameList_three_length]

theorem shellCard_two : V158.shellCard 2 = 2160 := by
  rw [shellCard_eq_frameList_length, frameList_two_length]
  norm_num

theorem shellCard_three : V158.shellCard 3 = 6720 := by
  rw [shellCard_eq_frameList_length, frameList_three_length]
  norm_num

end DesertOctavian.V201
