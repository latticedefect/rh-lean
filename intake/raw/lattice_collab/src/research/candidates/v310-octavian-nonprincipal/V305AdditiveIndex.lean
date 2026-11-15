import V305Nonprincipal

/-!
V310 additive index of the one-sided multiplication images of the native lattice and the
coprime joint reduction. The index is read from the determinant of the actual `ℤ`-linear
multiplication map; the determinant is obtained from the original Gram matrix `octG` and the
native norm composition. Structural facts only.
-/
noncomputable section
namespace DesertOctavian.V305Nonprincipal
open DesertOctavian

/-- The original Gram matrix of the native lattice. -/
def gramG : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of Generations.octG

/-- Gram dictionary in polarized form: `xᵀ G y = N(x + y) - N(x) - N(y)`. -/
theorem gram_polar (x y : VecZ) :
    dotProduct x (Matrix.mulVec gramG y) = latticeN (x + y) - latticeN x - latticeN y := by
  simp only [dotProduct, Matrix.mulVec, gramG, Matrix.of_apply, Fin.sum_univ_eight,
    Generations.octG, latticeN, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem gram_similarity (T : VecZ →ₗ[ℤ] VecZ) (d : ℤ)
    (hT : ∀ v : VecZ, latticeN (T v) = d * latticeN v) (x y : VecZ) :
    dotProduct (T x) (Matrix.mulVec gramG (T y)) = d * dotProduct x (Matrix.mulVec gramG y) := by
  rw [gram_polar, gram_polar, ← LinearMap.map_add, hT, hT, hT]
  ring

theorem entry_eq (A : Matrix (Fin 8) (Fin 8) ℤ) (s t : Fin 8) :
    dotProduct (Pi.single s 1) (Matrix.mulVec A (Pi.single t 1)) = A s t := by
  rw [single_one_dotProduct]
  show dotProduct (fun k => A s k) (Pi.single t 1) = A s t
  rw [dotProduct_single_one]

/-- `Tᵀ G T = d G` for the actual matrix of a norm similarity. -/
theorem transpose_gram_mul (T : VecZ →ₗ[ℤ] VecZ) (d : ℤ)
    (hT : ∀ v : VecZ, latticeN (T v) = d * latticeN v) :
    Matrix.transpose (LinearMap.toMatrix' T) * gramG * LinearMap.toMatrix' T = d • gramG := by
  have hmv : ∀ v : VecZ, Matrix.mulVec (LinearMap.toMatrix' T) v = T v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  refine Matrix.ext fun s t => ?_
  calc (Matrix.transpose (LinearMap.toMatrix' T) * gramG * LinearMap.toMatrix' T) s t
      = dotProduct (Pi.single s 1) (Matrix.mulVec
          (Matrix.transpose (LinearMap.toMatrix' T) * gramG * LinearMap.toMatrix' T)
          (Pi.single t 1)) := (entry_eq _ s t).symm
    _ = dotProduct (T (Pi.single s 1)) (Matrix.mulVec gramG (T (Pi.single t 1))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec _ (Matrix.transpose (LinearMap.toMatrix' T)) _,
          Matrix.vecMul_transpose, hmv, hmv]
    _ = d * dotProduct (Pi.single s 1) (Matrix.mulVec gramG (Pi.single t 1)) :=
        gram_similarity T d hT _ _
    _ = d * gramG s t := by rw [entry_eq]
    _ = (d • gramG) s t := by rw [Matrix.smul_apply, smul_eq_mul]

theorem det_sq (T : VecZ →ₗ[ℤ] VecZ) (d : ℤ)
    (hT : ∀ v : VecZ, latticeN (T v) = d * latticeN v) : (LinearMap.det T) ^ 2 = d ^ 8 := by
  have h := congrArg Matrix.det (transpose_gram_mul T d hT)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    LinearMap.det_toMatrix', Fintype.card_fin] at h
  have hG : gramG.det = 1 ∨ gramG.det = -1 := Generations.oct_det
  rcases hG with hG | hG
  · rw [hG] at h
    linear_combination h
  · rw [hG] at h
    linear_combination -h

theorem natAbs_det (T : VecZ →ₗ[ℤ] VecZ) (d : ℕ)
    (hT : ∀ v : VecZ, latticeN (T v) = (d : ℤ) * latticeN v) :
    (LinearMap.det T).natAbs = d ^ 4 := by
  have h := det_sq T d hT
  have h2 : (LinearMap.det T) ^ 2 = ((d : ℤ) ^ 4) ^ 2 := by
    rw [h]
    ring
  have h3 : (LinearMap.det T).natAbs ^ 2 = (d ^ 4) ^ 2 := by
    have h4 := congrArg Int.natAbs h2
    simpa [Int.natAbs_pow] using h4
  exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h3

/-- Index of the image of an injective norm similarity of ratio `d`. -/
theorem card_range (T : VecZ →ₗ[ℤ] VecZ) (d : ℕ) (hinj : Function.Injective T)
    (hT : ∀ v : VecZ, latticeN (T v) = (d : ℤ) * latticeN v) :
    Nat.card (VecZ ⧸ LinearMap.range T) = d ^ 4 := by
  have h := Submodule.natAbs_det_equiv (LinearMap.range T) (LinearEquiv.ofInjective T hinj)
  have key : ∀ g : VecZ →ₗ[ℤ] VecZ, g = T → (LinearMap.det g).natAbs = d ^ 4 := fun g hg => by
    rw [hg]
    exact natAbs_det T d hT
  exact h.symm.trans (key _ (LinearMap.ext fun v => rfl))

theorem leftMul_injective (a : VecZ) (ha : latticeN a ≠ 0) : Function.Injective (leftMul a) := by
  intro v w h
  have h2 : latticeN a • v = latticeN a • w := by
    rw [← conj_mul_mul a v, ← conj_mul_mul a w]
    exact congrArg (latticeProduct (conjCoefficients a)) h
  funext s
  have h3 : latticeN a * v s = latticeN a * w s := congrFun h2 s
  exact mul_left_cancel₀ ha h3

theorem rightMul_injective (a : VecZ) (ha : latticeN a ≠ 0) : Function.Injective (rightMul a) := by
  intro v w h
  have h2 : latticeN a • v = latticeN a • w := by
    rw [← mul_mul_conj_right a v, ← mul_mul_conj_right a w]
    exact congrArg (fun y => latticeProduct y (conjCoefficients a)) h
  funext s
  have h3 : latticeN a * v s = latticeN a * w s := congrFun h2 s
  exact mul_left_cancel₀ ha h3

/-- `[VecZ : a * VecZ] = N(a)^4`. -/
theorem card_L (a : VecZ) (d : ℕ) (hd : 0 < d) (ha : latticeN a = (d : ℤ)) :
    Nat.card (VecZ ⧸ L a) = d ^ 4 :=
  card_range (leftMul a) d
    (leftMul_injective a (by rw [ha]; exact_mod_cast hd.ne'))
    (fun v => by rw [leftMul_apply, latticeN_mul, ha])

/-- `[VecZ : VecZ * a] = N(a)^4`. -/
theorem card_R (a : VecZ) (d : ℕ) (hd : 0 < d) (ha : latticeN a = (d : ℤ)) :
    Nat.card (VecZ ⧸ R a) = d ^ 4 :=
  card_range (rightMul a) d
    (rightMul_injective a (by rw [ha]; exact_mod_cast hd.ne'))
    (fun v => by rw [rightMul_apply, latticeN_mul, ha, mul_comm])

theorem natCast_smul_mem_L (a : VecZ) (d : ℕ) (ha : latticeN a = (d : ℤ)) (v : VecZ) :
    (d : ℤ) • v ∈ L a := by
  have h := norm_smul_mem_L a v
  rwa [ha] at h

theorem natCast_smul_mem_R (a : VecZ) (d : ℕ) (ha : latticeN a = (d : ℤ)) (v : VecZ) :
    (d : ℤ) • v ∈ R a := by
  have h := norm_smul_mem_R a v
  rwa [ha] at h

/-- Coprime joint reduction is surjective (explicit Bezout representative). -/
theorem joint_surjective_of_coprime (P Q : Submodule ℤ VecZ) (m n : ℕ) (hcop : Nat.Coprime m n)
    (hP : ∀ v : VecZ, (m : ℤ) • v ∈ P) (hQ : ∀ v : VecZ, (n : ℤ) • v ∈ Q) :
    Function.Surjective (fun v : VecZ => (P.mkQ v, Q.mkQ v)) := by
  rintro ⟨p, q⟩
  obtain ⟨v2, rfl⟩ := Submodule.Quotient.mk_surjective P p
  obtain ⟨v3, rfl⟩ := Submodule.Quotient.mk_surjective Q q
  obtain ⟨r, s, hrs⟩ := Nat.isCoprime_iff_coprime.2 hcop
  refine ⟨(s * (n : ℤ)) • v2 + (r * (m : ℤ)) • v3, ?_⟩
  refine Prod.ext ?_ ?_
  · refine (Submodule.Quotient.eq P).2 ?_
    have h : (s * (n : ℤ)) • v2 + (r * (m : ℤ)) • v3 - v2 = (m : ℤ) • (r • (v3 - v2)) := by
      have hs : s * (n : ℤ) = 1 - r * (m : ℤ) := by linarith
      rw [hs]
      module
    rw [h]
    exact hP _
  · refine (Submodule.Quotient.eq Q).2 ?_
    have h : (s * (n : ℤ)) • v2 + (r * (m : ℤ)) • v3 - v3 = (n : ℤ) • (s • (v2 - v3)) := by
      have hr : r * (m : ℤ) = 1 - s * (n : ℤ) := by linarith
      rw [hr]
      module
    rw [h]
    exact hQ _

/-- Index of a coprime intersection through the quotient equivalence with the product. -/
theorem inf_card_of_coprime (P Q : Submodule ℤ VecZ) (m n : ℕ) (hcop : Nat.Coprime m n)
    (hP : ∀ v : VecZ, (m : ℤ) • v ∈ P) (hQ : ∀ v : VecZ, (n : ℤ) • v ∈ Q)
    (cP : Nat.card (VecZ ⧸ P) = m ^ 4) (cQ : Nat.card (VecZ ⧸ Q) = n ^ 4) :
    Nat.card (VecZ ⧸ (P ⊓ Q)) = (m * n) ^ 4 := by
  have hsurj : Function.Surjective (P.mkQ.prod Q.mkQ) :=
    joint_surjective_of_coprime P Q m n hcop hP hQ
  have hker : LinearMap.ker (P.mkQ.prod Q.mkQ) = P ⊓ Q := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have hcard : Nat.card (VecZ ⧸ LinearMap.ker (P.mkQ.prod Q.mkQ)) =
      Nat.card ((VecZ ⧸ P) × (VecZ ⧸ Q)) :=
    Nat.card_congr ((P.mkQ.prod Q.mkQ).quotKerEquivOfSurjective hsurj).toEquiv
  rw [hker] at hcard
  rw [hcard, Nat.card_prod, cP, cQ, mul_pow]

theorem nat_b : latticeN b = ((3 : ℕ) : ℤ) := by exact_mod_cast latticeN_b
theorem nat_c : latticeN c = ((401 : ℕ) : ℤ) := by exact_mod_cast latticeN_c
theorem nat_c2 : latticeN c2 = ((3 : ℕ) : ℤ) := by exact_mod_cast latticeN_c2
theorem nat_c3 : latticeN c3 = ((401 : ℕ) : ℤ) := by exact_mod_cast latticeN_c3

/-! ### The four orientation rows: joint reduction, index, finiteness -/

theorem left_left_joint_surjective :
    Function.Surjective (fun v : VecZ => ((L b).mkQ v, (L c).mkQ v)) :=
  joint_surjective_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_L b 3 nat_b)
    (natCast_smul_mem_L c 401 nat_c)

theorem right_left_joint_surjective :
    Function.Surjective (fun v : VecZ => ((R b).mkQ v, (L c).mkQ v)) :=
  joint_surjective_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_R b 3 nat_b)
    (natCast_smul_mem_L c 401 nat_c)

theorem right_right_joint_surjective :
    Function.Surjective (fun v : VecZ => ((R c2).mkQ v, (R c3).mkQ v)) :=
  joint_surjective_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_R c2 3 nat_c2)
    (natCast_smul_mem_R c3 401 nat_c3)

theorem left_right_joint_surjective :
    Function.Surjective (fun v : VecZ => ((L c2).mkQ v, (R c3).mkQ v)) :=
  joint_surjective_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_L c2 3 nat_c2)
    (natCast_smul_mem_R c3 401 nat_c3)

theorem left_left_index : Nat.card (VecZ ⧸ (L b ⊓ L c)) = 1203 ^ 4 :=
  (inf_card_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_L b 3 nat_b)
    (natCast_smul_mem_L c 401 nat_c) (card_L b 3 (by norm_num) nat_b)
    (card_L c 401 (by norm_num) nat_c)).trans (by norm_num)

theorem right_left_index : Nat.card (VecZ ⧸ (R b ⊓ L c)) = 1203 ^ 4 :=
  (inf_card_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_R b 3 nat_b)
    (natCast_smul_mem_L c 401 nat_c) (card_R b 3 (by norm_num) nat_b)
    (card_L c 401 (by norm_num) nat_c)).trans (by norm_num)

theorem right_right_index : Nat.card (VecZ ⧸ (R c2 ⊓ R c3)) = 1203 ^ 4 :=
  (inf_card_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_R c2 3 nat_c2)
    (natCast_smul_mem_R c3 401 nat_c3) (card_R c2 3 (by norm_num) nat_c2)
    (card_R c3 401 (by norm_num) nat_c3)).trans (by norm_num)

theorem left_right_index : Nat.card (VecZ ⧸ (L c2 ⊓ R c3)) = 1203 ^ 4 :=
  (inf_card_of_coprime _ _ 3 401 coprime_3_401 (natCast_smul_mem_L c2 3 nat_c2)
    (natCast_smul_mem_R c3 401 nat_c3) (card_L c2 3 (by norm_num) nat_c2)
    (card_R c3 401 (by norm_num) nat_c3)).trans (by norm_num)

theorem left_left_finite : Finite (VecZ ⧸ (L b ⊓ L c)) :=
  Nat.finite_of_card_ne_zero (by rw [left_left_index]; norm_num)

theorem right_left_finite : Finite (VecZ ⧸ (R b ⊓ L c)) :=
  Nat.finite_of_card_ne_zero (by rw [right_left_index]; norm_num)

theorem right_right_finite : Finite (VecZ ⧸ (R c2 ⊓ R c3)) :=
  Nat.finite_of_card_ne_zero (by rw [right_right_index]; norm_num)

theorem left_right_finite : Finite (VecZ ⧸ (L c2 ⊓ R c3)) :=
  Nat.finite_of_card_ne_zero (by rw [left_right_index]; norm_num)

end DesertOctavian.V305Nonprincipal
