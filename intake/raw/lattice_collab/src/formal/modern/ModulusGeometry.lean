import ClockAlgebra
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace DesertOctavian.V149

abbrev Place := Bool × Bool

noncomputable def placeA (p : Place) : ℝ := if p.1 then Real.sqrt 2 else -Real.sqrt 2
noncomputable def placeB (p : Place) : ℝ := if p.2 then Real.sqrt 3 else -Real.sqrt 3
noncomputable def placeModulus (p : Place) (y : VecR) : ℝ :=
  embeddingModulus (placeA p) (placeB p) y

theorem placeA_sq (p : Place) : placeA p ^ 2 = 2 := by
  rcases p with ⟨e, d⟩
  cases e <;> simp [placeA, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem placeB_sq (p : Place) : placeB p ^ 2 = 3 := by
  rcases p with ⟨e, d⟩
  cases d <;> simp [placeB, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

noncomputable def placeReal (p : Place) : VecR →ₗ[ℝ] ℝ where
  toFun y := y 0 + placeA p * y 1 + placeB p * y 2 + (placeA p * placeB p) * y 3
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def placeImag (p : Place) : VecR →ₗ[ℝ] ℝ where
  toFun y := y 4 + placeA p * y 5 + placeB p * y 6 + (placeA p * placeB p) * y 7
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def placeKernel (p : Place) : Submodule ℝ VecR :=
  LinearMap.ker (placeReal p) ⊓ LinearMap.ker (placeImag p)

theorem mem_placeKernel_iff (p : Place) (y : VecR) :
    y ∈ placeKernel p ↔ placeModulus p y = 0 := by
  exact (embeddingModulus_eq_zero_iff (placeA p) (placeB p) y).symm

theorem fieldNorm_zero_iff_place (y : VecR) :
    fieldNormPoly y = 0 ↔ ∃ p : Place, y ∈ placeKernel p := by
  rw [fieldNormPoly_eq_zero_iff]
  simp only [mem_placeKernel_iff, placeModulus, placeA, placeB,
    Prod.exists, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte]
  tauto

/-- A finite cover by linear subspaces contains a member covering the given subspace. -/
theorem submodule_finite_cover {ι : Type*} [Fintype ι]
    (S : Submodule ℝ VecR) (K : ι → Submodule ℝ VecR)
    (h : ∀ x ∈ S, ∃ i, x ∈ K i) : ∃ i, S ≤ K i := by
  let L : ι → Submodule ℝ S := fun i => (K i).comap S.subtype
  have hc : ∀ i, IsClosed (L i : Set S) := fun i => (L i).closed_of_finiteDimensional
  have hu : (⋃ i, (L i : Set S)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := h x x.property
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have htop := (L i).eq_top_of_nonempty_interior' hi
  refine ⟨i, ?_⟩
  intro x hx
  have : (⟨x, hx⟩ : S) ∈ L i := by rw [htop]; trivial
  exact this

/-- The actual four place kernels are an antichain, witnessed in the first real block. -/
theorem placeKernel_antichain (p q : Place) (h : placeKernel p ≤ placeKernel q) :
    p = q := by
  let x : VecR := ![-placeA p, 1, 0, 0, 0, 0, 0, 0]
  let y : VecR := ![-placeB p, 0, 1, 0, 0, 0, 0, 0]
  have hx : x ∈ placeKernel p := by
    rw [mem_placeKernel_iff]
    simp [placeModulus, embeddingModulus, x]
  have hy : y ∈ placeKernel p := by
    rw [mem_placeKernel_iff]
    simp [placeModulus, embeddingModulus, y]
  have ha : placeA p = placeA q := by
    have hq := (embeddingModulus_eq_zero_iff _ _ x).mp ((mem_placeKernel_iff q x).mp (h hx))
    have hh : -placeA p + placeA q = 0 := by simpa [x] using hq.1
    linarith
  have hb : placeB p = placeB q := by
    have hq := (embeddingModulus_eq_zero_iff _ _ y).mp ((mem_placeKernel_iff q y).mp (h hy))
    have hh : -placeB p + placeB q = 0 := by simpa [y] using hq.1
    linarith
  rcases p with ⟨e, d⟩
  rcases q with ⟨f, g⟩
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  apply Prod.ext
  · cases e <;> cases f <;> simp only [placeA, Bool.false_eq_true, ↓reduceIte] at ha
    all_goals first | rfl | exfalso; linarith
  · cases d <;> cases g <;> simp only [placeB, Bool.false_eq_true, ↓reduceIte] at hb
    all_goals first | rfl | exfalso; linarith

/-- The normalization comes from the original physical quadratic form. -/
theorem four_moduli_sum (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (y : VecR) :
    embeddingModulus a b y + embeddingModulus a (-b) y +
      embeddingModulus (-a) b y + embeddingModulus (-a) (-b) y = 4 * normSq y := by
  have hna : (-a) ^ 2 = 2 := by simpa only [neg_sq] using ha
  have hnb : (-b) ^ 2 = 3 := by simpa only [neg_sq] using hb
  rw [embeddingModulus_coordinates _ _ _ ha hb,
    embeddingModulus_coordinates _ _ _ ha hnb,
    embeddingModulus_coordinates _ _ _ hna hb,
    embeddingModulus_coordinates _ _ _ hna hnb]
  ring

theorem placeModulus_le_four_norm (p : Place) (y : VecR) :
    placeModulus p y ≤ 4 * normSq y := by
  have hs := four_moduli_sum (placeA p) (placeB p) (placeA_sq p) (placeB_sq p) y
  have h1 := embeddingModulus_nonneg (placeA p) (-placeB p) y
  have h2 := embeddingModulus_nonneg (-placeA p) (placeB p) y
  have h3 := embeddingModulus_nonneg (-placeA p) (-placeB p) y
  unfold placeModulus
  linarith

noncomputable def placeLift (p : Place) (r i : ℝ) : VecR :=
  ![r / 4, placeA p * r / 8, placeB p * r / 12, placeA p * placeB p * r / 24,
    i / 4, placeA p * i / 8, placeB p * i / 12, placeA p * placeB p * i / 24]

theorem placeReal_lift (p : Place) (r i : ℝ) : placeReal p (placeLift p r i) = r := by
  simp only [placeReal, placeLift, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  rw [placeA_sq, placeB_sq]
  ring

theorem placeImag_lift (p : Place) (r i : ℝ) : placeImag p (placeLift p r i) = i := by
  simp only [placeImag, placeLift, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
  ring_nf
  rw [placeA_sq, placeB_sq]
  ring

theorem normSq_placeLift (p : Place) (r i : ℝ) :
    4 * normSq (placeLift p r i) = r ^ 2 + i ^ 2 := by
  simp only [normSq, placeLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  rw [placeA_sq, placeB_sq]
  ring

theorem placeModulus_sub_kernel (p : Place) (y z : VecR) (hz : z ∈ placeKernel p) :
    placeModulus p (y - z) = placeModulus p y := by
  change placeReal p z = 0 ∧ placeImag p z = 0 at hz
  change (placeReal p (y - z)) ^ 2 + (placeImag p (y - z)) ^ 2 =
    (placeReal p y) ^ 2 + (placeImag p y) ^ 2
  rw [map_sub, map_sub, hz.1, hz.2, sub_zero, sub_zero]

theorem placeModulus_le_kernel_distance (p : Place) (y z : VecR)
    (hz : z ∈ placeKernel p) : placeModulus p y ≤ 4 * normSq (y - z) := by
  rw [← placeModulus_sub_kernel p y z hz]
  exact placeModulus_le_four_norm p (y - z)

/-- An explicit original-coordinate vector attains the minimum kernel distance. -/
theorem exists_placeKernel_minimum (p : Place) (y : VecR) :
    ∃ z ∈ placeKernel p, 4 * normSq (y - z) = placeModulus p y := by
  let v := placeLift p (placeReal p y) (placeImag p y)
  refine ⟨y - v, ?_, ?_⟩
  · change placeReal p (y - v) = 0 ∧ placeImag p (y - v) = 0
    simp [v, placeReal_lift, placeImag_lift]
  · rw [sub_sub_cancel]
    exact normSq_placeLift p (placeReal p y) (placeImag p y)

end DesertOctavian.V149
