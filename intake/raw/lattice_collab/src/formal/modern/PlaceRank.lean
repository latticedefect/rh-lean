import RankModel
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace DesertOctavian.V166

private theorem planeNorm_zero_iff (v : Plane) : planeNorm v = 0 ↔ v = 0 := by
  rcases v with ⟨x, y⟩
  constructor
  · intro h
    have hx : x = 0 := by dsimp [planeNorm] at h; nlinarith [sq_nonneg y]
    have hy : y = 0 := by dsimp [planeNorm] at h; nlinarith [sq_nonneg x]
    simp [hx, hy]
  · intro h
    rw [h]
    norm_num [planeNorm]

private theorem zero_of_norm_eq (a : Model) (p q : V149.Place)
    (h : planeNorm (a p) = planeNorm (a q)) (hp : a p = 0) : a q = 0 := by
  apply (planeNorm_zero_iff _).mp
  rw [← h, hp]
  norm_num [planeNorm]

private theorem four_places (p q : V149.Place) (hpq : p ≠ q) :
    ∃ r s : V149.Place, p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ∀ t : V149.Place, t = p ∨ t = q ∨ t = r ∨ t = s := by
  fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide

private noncomputable def evalPair (K : Submodule ℝ Model) (p q : V149.Place) :
    K →ₗ[ℝ] (Plane × Plane) where
  toFun a := (a.val p, a.val q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_le_four_of_pair (K : Submodule ℝ Model) (p q : V149.Place)
    (hzero : ∀ a ∈ K, a p = 0 → a q = 0 → a = 0) : Module.finrank ℝ K ≤ 4 := by
  have hinj : Function.Injective (evalPair K p q) := by
    apply (evalPair K p q).ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply Subtype.ext
    apply hzero a a.property
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Plane, Module.finrank_prod] using hh

private theorem modelSingle_self (p : V149.Place) (v : Plane) :
    modelSingle p v p = v := by simp [modelSingle]

private theorem modelSingle_other (p q : V149.Place) (v : Plane) (h : p ≠ q) :
    modelSingle q v p = 0 := by simp [modelSingle, h]

private theorem modelNorm_single (p : V149.Place) (v : Plane) :
    modelNorm (modelSingle p v) = planeNorm v := by
  classical
  unfold modelNorm
  rw [Finset.sum_eq_single p]
  · rw [modelSingle_self]
  · intro q _ hq
    rw [modelSingle_other q p v hq]
    norm_num [planeNorm]
  · simp

private theorem modelInner_single_right (x : Model) (p : V149.Place) (v : Plane) :
    modelInner x (modelSingle p v) = planeInner (x p) v := by
  classical
  unfold modelInner
  rw [Finset.sum_eq_single p]
  · rw [modelSingle_self]
  · intro q _ hq
    rw [modelSingle_other q p v hq]
    simp [planeInner]
  · simp

private theorem scalar_zero_of_place_zero (F : Model →ₗ[ℝ] Model)
    (a : Model) (p : V149.Place) (hp : a p = 0) (c : ℝ)
    (hc : ∀ x, 2 * modelInner (modelMul a (F x)) x = c * modelNorm x) : c = 0 := by
  have h := hc (modelSingle p (1, 0))
  rw [modelInner_single_right, modelNorm_single] at h
  simpa [modelMul, hp, planeMul, planeInner, planeNorm] using h.symm

private theorem scalar_diagonal (F : Model →ₗ[ℝ] Model) (a : Model)
    (hc : ∀ x, 2 * modelInner (modelMul a (F x)) x = 0 * modelNorm x)
    (p : V149.Place) :
    (F (modelSingle p (1, 0)) p).1 * (a p).1 -
      (F (modelSingle p (1, 0)) p).2 * (a p).2 = 0 := by
  have h := hc (modelSingle p (1, 0))
  rw [modelInner_single_right] at h
  dsimp [modelMul, planeMul, planeInner] at h
  nlinarith

private theorem isolated_column_norm (F : Model →ₗ[ℝ] Model)
    (hiso : ∀ x, modelNorm (F x) = modelNorm x) (p : V149.Place)
    (hp : ∀ q, q ≠ p → ¬ ModelMixes F q p) :
    planeNorm (F (modelSingle p (1, 0)) p) = 1 := by
  have h := hiso (modelSingle p (1, 0))
  rw [modelNorm_single] at h
  have hsum : modelNorm (F (modelSingle p (1, 0))) =
      planeNorm (F (modelSingle p (1, 0)) p) := by
    classical
    unfold modelNorm
    apply Finset.sum_eq_single p
    · intro q _ hq
      have hz : F (modelSingle p (1, 0)) q = 0 := by
        by_contra hn
        exact hp q hq ⟨(1, 0), hn⟩
      simp [hz, planeNorm]
    · simp
  rw [hsum] at h
  simpa [planeNorm] using h

private noncomputable def singletonReadout (w v : Plane) : ℝ :=
  w.2 * v.1 + w.1 * v.2

private theorem zero_of_diagonal_readout (w v : Plane) (hw : planeNorm w = 1)
    (hd : w.1 * v.1 - w.2 * v.2 = 0) (hr : singletonReadout w v = 0) : v = 0 := by
  apply Prod.ext
  · change v.1 = 0
    calc
      v.1 = (w.1 ^ 2 + w.2 ^ 2) * v.1 := by rw [show w.1 ^ 2 + w.2 ^ 2 = 1 from hw]; ring
      _ = w.1 * (w.1 * v.1 - w.2 * v.2) + w.2 * singletonReadout w v := by
        dsimp [singletonReadout]; ring
      _ = 0 := by rw [hd, hr]; ring
  · change v.2 = 0
    calc
      v.2 = (w.1 ^ 2 + w.2 ^ 2) * v.2 := by rw [show w.1 ^ 2 + w.2 ^ 2 = 1 from hw]; ring
      _ = -w.2 * (w.1 * v.1 - w.2 * v.2) + w.1 * singletonReadout w v := by
        dsimp [singletonReadout]; ring
      _ = 0 := by rw [hd, hr]; ring

private noncomputable def mixedReadout (K : Submodule ℝ Model)
    (p r s : V149.Place) (w z : Plane) : K →ₗ[ℝ] (Plane × (ℝ × ℝ)) where
  toFun a := (a.val p, singletonReadout w (a.val r), singletonReadout z (a.val s))
  map_add' a b := by
    ext <;> simp [singletonReadout, mul_add] <;> ring
  map_smul' c a := by
    ext <;> simp [singletonReadout, mul_add, mul_left_comm]

private theorem finrank_le_four_of_isolated (F : Model →ₗ[ℝ] Model)
    (K : Submodule ℝ Model) (p q r s : V149.Place)
    (hcover : ∀ t : V149.Place, t = p ∨ t = q ∨ t = r ∨ t = s)
    (hpq : ∀ a ∈ K, planeNorm (a p) = planeNorm (a q))
    (hiso : ∀ x, modelNorm (F x) = modelNorm x)
    (hscalar : ∀ a ∈ K, ∃ c : ℝ,
      ∀ x, 2 * modelInner (modelMul a (F x)) x = c * modelNorm x)
    (hr : ∀ t, t ≠ r → ¬ ModelMixes F t r)
    (hs : ∀ t, t ≠ s → ¬ ModelMixes F t s) : Module.finrank ℝ K ≤ 4 := by
  let w := F (modelSingle r (1, 0)) r
  let z := F (modelSingle s (1, 0)) s
  have hw : planeNorm w = 1 := isolated_column_norm F hiso r hr
  have hz : planeNorm z = 1 := isolated_column_norm F hiso s hs
  have hinj : Function.Injective (mixedReadout K p r s w z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    have hap : a.val p = 0 := congrArg Prod.fst ha
    have har : singletonReadout w (a.val r) = 0 := congrArg (fun x => x.2.1) ha
    have has : singletonReadout z (a.val s) = 0 := congrArg (fun x => x.2.2) ha
    obtain ⟨c, hc⟩ := hscalar a a.property
    have hc0 := scalar_zero_of_place_zero F a p hap c hc
    subst c
    have haq : a.val q = 0 := zero_of_norm_eq a p q (hpq a a.property) hap
    have har0 : a.val r = 0 := zero_of_diagonal_readout w (a.val r) hw
      (scalar_diagonal F a hc r) har
    have has0 : a.val s = 0 := zero_of_diagonal_readout z (a.val s) hz
      (scalar_diagonal F a hc s) has
    apply Subtype.ext
    funext t
    rcases hcover t with h | h | h | h <;> subst t
    · exact hap
    · exact haq
    · exact har0
    · exact has0
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Plane, Module.finrank_prod] using hh

/-- A nonzero off-diagonal place block forces the entire admitted multiplier
submodule to have real dimension at most four. No unit, representation or
nonzero-coordinate hypothesis is imposed on its elements. -/
theorem model_admission_finrank_le_four (F : Model →ₗ[ℝ] Model)
    (K : Submodule ℝ Model)
    (hiso : ∀ x, modelNorm (F x) = modelNorm x)
    (hscalar : ∀ a ∈ K, ∃ c : ℝ,
      ∀ x, 2 * modelInner (modelMul a (F x)) x = c * modelNorm x)
    (henergy : ∀ p q, ModelMixes F p q →
      ∀ a ∈ K, planeNorm (a p) = planeNorm (a q))
    (hmix : ∃ p q, p ≠ q ∧ ModelMixes F p q) : Module.finrank ℝ K ≤ 4 := by
  classical
  obtain ⟨p, q, hpq, hm⟩ := hmix
  have hpqn := henergy p q hm
  obtain ⟨r, s, hpr, hps, hqr, hqs, hrs, hcover⟩ := four_places p q hpq
  by_cases hprn : ∀ a ∈ K, planeNorm (a p) = planeNorm (a r)
  · apply finrank_le_four_of_pair K p s
    intro a ha hap has
    have haq := zero_of_norm_eq a p q (hpqn a ha) hap
    have har := zero_of_norm_eq a p r (hprn a ha) hap
    funext t
    rcases hcover t with h | h | h | h <;> subst t
    · exact hap
    · exact haq
    · exact har
    · exact has
  by_cases hpsn : ∀ a ∈ K, planeNorm (a p) = planeNorm (a s)
  · apply finrank_le_four_of_pair K p r
    intro a ha hap har
    have haq := zero_of_norm_eq a p q (hpqn a ha) hap
    have has := zero_of_norm_eq a p s (hpsn a ha) hap
    funext t
    rcases hcover t with h | h | h | h <;> subst t
    · exact hap
    · exact haq
    · exact har
    · exact has
  by_cases hrsn : ∀ a ∈ K, planeNorm (a r) = planeNorm (a s)
  · apply finrank_le_four_of_pair K p r
    intro a ha hap har
    have haq := zero_of_norm_eq a p q (hpqn a ha) hap
    have has := zero_of_norm_eq a r s (hrsn a ha) har
    funext t
    rcases hcover t with h | h | h | h <;> subst t
    · exact hap
    · exact haq
    · exact har
    · exact has
  apply finrank_le_four_of_isolated F K p q r s hcover hpqn hiso hscalar
  · intro t ht hmix
    have htr := henergy t r hmix
    rcases hcover t with h | h | h | h <;> subst t
    · exact hprn htr
    · exact hprn (fun a ha => (hpqn a ha).trans (htr a ha))
    · exact ht rfl
    · exact hrsn (fun a ha => (htr a ha).symm)
  · intro t ht hmix
    have hts := henergy t s hmix
    rcases hcover t with h | h | h | h <;> subst t
    · exact hpsn hts
    · exact hpsn (fun a ha => (hpqn a ha).trans (hts a ha))
    · exact hrsn hts
    · exact ht rfl

end DesertOctavian.V166
