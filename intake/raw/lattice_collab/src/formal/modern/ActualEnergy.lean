import AdmissionEnergy
import PlaceCoupling

namespace DesertOctavian.V165

theorem galoisLinear_norm (e d k : Bool) (x : VecR) :
    normSq (V160.galoisLinear e d k x) = normSq x := by
  cases e <;> cases d <;> cases k <;>
    simp [V160.galoisLinear, V146.galoisMap, V146.galoisSign, normSq]

theorem normSq_neg_vec (x : VecR) : normSq (-x) = normSq x := by
  rw [← neg_one_smul ℝ x, normSq_smul]
  ring

/-- The inverse of the literal Galois-after-inverse-outer map. -/
noncomputable def forwardOuterGalois (b : VecR) (e d k : Bool) : VecR →ₗ[ℝ] VecR :=
  (V151.normalizedOuterLinear b).comp (V160.galoisLinear e d k)

theorem forward_inverseOuterGalois (b : VecR) (hb : b ≠ 0) (e d k : Bool) (x : VecR) :
    forwardOuterGalois b e d k (V160.inverseOuterGalois b e d k x) = x := by
  exact V160.inverseOuterGalois_left_inverse b e d k (ne_of_gt (normSq_pos b hb)) x

theorem inverse_forwardOuterGalois (b : VecR) (hb : b ≠ 0) (e d k : Bool) (x : VecR) :
    V160.inverseOuterGalois b e d k (forwardOuterGalois b e d k x) = x := by
  change V160.galoisLinear e d k
    (-(V151.normalizedOuterLinear b
      (V151.normalizedOuterLinear b (V160.galoisLinear e d k x)))) = x
  have h := LinearMap.congr_fun
    (V151.normalizedOuterLinear_inverse_left b (ne_of_gt (normSq_pos b hb)))
    (V160.galoisLinear e d k x)
  change -(V151.normalizedOuterLinear b
    (V151.normalizedOuterLinear b (V160.galoisLinear e d k x))) =
      V160.galoisLinear e d k x at h
  rw [h, V160.galoisLinear_involutive]

theorem inverseOuterGalois_norm (b : VecR) (hb : b ≠ 0) (e d k : Bool) (x : VecR) :
    normSq (V160.inverseOuterGalois b e d k x) = normSq x := by
  change normSq (V160.galoisLinear e d k (-(V151.normalizedOuterLinear b x))) = _
  rw [galoisLinear_norm, normSq_neg_vec,
    V151.normalizedOuterLinear_norm b x (ne_of_gt (normSq_pos b hb))]

/-- Every admitted multiplier, with no field-unit restriction, has an energy
operator commuting with the actual inverse outer followed by any Galois label. -/
theorem actual_admitted_fieldEnergy_commutes (b : VecR) (hb : b ≠ 0)
    (e d k : Bool) (a : VecR)
    (ha : a ∈ V160.admissionSubmodule (V160.inverseOuterGalois b e d k)) (x : VecR) :
    V160.inverseOuterGalois b e d k (fieldMul (fieldEnergy a) x) =
      fieldMul (fieldEnergy a) (V160.inverseOuterGalois b e d k x) := by
  exact fieldEnergy_commutes (V160.inverseOuterGalois b e d k)
    (forwardOuterGalois b e d k) (inverse_forwardOuterGalois b hb e d k)
    (inverseOuterGalois_norm b hb e d k) a
    ((V160.mem_admissionSubmodule_iff _ a).mp ha) x

/-- A nonzero actual place block forces equal energies for every multiplier in
the entire admission submodule. This is not restricted to its unit locus. -/
theorem actual_admitted_placeModulus_eq (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p q : V149.Place) (hmix : MixesPlaces (V160.inverseOuterGalois b e d k) p q)
    (a : VecR) (ha : a ∈ V160.admissionSubmodule (V160.inverseOuterGalois b e d k)) :
    V149.placeModulus p a = V149.placeModulus q a := by
  apply placeModulus_eq_of_commutes_of_mixes (V160.inverseOuterGalois b e d k) a p q
    (fun x => actual_admitted_fieldEnergy_commutes b hb e d k a ha x) hmix

/-- One admitted multiplier separating two place energies rules out that entire
mixing block of the actual operator. -/
theorem actual_energy_separation_forbids_mixing (b : VecR) (hb : b ≠ 0)
    (e d k : Bool) (p q : V149.Place) (a : VecR)
    (ha : a ∈ V160.admissionSubmodule (V160.inverseOuterGalois b e d k))
    (hsep : V149.placeModulus p a ≠ V149.placeModulus q a) :
    ¬ MixesPlaces (V160.inverseOuterGalois b e d k) p q := by
  intro hmix
  exact hsep (actual_admitted_placeModulus_eq b hb e d k p q hmix a ha)

end DesertOctavian.V165
