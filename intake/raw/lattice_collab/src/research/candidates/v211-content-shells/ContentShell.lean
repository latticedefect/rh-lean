import ContentDescent

namespace DesertOctavian.V211
noncomputable section
open Classical
open scoped BigOperators

instance coefficientShellFintype (n : ℕ) : Fintype (V171.CoefficientShell n) :=
  Fintype.ofEquiv (ShellIndex n) (V171.coefficientShellEquiv n).symm

instance contentIndexFintype (p e : ℕ) : Fintype (ContentIndex p e) := by
  unfold ContentIndex
  infer_instance

theorem contentExponent_bound (e : ℕ) (r : ContentExponent e) : 2 * r.val ≤ e := by
  have := r.isLt
  omega

def assembleCoefficient (p e : ℕ) (z : ContentIndex p e) : VecZ :=
  (p : ℤ) ^ z.1.val • z.2.val.val

theorem assembleCoefficient_norm (p e : ℕ) (z : ContentIndex p e) :
    latticeN (assembleCoefficient p e z) = (p : ℤ) ^ e := by
  rw [assembleCoefficient, latticeN_zsmul, z.2.val.property]
  push_cast
  rw [← pow_mul, ← pow_add]
  congr 1
  have := contentExponent_bound e z.1
  omega

/-- Reconstruct the original shell index, rather than a projective image. -/
def assemble (p e : ℕ) (z : ContentIndex p e) : ShellIndex (p ^ e) :=
  V171.coefficientShellEquiv (p ^ e)
    ⟨assembleCoefficient p e z, by exact_mod_cast assembleCoefficient_norm p e z⟩

@[simp] theorem assemble_val (p e : ℕ) (z : ContentIndex p e) :
    (assemble p e z).val = latticeVec (assembleCoefficient p e z) := rfl

theorem assemble_bijective (p e : ℕ) (hp : p.Prime) :
    Function.Bijective (assemble p e) := by
  constructor
  · intro z w h
    have hc := V171.latticeVec_injective (congrArg Subtype.val h)
    rcases z with ⟨r, d, hd⟩
    rcases w with ⟨s, f, hf⟩
    obtain ⟨hrs, hdf⟩ := content_unique p hp r.val s.val d.val f.val hd hf hc
    have hr : r = s := Fin.ext hrs
    subst s
    have hD : d = f := Subtype.ext hdf
    subst f
    rfl
  · intro i
    let c := (V171.coefficientShellEquiv (p ^ e)).symm i
    have hc : latticeN c.val = (p : ℤ) ^ e := by exact_mod_cast c.property
    obtain ⟨r, d, hr, hd, he, hn⟩ := content_exists p e hp c.val hc
    let z : ContentIndex p e :=
      ⟨⟨r, by omega⟩, ⟨⟨d, by exact_mod_cast hn⟩, hd⟩⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change latticeVec ((p : ℤ) ^ r • d) = i.val
    rw [← he]
    exact congrArg Subtype.val ((V171.coefficientShellEquiv (p ^ e)).apply_symm_apply i)

/-- A full finite-shell equivalence, with each original multiplicity retained. -/
def contentShellEquiv (p e : ℕ) (hp : p.Prime) :
    ContentIndex p e ≃ ShellIndex (p ^ e) :=
  Equiv.ofBijective (assemble p e) (assemble_bijective p e hp)

@[simp] theorem contentShellEquiv_apply (p e : ℕ) (hp : p.Prime)
    (z : ContentIndex p e) : contentShellEquiv p e hp z = assemble p e z := rfl

def residualShell (p e : ℕ) (z : ContentIndex p e) :
    ShellIndex (p ^ (e - 2 * z.1.val)) :=
  V171.coefficientShellEquiv _ z.2.val

theorem assemble_physical (p e : ℕ) (z : ContentIndex p e) :
    physicalVec (assemble p e z).val =
      (p : ℝ) ^ z.1.val • physicalVec (residualShell p e z).val := by
  change physicalVec (latticeVec ((p : ℤ) ^ z.1.val • z.2.val.val)) = _
  rw [physical_lattice_zsmul]
  push_cast
  rfl

theorem primePower_one_le (p : ℕ) (hp : p.Prime) (e : ℕ) : 1 ≤ p ^ e :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e hp.ne_zero)

/-- The entire normalized sphere map survives the content decomposition. -/
theorem content_shellMap (p e : ℕ) (hp : p.Prime) (z : ContentIndex p e) :
    V158.shellMap (p ^ e) (primePower_one_le p hp e) (contentShellEquiv p e hp z) =
      V158.shellMap (p ^ (e - 2 * z.1.val))
        (primePower_one_le p hp _) (residualShell p e z) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact actual_shellMap_of_pos_proportional _ _ _ _ _ _
    ((p : ℝ) ^ z.1.val) (by positivity) (assemble_physical p e z)

theorem content_profile (p e : ℕ) (hp : p.Prime) (z : ContentIndex p e)
    (y : ClockSphere) :
    sphereFieldNorm (V158.shellMap (p ^ e) (primePower_one_le p hp e)
      (contentShellEquiv p e hp z) y) =
    sphereFieldNorm (V158.shellMap (p ^ (e - 2 * z.1.val))
      (primePower_one_le p hp _) (residualShell p e z) y) := by
  rw [content_shellMap]

/-- Exact counting across all primitive layers, including exponent-zero residuals. -/
theorem content_card (p e : ℕ) (hp : p.Prime) :
    Fintype.card (ShellIndex (p ^ e)) =
      ∑ r : ContentExponent e,
        Fintype.card {d : V171.CoefficientShell (p ^ (e - 2 * r.val)) //
          PPrimitive p d.val} := by
  rw [← Fintype.card_congr (contentShellEquiv p e hp)]
  exact Fintype.card_sigma

/-- Every original test value is reindexed once; no image quotient is taken. -/
theorem content_sum {M : Type*} [AddCommMonoid M] (p e : ℕ) (hp : p.Prime)
    (f : ShellIndex (p ^ e) → M) :
    (∑ i, f i) = ∑ z : ContentIndex p e, f (contentShellEquiv p e hp z) :=
  (Equiv.sum_comp (contentShellEquiv p e hp) f).symm

theorem content_pair_sum {M : Type*} [AddCommMonoid M] (p e : ℕ) (hp : p.Prime)
    (f : ShellIndex (p ^ e) → ShellIndex (p ^ e) → M) :
    (∑ i, ∑ j, f i j) =
      ∑ z : ContentIndex p e, ∑ w : ContentIndex p e,
        f (contentShellEquiv p e hp z) (contentShellEquiv p e hp w) := by
  rw [content_sum p e hp (fun i => ∑ j, f i j)]
  apply Finset.sum_congr rfl
  intro z _
  exact content_sum p e hp _

/-- The original signed-history normalization remains at p^e after reindexing. -/
theorem signedHistoryCoefficient_content (p e : ℕ) (hp : p.Prime) :
    V158.signedHistoryCoefficient (p ^ e) (primePower_one_le p hp e) =
    (V158.shellCard 2 * V158.shellCard 3 * V158.shellCard (p ^ e) *
      collisionNormalization (p ^ e))⁻¹ *
      ∑ h : V158.JointHistory, ∑ z : ContentIndex p e, ∑ w : ContentIndex p e,
        V158.historySign h *
          (if V158.fullProfileMatch (p ^ e) (primePower_one_le p hp e) h
            (contentShellEquiv p e hp z) (contentShellEquiv p e hp w) then 1 else 0) := by
  rw [V158.signedHistoryCoefficient_source]
  apply congrArg (fun s : ℝ =>
    (V158.shellCard 2 * V158.shellCard 3 * V158.shellCard (p ^ e) *
      collisionNormalization (p ^ e))⁻¹ * s)
  apply Finset.sum_congr rfl
  intro h _
  exact content_pair_sum p e hp _

end
end DesertOctavian.V211
