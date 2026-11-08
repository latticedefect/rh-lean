import CompactEnvelope

namespace DesertOctavian.V164

noncomputable def shellPair (n : ℕ) (i j : ShellIndex n) : PairR :=
  (V162.shellUnitVec n i, V162.shellUnitVec n j)

theorem pairCollisionLinear_shellPair (b : VecR) (n : ℕ) (i j : ShellIndex n)
    (x : VecR) :
    pairCollisionLinear b (shellPair n i j) x =
      V151.collisionLinear b (physicalVec i.1) (physicalVec j.1) x := by
  rw [pairCollisionLinear_apply]
  change star (V162.shellUnitVec n j)
    (star (V162.shellUnitVec n i) (V151.normalizedOuterLinear b x)) =
    V151.normalizedPairLinear (physicalVec i.1) (physicalVec j.1)
      (V151.normalizedOuterLinear b x)
  exact (V162.normalizedPair_eq_shellUnitVec n i j _).symm

/-- The same rational-before-normalization witness is the uniquely forced
multiplier in the fixed real envelope. -/
theorem shell_pair_rational_witness (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j) :
    ∃ a : VecQ, ∃ e d k : Bool,
      V138.FieldUnit a ∧ V138.FieldUnit (castQ a) ∧
      castQ a = forcedMultiplier (physicalVec b.1) (shellPair n i j) ∧
      (∀ x : VecR, pairCollisionLinear (physicalVec b.1) (shellPair n i j) x =
        fieldMul (castQ a) (V146.galoisMap e d k x)) ∧
      shellPair n i j ∈ branchEnvelope (physicalVec b.1) e d k := by
  obtain ⟨a, e, d, k, haQ, haR, hrep, -⟩ :=
    V162.shell_collision_rational_admission n hn m hm b i j hmatch
  have hr : ∀ x : VecR, pairCollisionLinear (physicalVec b.1) (shellPair n i j) x =
      fieldMul (castQ a) (V146.galoisMap e d k x) := by
    intro x
    rw [pairCollisionLinear_shellPair]
    exact hrep x
  refine ⟨a, e, d, k, haQ, haR, multiplier_unique _ _ _ _ _ _ hr, hr, ?_⟩
  apply (branchEnvelope_iff_witness _ _ e d k).mpr
  refine ⟨V162.shellUnitVec_norm n hn i, V162.shellUnitVec_norm n hn j, ?_, castQ a, haR, hr⟩
  intro x
  rw [pairCollisionLinear_shellPair]
  exact (V162.outerProfileMatch_iff_pb n hn m hm b i j).mp hmatch x

theorem shellPair_mem_collisionEnvelope (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j) :
    shellPair n i j ∈ collisionEnvelope (physicalVec b.1) := by
  obtain ⟨a, e, d, k, haQ, haR, ha, hr, hp⟩ :=
    shell_pair_rational_witness n hn m hm b i j hmatch
  exact (mem_collisionEnvelope_iff _ _).mpr ⟨e, d, k, hp⟩

/-- Undo normalization in the original stored integer coordinates. -/
theorem dilate_shellUnitVec (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n) :
    (12 * Real.sqrt (n : ℝ)) • V162.shellUnitVec n i = castZ i.1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnR)
  have hscale : (12 * Real.sqrt (n : ℝ)) *
      ((Real.sqrt (n : ℝ))⁻¹ * (1 / 12 : ℝ)) = 1 := by field_simp [hs]
  simp only [V162.shellUnitVec, physicalVec, smul_smul, hscale, one_smul]

theorem raw_pair_eq_dilate (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n) :
    (castZ i.1, castZ j.1) = (12 * Real.sqrt (n : ℝ)) • shellPair n i j := by
  apply Prod.ext
  · exact (dilate_shellUnitVec n hn i).symm
  · exact (dilate_shellUnitVec n hn j).symm

/-- The set is fixed by the outer; all positive shells use its literal dilation. -/
theorem raw_pair_mem_dilated_envelope (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j) :
    (castZ i.1, castZ j.1) ∈
      (fun p : PairR => (12 * Real.sqrt (n : ℝ)) • p) ''
        collisionEnvelope (physicalVec b.1) := by
  exact ⟨shellPair n i j, shellPair_mem_collisionEnvelope n hn m hm b i j hmatch,
    (raw_pair_eq_dilate n hn i j).symm⟩

/-- One strictly positive Gram margin works across every return shell for a
fixed actual nonpreserving outer. It is not asserted uniform over all outers. -/
theorem actual_shell_uniform_gram (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (houter : ¬ V159.preservingProfile m hm b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n),
      V158.outerProfileMatch n hn m hm b i j →
        δ ≤ V133.gram2 (V162.shellUnitVec n j) (octConj (V162.shellUnitVec n i)) := by
  have hnot : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear (physicalVec b.1) x) = fieldNormPoly x :=
    fun h => houter ((V162.preservingProfile_iff_pb m hm b).mpr h)
  obtain ⟨δ, hδ, hbound⟩ := collisionEnvelope_uniform_gram_pos (physicalVec b.1) hnot
  refine ⟨δ, hδ, ?_⟩
  intro n hn i j hmatch
  exact hbound (shellPair n i j) (shellPair_mem_collisionEnvelope n hn m hm b i j hmatch)

end DesertOctavian.V164
