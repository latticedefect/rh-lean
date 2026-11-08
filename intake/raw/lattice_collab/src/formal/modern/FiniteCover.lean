import ActualProjection
import CompactEnvelope

namespace DesertOctavian.V168

/-- Compactness converts local original-coordinate injection into a finite
cover by pieces of the intended set, including the empty-set case. -/
theorem compact_finite_original_projection_cover (S : Set V164.PairR)
    (hS : IsCompact S)
    (hlocal : ∀ p ∈ S, ∃ I : Finset V164.PairCoord, I.card ≤ 4 ∧
      ∃ U : Set V164.PairR, IsOpen U ∧ p ∈ U ∧
        Set.InjOn (originalProjection I) (S ∩ U)) :
    ∃ N : ℕ, ∃ E : Fin N → Set V164.PairR,
      ∃ axes : Fin N → Finset V164.PairCoord,
        S = ⋃ r : Fin N, E r ∧
        (∀ r, (axes r).card ≤ 4) ∧
        ∀ r, Set.InjOn (originalProjection (axes r)) (E r) := by
  classical
  choose axes hcard U hU hpU hinj using fun p : S => hlocal p p.property
  have hcover : S ⊆ ⋃ p : S, U p := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U hU hcover
  let idx := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, (fun r => S ∩ U (idx r).val),
    (fun r => axes (idx r).val), ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
      refine Set.mem_iUnion.mpr ⟨(Fintype.equivFin ↥s) ⟨q, hqs⟩, ?_⟩
      simpa only [idx, Equiv.symm_apply_apply] using And.intro hp hpq
    · intro p hp
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
      exact hr.1
  · intro r
    exact hcard _
  · intro r
    exact hinj _

/-- Selected original coordinates remain injective on every nonzero scalar
dilation of a piece; no new coordinate choice is made after the dilation. -/
theorem original_projection_injOn_dilation (I : Finset V164.PairCoord)
    (S : Set V164.PairR) (hS : Set.InjOn (originalProjection I) S)
    (t : ℝ) (ht : t ≠ 0) :
    Set.InjOn (originalProjection I) ((fun p : V164.PairR => t • p) '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hp : originalProjection I x = originalProjection I y := by
    have h := congrArg (fun v : I → ℝ => t⁻¹ • v) hxy
    simpa only [map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] using h
  exact congrArg (fun p : V164.PairR => t • p) (hS hx hy hp)

theorem branch_finite_original_projection_cover (b : VecR) (hb : b ≠ 0)
    (e d k : Bool)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x) :
    ∃ N : ℕ, ∃ E : Fin N → Set V164.PairR,
      ∃ axes : Fin N → Finset V164.PairCoord,
        V164.branchEnvelope b e d k = ⋃ r : Fin N, E r ∧
        (∀ r, (axes r).card ≤ 4) ∧
        ∀ r, Set.InjOn (originalProjection (axes r)) (E r) :=
  compact_finite_original_projection_cover _ (V164.isCompact_branchEnvelope b e d k)
    (fun p hp => branch_local_original_projection b hb e d k houter p hp)

/-- A finite cover of the entire exact eight-label envelope by pieces with
injective projections onto at most four original coordinates. N, pieces and
axes are fixed before every positive dilation; empty branches are permitted. -/
theorem collisionEnvelope_finite_original_projection_cover (b : VecR) (hb : b ≠ 0)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x) :
    ∃ N : ℕ, ∃ E : Fin N → Set V164.PairR,
      ∃ axes : Fin N → Finset V164.PairCoord,
        V164.collisionEnvelope b = ⋃ r : Fin N, E r ∧
        (∀ r, (axes r).card ≤ 4) ∧
        ∀ r (t : ℝ), 0 < t →
          Set.InjOn (originalProjection (axes r))
            ((fun p : V164.PairR => t • p) '' E r) := by
  classical
  let Label := Bool × (Bool × Bool)
  have hbranch (l : Label) := branch_finite_original_projection_cover
    b hb l.1 l.2.1 l.2.2 houter
  choose n E axes hE hcard hinj using hbranch
  let J := (l : Label) × Fin (n l)
  let idx := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, (fun r => E (idx r).1 (idx r).2),
    (fun r => axes (idx r).1 (idx r).2), ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨e, d, k, hp⟩ := (V164.mem_collisionEnvelope_iff b p).mp hp
      have hp' : p ∈ ⋃ r : Fin (n (e, d, k)), E (e, d, k) r := by
        rwa [← hE (e, d, k)]
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp'
      refine Set.mem_iUnion.mpr ⟨(Fintype.equivFin J) ⟨(e, d, k), r⟩, ?_⟩
      have hi : idx ((Fintype.equivFin J) ⟨(e, d, k), r⟩) =
          (⟨(e, d, k), r⟩ : J) := (Fintype.equivFin J).symm_apply_apply _
      rw [hi]
      exact hr
    · intro p hp
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
      apply (V164.mem_collisionEnvelope_iff b p).mpr
      refine ⟨(idx r).1.1, (idx r).1.2.1, (idx r).1.2.2, ?_⟩
      rw [hE (idx r).1]
      exact Set.mem_iUnion.mpr ⟨(idx r).2, hr⟩
  · intro r
    exact hcard _ _
  · intro r t ht
    exact original_projection_injOn_dilation _ _ (hinj _ _) t (ne_of_gt ht)

end DesertOctavian.V168
