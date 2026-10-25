/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.SpectralBridge

/-!
# RHClose.Interlacing — Cauchy interlacing from the tree's own Courant–Fischer

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search, run properly (2026-09-04, after a first attempt that grepped only the project word
"interlac" and therefore did not count).** Under the MATHEMATICAL names, over Mathlib:
`Poincare separation` 0, `courant` 0, `fischer` 0, `eigenvalues_submatrix` 0, `weyl_inequality` 0,
`eigenvalues_le`/`eigenvalues_mono` 0; what Mathlib has is only the TOP-eigenvalue Rayleigh
characterisation (`Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`) and
`Matrix.IsHermitian.submatrix` (a principal submatrix of a Hermitian matrix is Hermitian, with NO
eigenvalue relation). So Cauchy interlacing and Poincaré separation are genuinely absent from
Mathlib. **They are NOT absent from this tree.** `RiemannHypothesis/SpectralBridge.lean` already
proves the full Courant–Fischer identification (`minmaxEig_eq_eigenvalues`, line 455) together with
`minmaxEig_mono`, `minmaxEig_smul`, `minmaxEig_complement`, and the whole witness/pigeonhole
toolkit (`le_minmaxEig_of_finset`, `minmaxEig_le_of_finset`, `exists_nonzero_mem_of_finrank_pos`,
`exists_submodule_finrank_eq`, `infRQ_mono`). This file is a LEAF on that work, not a new build.

## Why (Tom, 2026-09-04: "quasicrystal that embeds into each other and resonance frequencies in
longer range")

`RHClose/SpectralDoor.lean` closes RH from a sequence of symmetric matrices whose characteristic
polynomials converge to `Ξ`. Symmetry gives real-rootedness at every stage for free; it says nothing
about WHERE the new roots go as the sequence grows. Nested quasicrystal shells give nested operators
— each shell's compression is the previous one — and for symmetric operators nesting forces
INTERLACING: every inflation step inserts the new eigenvalues strictly between the old ones. That is
the control the door's convergence half needs, and it is the direction the record has always pointed
at (the inflation/width direction; the LEVEL tower is proved zero-free, H-283).

## What is stated here

`compress T V` — the compression of `T` to a subspace, `P_V ∘ T ∘ P_V` restricted. Then, in the
tree's own `minmaxEig` coordinates:

* `minmaxEig_compress_le` — the EASY half: the max–min over subspaces of `V` runs over fewer
  subspaces than the max–min over all of `Vec n`, so the compression's `k`-th value is `≤` the
  ambient one. Pure `csSup` monotonicity over a smaller set.
* `le_minmaxEig_compress` — the HARD half (`λ_{k+1}(T) ≤ λ_k(T|_V)` for `V` of codimension 1): the
  dimension-count pigeonhole against the span of the bottom eigenvectors, exactly the argument
  `minmaxEig_le_of_finset` already runs in `SpectralBridge`.
* `cauchy_interlacing` — the two together.
-/

namespace RHClose.Interlacing

open RiemannHypothesis.SpectralBridge
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

/-- The compression of `T` to the subspace `V`: `P_V ∘ T` restricted to `V`, as an operator on
`Vec n` supported on `V` (so the same `minmaxEig` machinery applies without changing the ambient
space). -/
def compress (T : Vec n →ₗ[ℝ] Vec n) (V : Submodule ℝ (Vec n))
    [V.HasOrthogonalProjection] : Vec n →ₗ[ℝ] Vec n :=
  (V.starProjection : Vec n →ₗ[ℝ] Vec n) ∘ₗ T ∘ₗ (V.starProjection : Vec n →ₗ[ℝ] Vec n)

/-- The compression of a symmetric operator is symmetric. -/
theorem compress_isSymmetric {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (V : Submodule ℝ (Vec n)) [V.HasOrthogonalProjection] :
    (compress T V).IsSymmetric := by
  intro x y
  simp only [compress, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Submodule.inner_starProjection_left_eq_right, hT,
    Submodule.inner_starProjection_left_eq_right]

/-- **The easy half of interlacing.** The compression's `k`-th max–min value never exceeds the
ambient one: the supremum defining it ranges over a SUBSET of the subspaces (those inside `V`). -/
theorem minmaxEig_compress_le {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ) (V : Submodule ℝ (Vec n)) [V.HasOrthogonalProjection]
    (k : ℕ) :
    minmaxEig (compress T V) k ≤ minmaxEig T k := by
  have hinner : ∀ x : Vec n, ⟪x, compress T V x⟫_ℝ
      = ⟪(V.starProjection : Vec n →ₗ[ℝ] Vec n) x,
          T ((V.starProjection : Vec n →ₗ[ℝ] Vec n) x)⟫_ℝ := by
    intro x
    simp only [compress, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [← Submodule.inner_starProjection_left_eq_right]
  have hC0 : ∀ x : Vec n, 0 ≤ ⟪x, compress T V x⟫_ℝ := by
    intro x; rw [hinner x]; exact h0 _
  have hTk_nonneg : 0 ≤ minmaxEig T k := by
    rcases Set.eq_empty_or_nonempty
        {r : ℝ | ∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = k + 1 ∧ r = infRQ T W}
        with he | hne
    · rw [minmaxEig, he, Real.sSup_empty]
    · obtain ⟨r, W, hW, rfl⟩ := hne
      exact (infRQ_nonneg h0 W).trans (le_csSup (minmaxEig_set_bddAbove h0 h1 k) ⟨W, hW, rfl⟩)
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | ∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = k + 1 ∧ r = infRQ (compress T V) W}
      with he | hne
  · rw [minmaxEig, he, Real.sSup_empty]; exact hTk_nonneg
  · apply csSup_le hne
    rintro r ⟨W, hW, rfl⟩
    by_cases hcase : ∃ x ∈ W, x ≠ 0 ∧ (V.starProjection : Vec n →ₗ[ℝ] Vec n) x = 0
    · obtain ⟨x, hxW, hx0, hPx0⟩ := hcase
      have hcx0 : compress T V x = 0 := by
        simp only [compress, LinearMap.comp_apply, hPx0, map_zero]
      have hrq0 : rq (compress T V) x = 0 := by simp [rq, hcx0]
      have hle0 : infRQ (compress T V) W ≤ 0 := hrq0 ▸ infRQ_le hC0 hxW hx0
      exact hle0.trans hTk_nonneg
    · push_neg at hcase
      set P : Vec n →ₗ[ℝ] Vec n := (V.starProjection : Vec n →ₗ[ℝ] Vec n) with hPdef
      have hinj : Function.Injective (P.domRestrict W) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro a ha
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at ha
        by_contra hane
        have hane' : (a : Vec n) ≠ 0 := fun hc0 => hane (Subtype.ext (by simpa using hc0))
        exact hcase (a : Vec n) a.2 hane' ha
      have hWmap : Module.finrank ℝ (W.map P) = k + 1 := by
        rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
        exact hW
      have hstep : infRQ (compress T V) W ≤ infRQ T (W.map P) := by
        apply le_infRQ
        · obtain ⟨x0, hx0W, hx0ne⟩ :=
            exists_nonzero_mem_of_finrank_pos (V := W) (by omega)
          exact ⟨P x0, Submodule.mem_map_of_mem hx0W, hcase x0 hx0W hx0ne⟩
        · rintro y hyW hyne
          obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hyW
          have hxne : x ≠ 0 := by rintro rfl; simp at hyne
          have hnum_nonneg : 0 ≤ ⟪P x, T (P x)⟫_ℝ := h0 _
          have hnormle : ‖P x‖ ≤ ‖x‖ := by
            simpa [hPdef, ContinuousLinearMap.coe_coe] using
              Submodule.norm_starProjection_apply_le V x
          have hnormsqle : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
          have hPxpos : 0 < ‖P x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hyne) 2
          have hbound : rq (compress T V) x ≤ rq T (P x) := by
            unfold rq
            rw [hinner x]
            exact div_le_div_of_nonneg_left hnum_nonneg hPxpos hnormsqle
          exact (infRQ_le hC0 hxW hxne).trans hbound
      have hwitness : infRQ T (W.map P) ≤ minmaxEig T k :=
        le_csSup (minmaxEig_set_bddAbove h0 h1 k) ⟨W.map P, hWmap, rfl⟩
      exact hstep.trans hwitness

/-- Auxiliary (not in `SpectralBridge`, which fixes the ambient space to `Vec n`): any
finite-dimensional real inner product space carries a submodule of every dimension up to its
own. Same witness-span construction as `SpectralBridge.exists_submodule_finrank_eq` /
`finrank_span_image_eq_card`, generalized to an arbitrary ambient `E` — needed below with
`E := ↥(W ⊓ V)`, not literally `Vec n`. -/
private theorem exists_submodule_finrank_eq_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd : d ≤ Module.finrank ℝ E) :
    ∃ N : Submodule ℝ E, Module.finrank ℝ N = d := by
  have hli0 : LinearIndependent ℝ (⇑(stdOrthonormalBasis ℝ E)) := by
    have h := (stdOrthonormalBasis ℝ E).toBasis.linearIndependent
    rwa [OrthonormalBasis.coe_toBasis] at h
  refine ⟨Submodule.span ℝ ((stdOrthonormalBasis ℝ E) ''
    ((Finset.univ.map (Fin.castLEEmb hd)) : Set (Fin (Module.finrank ℝ E)))), ?_⟩
  have hli : LinearIndependent ℝ
      (⇑(stdOrthonormalBasis ℝ E) ∘
        (Subtype.val : ↥((Finset.univ.map (Fin.castLEEmb hd) : Finset (Fin (Module.finrank ℝ E)))
          : Set (Fin (Module.finrank ℝ E))) → Fin (Module.finrank ℝ E))) :=
    hli0.comp Subtype.val Subtype.coe_injective
  have hrange : Set.range
      (⇑(stdOrthonormalBasis ℝ E) ∘
        (Subtype.val : ↥((Finset.univ.map (Fin.castLEEmb hd) : Finset (Fin (Module.finrank ℝ E)))
          : Set (Fin (Module.finrank ℝ E))) → Fin (Module.finrank ℝ E)))
      = (stdOrthonormalBasis ℝ E) ''
        ((Finset.univ.map (Fin.castLEEmb hd) : Finset (Fin (Module.finrank ℝ E))) :
          Set (Fin (Module.finrank ℝ E))) := by
    rw [Set.range_comp, Subtype.range_coe]
  rw [← hrange, finrank_span_eq_card hli]
  exact Fintype.card_coe (Finset.univ.map (Fin.castLEEmb hd))
    |>.trans (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin])

/-- **The hard half.** For `V` of codimension one, the ambient `(k+1)`-st value is at most the
compression's `k`-th: the pigeonhole of `SpectralBridge.minmaxEig_le_of_finset`, run against `V`. -/
theorem le_minmaxEig_compress {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hn : Module.finrank ℝ (Vec n) = n) (V : Submodule ℝ (Vec n)) [V.HasOrthogonalProjection]
    (hV : Module.finrank ℝ V = n - 1) (k : ℕ) :
    minmaxEig T (k + 1) ≤ minmaxEig (compress T V) k := by
  have hinner : ∀ x : Vec n, ⟪x, compress T V x⟫_ℝ
      = ⟪(V.starProjection : Vec n →ₗ[ℝ] Vec n) x,
          T ((V.starProjection : Vec n →ₗ[ℝ] Vec n) x)⟫_ℝ := by
    intro x
    simp only [compress, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [← Submodule.inner_starProjection_left_eq_right]
  have hC0 : ∀ x : Vec n, 0 ≤ ⟪x, compress T V x⟫_ℝ := by
    intro x; rw [hinner x]; exact h0 _
  have hC1 : ∀ x : Vec n, ⟪x, compress T V x⟫_ℝ ≤ ⟪x, x⟫_ℝ := by
    intro x
    rw [hinner x]
    have hnormle : ‖(V.starProjection : Vec n →ₗ[ℝ] Vec n) x‖ ≤ ‖x‖ := by
      simpa [ContinuousLinearMap.coe_coe] using Submodule.norm_starProjection_apply_le V x
    calc ⟪(V.starProjection : Vec n →ₗ[ℝ] Vec n) x, T ((V.starProjection : Vec n →ₗ[ℝ] Vec n) x)⟫_ℝ
        ≤ ⟪(V.starProjection : Vec n →ₗ[ℝ] Vec n) x, (V.starProjection : Vec n →ₗ[ℝ] Vec n) x⟫_ℝ :=
          h1 _
      _ = ‖(V.starProjection : Vec n →ₗ[ℝ] Vec n) x‖ ^ 2 := real_inner_self_eq_norm_sq _
      _ ≤ ‖x‖ ^ 2 := by gcongr
      _ = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
  by_cases hk : k + 1 + 1 ≤ n
  · have hne : {r : ℝ | ∃ W' : Submodule ℝ (Vec n), Module.finrank ℝ W' = (k + 1) + 1
        ∧ r = infRQ T W'}.Nonempty := by
      obtain ⟨W0, hW0⟩ := exists_submodule_finrank_eq (EuclideanSpace.basisFun (Fin n) ℝ) hk
      exact ⟨infRQ T W0, W0, hW0, rfl⟩
    apply csSup_le hne
    rintro r ⟨W', hW', rfl⟩
    have heq := Submodule.finrank_sup_add_finrank_inf_eq W' V
    have hsupleq : Module.finrank ℝ ↥(W' ⊔ V) ≤ n := by
      have := Submodule.finrank_le (W' ⊔ V); rwa [hn] at this
    have hinter_ge : k + 1 ≤ Module.finrank ℝ ↥(W' ⊓ V) := by omega
    obtain ⟨q, hq⟩ := exists_submodule_finrank_eq_of_le (E := ↥(W' ⊓ V)) (d := k + 1) hinter_ge
    set U : Submodule ℝ (Vec n) := q.map (W' ⊓ V).subtype with hUdef
    have hUfr : Module.finrank ℝ U = k + 1 := by
      rw [hUdef, Submodule.finrank_map_subtype_eq]; exact hq
    have hUle : U ≤ W' ⊓ V := by rw [hUdef]; exact Submodule.map_subtype_le (W' ⊓ V) q
    have hUW' : U ≤ W' := hUle.trans inf_le_left
    have hUV : U ≤ V := hUle.trans inf_le_right
    have hUpos : 0 < Module.finrank ℝ U := by omega
    obtain ⟨x0, hx0U, hx0ne⟩ := exists_nonzero_mem_of_finrank_pos hUpos
    have hstep1 : infRQ T W' ≤ infRQ T U := by
      unfold infRQ
      have hSne : {q : ℝ | ∃ x : Vec n, x ∈ U ∧ x ≠ 0 ∧ q = rq T x}.Nonempty :=
        ⟨rq T x0, x0, hx0U, hx0ne, rfl⟩
      apply csInf_le_csInf (infRQ_set_bddBelow h0 W') hSne
      rintro q' ⟨x, hxU, hxne, rfl⟩
      exact ⟨x, hUW' hxU, hxne, rfl⟩
    have hrqeq : ∀ x ∈ U, rq T x = rq (compress T V) x := by
      intro x hxU
      have hxV : x ∈ V := hUV hxU
      have hPxeq : (V.starProjection : Vec n →ₗ[ℝ] Vec n) x = x := by
        simpa [ContinuousLinearMap.coe_coe] using (Submodule.starProjection_eq_self_iff).mpr hxV
      have hi : ⟪x, compress T V x⟫_ℝ = ⟪x, T x⟫_ℝ := by rw [hinner x, hPxeq]
      rw [rq, rq, hi]
    have hstep2 : infRQ T U = infRQ (compress T V) U := by
      unfold infRQ
      congr 1
      ext q'
      constructor
      · rintro ⟨x, hxU, hxne, rfl⟩; exact ⟨x, hxU, hxne, hrqeq x hxU⟩
      · rintro ⟨x, hxU, hxne, rfl⟩; exact ⟨x, hxU, hxne, (hrqeq x hxU).symm⟩
    have hstep3 : infRQ (compress T V) U ≤ minmaxEig (compress T V) k :=
      le_csSup (minmaxEig_set_bddAbove hC0 hC1 k) ⟨U, hUfr, rfl⟩
    calc infRQ T W' ≤ infRQ T U := hstep1
      _ = infRQ (compress T V) U := hstep2
      _ ≤ minmaxEig (compress T V) k := hstep3
  · have hTk1_zero : minmaxEig T (k + 1) = 0 := by
      have hSA : {r : ℝ | ∃ W' : Submodule ℝ (Vec n), Module.finrank ℝ W' = (k + 1) + 1
          ∧ r = infRQ T W'} = ∅ := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨W', hW', -⟩
        exact no_submodule_finrank_eq_of_gt W' hn (by omega) hW'
      rw [minmaxEig, hSA, Real.sSup_empty]
    rw [hTk1_zero]
    rcases Set.eq_empty_or_nonempty {r : ℝ | ∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = k + 1
        ∧ r = infRQ (compress T V) W} with he | hne
    · rw [minmaxEig, he, Real.sSup_empty]
    · obtain ⟨r, W, hW, rfl⟩ := hne
      exact (infRQ_nonneg hC0 W).trans (le_csSup (minmaxEig_set_bddAbove hC0 hC1 k) ⟨W, hW, rfl⟩)

/-- **Cauchy interlacing / Poincaré separation**, in the tree's `minmaxEig` coordinates: for a
symmetric `T` and a codimension-one subspace `V`, the compression's spectrum interlaces `T`'s.
Absent from Mathlib; a leaf on `SpectralBridge`'s Courant–Fischer here. -/
theorem cauchy_interlacing {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hn : Module.finrank ℝ (Vec n) = n) (V : Submodule ℝ (Vec n)) [V.HasOrthogonalProjection]
    (hV : Module.finrank ℝ V = n - 1) (k : ℕ) :
    minmaxEig T (k + 1) ≤ minmaxEig (compress T V) k ∧
      minmaxEig (compress T V) k ≤ minmaxEig T k :=
  ⟨le_minmaxEig_compress hT h0 h1 hn V hV k, minmaxEig_compress_le h0 h1 V k⟩

end

end RHClose.Interlacing
