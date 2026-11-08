import CarryEigenvectorChunk00
import CarryEigenvectorChunk01
import CarryEigenvectorChunk02
import CarryEigenvectorChunk03
import CarryEigenvectorChunk04
import CarryEigenvectorChunk05
import CarryEigenvectorChunk06
import CarryEigenvectorChunk07
import CarryEigenvectorChunk08
import CarryEigenvectorChunk09
import CarryEigenvectorChunk10
import CarryEigenvectorChunk11
import CarryEigenvectorChunk12
import CarryEigenvectorChunk13
import CarryEigenvectorChunk14
import CarryEigenvectorReps

/-!
# V229 carry eigenvector on the norm-5 shell: endpoints

Assembles the kernel certificates of `CarryEigenvectorChunk*` and `CarryEigenvectorReps`
over the definitions of `CarryEigenvectorCore` (overview there).
-/

namespace DesertOctavian.V229

open DesertOctavian

theorem all_chunks : ∀ p ∈ pairsC, ∃ ws, chk (enumChunk p.1 p.2) ws = true := by
  rw [pairsC_eq]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, chunk_m4_m2⟩, ⟨_, chunk_m4_m1⟩, ⟨_, chunk_m4_0⟩, ⟨_, chunk_m4_1⟩, ⟨_, chunk_m4_2⟩, ⟨_, chunk_m3_m4⟩, ⟨_, chunk_m3_m3⟩, ⟨_, chunk_m3_m2⟩, ⟨_, chunk_m3_m1⟩, ⟨_, chunk_m3_0⟩, ⟨_, chunk_m3_1⟩, ⟨_, chunk_m3_2⟩, ⟨_, chunk_m3_3⟩, ⟨_, chunk_m3_4⟩, ⟨_, chunk_m2_m5⟩, ⟨_, chunk_m2_m4⟩, ⟨_, chunk_m2_m3⟩, ⟨_, chunk_m2_m2⟩, ⟨_, chunk_m2_m1⟩, ⟨_, chunk_m2_0⟩, ⟨_, chunk_m2_1⟩, ⟨_, chunk_m2_2⟩, ⟨_, chunk_m2_3⟩, ⟨_, chunk_m2_4⟩, ⟨_, chunk_m2_5⟩, ⟨_, chunk_m1_m6⟩, ⟨_, chunk_m1_m5⟩, ⟨_, chunk_m1_m4⟩, ⟨_, chunk_m1_m3⟩, ⟨_, chunk_m1_m2⟩, ⟨_, chunk_m1_m1⟩, ⟨_, chunk_m1_0⟩, ⟨_, chunk_m1_1⟩, ⟨_, chunk_m1_2⟩, ⟨_, chunk_m1_3⟩, ⟨_, chunk_m1_4⟩, ⟨_, chunk_m1_5⟩, ⟨_, chunk_m1_6⟩, ⟨_, chunk_0_m6⟩, ⟨_, chunk_0_m5⟩, ⟨_, chunk_0_m4⟩, ⟨_, chunk_0_m3⟩, ⟨_, chunk_0_m2⟩, ⟨_, chunk_0_m1⟩, ⟨_, chunk_0_0⟩, ⟨_, chunk_0_1⟩, ⟨_, chunk_0_2⟩, ⟨_, chunk_0_3⟩, ⟨_, chunk_0_4⟩, ⟨_, chunk_0_5⟩, ⟨_, chunk_0_6⟩, ⟨_, chunk_1_m6⟩, ⟨_, chunk_1_m5⟩, ⟨_, chunk_1_m4⟩, ⟨_, chunk_1_m3⟩, ⟨_, chunk_1_m2⟩, ⟨_, chunk_1_m1⟩, ⟨_, chunk_1_0⟩, ⟨_, chunk_1_1⟩, ⟨_, chunk_1_2⟩, ⟨_, chunk_1_3⟩, ⟨_, chunk_1_4⟩, ⟨_, chunk_1_5⟩, ⟨_, chunk_1_6⟩, ⟨_, chunk_2_m5⟩, ⟨_, chunk_2_m4⟩, ⟨_, chunk_2_m3⟩, ⟨_, chunk_2_m2⟩, ⟨_, chunk_2_m1⟩, ⟨_, chunk_2_0⟩, ⟨_, chunk_2_1⟩, ⟨_, chunk_2_2⟩, ⟨_, chunk_2_3⟩, ⟨_, chunk_2_4⟩, ⟨_, chunk_2_5⟩, ⟨_, chunk_3_m4⟩, ⟨_, chunk_3_m3⟩, ⟨_, chunk_3_m2⟩, ⟨_, chunk_3_m1⟩, ⟨_, chunk_3_0⟩, ⟨_, chunk_3_1⟩, ⟨_, chunk_3_2⟩, ⟨_, chunk_3_3⟩, ⟨_, chunk_3_4⟩, ⟨_, chunk_4_m2⟩, ⟨_, chunk_4_m1⟩, ⟨_, chunk_4_0⟩, ⟨_, chunk_4_1⟩, ⟨_, chunk_4_2⟩]

theorem im_chunks : ∀ t1 ∈ imT1L, ∃ ws, chk (enumChunk 0 t1) ws = true ∧
    splitRep 6 (enumChunk 0 t1) ws = laOf t1 ∧ splitRep 7 (enumChunk 0 t1) ws = lbOf t1 := by
  intro t1 ht
  simp only [imT1L, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := imchunk_0_m6
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_m5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_m4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_m3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_m2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_m1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · have h := imchunk_0_6
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2.1, h.2.2⟩

theorem reps_Q : ∀ r < repsV.length, Q (repsV.getD r oneV).toVec := by
  intro r hr
  have h14 : repsV.length = 14 := rfl
  rw [h14] at hr
  interval_cases r
  exacts [Q_of_V8 repQ_0, Q_of_V8 repQ_1, Q_of_V8 repQ_2, Q_of_V8 repQ_3, Q_of_V8 repQ_4, Q_of_V8 repQ_5, Q_of_V8 repQ_6, Q_of_V8 repQ_7, Q_of_V8 repQ_8, Q_of_V8 repQ_9, Q_of_V8 repQ_10, Q_of_V8 repQ_11, Q_of_V8 repQ_12, Q_of_V8 repQ_13]


/-! ## (F) Assembly -/

theorem Q_all {c : VecZ} (hc : latticeN c = 5) : Q c := by
  obtain ⟨hp, hm⟩ := mem_enum hc
  obtain ⟨ws, hw⟩ := all_chunks _ hp
  obtain ⟨r, hr, w, he, -⟩ := chk_sound _ _ hw _ hm
  have h := (inv_applyWord Q_inv w (V8.ofVec c)).1
  rw [toVec_ofVec] at h
  apply h
  rw [he]
  exact reps_Q r hr

theorem mem_O1512V {v : V8} (hv : v ∈ O1512V) : IsIm5 v.toVec ∧ Hsplit v.toVec := by
  obtain ⟨t1, ht, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨ws, hc, hA, -⟩ := im_chunks t1 ht
  rw [← hA] at hv
  obtain ⟨w, hw⟩ := split_sound _ _ _ hc v hv
  have h1 := inv_applyWord isIm5_inv w v
  have h2 := inv_applyWord hsplit_inv w v
  rw [hw] at h1 h2
  exact ⟨h1.1 repA_im, h2.1 repA_split⟩

theorem mem_O6048V {v : V8} (hv : v ∈ O6048V) : IsIm5 v.toVec ∧ ¬ Hsplit v.toVec := by
  obtain ⟨t1, ht, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨ws, hc, -, hB⟩ := im_chunks t1 ht
  rw [← hB] at hv
  obtain ⟨w, hw⟩ := split_sound _ _ _ hc v hv
  have h1 := inv_applyWord isIm5_inv w v
  have h2 := inv_applyWord hsplit_inv w v
  rw [hw] at h1 h2
  exact ⟨h1.1 repB_im, fun h => repB_nsplit (h2.2 h)⟩

theorem im5_cover {c : VecZ} (hc : IsIm5 c) : V8.ofVec c ∈ O1512V ∨ V8.ofVec c ∈ O6048V := by
  have hc' := (isIm5_iff c).1 hc
  obtain ⟨hp, hm⟩ := mem_enum hc'.1
  rw [hc'.2] at hp hm
  have ht : c 1 ∈ imT1L := by
    have h : c 1 ∈ imT1 := List.mem_map.2 ⟨(0, c 1), List.mem_filter.2 ⟨hp, by simp⟩, rfl⟩
    rwa [imT1_eq] at h
  obtain ⟨ws, hw, hA, hB⟩ := im_chunks _ ht
  obtain ⟨r, hr, w, he, hs⟩ := chk_sound _ _ hw _ hm
  have h1 := (inv_applyWord isIm5_inv w (V8.ofVec c)).2 (by rwa [toVec_ofVec])
  rw [he] at h1
  have h0 : (repsV.getD r oneV).a0 = 0 := ((isIm5_iff _).1 h1).2
  rcases reps_im r hr h0 with rfl | rfl
  · exact Or.inl (List.mem_flatMap.2 ⟨c 1, ht, hA ▸ hs⟩)
  · exact Or.inr (List.mem_flatMap.2 ⟨c 1, ht, hB ▸ hs⟩)

/-! ### (1) The partition of `Im5` -/

/-- The 1512-orbit, as explicit coefficient vectors. -/
def O1512 : List VecZ := O1512V.map V8.toVec

/-- The 6048-orbit, as explicit coefficient vectors. -/
def O6048 : List VecZ := O6048V.map V8.toVec

/-- (5) Intrinsic identification of the 1512-orbit. -/
theorem mem_O1512_iff (c : VecZ) : c ∈ O1512 ↔ IsIm5 c ∧ Hsplit c := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    exact mem_O1512V hv
  · rintro ⟨hi, hs⟩
    rcases im5_cover hi with h | h
    · rw [← toVec_ofVec c]
      exact List.mem_map_of_mem h
    · have h2 := (mem_O6048V h).2
      rw [toVec_ofVec] at h2
      exact absurd hs h2

/-- (5) Intrinsic identification of the 6048-orbit. -/
theorem mem_O6048_iff (c : VecZ) : c ∈ O6048 ↔ IsIm5 c ∧ ¬ Hsplit c := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    exact mem_O6048V hv
  · rintro ⟨hi, hs⟩
    rcases im5_cover hi with h | h
    · have h2 := (mem_O1512V h).2
      rw [toVec_ofVec] at h2
      exact absurd h2 hs
    · rw [← toVec_ofVec c]
      exact List.mem_map_of_mem h

theorem O1512_isIm5 {c : VecZ} (h : c ∈ O1512) : IsIm5 c := ((mem_O1512_iff c).1 h).1

theorem O6048_isIm5 {c : VecZ} (h : c ∈ O6048) : IsIm5 c := ((mem_O6048_iff c).1 h).1

theorem O1512_latticeN {c : VecZ} (h : c ∈ O1512) : latticeN c = 5 := (O1512_isIm5 h).1

theorem O6048_latticeN {c : VecZ} (h : c ∈ O6048) : latticeN c = 5 := (O6048_isIm5 h).1

theorem O1512_O6048_disjoint {c : VecZ} (h1 : c ∈ O1512) : c ∉ O6048 := fun h2 =>
  ((mem_O6048_iff c).1 h2).2 ((mem_O1512_iff c).1 h1).2

/-- (1) Completeness: `Im5 = O1512 ∪ O6048`. -/
theorem isIm5_iff_mem (c : VecZ) : IsIm5 c ↔ c ∈ O1512 ∨ c ∈ O6048 := by
  constructor
  · intro hi
    by_cases hs : Hsplit c
    · exact Or.inl ((mem_O1512_iff c).2 ⟨hi, hs⟩)
    · exact Or.inr ((mem_O6048_iff c).2 ⟨hi, hs⟩)
  · rintro (h | h)
    · exact O1512_isIm5 h
    · exact O6048_isIm5 h

theorem O1512_length : O1512.length = 1512 := by
  rw [O1512, List.length_map]
  decide +kernel

theorem O6048_length : O6048.length = 6048 := by
  rw [O6048, List.length_map]
  decide +kernel

/-- Lexicographic key (coordinates lie in `(-512, 512)` for these lists). -/
def keyV (v : V8) : ℤ :=
  ((((((v.a0 + 512) * 1024 + (v.a1 + 512)) * 1024 + (v.a2 + 512)) * 1024 + (v.a3 + 512)) * 1024 +
    (v.a4 + 512)) * 1024 + (v.a5 + 512)) * 1024 * 1024 * 1024 + ((v.a6 + 512) * 1024 + (v.a7 + 512))

def sortedB : List ℤ → Bool
  | a :: b :: l => decide (a < b) && sortedB (b :: l)
  | _ => true

theorem sortedB_pairwise : ∀ l : List ℤ, sortedB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := sortedB_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ hp
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons hp hx)

theorem nodup_of_sorted {l : List V8} (h : sortedB (l.map keyV) = true) : l.Nodup :=
  List.Nodup.of_map keyV ((sortedB_pairwise _ h).imp (fun h => ne_of_lt h))

theorem toVec_injective : Function.Injective V8.toVec := fun _ _ h => toVec_inj h

theorem O1512_nodup : O1512.Nodup :=
  (nodup_of_sorted (by decide +kernel)).map toVec_injective

theorem O6048_nodup : O6048.Nodup :=
  (nodup_of_sorted (by decide +kernel)).map toVec_injective

/-! ### (2) The eigenfunction -/

/-- `Psi = 1` on `O6048`, `-4` on `O1512`, `0` elsewhere. -/
def Psi (c : VecZ) : ℤ := if c ∈ O6048 then 1 else if c ∈ O1512 then -4 else 0

theorem Psi_eq_PsiI (c : VecZ) : Psi c = PsiI c := by
  unfold Psi PsiI
  by_cases hB : c ∈ O6048
  · obtain ⟨hi, hs⟩ := (mem_O6048_iff c).1 hB
    rw [if_pos hB, if_pos ((isIm5_iff c).1 hi), if_neg hs]
  · rw [if_neg hB]
    by_cases hA : c ∈ O1512
    · obtain ⟨hi, hs⟩ := (mem_O1512_iff c).1 hA
      rw [if_pos hA, if_pos ((isIm5_iff c).1 hi), if_pos hs]
    · rw [if_neg hA, if_neg]
      intro hi
      rcases (isIm5_iff_mem c).1 ((isIm5_iff c).2 hi) with h | h
      · exact hA h
      · exact hB h

/-! ### (3) The pointwise carry eigen-relation and (4) the defect -/

/-- (3) For every `c` with `latticeN c = 5`: `Σ_{u ∈ unitList} Psi (u ⋆ c) = 40 Psi c`. -/
theorem carry_eigenvector (c : VecZ) (hc : latticeN c = 5) :
    (V228.unitList.map fun u => Psi (latticeProduct u c)).sum = 40 * Psi c := by
  have hf : Psi = PsiI := funext Psi_eq_PsiI
  rw [hf]
  exact Q_all hc

theorem carry_eigenvector_K1 (c : VecZ) (hc : latticeN c = 5) : K1 Psi c = 40 * Psi c :=
  carry_eigenvector c hc

/-- (3) The same with `u⁻¹ = conj u` (units are closed under conjugation, V228). -/
theorem carry_eigenvector_conj (c : VecZ) (hc : latticeN c = 5) :
    (V228.unitList.map fun u => Psi (latticeProduct (conjCoefficients u) c)).sum = 40 * Psi c := by
  have h := (V228.unit_conj_perm.map (fun u => Psi (latticeProduct u c))).sum_eq
  rw [List.map_map] at h
  rw [← carry_eigenvector c hc, ← h]
  rfl

/-- (4) `Σ_u Σ_v Psi (v ⋆ (u ⋆ c)) - 240 Σ_u Psi (u ⋆ c) = -8000 Psi c` on `S5`. -/
theorem carry_defect (c : VecZ) (hc : latticeN c = 5) :
    (V228.unitList.map fun u =>
        (V228.unitList.map fun v => Psi (latticeProduct v (latticeProduct u c))).sum).sum -
      240 * (V228.unitList.map fun u => Psi (latticeProduct u c)).sum = -8000 * Psi c := by
  have h1 : ∀ u ∈ V228.unitList,
      (V228.unitList.map fun v => Psi (latticeProduct v (latticeProduct u c))).sum =
        40 * Psi (latticeProduct u c) := by
    intro u hu
    apply carry_eigenvector
    rw [V228.latticeN_latticeProduct, (V228.mem_unitList_iff u).1 hu, hc]
    norm_num
  rw [List.map_congr_left h1, List.sum_map_mul_left, carry_eigenvector c hc]
  ring

theorem carry_defect_D (c : VecZ) (hc : latticeN c = 5) : Ddefect Psi c = -8000 * Psi c :=
  carry_defect c hc

/-! ### (5) The two lists are orbits of the explicit automorphism group -/

theorem genZ_aut (l : ℕ) : IsAut (genZ l) := (genZ_pair l).1

theorem O1512_closed (l : ℕ) {c : VecZ} (h : c ∈ O1512) : genZ l c ∈ O1512 := by
  rw [mem_O1512_iff] at h ⊢
  exact ⟨(isIm5_inv _ (genZ_pair l) c).2 h.1, (hsplit_inv _ (genZ_pair l) c).2 h.2⟩

theorem O6048_closed (l : ℕ) {c : VecZ} (h : c ∈ O6048) : genZ l c ∈ O6048 := by
  rw [mem_O6048_iff] at h ⊢
  exact ⟨(isIm5_inv _ (genZ_pair l) c).2 h.1, fun h' => h.2 ((hsplit_inv _ (genZ_pair l) c).1 h')⟩

theorem O1512_words {c : VecZ} (h : c ∈ O1512) :
    ∃ w, (applyWord w (V8.ofVec c)).toVec = (repsV.getD 6 oneV).toVec := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  obtain ⟨t1, ht, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨ws, hc, hA, -⟩ := im_chunks t1 ht
  rw [← hA] at hv
  obtain ⟨w, hw⟩ := split_sound _ _ _ hc v hv
  exact ⟨w, by rw [ofVec_toVec, hw]⟩

theorem O6048_words {c : VecZ} (h : c ∈ O6048) :
    ∃ w, (applyWord w (V8.ofVec c)).toVec = (repsV.getD 7 oneV).toVec := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  obtain ⟨t1, ht, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨ws, hc, -, hB⟩ := im_chunks t1 ht
  rw [← hB] at hv
  obtain ⟨w, hw⟩ := split_sound _ _ _ hc v hv
  exact ⟨w, by rw [ofVec_toVec, hw]⟩

end DesertOctavian.V229
