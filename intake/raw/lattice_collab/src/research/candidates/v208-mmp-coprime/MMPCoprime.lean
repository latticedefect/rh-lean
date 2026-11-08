import MMPLattice
import PMMCoprime

namespace DesertOctavian.V208
noncomputable section

theorem latticeSplitA_sq_le (c : VecZ) (n : ℕ)
    (hx : inA (physicalVec (latticeVec c)))
    (hnorm : normSq (physicalVec (latticeVec c)) = (n:ℝ)) :
    ∀ i, (latticeSplitA c i)^2 ≤ 4*(n:ℤ) := by
  have h := norm_splitA _ hx
  rw [hnorm,latticeSplitA_physical c hx] at h
  intro i
  have hr : (latticeSplitA c i:ℝ)^2 ≤ 4*(n:ℝ) := by
    fin_cases i
    · change (latticeSplitA c 0:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitA c 0:ℝ),
        sq_nonneg (latticeSplitA c 1:ℝ),
        sq_nonneg (latticeSplitA c 2:ℝ),
        sq_nonneg (latticeSplitA c 3:ℝ)]
    · change (latticeSplitA c 1:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitA c 0:ℝ),
        sq_nonneg (latticeSplitA c 1:ℝ),
        sq_nonneg (latticeSplitA c 2:ℝ),
        sq_nonneg (latticeSplitA c 3:ℝ)]
    · change (latticeSplitA c 2:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitA c 0:ℝ),
        sq_nonneg (latticeSplitA c 1:ℝ),
        sq_nonneg (latticeSplitA c 2:ℝ),
        sq_nonneg (latticeSplitA c 3:ℝ)]
    · change (latticeSplitA c 3:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitA c 0:ℝ),
        sq_nonneg (latticeSplitA c 1:ℝ),
        sq_nonneg (latticeSplitA c 2:ℝ),
        sq_nonneg (latticeSplitA c 3:ℝ)]
  exact_mod_cast hr

theorem latticeSplitB_sq_le (c : VecZ) (n : ℕ)
    (hx : inB (physicalVec (latticeVec c)))
    (hnorm : normSq (physicalVec (latticeVec c)) = (n:ℝ)) :
    ∀ i, (latticeSplitB c i)^2 ≤ 4*(n:ℤ) := by
  have h := norm_splitB _ hx
  rw [hnorm,latticeSplitB_physical c hx] at h
  intro i
  have hr : (latticeSplitB c i:ℝ)^2 ≤ 4*(n:ℝ) := by
    fin_cases i
    · change (latticeSplitB c 0:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitB c 0:ℝ),
        sq_nonneg (latticeSplitB c 1:ℝ),
        sq_nonneg (latticeSplitB c 2:ℝ),
        sq_nonneg (latticeSplitB c 3:ℝ),
        sq_nonneg ((latticeSplitB c 0:ℝ)+2*(latticeSplitB c 1:ℝ))]
    · change (latticeSplitB c 1:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitB c 0:ℝ),
        sq_nonneg (latticeSplitB c 1:ℝ),
        sq_nonneg (latticeSplitB c 2:ℝ),
        sq_nonneg (latticeSplitB c 3:ℝ),
        sq_nonneg (2*(latticeSplitB c 0:ℝ)+(latticeSplitB c 1:ℝ))]
    · change (latticeSplitB c 2:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitB c 0:ℝ),
        sq_nonneg (latticeSplitB c 1:ℝ),
        sq_nonneg (latticeSplitB c 2:ℝ),
        sq_nonneg (latticeSplitB c 3:ℝ),
        sq_nonneg ((latticeSplitB c 0:ℝ)+(latticeSplitB c 1:ℝ))]
    · change (latticeSplitB c 3:ℝ)^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeSplitB c 0:ℝ),
        sq_nonneg (latticeSplitB c 1:ℝ),
        sq_nonneg (latticeSplitB c 2:ℝ),
        sq_nonneg (latticeSplitB c 3:ℝ),
        sq_nonneg ((latticeSplitB c 0:ℝ)+(latticeSplitB c 1:ℝ))]
  exact_mod_cast hr

theorem knownPlane_of_A_block (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) (hz : V206.blockZero (latticeSplitA c)) :
    V206.knownPlane (physicalVec (latticeVec c)) := by
  have heq := latticeSplitA_physical c hx
  rcases hx with ⟨h2,h3,h4,h6⟩
  rcases hz with ⟨h0,h7⟩ | ⟨h1,h5⟩
  · have r0 := congrFun heq 0
    have r1 := congrFun heq 1
    rw [h0] at r0
    rw [h7] at r1
    simp only [Int.cast_zero] at r0 r1
    change physicalVec (latticeVec c) 0 = (0:ℝ) at r0
    change 2*physicalVec (latticeVec c) 7 = (0:ℝ) at r1
    have r7 : physicalVec (latticeVec c) 7 = 0 := by linarith
    exact Or.inr ⟨⟨r0,h3,h6,r7⟩,Or.inr ⟨h2,h4⟩⟩
  · have r2 := congrFun heq 2
    have r3 := congrFun heq 3
    rw [h1] at r2
    rw [h5] at r3
    simp only [Int.cast_zero] at r2 r3
    change 2*physicalVec (latticeVec c) 1+2*physicalVec (latticeVec c) 5 = (0:ℝ) at r2
    change 2*physicalVec (latticeVec c) 1-2*physicalVec (latticeVec c) 5 = (0:ℝ) at r3
    have r1z : physicalVec (latticeVec c) 1 = 0 := by linarith
    have r5z : physicalVec (latticeVec c) 5 = 0 := by linarith
    exact Or.inl ⟨⟨r1z,h2,h4,r5z⟩,Or.inr ⟨h3,h6⟩⟩

theorem knownPlane_of_B_block (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) (hz : V206.blockZero (latticeSplitB c)) :
    V206.knownPlane (physicalVec (latticeVec c)) := by
  have heq := latticeSplitB_physical c hx
  rcases hx with ⟨h0,h1,h5,h7⟩
  rcases hz with ⟨h2,h4⟩ | ⟨h3,h6⟩
  · have r0 := congrFun heq 0
    have r1 := congrFun heq 1
    rw [h2] at r0
    rw [h4] at r1
    simp only [Int.cast_zero] at r0 r1
    change 3*physicalVec (latticeVec c) 2+physicalVec (latticeVec c) 4 = (0:ℝ) at r0
    change physicalVec (latticeVec c) 4-3*physicalVec (latticeVec c) 2 = (0:ℝ) at r1
    have r2z : physicalVec (latticeVec c) 2 = 0 := by linarith
    have r4z : physicalVec (latticeVec c) 4 = 0 := by linarith
    exact Or.inl ⟨⟨h1,r2z,r4z,h5⟩,Or.inl ⟨h0,h7⟩⟩
  · have r2 := congrFun heq 2
    have r3 := congrFun heq 3
    rw [h3] at r2
    rw [h6] at r3
    simp only [Int.cast_zero] at r2 r3
    change 2*physicalVec (latticeVec c) 6+4*physicalVec (latticeVec c) 3 = (0:ℝ) at r2
    change 2*physicalVec (latticeVec c) 6-2*physicalVec (latticeVec c) 3 = (0:ℝ) at r3
    have r3z : physicalVec (latticeVec c) 3 = 0 := by linarith
    have r6z : physicalVec (latticeVec c) 6 = 0 := by linarith
    exact Or.inr ⟨⟨h0,r3z,r6z,h7⟩,Or.inl ⟨h1,h5⟩⟩

theorem mmp_coprime_A (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 5 ≤ p^e) (hcop : Nat.Coprime (p^e) m) (c d : VecZ)
    (hc : ∃ i, ¬ (p:ℤ) ∣ c i)
    (hx : inA (physicalVec (latticeVec c))) (hy : inA (physicalVec (latticeVec d)))
    (hnorm : normSq (physicalVec (latticeVec c)) = ((p^e:ℕ):ℝ))
    (ht : V205.linkedTransport (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) ((p^e:ℕ):ℝ) (m:ℝ) false false) :
    V206.knownPlane (physicalVec (latticeVec c)) := by
  have h := mmp_cross_splitA _ _ _ _ hx hy ht
  rw [latticeSplitA_physical c hx,latticeSplitA_physical d hy] at h
  exact knownPlane_of_A_block c hx (V206.primePower_block_zero p e hp hn _
    (latticeSplitA_prime_unit p hp hp2 c hx hc)
    (V206.crossDiv_of_real_scaled_products (p^e) m hcop _ _ h)
    (latticeSplitA_sq_le c (p^e) hx hnorm))

theorem mmp_coprime_B (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hn : 5 ≤ p^e) (hcop : Nat.Coprime (p^e) m) (c d : VecZ)
    (hc : ∃ i, ¬ (p:ℤ) ∣ c i)
    (hx : inB (physicalVec (latticeVec c))) (hy : inB (physicalVec (latticeVec d)))
    (hnorm : normSq (physicalVec (latticeVec c)) = ((p^e:ℕ):ℝ))
    (ht : V205.linkedTransport (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) ((p^e:ℕ):ℝ) (m:ℝ) false false) :
    V206.knownPlane (physicalVec (latticeVec c)) := by
  have h := mmp_cross_splitB _ _ _ _ hx hy ht
  rw [latticeSplitB_physical c hx,latticeSplitB_physical d hy] at h
  exact knownPlane_of_B_block c hx (V206.primePower_block_zero p e hp hn _
    (latticeSplitB_prime_unit p hp hp2 hp3 c hx hc)
    (V206.crossDiv_of_real_scaled_products (p^e) m hcop _ _ h)
    (latticeSplitB_sq_le c (p^e) hx hnorm))

/-- Actual-shell necessary support for mmp transport, with both exceptional primes explicit. -/
theorem actual_mmp_primitive_coprime_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hn : 5 ≤ p^e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p^e) m)
    (i : ShellIndex (p^e)) (j : ShellIndex m)
    (c : VecZ) (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p:ℤ) ∣ c k)
    (ht : V205.linkedTransport (physicalVec i.1) (physicalVec j.1)
      ((p^e:ℕ):ℝ) (m:ℝ) false false) : V206.knownPlane (physicalVec i.1) := by
  obtain ⟨d,hd⟩ := ((mem_shell m j.1).mp j.property).1
  have hpn : 0 < ((p^e:ℕ):ℝ) := by exact_mod_cast (show 0 < p^e by omega)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hxpos := physicalVec_norm_pos (show 1 ≤ p^e by omega) i.property
  have hnorm := physicalVec_norm_shell i.property
  rw [← hc_eq,← hd] at ht
  rw [← hc_eq] at hxpos hnorm ⊢
  obtain ⟨hx,hy⟩ := mmp_support _ _ _ _ hpn hmp ht
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact mmp_coprime_A p e m hp hp2 hn hcop c d hc hx hy hnorm ht
  · exact False.elim (mmp_not_AB _ _ _ _ hpn hmp hxpos hx hy ht)
  · exact False.elim (mmp_not_BA _ _ _ _ hpn hmp hxpos hx hy ht)
  · exact mmp_coprime_B p e m hp hp2 hp3 hn hcop c d hc hx hy hnorm ht


/-- All three nontrivial linked signs obey one necessary original-shell support law. -/
theorem actual_nontrivial_primitive_coprime_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hn : 5 ≤ p^e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p^e) m)
    (i : ShellIndex (p^e)) (j : ShellIndex m)
    (c : VecZ) (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p:ℤ) ∣ c k)
    (s2 s3 : Bool) (hs : s2 = false ∨ s3 = false)
    (ht : V205.linkedTransport (physicalVec i.1) (physicalVec j.1)
      ((p^e:ℕ):ℝ) (m:ℝ) s2 s3) : V206.knownPlane (physicalVec i.1) := by
  cases s2 <;> cases s3
  · exact actual_mmp_primitive_coprime_obstruction p e m hp hp2 hp3 hn hm hcop i j c hc_eq hc ht
  · exact V206.actual_mpm_primitive_coprime_obstruction p e m hp hp2 hn hm hcop i j c hc_eq hc ht
  · exact V207.actual_pmm_primitive_coprime_obstruction p e m hp hp2 hp3 hn hm hcop i j c hc_eq hc ht
  · simp at hs

end
end DesertOctavian.V208
