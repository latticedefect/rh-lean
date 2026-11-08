import MPMLattice

/-! A necessary arithmetic restriction for the specified (-,+,-) transport.
The partner norm is any positive integer coprime to the first prime-power norm.
Primitivity is in the original coefficient lattice, locally at that prime. -/
namespace DesertOctavian.V206
noncomputable section

/-- The four existing two-coordinate planes, as a literal support condition. -/
def knownPlane (x : VecR) : Prop :=
  (inA x ∧ ((x 0 = 0 ∧ x 7 = 0) ∨ (x 3 = 0 ∧ x 6 = 0))) ∨
  (inB x ∧ ((x 1 = 0 ∧ x 5 = 0) ∨ (x 2 = 0 ∧ x 4 = 0)))

theorem crossDiv_of_real_scaled_products (n m : ℕ) (hcop : Nat.Coprime n m)
    (z w : Fin 4 → ℤ)
    (h : (n:ℝ)*(w 0:ℝ)*(w 2:ℝ) = -(m:ℝ)*(z 0:ℝ)*(z 2:ℝ) ∧
      (n:ℝ)*(w 0:ℝ)*(w 3:ℝ) = -(m:ℝ)*(z 0:ℝ)*(z 3:ℝ) ∧
      (n:ℝ)*(w 1:ℝ)*(w 2:ℝ) = -(m:ℝ)*(z 1:ℝ)*(z 2:ℝ) ∧
      (n:ℝ)*(w 1:ℝ)*(w 3:ℝ) = -(m:ℝ)*(z 1:ℝ)*(z 3:ℝ)) :
    crossDiv n z := by
  have step (i j : Fin 4)
      (hh : (n:ℝ)*(w i:ℝ)*(w j:ℝ) = -(m:ℝ)*(z i:ℝ)*(z j:ℝ)) :
      (n:ℤ) ∣ z i*z j := by
    apply dvd_of_coprime_scaled_eq n m hcop (w i*w j) (z i*z j)
    exact_mod_cast (show (n:ℝ)*((w i:ℝ)*(w j:ℝ)) =
      -(m:ℝ)*((z i:ℝ)*(z j:ℝ)) by simpa only [mul_assoc] using hh)
  exact ⟨step 0 2 h.1,step 0 3 h.2.1,step 1 2 h.2.2.1,step 1 3 h.2.2.2⟩

theorem latticeDiagA_sq_le (c : VecZ) (n : ℕ)
    (hx : inA (physicalVec (latticeVec c)))
    (hnorm : normSq (physicalVec (latticeVec c)) = (n:ℝ)) :
    ∀ i, (latticeDiagA c i)^2 ≤ 4*(n:ℤ) := by
  have h := norm_diagA _ hx
  rw [hnorm,latticeDiagA_physical c hx] at h
  intro i
  have hr : ((latticeDiagA c i:ℝ))^2 ≤ 4*(n:ℝ) := by
    fin_cases i
    · change ((latticeDiagA c 0:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagA c 0:ℝ),sq_nonneg (latticeDiagA c 1:ℝ),
        sq_nonneg (latticeDiagA c 2:ℝ),sq_nonneg (latticeDiagA c 3:ℝ)]
    · change ((latticeDiagA c 1:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagA c 0:ℝ),sq_nonneg (latticeDiagA c 1:ℝ),
        sq_nonneg (latticeDiagA c 2:ℝ),sq_nonneg (latticeDiagA c 3:ℝ)]
    · change ((latticeDiagA c 2:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagA c 0:ℝ),sq_nonneg (latticeDiagA c 1:ℝ),
        sq_nonneg (latticeDiagA c 2:ℝ),sq_nonneg (latticeDiagA c 3:ℝ)]
    · change ((latticeDiagA c 3:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagA c 0:ℝ),sq_nonneg (latticeDiagA c 1:ℝ),
        sq_nonneg (latticeDiagA c 2:ℝ),sq_nonneg (latticeDiagA c 3:ℝ)]
  exact_mod_cast hr

theorem latticeDiagB_sq_le (c : VecZ) (n : ℕ)
    (hx : inB (physicalVec (latticeVec c)))
    (hnorm : normSq (physicalVec (latticeVec c)) = (n:ℝ)) :
    ∀ i, (latticeDiagB c i)^2 ≤ 4*(n:ℤ) := by
  have h := norm_diagB _ hx
  rw [hnorm,latticeDiagB_physical c hx] at h
  intro i
  have hr : ((latticeDiagB c i:ℝ))^2 ≤ 4*(n:ℝ) := by
    fin_cases i
    · change ((latticeDiagB c 0:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagB c 0:ℝ),sq_nonneg (latticeDiagB c 1:ℝ),
        sq_nonneg (latticeDiagB c 2:ℝ),sq_nonneg (latticeDiagB c 3:ℝ)]
    · change ((latticeDiagB c 1:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagB c 0:ℝ),sq_nonneg (latticeDiagB c 1:ℝ),
        sq_nonneg (latticeDiagB c 2:ℝ),sq_nonneg (latticeDiagB c 3:ℝ)]
    · change ((latticeDiagB c 2:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagB c 0:ℝ),sq_nonneg (latticeDiagB c 1:ℝ),
        sq_nonneg (latticeDiagB c 2:ℝ),sq_nonneg (latticeDiagB c 3:ℝ)]
    · change ((latticeDiagB c 3:ℝ))^2 ≤ 4*(n:ℝ)
      nlinarith [sq_nonneg (latticeDiagB c 0:ℝ),sq_nonneg (latticeDiagB c 1:ℝ),
        sq_nonneg (latticeDiagB c 2:ℝ),sq_nonneg (latticeDiagB c 3:ℝ)]
  exact_mod_cast hr

theorem knownPlane_of_A_block (c : VecZ)
    (hx : inA (physicalVec (latticeVec c))) (hz : blockZero (latticeDiagA c)) :
    knownPlane (physicalVec (latticeVec c)) := by
  left
  refine ⟨hx,?_⟩
  have heq := latticeDiagA_physical c hx
  rcases hz with ⟨h0,h1⟩ | ⟨h2,h3⟩
  · left
    have r0 := congrFun heq 0
    have r1 := congrFun heq 1
    norm_num [h0,h1,diagA] at r0 r1
    constructor <;> linarith
  · right
    have r2 := congrFun heq 2
    have r3 := congrFun heq 3
    norm_num [h2,h3,diagA] at r2 r3
    change 2*physicalVec (latticeVec c) 6+4*physicalVec (latticeVec c) 3 = 0 at r2
    change 2*physicalVec (latticeVec c) 6-2*physicalVec (latticeVec c) 3 = 0 at r3
    constructor <;> linarith

theorem knownPlane_of_B_block (c : VecZ)
    (hx : inB (physicalVec (latticeVec c))) (hz : blockZero (latticeDiagB c)) :
    knownPlane (physicalVec (latticeVec c)) := by
  right
  refine ⟨hx,?_⟩
  have heq := latticeDiagB_physical c hx
  rcases hz with ⟨h0,h1⟩ | ⟨h2,h3⟩
  · left
    have r0 := congrFun heq 0
    have r1 := congrFun heq 1
    norm_num [h0,h1,diagB] at r0 r1
    constructor <;> linarith
  · right
    have r2 := congrFun heq 2
    have r3 := congrFun heq 3
    norm_num [h2,h3,diagB] at r2 r3
    change 3*physicalVec (latticeVec c) 2+physicalVec (latticeVec c) 4 = 0 at r2
    change physicalVec (latticeVec c) 4-physicalVec (latticeVec c) 2 = 0 at r3
    constructor <;> linarith

theorem mpm_coprime_A (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 5 ≤ p^e) (hcop : Nat.Coprime (p^e) m) (c d : VecZ)
    (hc : ∃ i, ¬ (p:ℤ) ∣ c i)
    (hx : inA (physicalVec (latticeVec c))) (hy : inA (physicalVec (latticeVec d)))
    (hnorm : normSq (physicalVec (latticeVec c)) = ((p^e:ℕ):ℝ))
    (ht : V205.linkedTransport (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) ((p^e:ℕ):ℝ) (m:ℝ) false true) :
    knownPlane (physicalVec (latticeVec c)) := by
  have h := mpm_cross_diagA _ _ _ _ hx hy ht
  rw [latticeDiagA_physical c hx,latticeDiagA_physical d hy] at h
  exact knownPlane_of_A_block c hx (primePower_block_zero p e hp hn _
    (latticeDiagA_prime_unit p hp hp2 c hx hc)
    (crossDiv_of_real_scaled_products (p^e) m hcop _ _ h)
    (latticeDiagA_sq_le c (p^e) hx hnorm))

theorem mpm_coprime_B (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 5 ≤ p^e) (hcop : Nat.Coprime (p^e) m) (c d : VecZ)
    (hc : ∃ i, ¬ (p:ℤ) ∣ c i)
    (hx : inB (physicalVec (latticeVec c))) (hy : inB (physicalVec (latticeVec d)))
    (hnorm : normSq (physicalVec (latticeVec c)) = ((p^e:ℕ):ℝ))
    (ht : V205.linkedTransport (physicalVec (latticeVec c))
      (physicalVec (latticeVec d)) ((p^e:ℕ):ℝ) (m:ℝ) false true) :
    knownPlane (physicalVec (latticeVec c)) := by
  have h := mpm_cross_diagB _ _ _ _ hx hy ht
  rw [latticeDiagB_physical c hx,latticeDiagB_physical d hy] at h
  exact knownPlane_of_B_block c hx (primePower_block_zero p e hp hn _
    (latticeDiagB_prime_unit p hp hp2 c hx hc)
    (crossDiv_of_real_scaled_products (p^e) m hcop _ _ h)
    (latticeDiagB_sq_le c (p^e) hx hnorm))

/-- Universal necessary support for the actual original-shell transport.
No empirical count or assumed classification is a premise. -/
theorem actual_mpm_primitive_coprime_obstruction
    (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : 5 ≤ p^e)
    (hm : 1 ≤ m) (hcop : Nat.Coprime (p^e) m)
    (i : ShellIndex (p^e)) (j : ShellIndex m)
    (c : VecZ) (hc_eq : latticeVec c = i.1) (hc : ∃ k, ¬ (p:ℤ) ∣ c k)
    (ht : V205.linkedTransport (physicalVec i.1) (physicalVec j.1)
      ((p^e:ℕ):ℝ) (m:ℝ) false true) : knownPlane (physicalVec i.1) := by
  obtain ⟨d,hd⟩ := ((mem_shell m j.1).mp j.property).1
  have hpn : 0 < ((p^e:ℕ):ℝ) := by exact_mod_cast (show 0 < p^e by omega)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hxpos := physicalVec_norm_pos (show 1 ≤ p^e by omega) i.property
  have hnorm := physicalVec_norm_shell i.property
  rw [← hc_eq,← hd] at ht
  rw [← hc_eq] at hxpos hnorm ⊢
  obtain ⟨hx,hy⟩ := mpm_support _ _ _ _ hpn hmp ht
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact mpm_coprime_A p e m hp hp2 hn hcop c d hc hx hy hnorm ht
  · exact False.elim (mpm_not_AB _ _ _ _ hpn hmp hxpos hx hy ht)
  · exact False.elim (mpm_not_BA _ _ _ _ hpn hmp hxpos hx hy ht)
  · exact mpm_coprime_B p e m hp hp2 hn hcop c d hc hx hy hnorm ht

end
end DesertOctavian.V206
