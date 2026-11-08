import FullReturn

namespace DesertOctavian.V139
open V135

/-- The signed denominator form of the existing integer Bézout helper.
The parameter is real and the denominator can have either nonzero sign. -/
theorem integer_reduced_denominator_iff (N D : ℤ) (hD : D ≠ 0)
    (hcop : Int.gcd N D = 1) (x : ℝ) :
    IsInteger x ∧ IsInteger ((N:ℝ)*x/D) ↔
      ∃ m : ℤ, x = (D:ℝ)*m := by
  have hDr : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  constructor
  · rintro ⟨hx,hr⟩
    have hi : IsInteger (x/(D:ℝ)) := by
      apply integer_of_coprime_products N D hcop
      · convert hr using 1; ring
      · simpa only [div_mul_cancel₀ _ hDr] using hx
    obtain ⟨m,hm⟩ := hi
    refine ⟨m,?_⟩
    have he := (eq_div_iff hDr).mp hm
    nlinarith
  · rintro ⟨m,rfl⟩
    refine ⟨⟨D*m,by push_cast; rfl⟩,⟨N*m,?_⟩⟩
    push_cast
    field_simp

/-- The full signed swap has an exact rectangular integer mesh, including
the zero input. No assertion about admission of physical axes occurs here. -/
theorem reduced_swap_mesh_iff (N D : ℤ) (hN : N ≠ 0) (hD : 0 < D)
    (hcop : Int.gcd N D = 1) (l k : ℝ) :
    (IsInteger l ∧ IsInteger k) ∧
      (IsInteger ((D:ℝ)*k/N) ∧ IsInteger (-(N:ℝ)*l/D)) ↔
      ∃ m n : ℤ, l = (D:ℝ)*m ∧ k = (N:ℝ)*n := by
  have hneg : IsInteger (-(N:ℝ)*l/D) ↔ IsInteger ((N:ℝ)*l/D) := by
    simpa only [neg_mul,neg_div] using integer_neg_iff ((N:ℝ)*l/D)
  have hl := integer_reduced_denominator_iff N D (ne_of_gt hD) hcop l
  have hk := integer_reduced_denominator_iff D N hN
    (by simpa only [Int.gcd_comm] using hcop) k
  rw [hneg]
  constructor
  · rintro ⟨⟨hil,hik⟩,⟨hok,hol⟩⟩
    obtain ⟨m,hm⟩ := hl.mp ⟨hil,hol⟩
    obtain ⟨n,hn⟩ := hk.mp ⟨hik,hok⟩
    exact ⟨m,n,hm,hn⟩
  · rintro ⟨m,n,hm,hn⟩
    obtain ⟨hil,hol⟩ := hl.mpr ⟨m,hm⟩
    obtain ⟨hik,hok⟩ := hk.mpr ⟨n,hn⟩
    exact ⟨⟨hil,hik⟩,hok,hol⟩

/-- Using the signed numerator retains the forced output without an
unrecorded antipodal change. -/
theorem signed_swap_on_mesh (N D m n : ℤ) (hN : N ≠ 0) (hD : D ≠ 0) :
    (D:ℝ)*((N:ℝ)*n)/N = (D:ℝ)*n ∧
      -(N:ℝ)*((D:ℝ)*m)/D = -(N:ℝ)*m := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have hDr : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  constructor <;> field_simp

/-- Nonzero mesh steps make both integer labels unique. -/
theorem signed_mesh_labels_unique (N D m n m' n' : ℤ)
    (hN : N ≠ 0) (hD : D ≠ 0)
    (hm : (D:ℝ)*m = (D:ℝ)*m') (hn : (N:ℝ)*n = (N:ℝ)*n') :
    m = m' ∧ n = n' := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have hDr : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  constructor
  · exact_mod_cast (mul_left_cancel₀ hDr hm)
  · exact_mod_cast (mul_left_cancel₀ hNr hn)

/-- Reduced norm balance forces the common mesh coefficient to be the lcm.
This is conditional on balance, not a claim that arbitrary axes are admitted. -/
theorem reduced_norm_lcm (F G N D : ℤ) (hF : 0 < F) (hG : 0 < G)
    (_hN : N ≠ 0) (hD : 0 < D) (hcop : Int.gcd N D = 1)
    (hbalance : F*D^2 = G*N^2) :
    F*D^2 = (Int.lcm F G : ℤ) ∧ G*N^2 = (Int.lcm F G : ℤ) := by
  have hcp : IsCoprime (D^2) (N^2) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm.pow
  have hleft : (Int.lcm F G : ℤ) ∣ F*D^2 := by
    apply Int.coe_lcm_dvd_iff.mpr
    exact ⟨⟨D^2,rfl⟩,⟨N^2,hbalance⟩⟩
  have hright : F*D^2 ∣ (Int.lcm F G : ℤ) := by
    obtain ⟨a,ha⟩ := Int.dvd_lcm_left F G
    obtain ⟨b,hb⟩ := Int.dvd_lcm_right F G
    have he : F*(N^2*a) = F*(D^2*b) := by
      calc
        F*(N^2*a) = (F*a)*N^2 := by ring
        _ = (G*b)*N^2 := by rw [← ha,← hb]
        _ = (G*N^2)*b := by ring
        _ = F*(D^2*b) := by rw [← hbalance]; ring
    have hdvd : D^2 ∣ N^2*a := ⟨b,mul_left_cancel₀ (ne_of_gt hF) he⟩
    obtain ⟨c,hc⟩ := hcp.dvd_of_dvd_mul_left hdvd
    exact ⟨c,by rw [ha,hc]; ring⟩
  have he : F*D^2 = (Int.lcm F G : ℤ) :=
    Int.dvd_antisymm (by positivity) (by positivity) hright hleft
  exact ⟨he,hbalance ▸ he⟩

/-- Both signed mesh coordinates contribute the same positive integer norm
coefficient, retaining the two integer labels separately. -/
theorem mesh_norm_eq_lcm (F G N D m n : ℤ) (hF : 0 < F) (hG : 0 < G)
    (hN : N ≠ 0) (hD : 0 < D) (hcop : Int.gcd N D = 1)
    (hbalance : F*D^2 = G*N^2) :
    (F:ℝ)*((D:ℝ)*m)^2+(G:ℝ)*((N:ℝ)*n)^2 =
      (Int.lcm F G:ℝ)*((m:ℝ)^2+(n:ℝ)^2) := by
  obtain ⟨h1,h2⟩ := reduced_norm_lcm F G N D hF hG hN hD hcop hbalance
  have h1r : (F:ℝ)*(D:ℝ)^2 = (Int.lcm F G:ℝ) := by exact_mod_cast h1
  have h2r : (G:ℝ)*(N:ℝ)^2 = (Int.lcm F G:ℝ) := by exact_mod_cast h2
  calc
    _ = ((F:ℝ)*(D:ℝ)^2)*(m:ℝ)^2+((G:ℝ)*(N:ℝ)^2)*(n:ℝ)^2 := by ring
    _ = _ := by rw [h1r,h2r]; ring

/-- An integer label pair other than zero has squared length at least one. -/
theorem integer_pair_sq_ge_one (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    (1:ℝ) ≤ (m:ℝ)^2+(n:ℝ)^2 := by
  have hi : (1:ℤ) ≤ m^2+n^2 := by
    rcases h with hm | hn
    · have hp : 0 < m^2 := sq_pos_of_ne_zero hm
      have hq : 0 ≤ n^2 := sq_nonneg n
      omega
    · have hp : 0 < n^2 := sq_pos_of_ne_zero hn
      have hq : 0 ≤ m^2 := sq_nonneg m
      omega
  exact_mod_cast hi

/-- Every nonzero label on the exact mesh has norm at least the lcm. -/
theorem mesh_norm_lower_bound (F G N D m n : ℤ) (hF : 0 < F) (hG : 0 < G)
    (hN : N ≠ 0) (hD : 0 < D) (hcop : Int.gcd N D = 1)
    (hbalance : F*D^2 = G*N^2) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (Int.lcm F G:ℝ) ≤ (F:ℝ)*((D:ℝ)*m)^2+(G:ℝ)*((N:ℝ)*n)^2 := by
  rw [mesh_norm_eq_lcm F G N D m n hF hG hN hD hcop hbalance]
  have hlcm : (0:ℝ) ≤ (Int.lcm F G:ℝ) := by positivity
  exact le_mul_of_one_le_right hlcm (integer_pair_sq_ge_one m n hmn)

/-- The lower bound is attained at the first mesh generator. -/
theorem mesh_norm_minimum_attained (F G N D : ℤ) (hF : 0 < F) (hG : 0 < G)
    (hN : N ≠ 0) (hD : 0 < D) (hcop : Int.gcd N D = 1)
    (hbalance : F*D^2 = G*N^2) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      (F:ℝ)*((D:ℝ)*m)^2+(G:ℝ)*((N:ℝ)*n)^2 = (Int.lcm F G:ℝ) := by
  refine ⟨1,0,Or.inl (by norm_num),?_⟩
  simpa using mesh_norm_eq_lcm F G N D 1 0 hF hG hN hD hcop hbalance

/-- The full real-parameter return condition, rather than a preselected
integer subfamily, has this lower norm bound away from the zero input. -/
theorem reduced_swap_norm_lower_bound (F G N D : ℤ) (hF : 0 < F) (hG : 0 < G)
    (hN : N ≠ 0) (hD : 0 < D) (hcop : Int.gcd N D = 1)
    (hbalance : F*D^2 = G*N^2) (l k : ℝ)
    (hreturn : (IsInteger l ∧ IsInteger k) ∧
      (IsInteger ((D:ℝ)*k/N) ∧ IsInteger (-(N:ℝ)*l/D)))
    (hnonzero : l ≠ 0 ∨ k ≠ 0) :
    (Int.lcm F G:ℝ) ≤ (F:ℝ)*l^2+(G:ℝ)*k^2 := by
  obtain ⟨m,n,rfl,rfl⟩ := (reduced_swap_mesh_iff N D hN hD hcop l k).mp hreturn
  apply mesh_norm_lower_bound F G N D m n hF hG hN hD hcop hbalance
  by_contra h
  push_neg at h
  rcases h with ⟨rfl,rfl⟩
  simp at hnonzero

/-- The positive lcm is the attained minimum over all nonzero real inputs
whose input and signed swapped output are both integral. -/
theorem reduced_swap_norm_minimum (F G N D : ℤ) (hF : 0 < F) (hG : 0 < G)
    (hN : N ≠ 0) (hD : 0 < D) (hcop : Int.gcd N D = 1)
    (hbalance : F*D^2 = G*N^2) :
    (0:ℝ) < (Int.lcm F G:ℝ) ∧
    (∃ l k : ℝ, ((IsInteger l ∧ IsInteger k) ∧
        (IsInteger ((D:ℝ)*k/N) ∧ IsInteger (-(N:ℝ)*l/D))) ∧
      (l ≠ 0 ∨ k ≠ 0) ∧ (F:ℝ)*l^2+(G:ℝ)*k^2 = (Int.lcm F G:ℝ)) ∧
    (∀ l k : ℝ, ((IsInteger l ∧ IsInteger k) ∧
        (IsInteger ((D:ℝ)*k/N) ∧ IsInteger (-(N:ℝ)*l/D))) →
      (l ≠ 0 ∨ k ≠ 0) → (Int.lcm F G:ℝ) ≤ (F:ℝ)*l^2+(G:ℝ)*k^2) := by
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast Int.lcm_pos (ne_of_gt hF) (ne_of_gt hG)
  · refine ⟨D,0,?_,Or.inl (by exact_mod_cast ne_of_gt hD),?_⟩
    · apply (reduced_swap_mesh_iff N D hN hD hcop D 0).mpr
      exact ⟨1,0,by simp,by simp⟩
    · simpa using mesh_norm_eq_lcm F G N D 1 0 hF hG hN hD hcop hbalance
  · intro l k hreturn hnonzero
    exact reduced_swap_norm_lower_bound F G N D hF hG hN hD hcop hbalance
      l k hreturn hnonzero

end DesertOctavian.V139
