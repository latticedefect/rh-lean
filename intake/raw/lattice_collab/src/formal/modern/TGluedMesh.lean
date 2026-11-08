import TArithmetic

namespace DesertOctavian.V140
open V135

/-- The coupled half-integral coordinate grid, including both integral and
half-odd branches and the zero labels. -/
def tHalfGrid (l k : ℝ) : Prop :=
  ∃ M L : ℤ, l=(M:ℝ)/2 ∧ k=(L:ℝ)/2 ∧ M % 2 = L % 2

theorem t_plane_glued_grid_iff (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hg : A % 2 = D % 2 ∧ C % 2 = B % 2) (l k : ℝ) :
    InOriginalLattice (l • tPrimitiveP A C+k • tPrimitiveQ B D) ↔ tHalfGrid l k := by
  rw [t_primitive_plane_gluing_iff A C B D hAC hBD]
  unfold tHalfGrid
  constructor
  · rintro ⟨M,L,hl,hk,h | h⟩ <;> exact ⟨M,L,hl,hk,by omega⟩
  · rintro ⟨M,L,hl,hk,h⟩
    refine ⟨M,L,hl,hk,?_⟩
    rcases (show M % 2 = 0 ∨ M % 2 = 1 by omega) with hm | hm
    · left; omega
    · right; exact ⟨hm,by omega,hg⟩

theorem t_plane_unglued_grid_iff (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hg : ¬(A % 2 = D % 2 ∧ C % 2 = B % 2)) (l k : ℝ) :
    InOriginalLattice (l • tPrimitiveP A C+k • tPrimitiveQ B D) ↔
      IsInteger l ∧ IsInteger k := by
  rw [t_primitive_plane_gluing_iff A C B D hAC hBD]
  constructor
  · rintro ⟨M,L,rfl,rfl,h | h⟩
    · exact ⟨(t_integer_half_iff M).mpr (Int.dvd_iff_emod_eq_zero.mpr h.1),
        (t_integer_half_iff L).mpr (Int.dvd_iff_emod_eq_zero.mpr h.2)⟩
    · exact False.elim (hg ⟨h.2.2.1,h.2.2.2⟩)
  · rintro ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩
    refine ⟨2*m,2*n,by push_cast; ring,by push_cast; ring,Or.inl ?_⟩
    constructor <;> omega

/-- Reciprocal swap with its actual positive sign. N remains signed. -/
theorem t_integral_swap_mesh_iff (N d : ℤ) (hN : N ≠ 0) (hd : 0 < d)
    (hcop : Int.gcd N d = 1) (l k : ℝ) :
    (IsInteger l ∧ IsInteger k) ∧
      (IsInteger ((d:ℝ)*k/N) ∧ IsInteger ((N:ℝ)*l/d)) ↔
      ∃ m n : ℤ, l=(d:ℝ)*m ∧ k=(N:ℝ)*n := by
  have hl := V139.integer_reduced_denominator_iff N d (ne_of_gt hd) hcop l
  have hk := V139.integer_reduced_denominator_iff d N hN
    (by simpa only [Int.gcd_comm] using hcop) k
  constructor
  · rintro ⟨⟨hil,hik⟩,⟨hok,hol⟩⟩
    obtain ⟨m,hm⟩ := hl.mp ⟨hil,hol⟩
    obtain ⟨n,hn⟩ := hk.mp ⟨hik,hok⟩
    exact ⟨m,n,hm,hn⟩
  · rintro ⟨m,n,hm,hn⟩
    obtain ⟨hil,hol⟩ := hl.mpr ⟨m,hm⟩
    obtain ⟨hik,hok⟩ := hk.mpr ⟨n,hn⟩
    exact ⟨⟨hil,hik⟩,hok,hol⟩

/-- The complete all-real glued return mesh. Odd N,d preserve the coupling;
the two integer labels are independent and the sign of N is retained. -/
theorem t_half_swap_mesh_iff (N d : ℤ) (hN : N ≠ 0) (hd : 0 < d)
    (hcop : Int.gcd N d = 1) (hNo : N % 2 = 1) (hdo : d % 2 = 1)
    (l k : ℝ) :
    tHalfGrid l k ∧ tHalfGrid ((d:ℝ)*k/N) ((N:ℝ)*l/d) ↔
      ∃ m n : ℤ, l=(d:ℝ)*((m:ℝ)+n)/2 ∧ k=(N:ℝ)*((m:ℝ)-n)/2 := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  constructor
  · rintro ⟨⟨M,L,hl,hk,hML⟩,⟨M',L',hl',hk',_⟩⟩
    have h2l : IsInteger (2*l) := ⟨M,by linarith⟩
    have h2k : IsInteger (2*k) := ⟨L,by linarith⟩
    have h2lo : IsInteger ((N:ℝ)*(2*l)/d) := ⟨L',by calc
      (L':ℝ)=2*((N:ℝ)*l/d) := by linarith
      _ = _ := by ring⟩
    have h2ko : IsInteger ((d:ℝ)*(2*k)/N) := ⟨M',by calc
      (M':ℝ)=2*((d:ℝ)*k/N) := by linarith
      _ = _ := by ring⟩
    obtain ⟨a,ha⟩ := (V139.integer_reduced_denominator_iff N d (ne_of_gt hd) hcop (2*l)).mp ⟨h2l,h2lo⟩
    obtain ⟨b,hb⟩ := (V139.integer_reduced_denominator_iff d N hN
      (by simpa only [Int.gcd_comm] using hcop) (2*k)).mp ⟨h2k,h2ko⟩
    have hMa : M=d*a := by exact_mod_cast (show (M:ℝ)=(d:ℝ)*a by linarith)
    have hLb : L=N*b := by exact_mod_cast (show (L:ℝ)=(N:ℝ)*b by linarith)
    rw [hMa,hLb] at hML
    simp only [Int.mul_emod,hdo,hNo,one_mul,Int.emod_emod] at hML
    have hab : 2*((a+b)/2)=a+b ∧ 2*((a-b)/2)=a-b := by omega
    have hab1 : 2*(((a+b)/2:ℤ):ℝ)=(a:ℝ)+b := by exact_mod_cast hab.1
    have hab2 : 2*(((a-b)/2:ℤ):ℝ)=(a:ℝ)-b := by exact_mod_cast hab.2
    have hs : (((a+b)/2:ℤ):ℝ)+(((a-b)/2:ℤ):ℝ)=(a:ℝ) := by linarith
    have ht : (((a+b)/2:ℤ):ℝ)-(((a-b)/2:ℤ):ℝ)=(b:ℝ) := by linarith
    refine ⟨(a+b)/2,(a-b)/2,?_,?_⟩
    · rw [hs]; linarith
    · rw [ht]; linarith
  · rintro ⟨m,n,rfl,rfl⟩
    have he1 : ((d:ℝ)*((N:ℝ)*((m:ℝ)-n)/2)/N)=(d:ℝ)*((m:ℝ)-n)/2 := by field_simp
    have he2 : ((N:ℝ)*((d:ℝ)*((m:ℝ)+n)/2)/d)=(N:ℝ)*((m:ℝ)+n)/2 := by field_simp
    rw [he1,he2]
    constructor
    · refine ⟨d*(m+n),N*(m-n),by push_cast; ring,by push_cast; ring,?_⟩
      simp only [Int.mul_emod,hdo,hNo,one_mul,Int.emod_emod]
      omega
    · refine ⟨d*(m-n),N*(m+n),by push_cast; ring,by push_cast; ring,?_⟩
      simp only [Int.mul_emod,hdo,hNo,one_mul,Int.emod_emod]
      omega

/-- Coordinates of the complete mesh, with the half-grid selected by the
primitive physical norm. -/
noncomputable def tMeshL (F d m n : ℤ) : ℝ :=
  if F % 2 = 0 then (d:ℝ)*((m:ℝ)+n)/2 else (d:ℝ)*m

noncomputable def tMeshK (F N m n : ℤ) : ℝ :=
  if F % 2 = 0 then (N:ℝ)*((m:ℝ)-n)/2 else (N:ℝ)*n

noncomputable def tMinimumCoefficient (F G : ℤ) : ℝ :=
  if F % 2 = 0 then (Int.lcm F G:ℝ)/2 else (Int.lcm F G:ℝ)

/-- Both original-lattice coordinate tests. Reflection of the output Q
direction is separately justified by the original-slice reflection theorem. -/
def tReturnCoordinates (A C B D N d : ℤ) (l k : ℝ) : Prop :=
  InOriginalLattice (l • tPrimitiveP A C+k • tPrimitiveQ B D) ∧
  InOriginalLattice (((d:ℝ)*k/N) • tPrimitiveP A C+
    ((N:ℝ)*l/d) • tPrimitiveQ B D)

/-- Exact two-branch return classification for every real coordinate pair.
No integer-only restriction or positive-numerator convention is assumed. -/
theorem t_return_mesh_iff (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hN : N ≠ 0) (hd : 0 < d) (hcop : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) (l k : ℝ) :
    tReturnCoordinates A C B D N d l k ↔
      ∃ m n : ℤ, l=tMeshL (tPNorm A C) d m n ∧
        k=tMeshK (tPNorm A C) N m n := by
  obtain ⟨hNo,hdo,_⟩ := t_unit_parity A C B D N d hAC hBD hcop hbal
  have hglue := t_unit_glue_iff A C B D N d hAC hBD hcop hbal
  by_cases hF : tPNorm A C % 2 = 0
  · have hg := hglue.mpr hF
    unfold tReturnCoordinates
    rw [t_plane_glued_grid_iff A C B D hAC hBD hg,
      t_plane_glued_grid_iff A C B D hAC hBD hg]
    simpa only [tMeshL,tMeshK,hF,ite_true] using
      t_half_swap_mesh_iff N d hN hd hcop hNo hdo l k
  · have hg : ¬(A % 2 = D % 2 ∧ C % 2 = B % 2) := fun h => hF (hglue.mp h)
    unfold tReturnCoordinates
    rw [t_plane_unglued_grid_iff A C B D hAC hBD hg,
      t_plane_unglued_grid_iff A C B D hAC hBD hg]
    simpa only [tMeshL,tMeshK,hF,ite_false] using
      t_integral_swap_mesh_iff N d hN hd hcop l k

/-- The two exact norm forms share the same lcm or half-lcm coefficient. -/
theorem t_mesh_norm_eq (F G N d m n : ℤ) (hF : 0 < F) (hG : 0 < G)
    (hN : N ≠ 0) (hd : 0 < d) (hcop : Int.gcd N d = 1)
    (hbal : F*d^2=G*N^2) :
    (F:ℝ)*(tMeshL F d m n)^2+(G:ℝ)*(tMeshK F N m n)^2 =
      tMinimumCoefficient F G*((m:ℝ)^2+(n:ℝ)^2) := by
  obtain ⟨heF,heG⟩ := V139.reduced_norm_lcm F G N d hF hG hN hd hcop hbal
  have heFr : (F:ℝ)*(d:ℝ)^2=(Int.lcm F G:ℝ) := by exact_mod_cast heF
  have heGr : (G:ℝ)*(N:ℝ)^2=(Int.lcm F G:ℝ) := by exact_mod_cast heG
  unfold tMeshL tMeshK tMinimumCoefficient
  split_ifs
  · calc
      _ = ((F:ℝ)*(d:ℝ)^2)*(((m:ℝ)+n)^2/4)+
          ((G:ℝ)*(N:ℝ)^2)*(((m:ℝ)-n)^2/4) := by ring
      _ = _ := by rw [heFr,heGr]; ring
  · calc
      _ = ((F:ℝ)*(d:ℝ)^2)*(m:ℝ)^2+((G:ℝ)*(N:ℝ)^2)*(n:ℝ)^2 := by ring
      _ = _ := by rw [heFr,heGr]; ring

theorem t_minimum_coefficient_pos (F G : ℤ) (hF : 0 < F) (hG : 0 < G) :
    0 < tMinimumCoefficient F G := by
  have h : (0:ℝ) < (Int.lcm F G:ℝ) := by
    exact_mod_cast Int.lcm_pos (ne_of_gt hF) (ne_of_gt hG)
  unfold tMinimumCoefficient
  split_ifs <;> positivity

/-- Every nonzero point of the full all-real return locus obeys the sharp
norm lower bound, with the physical primitive-axis coefficients. -/
theorem t_return_norm_lower_bound (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hF : 0 < tPNorm A C) (hG : 0 < tQNorm B D)
    (hN : N ≠ 0) (hd : 0 < d) (hcop : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) (l k : ℝ)
    (hr : tReturnCoordinates A C B D N d l k) (hnz : l ≠ 0 ∨ k ≠ 0) :
    tMinimumCoefficient (tPNorm A C) (tQNorm B D) ≤
      (tPNorm A C:ℝ)*l^2+(tQNorm B D:ℝ)*k^2 := by
  obtain ⟨m,n,rfl,rfl⟩ := (t_return_mesh_iff A C B D N d hAC hBD hN hd hcop hbal l k).mp hr
  rw [t_mesh_norm_eq _ _ N d m n hF hG hN hd hcop hbal]
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨rfl,rfl⟩ := h
    simp [tMeshL,tMeshK] at hnz
  exact le_mul_of_one_le_right (le_of_lt (t_minimum_coefficient_pos _ _ hF hG))
    (V139.integer_pair_sq_ge_one m n hmn)

/-- Positive attained exact minimum over all nonzero real-coordinate
original-lattice returns. The witness is the first mesh generator. -/
theorem t_return_norm_minimum (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hF : 0 < tPNorm A C) (hG : 0 < tQNorm B D)
    (hN : N ≠ 0) (hd : 0 < d) (hcop : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    0 < tMinimumCoefficient (tPNorm A C) (tQNorm B D) ∧
    (∃ l k : ℝ, tReturnCoordinates A C B D N d l k ∧ (l ≠ 0 ∨ k ≠ 0) ∧
      (tPNorm A C:ℝ)*l^2+(tQNorm B D:ℝ)*k^2 =
        tMinimumCoefficient (tPNorm A C) (tQNorm B D)) ∧
    (∀ l k : ℝ, tReturnCoordinates A C B D N d l k → (l ≠ 0 ∨ k ≠ 0) →
      tMinimumCoefficient (tPNorm A C) (tQNorm B D) ≤
        (tPNorm A C:ℝ)*l^2+(tQNorm B D:ℝ)*k^2) := by
  have hp := t_minimum_coefficient_pos _ _ hF hG
  refine ⟨hp,?_,?_⟩
  · refine ⟨tMeshL (tPNorm A C) d 1 0,tMeshK (tPNorm A C) N 1 0,?_,?_,?_⟩
    · exact (t_return_mesh_iff A C B D N d hAC hBD hN hd hcop hbal _ _).mpr
        ⟨1,0,rfl,rfl⟩
    · have he := t_mesh_norm_eq _ _ N d 1 0 hF hG hN hd hcop hbal
      by_contra h
      push_neg at h
      rw [h.1,h.2] at he
      norm_num at he
      linarith
    · simpa using t_mesh_norm_eq _ _ N d 1 0 hF hG hN hd hcop hbal
  · intro l k hr hnz
    exact t_return_norm_lower_bound A C B D N d hAC hBD hF hG hN hd hcop hbal l k hr hnz

/-- The signed integer labels of either exact branch are unique. -/
theorem t_mesh_labels_unique (F N d m n m' n' : ℤ)
    (hN : N ≠ 0) (hd : d ≠ 0)
    (hl : tMeshL F d m n=tMeshL F d m' n')
    (hk : tMeshK F N m n=tMeshK F N m' n') : m=m' ∧ n=n' := by
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  by_cases hf : F % 2 = 0
  · simp only [tMeshL,tMeshK,hf,ite_true] at hl hk
    have hs : (m:ℝ)+n=(m':ℝ)+n' := mul_left_cancel₀ hdr (by linarith)
    have ht : (m:ℝ)-n=(m':ℝ)-n' := mul_left_cancel₀ hNr (by linarith)
    constructor
    · exact_mod_cast (show (m:ℝ)=(m':ℝ) by linarith)
    · exact_mod_cast (show (n:ℝ)=(n':ℝ) by linarith)
  · simp only [tMeshL,tMeshK,hf,ite_false] at hl hk
    exact V139.signed_mesh_labels_unique N d m n m' n' hN hd hl hk

/-- The sharp physical minimum is a positive odd integer, including the
half-lcm branch; integrality is a conclusion of primitive unit balance. -/
theorem t_minimum_coefficient_odd_integer (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hF : 0 < tPNorm A C) (hG : 0 < tQNorm B D)
    (hN : N ≠ 0) (hd : 0 < d) (hcop : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    ∃ H : ℤ, 0 < H ∧ H % 2 = 1 ∧
      tMinimumCoefficient (tPNorm A C) (tQNorm B D)=(H:ℝ) := by
  have hres := t_unit_lcm_residue A C B D N d hAC hBD hF hG hN hd hcop hbal
  let L : ℤ := Int.lcm (tPNorm A C) (tQNorm B D)
  have hp : 0 < L := by
    change (0:ℤ) < (Int.lcm (tPNorm A C) (tQNorm B D):ℤ)
    exact_mod_cast Int.lcm_pos (ne_of_gt hF) (ne_of_gt hG)
  by_cases hf : tPNorm A C % 2 = 0
  · simp only [hf,ite_true] at hres
    have hr : L % 4 = 2 := hres
    refine ⟨L/2,by omega,by omega,?_⟩
    have he : L=2*(L/2) := by omega
    have her : (L:ℝ)=2*((L/2:ℤ):ℝ) := by exact_mod_cast he
    simp only [tMinimumCoefficient,hf,ite_true]
    change (L:ℝ)/2=((L/2:ℤ):ℝ)
    linarith
  · simp only [hf,ite_false] at hres
    refine ⟨L,hp,hres,?_⟩
    simp only [tMinimumCoefficient,hf,ite_false]
    rfl

end DesertOctavian.V140
