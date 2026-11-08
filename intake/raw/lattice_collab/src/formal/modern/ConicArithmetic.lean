import ConjugateSlice

namespace DesertOctavian.V137
open V135 V136

theorem integer_add (x y : ℝ) (hx : IsInteger x) (hy : IsInteger y) :
    IsInteger (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by push_cast; rfl⟩

theorem integer_sub (x y : ℝ) (hx : IsInteger x) (hy : IsInteger y) :
    IsInteger (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by push_cast; rfl⟩

theorem integer_add_iff_right (x y : ℝ) (hx : IsInteger x) :
    IsInteger (x+y) ↔ IsInteger y := by
  constructor
  · intro h
    convert integer_sub (x+y) x h hx using 1
    ring
  · exact integer_add x y hx

theorem square_mod_two (a : ℤ) : a^2%2=a%2 := by
  have h : a%2=0 ∨ a%2=1 := by omega
  rw [pow_two,Int.mul_emod]
  rcases h with h | h <;> rw [h] <;> norm_num

/-- Balance and primitivity force both outer scalar coordinates to be odd. -/
theorem primitive_balance_odd (s u t : ℤ) (hbal : s^2+t^2=2*u^2)
    (hst : Int.gcd s t=1) : s%2=1 ∧ t%2=1 := by
  have hp : s%2=t%2 := by
    have hm := congrArg (fun z : ℤ => z%2) hbal
    dsimp only at hm
    rw [Int.add_emod,Int.mul_emod,square_mod_two,square_mod_two] at hm
    norm_num at hm
    omega
  have hn : ¬((2:ℤ) ∣ s ∧ (2:ℤ) ∣ t) := by
    rintro ⟨hs,ht⟩
    have hd := Int.dvd_gcd hs ht
    simp only [hst] at hd
    norm_num at hd
  constructor <;> omega

theorem primitive_balance_coprime (s u t : ℤ) (hbal : s^2+t^2=2*u^2)
    (hst : Int.gcd s t=1) : Int.gcd (2*s) t=1 := by
  have ht := (primitive_balance_odd s u t hbal hst).2
  have hc : IsCoprime (2:ℤ) t := by
    refine ⟨-(t/2),1,?_⟩
    omega
  exact Int.isCoprime_iff_gcd_eq_one.mp
    (hc.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hst))

/-- The orientation-sensitive content of the two noncircular coordinates. -/
def conicDelta (P Q : ℤ) : ℕ := Int.gcd (3*Q) (2*P+Q)

noncomputable def conicMesh (D u P Q : ℤ) : ℝ :=
  returnMesh D (u*(conicDelta P Q : ℤ))

/-- Exact paired return on a primitive balanced outer direction. This arithmetic
law requires no conic premise: the actual conic equation is imposed separately. -/
theorem primitive_ck_pair_lattice_iff (s u t P Q D : ℤ) (l k : ℝ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1) (hD : 0<D) :
    (InOriginalLattice (ckIn (s:ℝ) u t (P/D) (Q/D) l k) ∧
      InOriginalLattice (ckOut (s:ℝ) u t (P/D) (Q/D) l k)) ↔
    ∃ a b : ℤ, l=conicMesh D u P Q*a ∧ k=conicMesh D u P Q*b := by
  have hc := primitive_balance_coprime s u t hbal hst
  have ht (z : ℝ) : IsInteger (2*(-z*s)) ∧ IsInteger (z*t) ↔ IsInteger z := by
    have he : 2*(-z*s) = -(z*((2*s:ℤ):ℝ)) := by push_cast; ring
    rw [he,integer_neg_iff]
    constructor
    · rintro ⟨ha,hb⟩
      exact integer_of_coprime_products (2*s) t hc z ha hb
    · intro hz
      exact ⟨integer_mul _ _ hz ⟨2*s,rfl⟩,integer_mul _ _ hz ⟨t,rfl⟩⟩
  have hu (z : ℝ) :
      IsInteger (3*(-z*u*(Q/D))) ∧ IsInteger (2*z*u*(P/D)+z*u*(Q/D)) ↔
      IsInteger (z*((u*(conicDelta P Q:ℤ):ℤ):ℝ)/D) := by
    have h1 : 3*(-z*u*(Q/D)) = -((z*u/D)*((3*Q:ℤ):ℝ)) := by push_cast; ring
    have h2 : 2*z*u*(P/D)+z*u*(Q/D) = (z*u/D)*((2*P+Q:ℤ):ℝ) := by push_cast; ring
    rw [h1,h2,integer_neg_iff,integer_gcd_iff]
    have h3 : (z*u/D)*(Int.gcd (3*Q) (2*P+Q):ℝ) =
        z*((u*(conicDelta P Q:ℤ):ℤ):ℝ)/D := by
      dsimp [conicDelta]
      push_cast
      ring
    rw [h3]
  rw [ckIn,ckOut,slice_lattice_iff,slice_lattice_iff]
  change (IsInteger (2*(-l*s)) ∧ IsInteger (l*t) ∧
      IsInteger (3*(-k*u*(Q/D))) ∧ IsInteger (2*k*u*(P/D)-(-l*s)-(-k*u*(Q/D)))) ∧
    (IsInteger (2*(-k*s)) ∧ IsInteger (-k*t) ∧
      IsInteger (3*(-l*u*(Q/D))) ∧ IsInteger (2*l*u*(P/D)-(-k*s)-(-l*u*(Q/D)))) ↔ _
  have hn : -k*(t:ℝ)=-(k*t) := by ring
  rw [hn,integer_neg_iff]
  have hlform : 2*k*u*(P/D)-(-l*s)-(-k*u*(Q/D)) =
      l*s+(2*k*u*(P/D)+k*u*(Q/D)) := by ring
  have hkform : 2*l*u*(P/D)-(-k*s)-(-l*u*(Q/D)) =
      k*s+(2*l*u*(P/D)+l*u*(Q/D)) := by ring
  rw [hlform,hkform]
  constructor
  · rintro ⟨⟨hl1,hl2,hk3,hk4⟩,⟨hk1,hk2,hl3,hl4⟩⟩
    have hl := (ht l).mp ⟨hl1,hl2⟩
    have hk := (ht k).mp ⟨hk1,hk2⟩
    have hlu := (hu l).mp ⟨hl3,(integer_add_iff_right _ _ (integer_mul _ _ hk ⟨s,rfl⟩)).mp hl4⟩
    have hku := (hu k).mp ⟨hk3,(integer_add_iff_right _ _ (integer_mul _ _ hl ⟨s,rfl⟩)).mp hk4⟩
    obtain ⟨a,ha⟩ := (integer_denominator_iff D (u*(conicDelta P Q:ℤ)) hD l).mp ⟨hl,hlu⟩
    obtain ⟨b,hb⟩ := (integer_denominator_iff D (u*(conicDelta P Q:ℤ)) hD k).mp ⟨hk,hku⟩
    exact ⟨a,b,ha,hb⟩
  · rintro ⟨a,b,ha,hb⟩
    obtain ⟨hl,hlu⟩ := (integer_denominator_iff D (u*(conicDelta P Q:ℤ)) hD l).mpr ⟨a,ha⟩
    obtain ⟨hk,hku⟩ := (integer_denominator_iff D (u*(conicDelta P Q:ℤ)) hD k).mpr ⟨b,hb⟩
    obtain ⟨hl1,hl2⟩ := (ht l).mpr hl
    obtain ⟨hk1,hk2⟩ := (ht k).mpr hk
    obtain ⟨hl3,hl4⟩ := (hu l).mpr hlu
    obtain ⟨hk3,hk4⟩ := (hu k).mpr hku
    exact ⟨⟨hl1,hl2,hk3,integer_add _ _ (integer_mul _ _ hl ⟨s,rfl⟩) hk4⟩,
      ⟨hk1,hk2,hl3,integer_add _ _ (integer_mul _ _ hk ⟨s,rfl⟩) hl4⟩⟩

theorem square_mod_four (a : ℤ) : a^2%4=a%2 := by
  have he : a^2%4=(a%4)^2%4 := by simpa only [pow_two] using Int.mul_emod a a 4
  have hr : a%2=(a%4)%2 := by omega
  rw [he,hr]
  have hlo : 0 ≤ a%4 := Int.emod_nonneg _ (by norm_num)
  have hhi : a%4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize a%4=r at *
  interval_cases r <;> norm_num

/-- Primitive conic labels have odd P,Q,D; the half-integral slice is essential. -/
theorem primitive_conic_odd (P Q D : ℤ) (hcon : 6*P^2+3*Q^2=D^2)
    (hPQ : Int.gcd P Q=1) : P%2=1 ∧ Q%2=1 ∧ D%2=1 := by
  have hm := congrArg (fun z : ℤ => z%4) hcon
  dsimp only at hm
  rw [Int.add_emod,Int.mul_emod 6 (P^2) 4,Int.mul_emod 3 (Q^2) 4,
    square_mod_four,square_mod_four,square_mod_four] at hm
  have hn : ¬((2:ℤ) ∣ P ∧ (2:ℤ) ∣ Q) := by
    rintro ⟨hP,hQ⟩
    have hd := Int.dvd_gcd hP hQ
    simp only [hPQ] at hd
    norm_num at hd
  norm_num at hm
  omega

/-- Once Q is odd, primitive labels allow only the two contents 1 and 3. -/
theorem conic_delta_one_or_three (P Q : ℤ) (hPQ : Int.gcd P Q=1) (hQ : Q%2=1) :
    conicDelta P Q=1 ∨ conicDelta P Q=3 := by
  have hq : (conicDelta P Q:ℤ) ∣ 3*Q := Int.gcd_dvd_left _ _
  have hpq : (conicDelta P Q:ℤ) ∣ 2*P+Q := Int.gcd_dvd_right _ _
  have hp : (conicDelta P Q:ℤ) ∣ 6*P := by
    convert dvd_sub (dvd_mul_of_dvd_right hpq 3) hq using 1
    ring
  have hq6 : (conicDelta P Q:ℤ) ∣ 6*Q := by
    convert dvd_mul_of_dvd_right hq 2 using 1
    ring
  have hb : (1:ℤ)=P*Int.gcdA P Q+Q*Int.gcdB P Q := by
    simpa only [hPQ,Int.natCast_one] using Int.gcd_eq_gcd_ab P Q
  have hd6 : (conicDelta P Q:ℤ) ∣ 6 := by
    convert dvd_add (dvd_mul_of_dvd_left hp (Int.gcdA P Q))
      (dvd_mul_of_dvd_left hq6 (Int.gcdB P Q)) using 1
    linear_combination 6*hb
  have hdN : conicDelta P Q ∣ 6 := by exact_mod_cast hd6
  have hle := Nat.le_of_dvd (by decide : 0<6) hdN
  obtain ⟨v,hv⟩ := hpq
  generalize conicDelta P Q=g at *
  interval_cases g <;> norm_num at hdN <;> norm_num at hv ⊢ <;> omega

theorem square_mod_three_zero (a : ℤ) (ha : a^2%3=0) : a%3=0 := by
  have he : a^2%3=(a%3)^2%3 := by simpa only [pow_two] using Int.mul_emod a a 3
  rw [he] at ha
  have hlo : 0 ≤ a%3 := Int.emod_nonneg _ (by norm_num)
  have hhi : a%3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  generalize a%3=r at *
  interval_cases r
  · rfl
  · norm_num at ha
  · norm_num at ha

/-- Every integral conic denominator is divisible by three. -/
theorem conic_denominator_three (P Q D : ℤ) (hcon : 6*P^2+3*Q^2=D^2) :
    (3:ℤ) ∣ D := by
  apply Int.dvd_of_emod_eq_zero
  apply square_mod_three_zero
  have hm := congrArg (fun z : ℤ => z%3) hcon
  dsimp only at hm
  rw [Int.add_emod,Int.mul_emod 6 (P^2) 3,Int.mul_emod 3 (Q^2) 3] at hm
  norm_num at hm
  exact hm.symm

/-- A primitive balanced outer direction cannot absorb a factor of three. -/
theorem primitive_balance_not_three (s u t : ℤ) (hbal : s^2+t^2=2*u^2)
    (hst : Int.gcd s t=1) : ¬(3:ℤ) ∣ u := by
  intro hu
  have hur : u%3=0 := Int.emod_eq_zero_of_dvd hu
  have hm := congrArg (fun z : ℤ => z%3) hbal
  dsimp only at hm
  rw [Int.add_emod,Int.mul_emod 2 (u^2) 3] at hm
  have hs : s^2%3=(s%3)^2%3 := by simpa only [pow_two] using Int.mul_emod s s 3
  have ht : t^2%3=(t%3)^2%3 := by simpa only [pow_two] using Int.mul_emod t t 3
  have hU : u^2%3=0 := by
    rw [pow_two,Int.mul_emod,hur]
    norm_num
  rw [hs,ht,hU] at hm
  have hsl : 0 ≤ s%3 := Int.emod_nonneg _ (by norm_num)
  have hsh : s%3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have htl : 0 ≤ t%3 := Int.emod_nonneg _ (by norm_num)
  have hth : t%3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hst0 : s%3=0 ∧ t%3=0 := by
    generalize s%3=S at *
    generalize t%3=T at *
    interval_cases S <;> interval_cases T
    all_goals first | exact ⟨rfl,rfl⟩ | norm_num at hm
  have hd := Int.dvd_gcd (Int.dvd_of_emod_eq_zero hst0.1)
    (Int.dvd_of_emod_eq_zero hst0.2)
  simp only [hst] at hd
  norm_num at hd

/-- Neither primitive conic numerator is divisible by three. -/
theorem primitive_conic_not_three (P Q D : ℤ)
    (hcon : 6*P^2+3*Q^2=D^2) (hPQ : Int.gcd P Q=1) :
    ¬(3:ℤ) ∣ P ∧ ¬(3:ℤ) ∣ Q := by
  obtain ⟨d,hd⟩ := conic_denominator_three P Q D hcon
  have hn : ¬((3:ℤ) ∣ P ∧ (3:ℤ) ∣ Q) := by
    rintro ⟨hP,hQ⟩
    have hg := Int.dvd_gcd hP hQ
    simp only [hPQ] at hg
    norm_num at hg
  constructor
  · intro hP
    obtain ⟨p,hp⟩ := hP
    have hQ2 : Q^2=3*(d^2-6*p^2) := by rw [hp,hd] at hcon; nlinarith [hcon]
    have hQ : (3:ℤ) ∣ Q := Int.dvd_of_emod_eq_zero
      (square_mod_three_zero Q (by omega))
    exact hn ⟨⟨p,hp⟩,hQ⟩
  · intro hQ
    obtain ⟨q,hq⟩ := hQ
    have hP2 : 2*P^2=3*(d^2-3*q^2) := by rw [hq,hd] at hcon; nlinarith [hcon]
    have hP : (3:ℤ) ∣ P := Int.dvd_of_emod_eq_zero
      (square_mod_three_zero P (by omega))
    exact hn ⟨hP,⟨q,hq⟩⟩

theorem conic_delta_three_iff (P Q : ℤ) (hPQ : Int.gcd P Q=1) (hQ : Q%2=1) :
    conicDelta P Q=3 ↔ (3:ℤ) ∣ 2*P+Q := by
  constructor
  · intro hd
    have hh := Int.gcd_dvd_right (3*Q) (2*P+Q)
    change (conicDelta P Q:ℤ) ∣ 2*P+Q at hh
    simpa only [hd,Nat.cast_ofNat] using hh
  · intro hnum
    have hg : (3:ℕ) ∣ conicDelta P Q := Int.dvd_gcd (show (3:ℤ) ∣ 3*Q from ⟨Q,rfl⟩) hnum
    rcases conic_delta_one_or_three P Q hPQ hQ with h | h
    · rw [h] at hg
      norm_num at hg
    · exact h

/-- Reversing one conic coordinate exchanges the contents 1 and 3. -/
theorem opposite_conic_delta_product (P Q D : ℤ)
    (hcon : 6*P^2+3*Q^2=D^2) (hPQ : Int.gcd P Q=1) :
    conicDelta P Q * conicDelta P (-Q)=3 := by
  have hodd := (primitive_conic_odd P Q D hcon hPQ).2.1
  have hoddn : (-Q)%2=1 := by omega
  have hPQn : Int.gcd P (-Q)=1 := by simpa [Int.gcd] using hPQ
  have hP := (primitive_conic_not_three P Q D hcon hPQ).1
  have hQ := (primitive_conic_not_three P Q D hcon hPQ).2
  have hp := conic_delta_three_iff P Q hPQ hodd
  have hm := conic_delta_three_iff P (-Q) hPQn hoddn
  have hor : (3:ℤ) ∣ 2*P+Q ∨ (3:ℤ) ∣ 2*P+(-Q) := by
    have hp3 : P%3=1 ∨ P%3=2 := by omega
    have hq3 : Q%3=1 ∨ Q%3=2 := by omega
    rcases hp3 with hp3 | hp3 <;> rcases hq3 with hq3 | hq3 <;> omega
  have hnot : ¬((3:ℤ) ∣ 2*P+Q ∧ (3:ℤ) ∣ 2*P+(-Q)) := by omega
  rcases conic_delta_one_or_three P Q hPQ hodd with h1 | h1 <;>
    rcases conic_delta_one_or_three P (-Q) hPQn hoddn with h2 | h2
  · rcases hor with h | h
    · have := hp.mpr h
      omega
    · have := hm.mpr h
      omega
  · simp only [h1,h2,one_mul]
  · simp only [h1,h2,mul_one]
  · exact False.elim (hnot ⟨hp.mp h1,hm.mp h2⟩)

/-- An outer coordinate prime to three cannot cancel the conic factor three. -/
theorem gcd_conic_three (D u : ℤ) (hD : (3:ℤ) ∣ D) (hu : ¬(3:ℤ) ∣ u) :
    Int.gcd D (3*u)=3*Int.gcd D u := by
  obtain ⟨d,rfl⟩ := hD
  have hc : IsCoprime (3:ℤ) u := by
    have hr : u%3=1 ∨ u%3=2 := by omega
    rcases hr with hr | hr
    · exact ⟨-(u/3),1,by omega⟩
    · exact ⟨u/3+1,-1,by omega⟩
  have hg : Int.gcd (3*d) u=Int.gcd d u := by
    apply Nat.dvd_antisymm
    · have hgu := Int.gcd_dvd_right (3*d) u
      have hgd := Int.gcd_dvd_left (3*d) u
      obtain ⟨a,b,hab⟩ := hc
      have hd : (Int.gcd (3*d) u:ℤ) ∣ d := by
        convert dvd_add (dvd_mul_of_dvd_left hgd a)
          (dvd_mul_of_dvd_left hgu (d*b)) using 1
        linear_combination -d*hab
      exact Int.dvd_gcd hd hgu
    · have hd := Int.gcd_dvd_left d u
      have hu := Int.gcd_dvd_right d u
      exact Int.dvd_gcd (dvd_mul_of_dvd_right hd 3) hu
  calc
    Int.gcd (3*d) (3*u) = Int.gcd (d*3) (u*3) := by ring_nf
    _ = Int.gcd d u * (3:ℤ).natAbs := Int.gcd_mul_right d 3 u
    _ = 3*Int.gcd (3*d) u := by rw [hg]; norm_num [mul_comm]

/-- The reduced mesh is the un-oriented mesh divided by the exact content 1 or 3. -/
theorem primitive_conic_mesh_eq (s u t P Q D : ℤ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hPQ : Int.gcd P Q=1) :
    conicMesh D u P Q=returnMesh D u/(conicDelta P Q:ℝ) := by
  have hodd := (primitive_conic_odd P Q D hcon hPQ).2.1
  have hu := primitive_balance_not_three s u t hbal hst
  have hD := conic_denominator_three P Q D hcon
  rcases conic_delta_one_or_three P Q hPQ hodd with h | h
  · simp [conicMesh,returnMesh,h]
  · dsimp [conicMesh,returnMesh]
    rw [h]
    norm_num only [Nat.cast_ofNat,Int.cast_ofNat]
    rw [mul_comm u 3,gcd_conic_three D u hD hu]
    push_cast
    ring

/-- Every primitive conic has exactly a threefold mesh change between the two
coordinate orientations; both labels and both alternatives are retained. -/
theorem opposite_conic_mesh_ratio (s u t P Q D : ℤ)
    (hbal : s^2+t^2=2*u^2) (hst : Int.gcd s t=1)
    (hcon : 6*P^2+3*Q^2=D^2) (hPQ : Int.gcd P Q=1) :
    conicMesh D u P Q=3*conicMesh D u P (-Q) ∨
      conicMesh D u P (-Q)=3*conicMesh D u P Q := by
  have hconN : 6*P^2+3*(-Q)^2=D^2 := by nlinarith [hcon]
  have hPQN : Int.gcd P (-Q)=1 := by simpa [Int.gcd] using hPQ
  rw [primitive_conic_mesh_eq s u t P Q D hbal hst hcon hPQ,
    primitive_conic_mesh_eq s u t P (-Q) D hbal hst hconN hPQN]
  have hprod := opposite_conic_delta_product P Q D hcon hPQ
  have hodd := (primitive_conic_odd P Q D hcon hPQ).2.1
  rcases conic_delta_one_or_three P Q hPQ hodd with h | h
  · have hn : conicDelta P (-Q)=3 := by rw [h] at hprod; omega
    left
    rw [h,hn]
    norm_num only [Nat.cast_ofNat,div_one]
    ring
  · have hn : conicDelta P (-Q)=1 := by rw [h] at hprod; omega
    right
    rw [h,hn]
    norm_num only [Nat.cast_ofNat,div_one]
    ring

theorem conicMesh_pos (D u P Q : ℤ) (hD : 0<D) : 0<conicMesh D u P Q := by
  unfold conicMesh returnMesh
  apply div_pos
  · exact_mod_cast hD
  · exact_mod_cast Int.gcd_pos_of_ne_zero_left (u*(conicDelta P Q:ℤ)) (ne_of_gt hD)

end DesertOctavian.V137
