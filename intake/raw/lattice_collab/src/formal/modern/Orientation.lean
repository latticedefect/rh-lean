import FullReturn

namespace DesertOctavian.V136

/-- Content of the rotated half-integral pair in the original lattice basis. -/
def tiltContent (A B P Q : ℤ) : ℕ := Int.gcd (numeratorK A B P Q) (numeratorH A B P Q)

/-- The original two-coordinate norm, with its half-integral parity retained. -/
def tiltNorm (A B : ℤ) : ℤ := A^2-2*A*B+2*B^2

theorem adjugate_first (A B P Q D : ℤ) (hc : P^2+Q^2=D^2) :
    (P-Q)*numeratorK A B P Q+2*Q*numeratorH A B P Q=D^2*A := by
  dsimp [numeratorK,numeratorH]
  linear_combination A*hc

theorem adjugate_second (A B P Q D : ℤ) (hc : P^2+Q^2=D^2) :
    (P+Q)*numeratorH A B P Q-Q*numeratorK A B P Q=D^2*B := by
  dsimp [numeratorK,numeratorH]
  linear_combination B*hc

theorem conjugate_H_product (A B P Q D : ℤ) (hc : P^2+Q^2=D^2) :
    numeratorH A B P Q*numeratorH A B P (-Q)=D^2*B^2-Q^2*tiltNorm A B := by
  dsimp [numeratorH,tiltNorm]
  linear_combination B^2*hc

/-- Every prime-power threshold, including thresholds beyond the denominator
square, reduces to one orientation congruence and an exact saturation term. -/
theorem orientation_threshold (A B P Q D m : ℤ) (hc : P^2+Q^2=D^2)
    (hmQ : IsCoprime m Q) :
    (m ∣ numeratorK A B P Q ∧ m ∣ numeratorH A B P Q) ↔
    (m ∣ numeratorH A B P Q ∧ m ∣ D^2*B) := by
  constructor
  · rintro ⟨hK,hH⟩
    refine ⟨hH,?_⟩
    rw [← adjugate_second A B P Q D hc]
    exact dvd_sub (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right hK _)
  · rintro ⟨hH,hB⟩
    refine ⟨hmQ.dvd_of_dvd_mul_left ?_,hH⟩
    have he : Q*numeratorK A B P Q = (P+Q)*numeratorH A B P Q-D^2*B := by
      linear_combination -(adjugate_second A B P Q D hc)
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hH _) hB

/-- At a threshold dividing D², exactly one linear congruence remains. -/
theorem orientation_threshold_below_square (A B P Q D m : ℤ)
    (hc : P^2+Q^2=D^2) (hmQ : IsCoprime m Q) (hm : m ∣ D^2) :
    (m ∣ numeratorK A B P Q ∧ m ∣ numeratorH A B P Q) ↔
    m ∣ numeratorH A B P Q := by
  rw [orientation_threshold A B P Q D m hc hmQ]
  exact and_iff_left (dvd_mul_of_dvd_left hm B)

theorem primitive_circle_denominator_coprime (P Q D : ℤ)
    (hc : P^2+Q^2=D^2) (hpq : Int.gcd P Q=1) :
    IsCoprime (D^2) Q ∧ IsCoprime (D^2) (2*P) := by
  have hp : IsCoprime P Q := Int.isCoprime_iff_gcd_eq_one.mpr hpq
  have hq := hp.pow_left (m := 2) |>.add_mul_left_left Q
  have h2 := (Int.isCoprime_iff_gcd_eq_one.mpr
    (V135.primitive_circle_coprime P Q D hc hpq)).pow_right (n := 2)
      |>.add_mul_right_right (-Q)
  constructor
  · convert hq using 1
    nlinarith [hc]
  · have he : (P+Q)^2+(-Q)*(2*P)=D^2 := by nlinarith [hc]
    rw [he] at h2
    exact h2.symm

/-- Opposite circle orientations share only the original coordinate content
at any modulus coprime to 2P. This does not assume the factor is primitive. -/
theorem conjugate_threshold_intersection (A B P Q m : ℤ)
    (hm : IsCoprime m (2*P)) :
    ((m ∣ numeratorK A B P Q ∧ m ∣ numeratorH A B P Q) ∧
      (m ∣ numeratorK A B P (-Q) ∧ m ∣ numeratorH A B P (-Q))) ↔
    (m ∣ A ∧ m ∣ B) := by
  constructor
  · rintro ⟨⟨hK,hH⟩,⟨hK',hH'⟩⟩
    have hsumK : numeratorK A B P Q+numeratorK A B P (-Q)=2*P*A := by
      dsimp [numeratorK]; ring
    have hsumH : numeratorH A B P Q+numeratorH A B P (-Q)=2*P*B := by
      dsimp [numeratorH]; ring
    exact ⟨hm.dvd_of_dvd_mul_left (hsumK ▸ dvd_add hK hK'),
      hm.dvd_of_dvd_mul_left (hsumH ▸ dvd_add hH hH')⟩
  · rintro ⟨hA,hB⟩
    have hf (q : ℤ) : m ∣ numeratorK A B P q ∧ m ∣ numeratorH A B P q := by
      exact ⟨dvd_sub (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _),
        dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)⟩
    exact ⟨hf Q,hf (-Q)⟩

/-- Primitive coordinate content cannot acquire more than D². -/
theorem primitive_content_dvd_square (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hab : Int.gcd A B=1) : (tiltContent A B P Q : ℤ) ∣ D^2 := by
  have hK := Int.gcd_dvd_left (numeratorK A B P Q) (numeratorH A B P Q)
  have hH := Int.gcd_dvd_right (numeratorK A B P Q) (numeratorH A B P Q)
  have hA : (tiltContent A B P Q : ℤ) ∣ D^2*A := by
    rw [← adjugate_first A B P Q D hc]
    exact dvd_add (dvd_mul_of_dvd_right hK _) (dvd_mul_of_dvd_right hH _)
  have hB : (tiltContent A B P Q : ℤ) ∣ D^2*B := by
    rw [← adjugate_second A B P Q D hc]
    exact dvd_sub (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right hK _)
  obtain ⟨x,y,hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hab
  have he : D^2 = (D^2*A)*x+(D^2*B)*y := by linear_combination -D^2*hxy
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left hA x) (dvd_mul_of_dvd_left hB y)

/-- In a primitive direction the oriented content is an explicit one-row gcd. -/
theorem primitive_content_formula (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hpq : Int.gcd P Q=1) (hab : Int.gcd A B=1) :
    tiltContent A B P Q=Int.gcd (D^2) (numeratorH A B P Q) := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd (primitive_content_dvd_square A B P Q D hc hab)
      (Int.gcd_dvd_right _ _)
  · have hm := Int.gcd_dvd_left (D^2) (numeratorH A B P Q)
    have hmq := (primitive_circle_denominator_coprime P Q D hc hpq).1.of_isCoprime_of_dvd_left hm
    apply Int.dvd_gcd
    · exact ((orientation_threshold_below_square A B P Q D _ hc hmq hm).mpr
        (Int.gcd_dvd_right _ _)).1
    · exact Int.gcd_dvd_right _ _

/-- The two primitive orientation contents are coprime: no denominator prime
can be assigned to both orientations. -/
theorem primitive_conjugate_coprime (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hpq : Int.gcd P Q=1) (hab : Int.gcd A B=1) :
    IsCoprime (tiltContent A B P Q : ℤ) (tiltContent A B P (-Q) : ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Int.gcd_eq_one_iff.mpr
  intro m hm hp
  have hd := hm.trans (primitive_content_dvd_square A B P Q D hc hab)
  have hmc := (primitive_circle_denominator_coprime P Q D hc hpq).2.of_isCoprime_of_dvd_left hd
  have habm := (conjugate_threshold_intersection A B P Q m hmc).mp
    ⟨⟨hm.trans (Int.gcd_dvd_left _ _),hm.trans (Int.gcd_dvd_right _ _)⟩,
      ⟨hp.trans (Int.gcd_dvd_left _ _),hp.trans (Int.gcd_dvd_right _ _)⟩⟩
  obtain ⟨x,y,hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hab
  rw [← hxy]
  exact dvd_add (dvd_mul_of_dvd_right habm.1 x) (dvd_mul_of_dvd_right habm.2 y)

/-- The conjugate product retains the norm modulo the full denominator square. -/
theorem conjugate_norm_gcd (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hpq : Int.gcd P Q=1) :
    Int.gcd (D^2) (numeratorH A B P Q*numeratorH A B P (-Q)) =
      Int.gcd (D^2) (tiltNorm A B) := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd (Int.gcd_dvd_left _ _)
    have hd := Int.gcd_dvd_left (D^2) (numeratorH A B P Q*numeratorH A B P (-Q))
    have hp := Int.gcd_dvd_right (D^2) (numeratorH A B P Q*numeratorH A B P (-Q))
    have hmq := ((primitive_circle_denominator_coprime P Q D hc hpq).1.of_isCoprime_of_dvd_left hd).pow_right (n := 2)
    apply hmq.dvd_of_dvd_mul_left
    have he : Q^2*tiltNorm A B = D^2*B^2-numeratorH A B P Q*numeratorH A B P (-Q) := by
      linear_combination conjugate_H_product A B P Q D hc
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) hp
  · apply Int.dvd_gcd (Int.gcd_dvd_left _ _)
    rw [conjugate_H_product A B P Q D hc]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

/-- Exact universal conservation of cancellation between the two orientations
in every primitive original half-integral direction. -/
theorem primitive_conjugate_product (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hpq : Int.gcd P Q=1) (hab : Int.gcd A B=1) :
    tiltContent A B P Q*tiltContent A B P (-Q)=Int.gcd (D^2) (tiltNorm A B) := by
  have hc' : P^2+(-Q)^2=D^2 := by simpa using hc
  have hpq' : Int.gcd P (-Q)=1 := by simpa using hpq
  rw [← conjugate_norm_gcd A B P Q D hc hpq]
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have h := (primitive_conjugate_coprime A B P Q D hc hpq hab).mul_dvd
        (primitive_content_dvd_square A B P Q D hc hab)
        (primitive_content_dvd_square A B P (-Q) D hc' hab)
      exact_mod_cast h
    · have h := mul_dvd_mul
        (Int.gcd_dvd_right (numeratorK A B P Q) (numeratorH A B P Q))
        (Int.gcd_dvd_right (numeratorK A B P (-Q)) (numeratorH A B P (-Q)))
      exact_mod_cast h
  · rw [primitive_content_formula A B P Q D hc hpq hab,
      primitive_content_formula A B P (-Q) D hc' hpq' hab]
    have h := gcd_mul_dvd_mul_gcd (D^2).natAbs (numeratorH A B P Q).natAbs
      (numeratorH A B P (-Q)).natAbs
    simpa only [Int.gcd,Int.natAbs_mul] using h

/-- Exact scaling retains all nonprimitive coordinate content. -/
theorem tiltContent_scale (A B P Q g : ℤ) :
    tiltContent (A*g) (B*g) P Q=tiltContent A B P Q*g.natAbs := by
  have hK : numeratorK (A*g) (B*g) P Q=numeratorK A B P Q*g := by
    dsimp [numeratorK]; ring
  have hH : numeratorH (A*g) (B*g) P Q=numeratorH A B P Q*g := by
    dsimp [numeratorH]; ring
  simp only [tiltContent,hK,hH,Int.gcd_mul_right]

theorem tiltNorm_scale (A B g : ℤ) :
    tiltNorm (A*g) (B*g)=tiltNorm A B*g^2 := by dsimp [tiltNorm]; ring

/-- The common content of opposite orientations is exactly the original
content, for every integer pair including zero and nonprimitive pairs. -/
theorem conjugate_content_gcd (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hpq : Int.gcd P Q=1) :
    Nat.gcd (tiltContent A B P Q) (tiltContent A B P (-Q))=Int.gcd A B := by
  by_cases hz : Int.gcd A B=0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hz
    simp [tiltContent,numeratorK,numeratorH]
  · obtain ⟨a,b,hab,ha,hb⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero hz)
    have hcop := primitive_conjugate_coprime a b P Q D hc hpq hab
    have hn : Nat.gcd (tiltContent a b P Q) (tiltContent a b P (-Q))=1 := by
      exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hs (q : ℤ) : tiltContent A B P q=tiltContent a b P q*Int.gcd A B := by
      calc
        _ = tiltContent (a*(Int.gcd A B:ℤ)) (b*(Int.gcd A B:ℤ)) P q :=
          congrArg₂ (fun x y => tiltContent x y P q) ha hb
        _ = _ := by rw [tiltContent_scale,Int.natAbs_natCast]
    rw [hs Q,hs (-Q)]
    simp only [Nat.gcd_mul_right,hn,one_mul]

/-- Exact conservation law on the full integer coordinate pair. This is an
identity, not a statistic: the two oriented contents multiply to the norm
content capped by D² times the square of the original coordinate content. -/
theorem conjugate_content_product (A B P Q D : ℤ) (hc : P^2+Q^2=D^2)
    (hpq : Int.gcd P Q=1) :
    tiltContent A B P Q*tiltContent A B P (-Q)=
      Int.gcd (D^2*(Int.gcd A B:ℤ)^2) (tiltNorm A B) := by
  by_cases hz : Int.gcd A B=0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hz
    simp [tiltContent,numeratorK,numeratorH,tiltNorm]
  · obtain ⟨a,b,hab,ha,hb⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero hz)
    have he : tiltNorm A B=tiltNorm a b*(Int.gcd A B:ℤ)^2 := by
      exact (congrArg₂ tiltNorm ha hb).trans (tiltNorm_scale a b (Int.gcd A B:ℤ))
    rw [he,Int.gcd_mul_right,Int.natAbs_pow,Int.natAbs_natCast]
    have hs (q : ℤ) : tiltContent A B P q=tiltContent a b P q*Int.gcd A B := by
      calc
        _ = tiltContent (a*(Int.gcd A B:ℤ)) (b*(Int.gcd A B:ℤ)) P q :=
          congrArg₂ (fun x y => tiltContent x y P q) ha hb
        _ = _ := by rw [tiltContent_scale,Int.natAbs_natCast]
    rw [hs Q,hs (-Q)]
    calc
      tiltContent a b P Q*Int.gcd A B*(tiltContent a b P (-Q)*Int.gcd A B) =
        (tiltContent a b P Q*tiltContent a b P (-Q))*(Int.gcd A B)^2 := by ring
      _ = _ := by rw [primitive_conjugate_product a b P Q D hc hpq hab]

/-- Every divisibility threshold of the actual paired lattice return, retaining
both unrotated coordinates and both rotated coordinates. -/
theorem returnContent_dvd_iff (s t A B P Q D : ℤ) (m : ℕ) :
    m ∣ returnContent s t A B P Q D ↔
    ((m:ℤ) ∣ D*s ∧ (m:ℤ) ∣ D*t) ∧
      ((m:ℤ) ∣ numeratorK A B P Q ∧ (m:ℤ) ∣ numeratorH A B P Q) := by
  simp only [returnContent,Int.dvd_gcd_iff,Int.natCast_dvd_natCast]

/-- Full return content at any threshold coprime to Q. The Ds,Dt cap is not
lost when the orientation congruence is substituted. -/
theorem returnContent_threshold (s t A B P Q D : ℤ) (m : ℕ)
    (hc : P^2+Q^2=D^2) (hmQ : IsCoprime (m:ℤ) Q) :
    m ∣ returnContent s t A B P Q D ↔
    ((m:ℤ) ∣ D*s ∧ (m:ℤ) ∣ D*t) ∧
      ((m:ℤ) ∣ numeratorH A B P Q ∧ (m:ℤ) ∣ D^2*B) := by
  rw [returnContent_dvd_iff,orientation_threshold A B P Q D m hc hmQ]

/-- For every power of every natural divisor of D, the primitive-circle
hypotheses themselves supply the required coprimality. No prime powers are
truncated and no numerical sample is used. -/
theorem returnContent_denominator_power (s t A B P Q D : ℤ) (p e : ℕ)
    (hc : P^2+Q^2=D^2) (hpq : Int.gcd P Q=1) (hpd : (p:ℤ) ∣ D) :
    p^e ∣ returnContent s t A B P Q D ↔
    ((p:ℤ)^e ∣ D*s ∧ (p:ℤ)^e ∣ D*t) ∧
      ((p:ℤ)^e ∣ numeratorH A B P Q ∧ (p:ℤ)^e ∣ D^2*B) := by
  have hpd2 : (p:ℤ) ∣ D^2 := by simpa only [pow_two] using dvd_mul_of_dvd_left hpd D
  have hp := ((primitive_circle_denominator_coprime P Q D hc hpq).1.of_isCoprime_of_dvd_left hpd2).pow_left (m := e)
  simpa only [Nat.cast_pow] using returnContent_threshold s t A B P Q D (p^e) hc hp

end DesertOctavian.V136
