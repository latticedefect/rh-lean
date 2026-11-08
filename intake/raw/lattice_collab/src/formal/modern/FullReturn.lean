import Arithmetic

namespace DesertOctavian.V136
open V135

/-- Twice the first rotated half-integral coordinate, before division by D. -/
def numeratorK (A B P Q : ℤ) : ℤ := (P+Q)*A-2*Q*B

/-- The sum of the two rotated half-integral coordinates, before division by D. -/
def numeratorH (A B P Q : ℤ) : ℤ := Q*A+(P-Q)*B

/-- Content of the four exact original-lattice return numerators. -/
def returnContent (s t A B P Q D : ℤ) : ℕ :=
  Int.gcd (Int.gcd (D*s) (D*t) : ℤ)
    (Int.gcd (numeratorK A B P Q) (numeratorH A B P Q) : ℤ)

/-- Bézout and gcd divisibility identify the full scalar integrality condition,
including the zero gcd. -/
theorem integer_gcd_iff (a b : ℤ) (z : ℝ) :
    IsInteger (z*a) ∧ IsInteger (z*b) ↔ IsInteger (z*(Int.gcd a b : ℝ)) := by
  constructor
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hbez : (Int.gcd a b : ℝ) =
        (a : ℝ)*Int.gcdA a b+(b : ℝ)*Int.gcdB a b := by
      exact_mod_cast Int.gcd_eq_gcd_ab a b
    refine ⟨A*Int.gcdA a b+B*Int.gcdB a b,?_⟩
    push_cast
    rw [hA,hB,hbez]
    ring
  · intro h
    obtain ⟨A,hA⟩ := Int.gcd_dvd_left a b
    obtain ⟨B,hB⟩ := Int.gcd_dvd_right a b
    have hAr : (a : ℝ) = (Int.gcd a b : ℝ)*A := by exact_mod_cast hA
    have hBr : (b : ℝ) = (Int.gcd a b : ℝ)*B := by exact_mod_cast hB
    constructor
    · rw [hAr,← mul_assoc]
      exact integer_mul _ _ h ⟨A,rfl⟩
    · rw [hBr,← mul_assoc]
      exact integer_mul _ _ h ⟨B,rfl⟩

theorem integer_gcd_four_iff (a b c d : ℤ) (z : ℝ) :
    (IsInteger (z*a) ∧ IsInteger (z*b)) ∧
      (IsInteger (z*c) ∧ IsInteger (z*d)) ↔
    IsInteger (z*(Int.gcd (Int.gcd a b : ℤ) (Int.gcd c d : ℤ) : ℝ)) := by
  rw [integer_gcd_iff,integer_gcd_iff]
  exact integer_gcd_iff (Int.gcd a b : ℤ) (Int.gcd c d : ℤ) z

/-- The input and output here are the literal V135 factors in the actual
physical coefficient lattice. No balance, unit-circle or primitivity premise
is needed for this arithmetic equivalence. Zero content is included. -/
theorem full_pair_lattice_iff (s t A B P Q D : ℤ) (l k : ℝ) (hD : D ≠ 0) :
    (InOriginalLattice (inFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)
        (P/D) (Q/D) l k) ∧
      InOriginalLattice (outFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)
        (P/D) (Q/D) l k)) ↔
    IsInteger ((l/(D:ℝ))*(returnContent s t A B P Q D : ℝ)) ∧
      IsInteger ((k/(D:ℝ))*(returnContent s t A B P Q D : ℝ)) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hs (z : ℝ) : z*s = (z/(D:ℝ))*((D*s:ℤ):ℝ) := by
    push_cast
    field_simp
  have ht (z : ℝ) : z*t = (z/(D:ℝ))*((D*t:ℤ):ℝ) := by
    push_cast
    field_simp
  have hK (z : ℝ) :
      2*(z*((A:ℝ)/2*(P/D)-((B:ℝ)-(A:ℝ)/2)*(Q/D))) =
        (z/(D:ℝ))*(numeratorK A B P Q : ℝ) := by
    dsimp [numeratorK]
    push_cast
    ring
  have hH (z : ℝ) :
      z*((A:ℝ)/2*(P/D)-((B:ℝ)-(A:ℝ)/2)*(Q/D))+
        z*((A:ℝ)/2*(Q/D)+((B:ℝ)-(A:ℝ)/2)*(P/D)) =
          (z/(D:ℝ))*(numeratorH A B P Q : ℝ) := by
    dsimp [numeratorH]
    push_cast
    ring
  simp only [inFactor,outFactor,quaternion_lattice_iff,neg_mul]
  change (IsInteger (l*t) ∧ IsInteger (l*s) ∧
      IsInteger (2*(k*((A:ℝ)/2*(P/D)-((B:ℝ)-(A:ℝ)/2)*(Q/D)))) ∧
      IsInteger (k*((A:ℝ)/2*(P/D)-((B:ℝ)-(A:ℝ)/2)*(Q/D))+
        k*((A:ℝ)/2*(Q/D)+((B:ℝ)-(A:ℝ)/2)*(P/D)))) ∧
    (IsInteger (k*t) ∧ IsInteger (-(k*s)) ∧
      IsInteger (2*(l*((A:ℝ)/2*(P/D)-((B:ℝ)-(A:ℝ)/2)*(Q/D)))) ∧
      IsInteger (l*((A:ℝ)/2*(P/D)-((B:ℝ)-(A:ℝ)/2)*(Q/D))+
        l*((A:ℝ)/2*(Q/D)+((B:ℝ)-(A:ℝ)/2)*(P/D)))) ↔ _
  rw [integer_neg_iff,hs,hs,ht,ht,hK,hK,hH,hH]
  have hg (z : ℝ) := integer_gcd_four_iff (D*s) (D*t)
    (numeratorK A B P Q) (numeratorH A B P Q) (z/(D:ℝ))
  change _ ↔ IsInteger ((l/(D:ℝ))*(Int.gcd (Int.gcd (D*s) (D*t) : ℤ)
      (Int.gcd (numeratorK A B P Q) (numeratorH A B P Q) : ℤ) : ℝ)) ∧
    IsInteger ((k/(D:ℝ))*(Int.gcd (Int.gcd (D*s) (D*t) : ℤ)
      (Int.gcd (numeratorK A B P Q) (numeratorH A B P Q) : ℤ) : ℝ))
  rw [← hg l,← hg k]
  tauto

/-- The nonzero-content form of the scalar return condition. -/
theorem integer_scaled_content_iff (D : ℤ) (G : ℕ) (hD : D ≠ 0) (hG : G ≠ 0)
    (z : ℝ) :
    IsInteger ((z/(D:ℝ))*(G:ℝ)) ↔ ∃ m : ℤ, z = ((D:ℝ)/G)*m := by
  have hDr : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  have hGr : (G:ℝ) ≠ 0 := by exact_mod_cast hG
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hGr).mpr
    rw [div_mul_eq_mul_div] at hm
    have he := (eq_div_iff hDr).mp hm
    exact he.symm.trans (mul_comm _ _)
  · rintro ⟨m,rfl⟩
    refine ⟨m,?_⟩
    field_simp

/-- Exact square parameter mesh, without discarding either indexed parameter. -/
theorem full_pair_mesh_iff (s t A B P Q D : ℤ) (l k : ℝ) (hD : D ≠ 0)
    (hG : returnContent s t A B P Q D ≠ 0) :
    (InOriginalLattice (inFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)
        (P/D) (Q/D) l k) ∧
      InOriginalLattice (outFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)
        (P/D) (Q/D) l k)) ↔
    ∃ m n : ℤ, l = ((D:ℝ)/returnContent s t A B P Q D)*m ∧
      k = ((D:ℝ)/returnContent s t A B P Q D)*n := by
  rw [full_pair_lattice_iff s t A B P Q D l k hD,
    integer_scaled_content_iff D _ hD hG,integer_scaled_content_iff D _ hD hG]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    exact ⟨m,n,hm,hn⟩
  · rintro ⟨m,n,hm,hn⟩
    exact ⟨⟨m,hm⟩,⟨n,hn⟩⟩

/-- In the balanced family, zero content occurs exactly at the zero outer
factor. This includes all coordinate degeneracies and requires no circle premise. -/
theorem balanced_content_zero_iff (s t A B P Q D : ℤ) (hD : D ≠ 0)
    (hbal : 2*(s^2+t^2)=A^2+(2*B-A)^2) :
    returnContent s t A B P Q D = 0 ↔ s=0 ∧ t=0 ∧ A=0 ∧ B=0 := by
  constructor
  · intro hG
    have hgs : (returnContent s t A B P Q D : ℤ) ∣ D*s :=
      dvd_trans (Int.gcd_dvd_left (Int.gcd (D*s) (D*t) : ℤ)
        (Int.gcd (numeratorK A B P Q) (numeratorH A B P Q) : ℤ))
        (Int.gcd_dvd_left (D*s) (D*t))
    have hgt : (returnContent s t A B P Q D : ℤ) ∣ D*t :=
      dvd_trans (Int.gcd_dvd_left (Int.gcd (D*s) (D*t) : ℤ)
        (Int.gcd (numeratorK A B P Q) (numeratorH A B P Q) : ℤ))
        (Int.gcd_dvd_right (D*s) (D*t))
    have hs : s=0 := (mul_eq_zero.mp (show D*s=0 by simpa [hG] using hgs)).resolve_left hD
    have ht : t=0 := (mul_eq_zero.mp (show D*t=0 by simpa [hG] using hgt)).resolve_left hD
    have hA2 : A^2=0 := by nlinarith [sq_nonneg (2*B-A)]
    have hA : A=0 := eq_zero_of_pow_eq_zero hA2
    have hB2 : (2*B)^2=0 := by simpa [hs,ht,hA] using hbal.symm
    have hB : B=0 := by
      have htwo : 2*B=0 := eq_zero_of_pow_eq_zero hB2
      omega
    exact ⟨hs,ht,hA,hB⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp [returnContent,numeratorK,numeratorH]

/-- Thus every nonzero actual balanced outer has the nonzero content needed
by the mesh theorem. There is no independent missing content premise. -/
theorem balanced_content_ne_zero (s t A B P Q D : ℤ) (hD : D ≠ 0)
    (hbal : 2*(s^2+t^2)=A^2+(2*B-A)^2)
    (hb : V134.quaternion (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2) ≠ 0) :
    returnContent s t A B P Q D ≠ 0 := by
  intro hG
  obtain ⟨hs,ht,hA,hB⟩ := (balanced_content_zero_iff s t A B P Q D hD hbal).mp hG
  apply hb
  ext i
  fin_cases i <;> simp [hs,ht,hA,hB,V134.quaternion]

/-- Exact physical norm on the complete mesh. The integer balance equation
retains both half-integral coordinates and their original parity. -/
theorem full_mesh_norm (s t A B P Q D m n : ℤ) (hD : D ≠ 0)
    (hbal : 2*(s^2+t^2)=A^2+(2*B-A)^2) (hcircle : P^2+Q^2=D^2) :
    normSq (inFactor (s:ℝ) ((A:ℝ)/2) t ((B:ℝ)-(A:ℝ)/2)
      (P/D) (Q/D) (((D:ℝ)/returnContent s t A B P Q D)*m)
      (((D:ℝ)/returnContent s t A B P Q D)*n)) =
      ((s:ℝ)^2+(t:ℝ)^2)*((D:ℝ)/returnContent s t A B P Q D)^2*
        ((m:ℝ)^2+(n:ℝ)^2) := by
  have hDr : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  have hbr : 2*((s:ℝ)^2+(t:ℝ)^2)=(A:ℝ)^2+(2*(B:ℝ)-(A:ℝ))^2 := by
    exact_mod_cast hbal
  have hb : (s:ℝ)^2+(t:ℝ)^2=2*(((A:ℝ)/2)^2+((B:ℝ)-(A:ℝ)/2)^2) := by
    nlinarith [hbr]
  have hcr : (P:ℝ)^2+(Q:ℝ)^2=(D:ℝ)^2 := by exact_mod_cast hcircle
  have hc : (P/D:ℝ)^2+(Q/D:ℝ)^2=1 := by
    field_simp
    exact hcr
  rw [inFactor_norm _ _ _ _ _ _ _ _ hb hc,← hb]
  ring

end DesertOctavian.V136
