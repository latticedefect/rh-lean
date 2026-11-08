import LatticeSlice
import Swap

namespace DesertOctavian.V135

def IsInteger (x : ℝ) : Prop := ∃ n : ℤ, (n : ℝ) = x

theorem integer_neg_iff (x : ℝ) : IsInteger (-x) ↔ IsInteger x := by
  constructor <;> rintro ⟨n,hn⟩ <;> refine ⟨-n,?_⟩ <;> push_cast <;> linarith

theorem integer_mul (x y : ℝ) (hx : IsInteger x) (hy : IsInteger y) :
    IsInteger (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by push_cast; rfl⟩

/-- Bézout prevents a scalar from hiding a denominator in two coprime coordinates. -/
theorem integer_of_coprime_products (a b : ℤ) (hab : Int.gcd a b = 1) (z : ℝ)
    (ha : IsInteger (z*a)) (hb : IsInteger (z*b)) : IsInteger z := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  have hbez : (1 : ℝ) = (a : ℝ)*Int.gcdA a b + (b : ℝ)*Int.gcdB a b := by
    exact_mod_cast (show (1 : ℤ) = a*Int.gcdA a b + b*Int.gcdB a b by
      simpa only [hab, Int.natCast_one] using Int.gcd_eq_gcd_ab a b)
  refine ⟨A*Int.gcdA a b + B*Int.gcdB a b,?_⟩
  push_cast
  rw [hA,hB]
  calc
    z*a*Int.gcdA a b + z*b*Int.gcdB a b =
        z*((a : ℝ)*Int.gcdA a b + (b : ℝ)*Int.gcdB a b) := by ring
    _ = z := by rw [← hbez,mul_one]

/-- Every primitive rational circle has the exact coprimality needed by the
    half-integral original lattice slice. This includes both axis endpoints. -/
theorem primitive_circle_coprime (P Q D : ℤ)
    (hcircle : P^2+Q^2=D^2) (hPQ : Int.gcd P Q = 1) :
    Int.gcd (2*P) (P+Q) = 1 := by
  have hpy : PythagoreanTriple P Q D := by simpa only [PythagoreanTriple, pow_two] using hcircle
  have hodd : (P+Q)%2 = 1 := by
    rcases hpy.even_odd_of_coprime hPQ with h | h <;> omega
  have h2 : IsCoprime (2 : ℤ) (P+Q) := by
    refine ⟨-((P+Q)/2),1,?_⟩
    omega
  have hP : IsCoprime P (P+Q) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa only [add_comm P Q, Int.gcd_add_self_right] using hPQ
  exact Int.isCoprime_iff_gcd_eq_one.mp (h2.mul_left hP)

/-- The exact denominator after cancellation with the outer coordinate. -/
noncomputable def returnMesh (D u : ℤ) : ℝ := (D : ℝ) / Int.gcd D u

theorem integer_denominator_iff (D u : ℤ) (hD : 0 < D) (z : ℝ) :
    IsInteger z ∧ IsInteger (z*u/D) ↔
      ∃ k : ℤ, z = returnMesh D u * k := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hg : 0 < Int.gcd D u := Int.gcd_pos_of_ne_zero_left u (ne_of_gt hD)
  have hgr : (Int.gcd D u : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hg
  constructor
  · rintro ⟨⟨L,hL⟩,⟨M,hM⟩⟩
    have hbez : (Int.gcd D u : ℝ) =
        (D : ℝ)*Int.gcdA D u + (u : ℝ)*Int.gcdB D u := by
      exact_mod_cast Int.gcd_eq_gcd_ab D u
    have hm : (M : ℝ)*D = z*u := (eq_div_iff hDr).mp hM
    refine ⟨L*Int.gcdA D u + M*Int.gcdB D u,?_⟩
    have he : z*(Int.gcd D u : ℝ) =
        D*((L : ℝ)*Int.gcdA D u + (M : ℝ)*Int.gcdB D u) := by
      rw [hbez, hL]
      linear_combination -(Int.gcdB D u : ℝ)*hm
    dsimp [returnMesh]
    push_cast
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hgr).mpr
    exact he
  · rintro ⟨k,rfl⟩
    obtain ⟨A,hA⟩ := Int.gcd_dvd_left D u
    obtain ⟨B,hB⟩ := Int.gcd_dvd_right D u
    have hAr : (D : ℝ) = (Int.gcd D u : ℝ)*A := by exact_mod_cast hA
    have hBr : (u : ℝ) = (Int.gcd D u : ℝ)*B := by exact_mod_cast hB
    refine ⟨⟨A*k,?_⟩,⟨B*k,?_⟩⟩
    · dsimp [returnMesh]
      push_cast
      rw [hAr,mul_div_cancel_left₀ _ hgr]
    · dsimp [returnMesh]
      push_cast
      field_simp [hDr,hgr]
      rw [hBr]
      ring

/-- Exact paired original-lattice return for primitive three-coordinate outer
    directions and every primitive rational field-circle branch. -/
theorem primitive_pair_lattice_iff (s u t P Q D : ℤ) (l k : ℝ)
    (hst : Int.gcd s t = 1) (hD : 0 < D)
    (hcircle : P^2+Q^2=D^2) (hPQ : Int.gcd P Q = 1) :
    (InOriginalLattice (inFactor (s:ℝ) u t 0 (P/D) (Q/D) l k) ∧
      InOriginalLattice (outFactor (s:ℝ) u t 0 (P/D) (Q/D) l k)) ↔
    ∃ a b : ℤ, l = returnMesh D u * a ∧ k = returnMesh D u * b := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hpc := primitive_circle_coprime P Q D hcircle hPQ
  have ht (z : ℝ) :
      (IsInteger (z*t) ∧ IsInteger (z*s)) ↔ IsInteger z := by
    constructor
    · rintro ⟨ha,hb⟩
      exact integer_of_coprime_products s t hst z hb ha
    · intro hz
      exact ⟨integer_mul _ _ hz ⟨t,rfl⟩,integer_mul _ _ hz ⟨s,rfl⟩⟩
  have hu (z : ℝ) :
      (IsInteger (2*(z*((u:ℝ)*(P/D)))) ∧
        IsInteger (z*((u:ℝ)*(P/D))+z*((u:ℝ)*(Q/D)))) ↔
        IsInteger (z*u/D) := by
    have h1 : 2*(z*((u:ℝ)*(P/D))) = (z*u/D)*(2*P) := by ring
    have h2 : z*((u:ℝ)*(P/D))+z*((u:ℝ)*(Q/D)) = (z*u/D)*(P+Q) := by ring
    rw [h1,h2]
    constructor
    · rintro ⟨ha,hb⟩
      apply integer_of_coprime_products (2*P) (P+Q) hpc (z*u/D)
      · simpa only [Int.cast_mul, Int.cast_ofNat] using ha
      · simpa only [Int.cast_add] using hb
    · intro hz
      constructor
      · simpa only [Int.cast_mul, Int.cast_ofNat] using
          integer_mul _ _ hz (show IsInteger ((2*P : ℤ) : ℝ) from ⟨2*P,rfl⟩)
      · simpa only [Int.cast_add] using
          integer_mul _ _ hz (show IsInteger ((P+Q : ℤ) : ℝ) from ⟨P+Q,rfl⟩)
  simp only [inFactor,outFactor,zero_mul,sub_zero,add_zero,quaternion_lattice_iff,neg_mul]
  change (IsInteger (l*t) ∧ IsInteger (l*s) ∧ IsInteger (2*(k*((u:ℝ)*(P/D)))) ∧
      IsInteger (k*((u:ℝ)*(P/D))+k*((u:ℝ)*(Q/D)))) ∧
    (IsInteger (k*t) ∧ IsInteger (-(k*s)) ∧ IsInteger (2*(l*((u:ℝ)*(P/D)))) ∧
      IsInteger (l*((u:ℝ)*(P/D))+l*((u:ℝ)*(Q/D)))) ↔ _
  rw [integer_neg_iff]
  have he : (IsInteger l ∧ IsInteger (k*u/D)) ∧
      (IsInteger k ∧ IsInteger (l*u/D)) ↔
      ∃ a b : ℤ, l = returnMesh D u*a ∧ k = returnMesh D u*b := by
    constructor
    · rintro ⟨⟨hl,hku⟩,⟨hk,hlu⟩⟩
      obtain ⟨a,ha⟩ := (integer_denominator_iff D u hD l).mp ⟨hl,hlu⟩
      obtain ⟨b,hb⟩ := (integer_denominator_iff D u hD k).mp ⟨hk,hku⟩
      exact ⟨a,b,ha,hb⟩
    · rintro ⟨a,b,ha,hb⟩
      obtain ⟨hl,hlu⟩ := (integer_denominator_iff D u hD l).mpr ⟨a,ha⟩
      obtain ⟨hk,hku⟩ := (integer_denominator_iff D u hD k).mpr ⟨b,hb⟩
      exact ⟨⟨hl,hku⟩,⟨hk,hlu⟩⟩
  simpa only [← and_assoc, ht, hu] using he

theorem returnMesh_integer (D u : ℤ) (hD : 0 < D) : IsInteger (returnMesh D u) := by
  exact ((integer_denominator_iff D u hD (returnMesh D u)).mpr
    ⟨1,by simp only [Int.cast_one,mul_one]⟩).1

theorem rational_circle_unit (P Q D : ℤ) (hD : 0 < D)
    (hcircle : P^2+Q^2=D^2) : (P/D : ℝ)^2+(Q/D : ℝ)^2=1 := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hc : (P : ℝ)^2+(Q : ℝ)^2=(D : ℝ)^2 := by exact_mod_cast hcircle
  field_simp
  exact hc

/-- The complete returned parameter family has this exact physical norm;
    the factor is the integer u*D/gcd(D,u), without discarded multiplicities. -/
theorem mesh_pair_norm (s u t P Q D a b : ℤ)
    (hbal : s^2+t^2=2*u^2) (hD : 0 < D) (hcircle : P^2+Q^2=D^2) :
    normSq (inFactor (s:ℝ) u t 0 (P/D) (Q/D)
      (returnMesh D u*a) (returnMesh D u*b)) =
        2*((u:ℝ)*returnMesh D u)^2*((a:ℝ)^2+(b:ℝ)^2) := by
  have hb : (s:ℝ)^2+(t:ℝ)^2=2*((u:ℝ)^2+(0:ℝ)^2) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
      (show (s:ℝ)^2+(t:ℝ)^2=2*(u:ℝ)^2 by exact_mod_cast hbal)
  rw [inFactor_norm _ _ _ _ _ _ _ _ hb (rational_circle_unit P Q D hD hcircle)]
  ring

/-- No odd original shell can contain the input of a returned primitive
    three-coordinate pair. The shell index here is the actual physical norm. -/
theorem primitive_return_shell_even (s u t P Q D : ℤ) (l k : ℝ)
    (hst : Int.gcd s t = 1) (hbal : s^2+t^2=2*u^2) (hD : 0 < D)
    (hcircle : P^2+Q^2=D^2) (hPQ : Int.gcd P Q = 1)
    (n : ℕ) (v : VecZ) (hv : v ∈ shell n)
    (hi : physicalVec v = inFactor (s:ℝ) u t 0 (P/D) (Q/D) l k)
    (ho : InOriginalLattice (outFactor (s:ℝ) u t 0 (P/D) (Q/D) l k)) :
    Even n := by
  have hil : InOriginalLattice (inFactor (s:ℝ) u t 0 (P/D) (Q/D) l k) := by
    obtain ⟨c,hc⟩ := ((mem_shell n v).mp hv).1
    exact ⟨c,by rw [hc]; exact hi⟩
  obtain ⟨a,b,ha,hb⟩ := (primitive_pair_lattice_iff s u t P Q D l k hst hD
    hcircle hPQ).mp ⟨hil,ho⟩
  obtain ⟨L,hL⟩ := returnMesh_integer D u hD
  have hn : (n:ℝ) = 2*((u:ℝ)*L)^2*((a:ℝ)^2+(b:ℝ)^2) := by
    rw [← physicalVec_norm_shell hv,hi,ha,hb,mesh_pair_norm s u t P Q D a b hbal hD hcircle,← hL]
  have hnZ : (n:ℤ) = 2*(u*L)^2*(a^2+b^2) := by exact_mod_cast hn
  have hd : (2:ℤ) ∣ (n:ℤ) := ⟨(u*L)^2*(a^2+b^2),by rw [hnZ]; ring⟩
  have hdN : 2 ∣ n := by exact_mod_cast hd
  exact even_iff_two_dvd.mpr hdN

theorem primitive_return_no_odd_shell (s u t P Q D : ℤ) (l k : ℝ)
    (hst : Int.gcd s t = 1) (hbal : s^2+t^2=2*u^2) (hD : 0 < D)
    (hcircle : P^2+Q^2=D^2) (hPQ : Int.gcd P Q = 1)
    (n : ℕ) (hn : Odd n) (v : VecZ) (hv : v ∈ shell n)
    (hi : physicalVec v = inFactor (s:ℝ) u t 0 (P/D) (Q/D) l k) :
    ¬ InOriginalLattice (outFactor (s:ℝ) u t 0 (P/D) (Q/D) l k) := by
  intro ho
  exact (Nat.not_even_iff_odd.mpr hn)
    (primitive_return_shell_even s u t P Q D l k hst hbal hD hcircle hPQ n v hv hi ho)

end DesertOctavian.V135
