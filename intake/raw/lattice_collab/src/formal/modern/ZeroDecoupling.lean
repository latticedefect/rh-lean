import ZeroCoordinate

/-! Complete decoupling of the twelve actual identity-kernel equations.
Every elimination below is an explicit polynomial identity checked by Lean.
Only the squared norm is cancelled. In particular there is no order assumption,
no positivity argument, and no division by a remaining outer coordinate. -/
namespace DesertOctavian.V154
open V134 V138 V133 V152
variable {R : Type*} [CommRing R]

/-- Determinant of the b₁,b₅ paired block. -/
def determinantP (b : Fin 8 → R) : R := b 1^2+b 5^2

/-- Determinant of the b₃,b₆ paired block. -/
def determinantQ (b : Fin 8 → R) : R := 2*b 3^2+b 6^2

/-- Determinant of the radial,b₇ paired block. -/
def determinantR (b : Fin 8 → R) : R :=
  radialImbalance b^2+24*b 0^2*b 7^2

/-- Actual outer norm relates all three paired determinants. -/
theorem determinant_norm_identity (b : Fin 8 → R) (h2 : b 2=0) (h4 : b 4=0) :
    normSq b^2 = determinantR b+8*b 0^2*determinantP b+12*b 0^2*determinantQ b := by
  simp only [normSq, radialImbalance, determinantP, determinantQ, determinantR, h2, h4]
  ring

/-- The complete product constraints, grouped by multiplier coordinates
{1,7}, {2,4}, {3,5}; coordinates 0 and 6 are unrestricted. -/
def ZeroProducts (b a : Fin 8 → R) : Prop :=
  (a 1)*(b 1)=0 ∧
  (a 1)*(b 3)=0 ∧
  (a 1)*(b 5)=0 ∧
  (a 1)*(b 6)=0 ∧
  (a 7)*(b 1)=0 ∧
  (a 7)*(b 3)=0 ∧
  (a 7)*(b 5)=0 ∧
  (a 7)*(b 6)=0 ∧
  (a 2)*(radialImbalance b)=0 ∧
  (a 2)*(b 3)=0 ∧
  (a 2)*(b 6)=0 ∧
  (a 2)*(b 7)=0 ∧
  (a 4)*(radialImbalance b)=0 ∧
  (a 4)*(b 3)=0 ∧
  (a 4)*(b 6)=0 ∧
  (a 4)*(b 7)=0 ∧
  (a 3)*(radialImbalance b)=0 ∧
  (a 3)*(b 1)=0 ∧
  (a 3)*(b 5)=0 ∧
  (a 3)*(b 7)=0 ∧
  (a 5)*(radialImbalance b)=0 ∧
  (a 5)*(b 1)=0 ∧
  (a 5)*(b 5)=0 ∧
  (a 5)*(b 7)=0

/-- All products between distinct multiplier-coordinate groups vanish. -/
def ZeroCrossProducts (a : Fin 8 → R) : Prop :=
  (a 1)*(a 2)=0 ∧
  (a 1)*(a 4)=0 ∧
  (a 7)*(a 2)=0 ∧
  (a 7)*(a 4)=0 ∧
  (a 1)*(a 3)=0 ∧
  (a 1)*(a 5)=0 ∧
  (a 7)*(a 3)=0 ∧
  (a 7)*(a 5)=0 ∧
  (a 2)*(a 3)=0 ∧
  (a 2)*(a 5)=0 ∧
  (a 4)*(a 3)=0 ∧
  (a 4)*(a 5)=0

/-- Product constraints imply every coupled equation over any commutative ring. -/
theorem products_paired (b a : Fin 8 → R) (hp : ZeroProducts b a) : ZeroPaired b a := by
  rcases hp with ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24⟩
  unfold ZeroPaired
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination p1-p23
  · linear_combination p3+p22
  · linear_combination p19+p5
  · linear_combination p18-p7
  · linear_combination p4+p14
  · linear_combination 2*p2-p15
  · linear_combination p10-p8
  · linear_combination p11+2*p6
  · linear_combination p21+6*b 0*p12
  · linear_combination p9-4*b 0*p24
  · linear_combination p17-2*b 0*p16
  · linear_combination p13+12*b 0*p20

section Field
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem product_certificate_1 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(b 1)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(b 1))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination ((radialImbalance b)^2 + 8*(b 0)^2*(b 1)^2 + 24*(b 0)^2*(b 7)^2)*g1 + (8*(b 0)^2*(b 1)*(b 5))*g2 + (12*(b 0)^2*(b 1)*(b 6))*g5 + (12*(b 0)^2*(b 1)*(b 3))*g6 + ((radialImbalance b)*(b 5))*g9 + (-6*(b 0)*(b 5)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

private theorem product_certificate_2 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(b 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(b 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 3))*g1 + (8*(b 0)^2*(b 3)*(b 5))*g2 + (12*(b 0)^2*(b 3)*(b 6))*g5 + ((radialImbalance b)^2/2 + 12*(b 0)^2*(b 3)^2 + 12*(b 0)^2*(b 7)^2)*g6 + (-6*(b 0)*(b 6)*(b 7))*g11 + ((radialImbalance b)*(b 6)/2)*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_3 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(b 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(b 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 5))*g1 + ((radialImbalance b)^2 + 8*(b 0)^2*(b 5)^2 + 24*(b 0)^2*(b 7)^2)*g2 + (12*(b 0)^2*(b 5)*(b 6))*g5 + (12*(b 0)^2*(b 3)*(b 5))*g6 + (-(radialImbalance b)*(b 1))*g9 + (6*(b 0)*(b 1)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_4 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(b 6)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(b 6))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 6))*g1 + (8*(b 0)^2*(b 5)*(b 6))*g2 + ((radialImbalance b)^2 + 12*(b 0)^2*(b 6)^2 + 24*(b 0)^2*(b 7)^2)*g5 + (12*(b 0)^2*(b 3)*(b 6))*g6 + (12*(b 0)*(b 3)*(b 7))*g11 + (-(radialImbalance b)*(b 3))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_5 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(b 1)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(b 1))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination ((radialImbalance b)^2 + 8*(b 0)^2*(b 1)^2 + 24*(b 0)^2*(b 7)^2)*g3 + (-8*(b 0)^2*(b 1)*(b 5))*g4 + (-12*(b 0)^2*(b 1)*(b 6))*g7 + (12*(b 0)^2*(b 1)*(b 3))*g8 + (-(radialImbalance b)*(b 5))*g11 + (-2*(b 0)*(b 5)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

private theorem product_certificate_6 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(b 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(b 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 3))*g3 + (-8*(b 0)^2*(b 3)*(b 5))*g4 + (-12*(b 0)^2*(b 3)*(b 6))*g7 + ((radialImbalance b)^2/2 + 12*(b 0)^2*(b 3)^2 + 12*(b 0)^2*(b 7)^2)*g8 + (-2*(b 0)*(b 6)*(b 7))*g9 + (-(radialImbalance b)*(b 6)/2)*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_7 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(b 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(b 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 5))*g3 + (-(radialImbalance b)^2 - 8*(b 0)^2*(b 5)^2 - 24*(b 0)^2*(b 7)^2)*g4 + (-12*(b 0)^2*(b 5)*(b 6))*g7 + (12*(b 0)^2*(b 3)*(b 5))*g8 + ((radialImbalance b)*(b 1))*g11 + (2*(b 0)*(b 1)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_8 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(b 6)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(b 6))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 6))*g3 + (-8*(b 0)^2*(b 5)*(b 6))*g4 + (-(radialImbalance b)^2 - 12*(b 0)^2*(b 6)^2 - 24*(b 0)^2*(b 7)^2)*g7 + (12*(b 0)^2*(b 3)*(b 6))*g8 + (4*(b 0)*(b 3)*(b 7))*g9 + ((radialImbalance b)*(b 3))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_9 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 2)*(radialImbalance b)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 2)*(radialImbalance b))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-32*(b 0)^3*(b 5)*(b 7))*g1 + (32*(b 0)^3*(b 1)*(b 7))*g2 + (24*(radialImbalance b)*(b 0)^2*(b 3))*g7 + (12*(radialImbalance b)*(b 0)^2*(b 6))*g8 + (4*(radialImbalance b)*(b 0)*(b 7))*g9 + ((radialImbalance b)^2 + 8*(b 0)^2*(b 1)^2 + 8*(b 0)^2*(b 5)^2)*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_10 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 2)*(b 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 2)*(b 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 6))*g3 + (-8*(b 0)^2*(b 5)*(b 6))*g4 + (8*(b 0)^2*(b 1)^2 + 24*(b 0)^2*(b 3)^2 + 8*(b 0)^2*(b 5)^2)*g7 + (12*(b 0)^2*(b 3)*(b 6))*g8 + (4*(b 0)*(b 3)*(b 7))*g9 + ((radialImbalance b)*(b 3))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_11 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 2)*(b 6)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 2)*(b 6))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-16*(b 0)^2*(b 1)*(b 3))*g3 + (16*(b 0)^2*(b 3)*(b 5))*g4 + (24*(b 0)^2*(b 3)*(b 6))*g7 + (8*(b 0)^2*(b 1)^2 + 8*(b 0)^2*(b 5)^2 + 12*(b 0)^2*(b 6)^2)*g8 + (4*(b 0)*(b 6)*(b 7))*g9 + ((radialImbalance b)*(b 6))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

private theorem product_certificate_12 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 2)*(b 7)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 2)*(b 7))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (4*(radialImbalance b)*(b 0)*(b 5)/3)*g1 + (-4*(radialImbalance b)*(b 0)*(b 1)/3)*g2 + (24*(b 0)^2*(b 3)*(b 7))*g7 + (12*(b 0)^2*(b 6)*(b 7))*g8 + (4*(b 0)*(b 1)^2/3 + 4*(b 0)*(b 5)^2/3 + 4*(b 0)*(b 7)^2)*g9 + ((radialImbalance b)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_13 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 4)*(radialImbalance b)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 4)*(radialImbalance b))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-96*(b 0)^3*(b 5)*(b 7))*g3 + (-96*(b 0)^3*(b 1)*(b 7))*g4 + (24*(radialImbalance b)*(b 0)^2*(b 3))*g5 + (-12*(radialImbalance b)*(b 0)^2*(b 6))*g6 + (-12*(radialImbalance b)*(b 0)*(b 7))*g11 + ((radialImbalance b)^2 + 8*(b 0)^2*(b 1)^2 + 8*(b 0)^2*(b 5)^2)*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_14 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 4)*(b 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 4)*(b 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-8*(b 0)^2*(b 1)*(b 6))*g1 + (-8*(b 0)^2*(b 5)*(b 6))*g2 + (8*(b 0)^2*(b 1)^2 + 24*(b 0)^2*(b 3)^2 + 8*(b 0)^2*(b 5)^2)*g5 + (-12*(b 0)^2*(b 3)*(b 6))*g6 + (-12*(b 0)*(b 3)*(b 7))*g11 + ((radialImbalance b)*(b 3))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_15 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 4)*(b 6)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 4)*(b 6))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (16*(b 0)^2*(b 1)*(b 3))*g1 + (16*(b 0)^2*(b 3)*(b 5))*g2 + (24*(b 0)^2*(b 3)*(b 6))*g5 + (-8*(b 0)^2*(b 1)^2 - 8*(b 0)^2*(b 5)^2 - 12*(b 0)^2*(b 6)^2)*g6 + (-12*(b 0)*(b 6)*(b 7))*g11 + ((radialImbalance b)*(b 6))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_16 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 4)*(b 7)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 4)*(b 7))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (4*(radialImbalance b)*(b 0)*(b 5))*g3 + (4*(radialImbalance b)*(b 0)*(b 1))*g4 + (24*(b 0)^2*(b 3)*(b 7))*g5 + (-12*(b 0)^2*(b 6)*(b 7))*g6 + (-4*(b 0)*(b 1)^2 - 4*(b 0)*(b 5)^2 - 12*(b 0)*(b 7)^2)*g11 + ((radialImbalance b)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_17 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 3)*(radialImbalance b)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 3)*(radialImbalance b))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(radialImbalance b)*(b 0)^2*(b 5))*g3 + (8*(radialImbalance b)*(b 0)^2*(b 1))*g4 + (48*(b 0)^3*(b 3)*(b 7))*g5 + (-24*(b 0)^3*(b 6)*(b 7))*g6 + ((radialImbalance b)^2 + 24*(b 0)^2*(b 3)^2 + 12*(b 0)^2*(b 6)^2)*g11 + (2*(radialImbalance b)*(b 0)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_18 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 3)*(b 1)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 3)*(b 1))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 1)*(b 5))*g3 + (8*(b 0)^2*(b 1)^2 + 24*(b 0)^2*(b 3)^2 + 12*(b 0)^2*(b 6)^2)*g4 + (-12*(b 0)^2*(b 5)*(b 6))*g7 + (12*(b 0)^2*(b 3)*(b 5))*g8 + ((radialImbalance b)*(b 1))*g11 + (2*(b 0)*(b 1)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_19 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 3)*(b 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 3)*(b 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (24*(b 0)^2*(b 3)^2 + 8*(b 0)^2*(b 5)^2 + 12*(b 0)^2*(b 6)^2)*g3 + (8*(b 0)^2*(b 1)*(b 5))*g4 + (12*(b 0)^2*(b 1)*(b 6))*g7 + (-12*(b 0)^2*(b 1)*(b 3))*g8 + ((radialImbalance b)*(b 5))*g11 + (2*(b 0)*(b 5)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_20 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 3)*(b 7)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 3)*(b 7))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(b 0)^2*(b 5)*(b 7))*g3 + (8*(b 0)^2*(b 1)*(b 7))*g4 + (-2*(radialImbalance b)*(b 0)*(b 3))*g5 + ((radialImbalance b)*(b 0)*(b 6))*g6 + ((radialImbalance b)*(b 7))*g11 + (2*(b 0)*(b 3)^2 + (b 0)*(b 6)^2 + 2*(b 0)*(b 7)^2)*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_21 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 5)*(radialImbalance b)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 5)*(radialImbalance b))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-8*(radialImbalance b)*(b 0)^2*(b 5))*g1 + (8*(radialImbalance b)*(b 0)^2*(b 1))*g2 + (-144*(b 0)^3*(b 3)*(b 7))*g7 + (-72*(b 0)^3*(b 6)*(b 7))*g8 + ((radialImbalance b)^2 + 24*(b 0)^2*(b 3)^2 + 12*(b 0)^2*(b 6)^2)*g9 + (-6*(radialImbalance b)*(b 0)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_22 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 5)*(b 1)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 5)*(b 1))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-8*(b 0)^2*(b 1)*(b 5))*g1 + (8*(b 0)^2*(b 1)^2 + 24*(b 0)^2*(b 3)^2 + 12*(b 0)^2*(b 6)^2)*g2 + (-12*(b 0)^2*(b 5)*(b 6))*g5 + (-12*(b 0)^2*(b 3)*(b 5))*g6 + ((radialImbalance b)*(b 1))*g9 + (-6*(b 0)*(b 1)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_23 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 5)*(b 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 5)*(b 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-24*(b 0)^2*(b 3)^2 - 8*(b 0)^2*(b 5)^2 - 12*(b 0)^2*(b 6)^2)*g1 + (8*(b 0)^2*(b 1)*(b 5))*g2 + (12*(b 0)^2*(b 1)*(b 6))*g5 + (12*(b 0)^2*(b 1)*(b 3))*g6 + ((radialImbalance b)*(b 5))*g9 + (-6*(b 0)*(b 5)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem product_certificate_24 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 5)*(b 7)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 5)*(b 7))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-8*(b 0)^2*(b 5)*(b 7))*g1 + (8*(b 0)^2*(b 1)*(b 7))*g2 + (6*(radialImbalance b)*(b 0)*(b 3))*g7 + (3*(radialImbalance b)*(b 0)*(b 6))*g8 + ((radialImbalance b)*(b 7))*g9 + (-6*(b 0)*(b 3)^2 - 3*(b 0)*(b 6)^2 - 6*(b 0)*(b 7)^2)*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

/-- Necessity of all 24 product constraints, including every zero intersection.
The raw-kernel extraction needs b₀≠0; this algebraic implication does not. -/
theorem paired_products (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : ZeroProducts b a := by
  exact ⟨product_certificate_1 b a h2 h4 hq hg,
    product_certificate_2 b a h2 h4 hq hg,
    product_certificate_3 b a h2 h4 hq hg,
    product_certificate_4 b a h2 h4 hq hg,
    product_certificate_5 b a h2 h4 hq hg,
    product_certificate_6 b a h2 h4 hq hg,
    product_certificate_7 b a h2 h4 hq hg,
    product_certificate_8 b a h2 h4 hq hg,
    product_certificate_9 b a h2 h4 hq hg,
    product_certificate_10 b a h2 h4 hq hg,
    product_certificate_11 b a h2 h4 hq hg,
    product_certificate_12 b a h2 h4 hq hg,
    product_certificate_13 b a h2 h4 hq hg,
    product_certificate_14 b a h2 h4 hq hg,
    product_certificate_15 b a h2 h4 hq hg,
    product_certificate_16 b a h2 h4 hq hg,
    product_certificate_17 b a h2 h4 hq hg,
    product_certificate_18 b a h2 h4 hq hg,
    product_certificate_19 b a h2 h4 hq hg,
    product_certificate_20 b a h2 h4 hq hg,
    product_certificate_21 b a h2 h4 hq hg,
    product_certificate_22 b a h2 h4 hq hg,
    product_certificate_23 b a h2 h4 hq hg,
    product_certificate_24 b a h2 h4 hq hg⟩

omit [CharZero K] in
private theorem cross_certificate_1 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(a 2)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(a 2))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 2)*(b 0)^2*(b 1))*g1 + (8*(a 2)*(b 0)^2*(b 5))*g2 + (12*(a 2)*(b 0)^2*(b 6))*g5 + (12*(a 2)*(b 0)^2*(b 3))*g6 + (4*(a 1)*(b 0)*(b 7))*g9 + ((a 1)*(radialImbalance b))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_2 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(a 4)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(a 4))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 4)*(b 0)^2*(b 1))*g1 + (8*(a 4)*(b 0)^2*(b 5))*g2 + (12*(a 4)*(b 0)^2*(b 6))*g5 + (12*(a 4)*(b 0)^2*(b 3))*g6 + (-12*(a 1)*(b 0)*(b 7))*g11 + ((a 1)*(radialImbalance b))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_3 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(a 2)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(a 2))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 2)*(b 0)^2*(b 1))*g3 + (-8*(a 2)*(b 0)^2*(b 5))*g4 + (-12*(a 2)*(b 0)^2*(b 6))*g7 + (12*(a 2)*(b 0)^2*(b 3))*g8 + (4*(a 7)*(b 0)*(b 7))*g9 + ((a 7)*(radialImbalance b))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_4 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(a 4)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(a 4))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 4)*(b 0)^2*(b 1))*g3 + (-8*(a 4)*(b 0)^2*(b 5))*g4 + (-12*(a 4)*(b 0)^2*(b 6))*g7 + (12*(a 4)*(b 0)^2*(b 3))*g8 + (-12*(a 7)*(b 0)*(b 7))*g11 + ((a 7)*(radialImbalance b))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_5 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(a 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(a 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 3)*(b 0)^2*(b 1))*g1 + (8*(a 3)*(b 0)^2*(b 5))*g2 + (12*(a 3)*(b 0)^2*(b 6))*g5 + (12*(a 3)*(b 0)^2*(b 3))*g6 + ((a 1)*(radialImbalance b))*g11 + (2*(a 1)*(b 0)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_6 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 1)*(a 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 1)*(a 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 5)*(b 0)^2*(b 1))*g1 + (8*(a 5)*(b 0)^2*(b 5))*g2 + (12*(a 5)*(b 0)^2*(b 6))*g5 + (12*(a 5)*(b 0)^2*(b 3))*g6 + ((a 1)*(radialImbalance b))*g9 + (-6*(a 1)*(b 0)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_7 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(a 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(a 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 3)*(b 0)^2*(b 1))*g3 + (-8*(a 3)*(b 0)^2*(b 5))*g4 + (-12*(a 3)*(b 0)^2*(b 6))*g7 + (12*(a 3)*(b 0)^2*(b 3))*g8 + ((a 7)*(radialImbalance b))*g11 + (2*(a 7)*(b 0)*(b 7))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_8 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 7)*(a 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 7)*(a 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 5)*(b 0)^2*(b 1))*g3 + (-8*(a 5)*(b 0)^2*(b 5))*g4 + (-12*(a 5)*(b 0)^2*(b 6))*g7 + (12*(a 5)*(b 0)^2*(b 3))*g8 + ((a 7)*(radialImbalance b))*g9 + (-6*(a 7)*(b 0)*(b 7))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_9 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 2)*(a 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 2)*(a 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 2)*(b 0)^2*(b 5))*g3 + (8*(a 2)*(b 0)^2*(b 1))*g4 + (24*(a 3)*(b 0)^2*(b 3))*g7 + (12*(a 3)*(b 0)^2*(b 6))*g8 + (4*(a 3)*(b 0)*(b 7))*g9 + ((a 3)*(radialImbalance b))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_10 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 2)*(a 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 2)*(a 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-8*(a 2)*(b 0)^2*(b 5))*g1 + (8*(a 2)*(b 0)^2*(b 1))*g2 + (24*(a 5)*(b 0)^2*(b 3))*g7 + (12*(a 5)*(b 0)^2*(b 6))*g8 + (4*(a 5)*(b 0)*(b 7))*g9 + ((a 5)*(radialImbalance b))*g10
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_11 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 4)*(a 3)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 4)*(a 3))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (8*(a 4)*(b 0)^2*(b 5))*g3 + (8*(a 4)*(b 0)^2*(b 1))*g4 + (24*(a 3)*(b 0)^2*(b 3))*g5 + (-12*(a 3)*(b 0)^2*(b 6))*g6 + (-12*(a 3)*(b 0)*(b 7))*g11 + ((a 3)*(radialImbalance b))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
private theorem cross_certificate_12 (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : (a 4)*(a 5)=0 := by
  rcases hg with ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12⟩
  have he : normSq b^2*((a 4)*(a 5))=0 := by
    rw [determinant_norm_identity b h2 h4]
    dsimp only [determinantP, determinantQ, determinantR]
    linear_combination (-8*(a 4)*(b 0)^2*(b 5))*g1 + (8*(a 4)*(b 0)^2*(b 1))*g2 + (24*(a 5)*(b 0)^2*(b 3))*g5 + (-12*(a 5)*(b 0)^2*(b 6))*g6 + (-12*(a 5)*(b 0)*(b 7))*g11 + ((a 5)*(radialImbalance b))*g12
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hq)

omit [CharZero K] in
/-- Mixed products from distinct coordinate groups are excluded by the kernel. -/
theorem paired_cross (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hg : ZeroPaired b a) : ZeroCrossProducts a := by
  exact ⟨cross_certificate_1 b a h2 h4 hq hg,
    cross_certificate_2 b a h2 h4 hq hg,
    cross_certificate_3 b a h2 h4 hq hg,
    cross_certificate_4 b a h2 h4 hq hg,
    cross_certificate_5 b a h2 h4 hq hg,
    cross_certificate_6 b a h2 h4 hq hg,
    cross_certificate_7 b a h2 h4 hq hg,
    cross_certificate_8 b a h2 h4 hq hg,
    cross_certificate_9 b a h2 h4 hq hg,
    cross_certificate_10 b a h2 h4 hq hg,
    cross_certificate_11 b a h2 h4 hq hg,
    cross_certificate_12 b a h2 h4 hq hg⟩

/-- Exact complete decoupling; no further nonzero-coordinate hypothesis. -/
theorem paired_iff_products (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0) :
    ZeroPaired b a ↔ ZeroProducts b a :=
  ⟨paired_products b a h2 h4 hq, products_paired b a⟩

omit [CharZero K] in
/-- The decoupled product kernel excludes all simultaneous cross-group products. -/
theorem products_cross (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0)
    (hp : ZeroProducts b a) : ZeroCrossProducts a :=
  paired_cross b a h2 h4 hq (products_paired b a hp)

end Field
end DesertOctavian.V154
