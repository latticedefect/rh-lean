import MixedProfile
import LatticeClosure

/-! Actual norm-two shell reversal on the integral-realpart domain.
The universal sandwich identity is prior V112 algebra; this file supplies its
Lean proof and the scale-12 actual-lattice pairing. Classification of all
coprime-six profile collisions into this domain is not asserted. -/
noncomputable section
namespace DesertOctavian

/-- The classical left Moufang identity in the project's literal coordinates. -/
theorem star_left_moufang (x z y : VecR) :
    star x (star z (star x y)) = star (star (star x z) x) y := by
  funext i
  fin_cases i <;>
    simp only [star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The sandwich has a lattice-friendly expression using its real part. -/
theorem star_sandwich_coordinates (x z : VecR) :
    star (star x z) x = (2 * star x z 0) • x - normSq x • octConj z := by
  funext i
  fin_cases i <;>
    simp only [star, octConj, normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

def sandwichMate (p : ℝ) (x z : VecR) : VecR := p • x - octConj z

theorem sandwichMate_eq_half_sandwich (x z : VecR) (hx : normSq x = 2)
    {p : ℝ} (hp : star x z 0 = p) :
    sandwichMate p x z = (1 / 2 : ℝ) • star (star x z) x := by
  rw [star_sandwich_coordinates, hx, hp]
  simp only [sandwichMate, smul_sub, smul_smul]
  congr 1 <;> module

theorem sandwichMate_norm (x z : VecR) (hx : normSq x = 2)
    {p : ℝ} (hp : star x z 0 = p) : normSq (sandwichMate p x z) = normSq z := by
  rw [sandwichMate_eq_half_sandwich x z hx hp, normSq_smul,
    normSq_star, normSq_star, hx]
  ring

theorem sandwichMate_realpart (x z : VecR) (hx : normSq x = 2)
    {p : ℝ} (hp : star x z 0 = p) :
    star (octConj x) (sandwichMate p x z) 0 = p := by
  have h : star (octConj x) (sandwichMate p x z) 0 = p * normSq x - star x z 0 := by
    simp only [star, octConj, sandwichMate, normSq, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h, hx, hp]
  ring

theorem sandwichMate_involutive (x z : VecR) (p : ℝ) :
    sandwichMate p (octConj x) (sandwichMate p x z) = z := by
  funext i
  fin_cases i <;>
    simp only [sandwichMate, octConj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem sandwichMate_intertwines (x z y : VecR) (hx : normSq x = 2)
    {p : ℝ} (hp : star x z 0 = p) :
    star z (star x y) = star (octConj x) (star (sandwichMate p x z) y) := by
  rw [sandwichMate_eq_half_sandwich x z hx hp, star_smul_left,
    star_smul_right, ← star_left_moufang, star_octConj_left, hx, smul_smul]
  norm_num

/-- Equality of the entire normalized map, on every vector. -/
theorem sandwichMate_rotations (x z y : VecR) (hx : normSq x = 2)
    {p : ℝ} (hp : star x z 0 = p) :
    leftRotate z (leftRotate x y) =
      leftRotate (octConj x) (leftRotate (sandwichMate p x z) y) := by
  simp only [leftRotate, normSq_octConj, sandwichMate_norm x z hx hp,
    star_smul_right, smul_smul]
  rw [← sandwichMate_intertwines x z y hx hp, mul_comm]


open scoped BigOperators

theorem latticeVec_integer_sub (p : ℤ) (c d : VecZ) :
    latticeVec (p • c - d) = p • latticeVec c - latticeVec d := by
  funext i
  simp only [latticeVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

theorem isOctavian_integer_sub (p : ℤ) {k l : VecZ}
    (hk : IsOctavian k) (hl : IsOctavian l) : IsOctavian (p • k - l) := by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨d, rfl⟩ := hl
  exact ⟨p • c - d, latticeVec_integer_sub p c d⟩

/-- Integral coordinates for the mate. The physical encoding remains k/12. -/
def sandwichMateZ (p : ℤ) (k l : VecZ) : VecZ := p • k - conjZ l

theorem physicalVec_conjZ (k : VecZ) :
    physicalVec (conjZ k) = octConj (physicalVec k) := by
  funext i
  fin_cases i <;>
    simp [physicalVec, conjZ, octConj, castZ]

theorem physicalVec_sandwichMateZ (p : ℤ) (k l : VecZ) :
    physicalVec (sandwichMateZ p k l) =
      sandwichMate (p : ℝ) (physicalVec k) (physicalVec l) := by
  rw [sandwichMate, ← physicalVec_conjZ]
  funext i
  simp only [sandwichMateZ, physicalVec, castZ, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_mul]
  ring

theorem sandwichMateZ_isOctavian (p : ℤ) {k l : VecZ}
    (hk : IsOctavian k) (hl : IsOctavian l) : IsOctavian (sandwichMateZ p k l) :=
  isOctavian_integer_sub p hk (isOctavian_conjZ hl)

theorem sandwichMateZ_involutive (p : ℤ) (k l : VecZ) :
    sandwichMateZ p (conjZ k) (sandwichMateZ p k l) = l := by
  funext i
  fin_cases i <;>
    simp only [sandwichMateZ, conjZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

-- Suppress finite-set reduction; actual shell membership is supplied by lemmas.
attribute [local irreducible] shell

theorem sandwichMateZ_mem_shell {m : ℕ} {p : ℤ} {k l : VecZ}
    (hk : k ∈ shell 2) (hl : l ∈ shell m)
    (hp : star (physicalVec k) (physicalVec l) 0 = (p : ℝ)) :
    sandwichMateZ p k l ∈ shell m := by
  apply (mem_shell m _).mpr
  refine ⟨sandwichMateZ_isOctavian p ((mem_shell 2 k).mp hk).1
    ((mem_shell m l).mp hl).1, ?_⟩
  have hn := sandwichMate_norm (physicalVec k) (physicalVec l)
    (by simpa only [Nat.cast_ofNat] using physicalVec_norm_shell hk) hp
  rw [← physicalVec_sandwichMateZ, physicalVec_norm, physicalVec_norm_shell hl] at hn
  have hn' : (Generations.normZ (sandwichMateZ p k l) : ℝ) = 144 * (m : ℝ) := by
    linarith
  exact_mod_cast hn'

theorem sandwichMateZ_realpart {p : ℤ} {k l : VecZ}
    (hk : k ∈ shell 2)
    (hp : star (physicalVec k) (physicalVec l) 0 = (p : ℝ)) :
    star (physicalVec (conjZ k)) (physicalVec (sandwichMateZ p k l)) 0 = (p : ℝ) := by
  rw [physicalVec_conjZ, physicalVec_sandwichMateZ]
  exact sandwichMate_realpart (physicalVec k) (physicalVec l)
    (by simpa only [Nat.cast_ofNat] using physicalVec_norm_shell hk) hp

/-- Full normalized map identity, in the original physical shell encoding. -/
theorem sandwichMateZ_rotations {p : ℤ} {k l : VecZ}
    (hk : k ∈ shell 2)
    (hp : star (physicalVec k) (physicalVec l) 0 = (p : ℝ)) (v : VecR) :
    leftRotate (physicalVec l) (leftRotate (physicalVec k) v) =
      leftRotate (physicalVec (conjZ k))
        (leftRotate (physicalVec (sandwichMateZ p k l)) v) := by
  rw [physicalVec_conjZ, physicalVec_sandwichMateZ]
  exact sandwichMate_rotations (physicalVec k) (physicalVec l) v
    (by simpa only [Nat.cast_ofNat] using physicalVec_norm_shell hk) hp

/-- Both shell labels and the actual integer realpart are retained. -/
def IntegralSandwichDomain (m : ℕ) (p : ℤ) :=
  {q : VecZ × VecZ // q.1 ∈ shell 2 ∧ q.2 ∈ shell m ∧
    star (physicalVec q.1) (physicalVec q.2) 0 = (p : ℝ)}

def sandwichShellMap {m : ℕ} {p : ℤ} (q : IntegralSandwichDomain m p) :
    IntegralSandwichDomain m p :=
  ⟨(conjZ q.1.1, sandwichMateZ p q.1.1 q.1.2),
    (conjZ_mem_shell 2 q.1.1).mpr q.2.1,
    sandwichMateZ_mem_shell q.2.1 q.2.2.1 q.2.2.2,
    sandwichMateZ_realpart q.2.1 q.2.2.2⟩

theorem sandwichShellMap_involutive {m : ℕ} {p : ℤ}
    (q : IntegralSandwichDomain m p) : sandwichShellMap (sandwichShellMap q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · exact conjZ_involutive q.1.1
  · exact sandwichMateZ_involutive p q.1.1 q.1.2

def sandwichShellEquiv (m : ℕ) (p : ℤ) :
    IntegralSandwichDomain m p ≃ IntegralSandwichDomain m p where
  toFun := sandwichShellMap
  invFun := sandwichShellMap
  left_inv := sandwichShellMap_involutive
  right_inv := sandwichShellMap_involutive

theorem sandwichShellMap_rotations {m : ℕ} {p : ℤ}
    (q : IntegralSandwichDomain m p) (v : VecR) :
    leftRotate (physicalVec q.1.2) (leftRotate (physicalVec q.1.1) v) =
      leftRotate (physicalVec (sandwichShellMap q).1.1)
        (leftRotate (physicalVec (sandwichShellMap q).1.2) v) :=
  sandwichMateZ_rotations q.2.1 q.2.2.2 v

/-- Equality is of the full sphere map and hence of its field-norm profile. -/
theorem sandwichShellMap_profile {m : ℕ} {p : ℤ}
    (q : IntegralSandwichDomain m p) :
    orderedSphereProfile (physicalVec q.1.1) (physicalVec q.1.2) =
      orderedSphereProfile (physicalVec (sandwichShellMap q).1.2)
        (physicalVec (sandwichShellMap q).1.1) := by
  funext y
  unfold orderedSphereProfile
  rw [sandwichShellMap_rotations]


/-- True is the positive order (2,m), false the negative order (m,2). -/
abbrev SignedSandwichHistory (m : ℕ) (p : ℤ) := Bool × IntegralSandwichDomain m p

def signedSandwichMap {m : ℕ} {p : ℤ} (h : SignedSandwichHistory m p) :
    SignedSandwichHistory m p := (!h.1, sandwichShellMap h.2)

def signedSandwichSign {m : ℕ} {p : ℤ} (h : SignedSandwichHistory m p) : ℤ :=
  if h.1 then 1 else -1

def signedSandwichRotation {m : ℕ} {p : ℤ} (h : SignedSandwichHistory m p)
    (v : VecR) : VecR :=
  if h.1 then leftRotate (physicalVec h.2.1.2) (leftRotate (physicalVec h.2.1.1) v)
  else leftRotate (physicalVec h.2.1.1) (leftRotate (physicalVec h.2.1.2) v)

theorem signedSandwichMap_involutive {m : ℕ} {p : ℤ}
    (h : SignedSandwichHistory m p) : signedSandwichMap (signedSandwichMap h) = h := by
  rcases h with ⟨b, q⟩
  simp only [signedSandwichMap, Bool.not_not, sandwichShellMap_involutive]

def signedSandwichEquiv (m : ℕ) (p : ℤ) :
    SignedSandwichHistory m p ≃ SignedSandwichHistory m p where
  toFun := signedSandwichMap
  invFun := signedSandwichMap
  left_inv := signedSandwichMap_involutive
  right_inv := signedSandwichMap_involutive

theorem signedSandwichMap_sign {m : ℕ} {p : ℤ}
    (h : SignedSandwichHistory m p) :
    signedSandwichSign (signedSandwichMap h) = - signedSandwichSign h := by
  rcases h with ⟨b, q⟩
  cases b <;> norm_num [signedSandwichSign, signedSandwichMap]

theorem signedSandwichMap_no_fixed_point {m : ℕ} {p : ℤ}
    (h : SignedSandwichHistory m p) : signedSandwichMap h ≠ h := by
  intro he
  have hb := congrArg Prod.fst he
  rcases h with ⟨b, q⟩
  cases b <;> simp [signedSandwichMap] at hb

/-- Both orders preserve the whole map under the sign-reversing involution. -/
theorem signedSandwichMap_rotation {m : ℕ} {p : ℤ}
    (h : SignedSandwichHistory m p) (v : VecR) :
    signedSandwichRotation (signedSandwichMap h) v = signedSandwichRotation h v := by
  rcases h with ⟨b, q⟩
  cases b
  · change leftRotate (physicalVec (sandwichShellMap q).1.2)
        (leftRotate (physicalVec (sandwichShellMap q).1.1) v) =
      leftRotate (physicalVec q.1.1) (leftRotate (physicalVec q.1.2) v)
    simpa only [sandwichShellMap_involutive] using
      sandwichShellMap_rotations (sandwichShellMap q) v
  · exact (sandwichShellMap_rotations q v).symm

/-- Cancellation for every test function and actual sphere input; no clock,
height, profile approximation or representative table enters this identity. -/
theorem signedSandwichMap_test_cancel {m : ℕ} {p : ℤ}
    (h : SignedSandwichHistory m p) (y : ClockSphere) (F : VecR → ℂ) :
    (signedSandwichSign h : ℂ) * F (signedSandwichRotation h (unweigh y)) +
      (signedSandwichSign (signedSandwichMap h) : ℂ) *
        F (signedSandwichRotation (signedSandwichMap h) (unweigh y)) = 0 := by
  rw [signedSandwichMap_rotation, signedSandwichMap_sign]
  push_cast
  ring

end DesertOctavian
