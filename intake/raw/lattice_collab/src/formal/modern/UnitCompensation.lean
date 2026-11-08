import NaturalReturn

/-! Fixed physical unit i, complete-shell compensation, and all-height clock invariance.
This is the fixed-i specialization of the prior V110/V112 paper symmetry. -/
noncomputable section
namespace DesertOctavian
open scoped BigOperators

def unitI : VecR := ![0,0,0,0,1,0,0,0]
def unitI12 : VecZ := Generations.octB 4

theorem unitI_physical : physicalVec unitI12 = unitI := by
  have h : unitI12 = ![0,0,0,0,12,0,0,0] := by decide
  rw [h]
  funext j
  fin_cases j <;> norm_num [unitI, physicalVec, castZ, Fin.reduceFinMk]

theorem unitI12_mem_shell : unitI12 ∈ shell 1 := by
  rw [mem_shell]
  refine ⟨⟨![0,0,0,0,1,0,0,0], ?_⟩, ?_⟩
  · funext j; fin_cases j <;> decide
  · decide

theorem unitI_norm : normSq unitI = 1 := by
  simp only [normSq, unitI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

def unitJ {R : Type*} [CommRing R] (x : Fin 8 → R) : Fin 8 → R :=
  ![x 0,-x 1,-x 2,-x 3,x 4,-x 5,-x 6,-x 7]

theorem unitJ_involutive {R : Type*} [CommRing R] (x : Fin 8 → R) :
    unitJ (unitJ x) = x := by
  funext j; fin_cases j <;> simp [unitJ]

theorem unitJ_norm {R : Type*} [CommRing R] (x : Fin 8 → R) :
    normSq (unitJ x) = normSq x := by simp [normSq, unitJ]

theorem unitJ_conjugation (x : VecR) : unitJ x = -star unitI (star x unitI) := by
  funext j
  fin_cases j <;>
    simp only [unitJ, unitI, star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem unitI_intertwines (x y : VecR) :
    star x (star unitI y) = star unitI (star (unitJ x) y) := by
  funext j
  fin_cases j <;>
    simp only [unitJ, unitI, star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

def unitJCoefficients (c : VecZ) : VecZ :=
  ![c 0,-c 1,-c 2,-c 3,c 4+c 2,-c 5,-c 6-c 0,-c 7]

theorem latticeVec_unitJ (c : VecZ) :
    latticeVec (unitJCoefficients c) = unitJ (latticeVec c) := by
  funext j
  rw [latticeVec_apply]
  fin_cases j <;>
    simp only [unitJCoefficients, unitJ, latticeVec_apply, Generations.octB,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem isOctavian_unitJ {k : VecZ} (hk : IsOctavian k) : IsOctavian (unitJ k) := by
  obtain ⟨c, rfl⟩ := hk
  exact ⟨unitJCoefficients c, latticeVec_unitJ c⟩

@[simp] theorem unitJ_mem_shell (n : ℕ) (k : VecZ) :
    unitJ k ∈ shell n ↔ k ∈ shell n := by
  have hnorm : Generations.normZ (unitJ k) = Generations.normZ k := unitJ_norm k
  simp only [mem_shell, hnorm]
  constructor
  · rintro ⟨hk, hn⟩
    exact ⟨by simpa only [unitJ_involutive] using isOctavian_unitJ hk, hn⟩
  · rintro ⟨hk, hn⟩
    exact ⟨isOctavian_unitJ hk, hn⟩

def shellUnitJ (n : ℕ) : Equiv.Perm (ShellIndex n) where
  toFun k := ⟨unitJ k.1, (unitJ_mem_shell n k.1).mpr k.2⟩
  invFun k := ⟨unitJ k.1, (unitJ_mem_shell n k.1).mpr k.2⟩
  left_inv k := Subtype.ext (unitJ_involutive k.1)
  right_inv k := Subtype.ext (unitJ_involutive k.1)

theorem physicalVec_unitJ (k : VecZ) : physicalVec (unitJ k) = unitJ (physicalVec k) := by
  funext j; fin_cases j <;> simp [unitJ, physicalVec, castZ]

theorem unitI_fieldNorm (y : VecR) : fieldNormPoly (star unitI y) = fieldNormPoly y := by
  have hn : normSq (star unitI y) = normSq y := by rw [normSq_star, unitI_norm, one_mul]
  have h2 : cm2 (star unitI y) = cm2 y := by simp [cm2, unitI, star]; ring
  have h3 : cm3 (star unitI y) = -cm3 y := by simp [cm3, unitI, star]; ring
  have h6 : cm6 (star unitI y) = -cm6 y := by simp [cm6, unitI, star]; ring
  simp only [fieldNormPoly, hn, h2, h3, h6, neg_sq]
  ring

theorem leftRotate_unitI (y : VecR) : leftRotate unitI y = star unitI y := by
  simp [leftRotate, unitI_norm]

theorem unitI_leftRotate_intertwines (x y : VecR) :
    leftRotate x (leftRotate unitI y) = leftRotate unitI (leftRotate (unitJ x) y) := by
  simp only [leftRotate, unitJ_norm, unitI_norm, Real.sqrt_one, inv_one,
    one_smul, star_smul_right, unitI_intertwines]

def unitISphere : ClockSphere ≃ₜ ClockSphere :=
  sphereRotation (clockRotation unitI (by rw [unitI_norm]; norm_num))

theorem unweigh_unitISphere (y : ClockSphere) :
    unweigh (unitISphere y) = star unitI (unweigh y) := by
  change unweigh (clockRotation unitI _ y) = _
  rw [unweigh_clockRotation, leftRotate_unitI]

theorem unitISphere_fieldNorm (y : ClockSphere) :
    sphereFieldNorm (unitISphere y) = sphereFieldNorm y := by
  change fieldNormPoly (unweigh (unitISphere y)) = fieldNormPoly (unweigh y)
  rw [unweigh_unitISphere, unitI_fieldNorm]

theorem unitISphere_clock (t : ℝ) (y : ClockSphere) :
    sphereClock t (unitISphere y) = sphereClock t y := by
  simp only [sphereClock, phaseClock, unitISphere_fieldNorm]

theorem shellRotation_unitI (n : ℕ) (hn : 1 ≤ n) (k : ShellIndex n) (y : ClockSphere) :
    sphereRotation (shellRotation n hn k) (unitISphere y) =
      unitISphere (sphereRotation (shellRotation n hn (shellUnitJ n k)) y) := by
  apply Subtype.ext
  apply coordinateEquiv.symm.injective
  change unweigh (sphereRotation (shellRotation n hn k) (unitISphere y)) =
    unweigh (unitISphere (sphereRotation (shellRotation n hn (shellUnitJ n k)) y))
  rw [unweigh_shellRotation, unweigh_unitISphere, unweigh_unitISphere,
    unweigh_shellRotation]
  change leftRotate (physicalVec k.1) (star unitI (unweigh y)) =
    star unitI (leftRotate (physicalVec (unitJ k.1)) (unweigh y))
  rw [physicalVec_unitJ, ← leftRotate_unitI, ← leftRotate_unitI]
  exact unitI_leftRotate_intertwines _ _

/-- Unnormalized reindexing, so any common shell normalization is preserved. -/
theorem shellRotationSum_unitI (n : ℕ) (hn : 1 ≤ n) (f : ClockSphere → ℂ)
    (hf : ∀ y, f (unitISphere y) = f y) (y : ClockSphere) :
    rotationSum (shellRotation n hn) f (unitISphere y) =
      rotationSum (shellRotation n hn) f y := by
  unfold rotationSum
  simp_rw [shellRotation_unitI, hf]
  exact Equiv.sum_comp (shellUnitJ n) (fun k => f (sphereRotation (shellRotation n hn k) y))

/-- Any i-invariant observable remains i-invariant under every full shell sum. -/
theorem normalizedShellSum_unitI (n : ℕ) (hn : 1 ≤ n) (f : ClockSphere → ℂ)
    (hf : ∀ y, f (unitISphere y) = f y) (y : ClockSphere) :
    normalizedRotationSum (shellRotation n hn) f (unitISphere y) =
      normalizedRotationSum (shellRotation n hn) f y := by
  unfold normalizedRotationSum rotationSum
  congr 1
  simp_rw [shellRotation_unitI, hf]
  exact Equiv.sum_comp (shellUnitJ n) (fun k => f (sphereRotation (shellRotation n hn k) y))

/-- Literal insertion between any two complete shell factors, including normalization. -/
theorem completeShell_insertion (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : ClockSphere → ℂ) (hf : ∀ y, f (unitISphere y) = f y) (y : ClockSphere) :
    normalizedRotationSum (shellRotation m hm)
      (fun z => normalizedRotationSum (shellRotation n hn) f (unitISphere z)) y =
    normalizedRotationSum (shellRotation m hm)
      (normalizedRotationSum (shellRotation n hn) f) y := by
  simp_rw [normalizedShellSum_unitI n hn f hf]

theorem completeShell_clock_insertion (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    normalizedRotationSum (shellRotation m hm)
      (fun z => normalizedRotationSum (shellRotation n hn) (sphereClock t) (unitISphere z)) y =
    normalizedRotationSum (shellRotation m hm)
      (normalizedRotationSum (shellRotation n hn) (sphereClock t)) y :=
  completeShell_insertion m n hm hn _ (unitISphere_clock t) y

theorem completeShell_clock_commutator_insertion (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (normalizedRotationSum (shellRotation m hm)
      (fun z => normalizedRotationSum (shellRotation n hn) (sphereClock t) (unitISphere z)) y -
    normalizedRotationSum (shellRotation n hn)
      (fun z => normalizedRotationSum (shellRotation m hm) (sphereClock t) (unitISphere z)) y) =
    (normalizedRotationSum (shellRotation m hm)
      (normalizedRotationSum (shellRotation n hn) (sphereClock t)) y -
    normalizedRotationSum (shellRotation n hn)
      (normalizedRotationSum (shellRotation m hm) (sphereClock t)) y) := by
  rw [completeShell_clock_insertion, completeShell_clock_insertion]

/-- The paper's probability normalization, over every literal shell index. -/
def probabilityShellSum (n : ℕ) (hn : 1 ≤ n) (f : ClockSphere → ℂ)
    (y : ClockSphere) : ℂ :=
  ((shell n).card : ℂ)⁻¹ * rotationSum (shellRotation n hn) f y

theorem probabilityShellSum_unitI (n : ℕ) (hn : 1 ≤ n) (f : ClockSphere → ℂ)
    (hf : ∀ y, f (unitISphere y) = f y) (y : ClockSphere) :
    probabilityShellSum n hn f (unitISphere y) = probabilityShellSum n hn f y := by
  unfold probabilityShellSum
  rw [shellRotationSum_unitI n hn f hf]

theorem probabilityShell_insertion (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : ClockSphere → ℂ) (hf : ∀ y, f (unitISphere y) = f y) (y : ClockSphere) :
    probabilityShellSum m hm (fun z => probabilityShellSum n hn f (unitISphere z)) y =
      probabilityShellSum m hm (probabilityShellSum n hn f) y := by
  simp_rw [probabilityShellSum_unitI n hn f hf]

theorem probabilityShell_clock_commutator_insertion (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (probabilityShellSum m hm (fun z => probabilityShellSum n hn (sphereClock t) (unitISphere z)) y -
    probabilityShellSum n hn (fun z => probabilityShellSum m hm (sphereClock t) (unitISphere z)) y) =
    (probabilityShellSum m hm (probabilityShellSum n hn (sphereClock t)) y -
    probabilityShellSum n hn (probabilityShellSum m hm (sphereClock t)) y) := by
  rw [probabilityShell_insertion m n hm hn _ (unitISphere_clock t),
    probabilityShell_insertion n m hn hm _ (unitISphere_clock t)]

end DesertOctavian
