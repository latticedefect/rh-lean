import UnitCompensation

/-! Actual complete signed histories and their all-sphere profile reductions.
All products below are compositions of actual sphere homeomorphisms, with
the displayed order retained. No octavian reassociation is used. -/
noncomputable section
namespace DesertOctavian.V158

/-- The complete indexed source: true is plus, false is minus. -/
abbrev JointHistory := Bool × ShellIndex 2 × ShellIndex 3

def historySign (h : JointHistory) : ℝ := if h.1 then 1 else -1

/-- Actual normalized rotation from the complete physical shell. -/
def shellMap (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n) :
    ClockSphere ≃ₜ ClockSphere := sphereRotation (shellRotation n hn i)

theorem shellMap_physical (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n)
    (y : ClockSphere) :
    unweigh (shellMap n hn i y) = leftRotate (physicalVec i.1) (unweigh y) :=
  unweigh_shellRotation n hn i y

/-- The conjugate index is the actual inverse rotation on the sphere. -/
theorem shellMap_inverse (n : ℕ) (hn : 1 ≤ n) (i : ShellIndex n) :
    shellMap n hn (shellConjEquiv n i) = (shellMap n hn i).symm := by
  unfold shellMap
  rw [shellRotation_inverse]
  rfl

/-- A_b = R_b ∘ H ∘ R_b⁻¹. -/
def outerMap (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    ClockSphere ≃ₜ ClockSphere :=
  (shellMap m hm b).symm.trans (unitISphere.trans (shellMap m hm b))

def originalMap (h : JointHistory) : ClockSphere ≃ₜ ClockSphere :=
  if h.1 then
    (shellMap 2 (by omega) h.2.1).trans (shellMap 3 (by omega) h.2.2)
  else
    (shellMap 3 (by omega) h.2.2).trans (shellMap 2 (by omega) h.2.1)

def insertedMap (h : JointHistory) : ClockSphere ≃ₜ ClockSphere :=
  if h.1 then
    (shellMap 2 (by omega) h.2.1).trans
      (unitISphere.trans (shellMap 3 (by omega) h.2.2))
  else
    (shellMap 3 (by omega) h.2.2).trans
      (unitISphere.trans (shellMap 2 (by omega) h.2.1))

/-- Ordered return: R_j ∘ R_i, including every ordered shell pair. -/
def returnMap (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n) :
    ClockSphere ≃ₜ ClockSphere := (shellMap n hn i).trans (shellMap n hn j)

@[simp] theorem historySign_pos (x : ShellIndex 2) (z : ShellIndex 3) :
    historySign (true, x, z) = 1 := rfl

@[simp] theorem historySign_neg (x : ShellIndex 2) (z : ShellIndex 3) :
    historySign (false, x, z) = -1 := rfl

@[simp] theorem originalMap_pos_apply (x : ShellIndex 2) (z : ShellIndex 3)
    (y : ClockSphere) :
    originalMap (true, x, z) y =
      shellMap 3 (by omega) z (shellMap 2 (by omega) x y) := rfl

@[simp] theorem originalMap_neg_apply (x : ShellIndex 2) (z : ShellIndex 3)
    (y : ClockSphere) :
    originalMap (false, x, z) y =
      shellMap 2 (by omega) x (shellMap 3 (by omega) z y) := rfl

@[simp] theorem insertedMap_pos_apply (x : ShellIndex 2) (z : ShellIndex 3)
    (y : ClockSphere) :
    insertedMap (true, x, z) y =
      shellMap 3 (by omega) z (unitISphere (shellMap 2 (by omega) x y)) := rfl

@[simp] theorem insertedMap_neg_apply (x : ShellIndex 2) (z : ShellIndex 3)
    (y : ClockSphere) :
    insertedMap (false, x, z) y =
      shellMap 2 (by omega) x (unitISphere (shellMap 3 (by omega) z y)) := rfl

@[simp] theorem outerMap_apply (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (y : ClockSphere) :
    outerMap m hm b y = shellMap m hm b (unitISphere ((shellMap m hm b).symm y)) :=
  rfl

@[simp] theorem returnMap_apply (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n)
    (y : ClockSphere) :
    returnMap n hn i j y = shellMap n hn j (shellMap n hn i y) := rfl

/-- Equality of the complete original and inserted-return profiles at every
sphere input. It is independent of the reduced outer-profile predicate. -/
def fullProfileMatch (n : ℕ) (hn : 1 ≤ n) (h : JointHistory)
    (i j : ShellIndex n) : Prop :=
  ∀ y : ClockSphere,
    sphereFieldNorm (returnMap n hn i j (insertedMap h y)) =
      sphereFieldNorm (originalMap h y)

/-- The outer collision predicate, also over every sphere input. -/
def outerProfileMatch (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) : Prop :=
  ∀ y : ClockSphere,
    sphereFieldNorm (returnMap n hn i j (outerMap m hm b y)) = sphereFieldNorm y

theorem insertedMap_pos_factor (x : ShellIndex 2) (z : ShellIndex 3)
    (y : ClockSphere) :
    insertedMap (true, x, z) y =
      outerMap 3 (by omega) z (originalMap (true, x, z) y) := by
  simp only [insertedMap_pos_apply, originalMap_pos_apply, outerMap_apply,
    Homeomorph.symm_apply_apply]

theorem insertedMap_neg_factor (x : ShellIndex 2) (z : ShellIndex 3)
    (y : ClockSphere) :
    insertedMap (false, x, z) y =
      outerMap 2 (by omega) x (originalMap (false, x, z) y) := by
  simp only [insertedMap_neg_apply, originalMap_neg_apply, outerMap_apply,
    Homeomorph.symm_apply_apply]

/-- The plus profile is independent of the inner shell-two index. -/
theorem fullProfileMatch_pos (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) (i j : ShellIndex n) :
    fullProfileMatch n hn (true, x, z) i j ↔
      outerProfileMatch n hn 3 (by omega) z i j := by
  constructor
  · intro h y
    obtain ⟨w, rfl⟩ := (originalMap (true, x, z)).surjective y
    rw [← insertedMap_pos_factor]
    exact h w
  · intro h y
    rw [insertedMap_pos_factor]
    exact h (originalMap (true, x, z) y)

/-- The minus profile is independent of the inner shell-three index. -/
theorem fullProfileMatch_neg (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) (i j : ShellIndex n) :
    fullProfileMatch n hn (false, x, z) i j ↔
      outerProfileMatch n hn 2 (by omega) x i j := by
  constructor
  · intro h y
    obtain ⟨w, rfl⟩ := (originalMap (false, x, z)).surjective y
    rw [← insertedMap_neg_factor]
    exact h w
  · intro h y
    rw [insertedMap_neg_factor]
    exact h (originalMap (false, x, z) y)

/-- Literal lookup order: A_b⁻¹ is applied after R_bar(i), i.e. is the
leftmost factor of the composition A_b⁻¹ ∘ R_bar(i). -/
theorem outerProfileMatch_lookup (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    outerProfileMatch n hn m hm b i j ↔
      ∀ y : ClockSphere, sphereFieldNorm (shellMap n hn j y) =
        sphereFieldNorm ((outerMap m hm b).symm
          (shellMap n hn (shellConjEquiv n i) y)) := by
  rw [shellMap_inverse]
  constructor
  · intro h y
    have hy := h ((outerMap m hm b).symm ((shellMap n hn i).symm y))
    simpa only [returnMap_apply, Homeomorph.apply_symm_apply] using hy
  · intro h y
    have hy := h (shellMap n hn i (outerMap m hm b y))
    simpa only [returnMap_apply, Homeomorph.symm_apply_apply] using hy

end DesertOctavian.V158
