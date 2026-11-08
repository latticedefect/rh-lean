import OctavianLattice
import ClockAlgebra
import CollisionCounting

/-!
The actual degree-eight coordinate clock profile on complete octavian shells.
The normalization lower bound uses actual antipodal polynomial equality,
not an assumed collision relation or an imported shell enumeration.
-/
namespace DesertOctavian

/-- The unnormalized field-norm polynomial after actual left multiplication.
On a fixed shell the physical/orthogonal normalization is common to every lift. -/
def clockProfile (k : VecZ) : VecR → ℝ :=
  fun y => fieldNormPoly (star (castZ k) y)

def clockCollision (k l : VecZ) : Prop := clockProfile k = clockProfile l

noncomputable def collisionNormalization (n : ℕ) : ℝ :=
  (DesertCollisionCounting.matchingPairs (shell n) clockCollision).card /
    ((shell n).card : ℝ)

theorem castZ_neg (k : VecZ) : castZ (-k) = -castZ k := by
  funext i
  simp [castZ]

theorem castZ_conjZ (k : VecZ) : castZ (conjZ k) = octConj (castZ k) := by
  funext i
  fin_cases i <;> simp [castZ, conjZ, octConj]

theorem clockCollision_refl (k : VecZ) : clockCollision k k := rfl

theorem clockCollision_neg (k : VecZ) : clockCollision k (-k) := by
  unfold clockCollision clockProfile
  funext y
  rw [castZ_neg, fieldNormPoly_star_neg_left]

theorem collisionNormalization_two_le {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ collisionNormalization n := by
  unfold collisionNormalization
  apply DesertCollisionCounting.two_le_normalized_pair_count
    (shell n) clockCollision (fun k => -k) (shell_nonempty n)
  · intro k hk
    exact (neg_mem_shell n k).mpr hk
  · intro k hk h
    exact shell_no_antipodal_fixed_point hn hk h.symm
  · intro k _
    exact clockCollision_refl k
  · intro k _
    exact clockCollision_neg k

theorem collisionNormalization_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < collisionNormalization n := lt_of_lt_of_le (by norm_num) (collisionNormalization_two_le hn)

theorem shell_castZ_normSq {n : ℕ} {k : VecZ} (hk : k ∈ shell n) :
    normSq (castZ k) = 144*(n : ℝ) := by
  change normR (castZ k) = 144*(n : ℝ)
  rw [normSq_intCast, (mem_shell n k).mp hk |>.2]
  push_cast
  rfl

/-- On a fixed positive shell, the counted collision is exactly equality
of the actual normalized left-rotation field-norm profiles. -/
theorem clockCollision_iff_rotated {n : ℕ} (hn : 1 ≤ n) {k l : VecZ}
    (hk : k ∈ shell n) (hl : l ∈ shell n) :
    clockCollision k l ↔
      (fun y : VecR => fieldNormPoly (leftRotate (castZ k) y)) =
      (fun y : VecR => fieldNormPoly (leftRotate (castZ l) y)) := by
  have hp : 0 < 144*(n : ℝ) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    positivity
  have hkp : 0 < normSq (castZ k) := by rw [shell_castZ_normSq hk]; exact hp
  have hlp : 0 < normSq (castZ l) := by rw [shell_castZ_normSq hl]; exact hp
  have hd : (144*(n : ℝ))^4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hp)
  constructor
  · intro h
    funext y
    rw [fieldNormPoly_leftRotate _ _ hkp, fieldNormPoly_leftRotate _ _ hlp,
      shell_castZ_normSq hk, shell_castZ_normSq hl]
    exact congrArg (fun z : ℝ => z/(144*(n : ℝ))^4) (congrFun h y)
  · intro h
    unfold clockCollision clockProfile
    funext y
    have he := congrFun h y
    change fieldNormPoly (leftRotate (castZ k) y) = fieldNormPoly (leftRotate (castZ l) y) at he
    rw [fieldNormPoly_leftRotate _ _ hkp, fieldNormPoly_leftRotate _ _ hlp,
      shell_castZ_normSq hk, shell_castZ_normSq hl] at he
    exact (div_left_inj' hd).mp he

#print axioms castZ_conjZ
#print axioms clockCollision_neg
#print axioms collisionNormalization_two_le
#print axioms clockCollision_iff_rotated

end DesertOctavian
