import ShellEnumeration
import FiniteProfile

namespace DesertOctavian.V201
open scoped BigOperators

/-- Exact raw integer coordinates reconstructed from the preserved frame. -/
def frameRaw (D : VecZ) : VecZ :=
  ![3*(D 6+D 7), 3*D 5, D 2+D 3+2*D 4, D 1-D 6+D 7,
    3*(D 3-D 2), 3*D 0, -2*D 1-D 6+D 7, -D 2-D 3+D 4]

theorem frameRaw_integerFrame (c : VecZ) : frameRaw (integerFrame c) = latticeVec c := by
  funext j
  fin_cases j <;>
    simp [frameRaw, integerFrame, latticeVec, Fin.sum_univ_eight, Generations.octB] <;> ring

theorem frameRaw_eq_latticeVec {D : VecZ} (hD : V171.FrameAdmissible D) :
    frameRaw D = latticeVec (V171.frameInverse D) := by
  rw [← V171.integerFrame_frameInverse hD, frameRaw_integerFrame]
  rw [V171.frameInverse_integerFrame]

theorem frameRaw_shellFrame (n : ℕ) (b : ShellIndex n) :
    frameRaw ((V171.shellFrameEquiv n b).val) = b.val := by
  rw [frameRaw_eq_latticeVec (V171.shellFrameEquiv n b).property.1]
  exact congrArg Subtype.val ((V171.shellFrameEquiv n).symm_apply_apply b)

/-- Division-free computation of the same raw multiplier. -/
def rawMultiplierFast (b : VecZ) : VecZ :=
  ![0,2*b 0*b 5+2*b 1*b 4,-2*b 0*b 6+2*b 2*b 4,
    -2*b 0*b 7+2*b 3*b 4,2*(b 0^2+b 4^2)-normSq b,
    -2*b 0*b 1+2*b 4*b 5,2*b 0*b 2+2*b 4*b 6,2*b 0*b 3+2*b 4*b 7]

def transverseFrame (D : VecZ) : Prop := (frameRaw D) 0 = 0 ∧ (frameRaw D) 4 = 0
instance (D : VecZ) : Decidable (transverseFrame D) := inferInstanceAs (Decidable (_ ∧ _))

def scalarFrame (D : VecZ) : Prop :=
  let a := rawMultiplierFast (frameRaw D)
  cm2 a = 0 ∧ cm3 a = 0 ∧ cm6 a = 0
instance (D : VecZ) : Decidable (scalarFrame D) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem scalarFrame_iff (D : VecZ) : scalarFrame D ↔ rawUnitTest (frameRaw D) := by
  unfold scalarFrame rawUnitTest
  rw [rawMultiplier_eq]
  rfl

def transverseCount (n : ℕ) : ℕ :=
  ((frameList n).filter (fun D => decide (transverseFrame D))).length

def scalarCount (n : ℕ) : ℕ :=
  ((frameList n).filter (fun D => decide (scalarFrame D))).length

theorem frame_indicator_count (n : ℕ) (p : VecZ → Prop) [DecidablePred p] :
    (∑ D ∈ frameFinset n, if p D then (1 : ℕ) else 0) =
      ((frameList n).filter (fun D => decide (p D))).length := by
  rw [Finset.sum_boole]
  rfl

end DesertOctavian.V201
