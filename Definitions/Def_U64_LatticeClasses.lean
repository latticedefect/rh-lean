-- GENERATED definitions from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.Walk.ip, YangMills.Walk.total, YangMills.Walk.wsum, YangMills.Walk.Contracts, YangMills.Walk.sqLoss, YangMills.Walk.var, YangMills.HalfStepFamily, YangMills.HalfStepFamily.casesOn, YangMills.HalfStepFamily.rec, YangMills.HalfStepFamily.noConfusion, YangMills.HalfStepFamily.mk, YangMills.HalfStepFamily.mk.noConfusion, YangMills.HalfStepFamily.q, YangMills.HalfStepFamily.count, YangMills.HalfStepFamily.mass, YangMills.HalfStepFamily.mass_pos, YangMills.HalfStepFamily.ward, YangMills.HalfStepFamily.balance, YangMills.HalfStepFamily.walk, YangMills.HalfStepFamily.Ramanujan, YangMills.HalfStepFamily.kappa, YangMills.HalfStepFamily.r, YangMills.oneClass, YangMills.level11_two, YangMills.level11_three, YangMills.brandt167, YangMills.mass167, YangMills.brandt167_ward, YangMills.brandt167_balance, YangMills.mass167_pos, YangMills.level167_two, YangMills.cert167N, YangMills.cert167a, YangMills.cert167V, YangMills.brandt167_three, YangMills.brandt167_three_ward, YangMills.brandt167_three_balance, YangMills.level167_three, YangMills.cert167N3, YangMills.cert167a3, YangMills.cert167V3
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Unique
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- The pairing with the weights: `Σ π_i u_i v_i`. -/
def ip (u v : ι → ℝ) : ℝ := ∑ i, w.π i * (u i * v i)

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- The total weight. -/
def total : ℝ := ∑ i, w.π i

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- The weighted sum of an observable: its pairing with the constant `1`. -/
def wsum (u : ι → ℝ) : ℝ := ∑ i, w.π i * u i

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **One step contracts the square norm by `κ` off the constants**: on the observables with weighted sum zero. -/
def Contracts (κ : ℝ) : Prop :=
  ∀ u : ι → ℝ, w.wsum u = 0 → w.ip (w.step u) (w.step u) ≤ κ * w.ip u u

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The loss of the square norm in one step.** For the walk `P = e^{−hH}` this is the `D_k` of
`YMGap/LossContraction.lean` at the vector `P^k u`. -/
def sqLoss (u : ι → ℝ) : ℝ := w.ip u u - w.ip (w.step u) (w.step u)

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- The square norm of the observable with its weighted mean removed. -/
def var (u : ι → ℝ) : ℝ := w.ip u u - w.wsum u ^ 2 / w.total

end

end YangMills.Walk

namespace YangMills

noncomputable section
open Finset

/-- **A family of lattice classes with half-steps of norm `q`.** `ι` indexes the classes (the shapes of the
lattices). A lattice of class `i` has `q + 1` half-step sublattices, `count i j` of them of class `j`; `mass` is
the weight of a class. For the left ideal classes of a quaternion order of level `p`, `count` is the Brandt matrix
`B_q(p)` and `mass i` is the reciprocal of the number of units of the class. -/
structure HalfStepFamily (ι : Type*) [Fintype ι] where
  q : ℕ
  count : ι → ι → ℕ
  mass : ι → ℝ
  mass_pos : ∀ i, 0 < mass i
  /-- Ward: every lattice has `q + 1` half-step sublattices. -/
  ward : ∀ i, ∑ j, count i j = q + 1
  /-- Eichler: the counts are symmetric for the masses. -/
  balance : ∀ i j, mass i * (count i j : ℝ) = mass j * (count j i : ℝ)

end

end YangMills

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The walk of the family**: from a lattice to one of its `q + 1` half-step sublattices, each with the same
chance. On an observable of the class, its step is the average over the half-steps. -/
def walk : Walk ι :=
  Walk.ofRowSum F.mass (fun i j => (F.count i j : ℝ)) ((F.q : ℝ) + 1) F.mass_pos
    (fun _ _ => Nat.cast_nonneg _) (by positivity) (fun i => by exact_mod_cast F.ward i) F.balance

end

end YangMills.HalfStepFamily

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The bound of Ramanujan and Deligne for the family** (a hypothesis in general). On the observables with
weighted sum zero, the sum over the half-steps is at most `2√q` in norm:
`Σ m_i (Σ_j count i j · u_j)² ≤ 4q Σ m_i u_i²`. -/
def Ramanujan : Prop :=
  ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ 4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2

end

end YangMills.HalfStepFamily

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- The contraction of one averaged half-step: `4q/(q + 1)²`. -/
def kappa : ℝ := 4 * (F.q : ℝ) / ((F.q : ℝ) + 1) ^ 2

end

end YangMills.HalfStepFamily

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- Its square root, `2√q/(q + 1)`. -/
def r : ℝ := 2 * Real.sqrt F.q / ((F.q : ℝ) + 1)

end

end YangMills.HalfStepFamily

namespace YangMills

noncomputable section
open Finset

/-- **One class.** A lattice all of whose half-step sublattices have its own shape: `ℤ⁴` with the integer
quaternions (`YMGap/HalfBlock.lean`), `E₈` with the octonions or the icosians (`YMGap/E8Block.lean`). -/
def oneClass (q : ℕ) : HalfStepFamily Unit where
  q := q
  count := fun _ _ => q + 1
  mass := fun _ => 1
  mass_pos := fun _ => one_pos
  ward := fun _ => by simp
  balance := fun _ _ => rfl

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- **Level 11, half-steps of norm 2.** The quaternion algebra ramified at `11` and `∞` has two classes of
maximal lattices; the Brandt matrix is `B₂(11) = (1 2; 3 0)` and the classes have `4` and `6` units, so the
masses are in the ratio `3 : 2` (Sage, `BrandtModule(11)`: `hecke_matrix(2)`, `monodromy_weights()`). -/
def level11_two : HalfStepFamily (Fin 2) where
  q := 2
  count := ![![1, 2], ![3, 0]]
  mass := ![3, 2]
  mass_pos := by
    intro i
    fin_cases i <;> simp
  ward := by decide
  balance := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- **Level 11, half-steps of norm 3**: `B₃(11) = (2 2; 3 1)`. -/
def level11_three : HalfStepFamily (Fin 2) where
  q := 3
  count := ![![2, 2], ![3, 1]]
  mass := ![3, 2]
  mass_pos := by
    intro i
    fin_cases i <;> simp
  ward := by decide
  balance := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- **The Brandt matrix `B₂(167)`**: the fifteen classes of maximal lattices of the quaternion algebra ramified at
`167` and `∞`, and for each the classes of its three half-step sublattices of norm 2 (Sage,
`BrandtModule(167).hecke_matrix(2)`). -/
def brandt167 : Fin 15 → Fin 15 → ℕ :=
  ![![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]]

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- Six times the masses of the fifteen classes: the classes have `4`, `2` or `6` units (Sage,
`monodromy_weights()` = `(2, 1, …, 1, 3, 1, 1, 1)`). -/
def mass167 : Fin 15 → ℕ := ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- Ward at 167: every one of the fifteen lattices has three half-step sublattices of norm 2. -/
theorem brandt167_ward : ∀ i, ∑ j, brandt167 i j = 2 + 1 := by decide +kernel

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- Eichler at 167: the matrix is symmetric for the masses. -/
theorem brandt167_balance : ∀ i j, mass167 i * brandt167 i j = mass167 j * brandt167 j i := by
  decide +kernel

end

end YangMills

namespace YangMills

noncomputable section
open Finset

theorem mass167_pos : ∀ i, 0 < mass167 i := by decide +kernel

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- **Level 167, half-steps of norm 2: the fifteen classes.** -/
def level167_two : HalfStepFamily (Fin 15) where
  q := 2
  count := brandt167
  mass := fun i => (mass167 i : ℝ)
  mass_pos := fun i => by exact_mod_cast mass167_pos i
  ward := brandt167_ward
  balance := fun i j => by exact_mod_cast brandt167_balance i j

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- The certificate at `(167, 2)`: a positive integer `N`, nonnegative integers `a_k` and integer vectors `v_k`,
`k < 14`, with `N · G = Σ a_k v_k v_kᵀ` for the integer matrix `G = 83 (8 M − Bᵀ M B) + m mᵀ` (`B = B₂(167)`, `m`
the masses, `M` their diagonal matrix, `83 = Σ m`). Computed by the rational `LDLᵀ` elimination in Sage
(`scripts/cert167.sage`); the identity is checked here by the kernel (`cert167_entry`). -/
def cert167N : ℤ := 508345537070869510129187150907134312175291120

end

end YangMills

namespace YangMills

noncomputable section
open Finset

def cert167a : Fin 14 → ℤ :=
    ![14593651781938837611364224427956008961970080, 1564952322869410234810375487752388557937360,
      630810097357197182401867843664897220075040, 58430710310491936234926485279635046474160,
      2992672820268688589698165912726899945360, 146870589708718001782630939991695108440,
      143906737796767972420292713995927741995, 8642972924889909435246398013278202229,
      912863441166481160801245940335549660944, 53407725255031855502264929204565193192,
      709897599401535969058567875923983912, 10385722025956578429390242005677080,
      67203344375889869451053612648974320, 662318456363005911950821022834794725929614281360]

end

end YangMills

namespace YangMills

noncomputable section
open Finset

def cert167V : Fin 14 → Fin 15 → ℤ :=
  ![![209, -80, -80, -80, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3],
    ![0, 774, -62, -62, -191, 18, -191, 18, 18, -191, 18, -203, 18, 18, 18],
    ![0, 0, 1037, -511, 5, 36, 5, 36, 36, 5, -351, -19, -351, 36, 36],
    ![0, 0, 0, 4178, 20, -1930, 20, -893, -893, 20, -367, -76, -367, 144, 144],
    ![0, 0, 0, 0, 20247, 424, -8999, -3774, 404, -643, -3764, -899, 414, -3794, 384],
    ![0, 0, 0, 0, 0, 85132, 2968, -26571, -26995, -18127, -878, 382, -1302, 3031, -17640],
    ![0, 0, 0, 0, 0, 0, 82656, -5513, -17321, -4067, -27664, -6629, 3094, -28028, 3472],
    ![0, 0, 0, 0, 0, 0, 0, 354365, -129763, -18529, -20048, -1855, 2786, -92092, -94864],
    ![0, 0, 0, 0, 0, 0, 0, 0, 32086, -2647, -2864, -265, 398, -13156, -13552],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 147730, -1371, -39691, -60923, -4931, -40814],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1206963, -40207, -358541, -500777, -307438],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5048911, -2463190, -1023613, -1562108],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2238314, -772585, -1465729],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]]

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- **The Brandt matrix `B₃(167)`**: for each of the fifteen classes, the classes of its four half-step
sublattices of norm 3 (Sage, `BrandtModule(167).hecke_matrix(3)`). In the thesis the norm 3 is the strong
sector. -/
def brandt167_three : Fin 15 → Fin 15 → ℕ :=
  ![![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

end

end YangMills

namespace YangMills

noncomputable section
open Finset

theorem brandt167_three_ward : ∀ i, ∑ j, brandt167_three i j = 3 + 1 := by decide +kernel

end

end YangMills

namespace YangMills

noncomputable section
open Finset

theorem brandt167_three_balance :
    ∀ i j, mass167 i * brandt167_three i j = mass167 j * brandt167_three j i := by
  decide +kernel

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- **Level 167, half-steps of norm 3: the fifteen classes.** -/
def level167_three : HalfStepFamily (Fin 15) where
  q := 3
  count := brandt167_three
  mass := fun i => (mass167 i : ℝ)
  mass_pos := fun i => by exact_mod_cast mass167_pos i
  ward := brandt167_three_ward
  balance := fun i j => by exact_mod_cast brandt167_three_balance i j

end

end YangMills

namespace YangMills

noncomputable section
open Finset

/-- The certificate at `(167, 3)`: `N · G = Σ a_k v_k v_kᵀ` for `G = 83 (12 M − Bᵀ M B) + 4 m mᵀ`, `B = B₃(167)`
(`sage scripts/cert167.sage 3`). -/
def cert167N3 : ℤ := 107519565181824083407155030657603947350314671374711508260551020518158900

end

end YangMills

namespace YangMills

noncomputable section
open Finset

def cert167a3 : Fin 14 → ℤ :=
    ![1908631334588593196576716520549182497342863988900204288648834683754300,
      226309143958361764736953530293688781827796730112452794225504683930867,
      3322582341148739313747297942805438635122721517592261508479740386093,
      5226534019784533751962041707783836055249224859133894507720939933180,
      103304594589692603328122074893067831594735795559076033865074134580,
      24670111385769914080131202076737887362799248487538754917372200,
      572194075305745768180933995689755341054014570423305275791385,
      11223839770873446060213628976142217080078220873631610436515,
      2889896901356107031214376764666565039191016251857399390863800,
      23651811359777339913670537574870833995771088227600635431700,
      1204581812753780866196179954512286593269359234777172330680,
      210688360506973294110272402119125740204827109364519829080,
      35326441852701435848048354580787534662871505186890009620,
      40447022731415111872896449737354214729852785183411294870876633201947964980]

end

end YangMills

namespace YangMills

noncomputable section
open Finset

def cert167V3 : Fin 14 → Fin 15 → ℤ :=
  ![![338, 12, 12, 12, 12, 12, 12, -71, -71, -71, 12, 4, -71, -154, 12],
    ![0, 1400, -121, 48, -121, 48, -121, -284, -284, 54, -121, 16, -284, 60, -290],
    ![0, 0, 11511, 432, -1089, -2368, -1089, -1156, -1156, -2314, 311, 144, 244, 540, -4010],
    ![0, 0, 0, 8010, -847, -847, -847, 522, 522, 474, -2174, -1167, -2084, -2138, 576],
    ![0, 0, 0, 0, 64709, -15391, -15391, 1116, -6894, -14178, 508, 129, -7862, 1966, -8712],
    ![0, 0, 0, 0, 0, 3726821, -1385190, 165149, 26630, -1405438, -1054333, 11610, 4219, 176940, -266408],
    ![0, 0, 0, 0, 0, 0, 25109320, -2691271, -180339, -11508440, -2215150, 101910, -4517970, 1553140, -5651200],
    ![0, 0, 0, 0, 0, 0, 0, 189994239, -83697349, -5257060, -17004290, 4953450, -55769530, 3667780, -36887240],
    ![0, 0, 0, 0, 0, 0, 0, 0, 10629689, -525706, -1700429, 495345, -5576953, 366778, -3688724],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 106488297, -10966666, 4690262, -14496849, -33250034, -52465010],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 417425195, -218705986, -122534568, -7661456, -68523185],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 608832237, -197381854, -467362753, 55912370],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2489541130, -1102559549, -1386981581],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]]

end

end YangMills
