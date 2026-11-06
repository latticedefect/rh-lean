-- GENERATED definitions from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.ssCount, RH.Plans.FillM8.BrandtCert, RH.Plans.FillM8.BrandtCert.mk, RH.Plans.FillM8.BrandtCert.B, RH.Plans.FillM8.BrandtCert.mass, RH.Plans.FillM8.BrandtCert.fr, RH.Plans.FillM8.mkMat, RH.Plans.FillM8.BrandtCert.Good, RH.Plans.FillM8.BrandtCert.good_mass_sum, RH.Plans.FillM8.BrandtCert.good_pos, RH.Plans.FillM8.BrandtCert.good_nonneg, RH.Plans.FillM8.BrandtCert.good_row, RH.Plans.FillM8.BrandtCert.good_sa, RH.Plans.FillM8.BrandtCert.good_invol, RH.Plans.FillM8.BrandtCert.good_mass_fr, RH.Plans.FillM8.BrandtCert.good_B_fr, RH.Plans.FillM8.BrandtCert.nonempty, RH.Plans.FillM8.BrandtCert.toLevelData, RH.Plans.FillM8.BrandtCert.cascadeLevel, RH.Plans.FillM8.RamCert, RH.Plans.FillM8.RamCert.mk, RH.Plans.FillM8.RamCert.L, RH.Plans.FillM8.RamCert.D, RH.Plans.FillM8.mkLow, RH.Plans.FillM8.BrandtCert.Ncert, RH.Plans.FillM8.RamCert.Good, RH.Plans.FillM8.LevelBundle, RH.Plans.FillM8.c11, RH.Plans.FillM8.r11, RH.Plans.FillM8.c13, RH.Plans.FillM8.r13, RH.Plans.FillM8.c17, RH.Plans.FillM8.r17, RH.Plans.FillM8.c19, RH.Plans.FillM8.r19, RH.Plans.FillM8.c23, RH.Plans.FillM8.good23, RH.Plans.FillM8.r23, RH.Plans.FillM8.LD23, RH.Plans.FillM8.c29, RH.Plans.FillM8.r29, RH.Plans.FillM8.c31, RH.Plans.FillM8.r31, RH.Plans.FillM8.c37, RH.Plans.FillM8.r37, RH.Plans.FillM8.c41, RH.Plans.FillM8.r41, RH.Plans.FillM8.c43, RH.Plans.FillM8.r43, RH.Plans.FillM8.c47, RH.Plans.FillM8.good47, RH.Plans.FillM8.r47, RH.Plans.FillM8.LD47, RH.Plans.FillM8.c53, RH.Plans.FillM8.r53, RH.Plans.FillM8.c59, RH.Plans.FillM8.r59, RH.Plans.FillM8.c61, RH.Plans.FillM8.r61, RH.Plans.FillM8.c67, RH.Plans.FillM8.good67, RH.Plans.FillM8.r67, RH.Plans.FillM8.c71, RH.Plans.FillM8.r71, RH.Plans.FillM8.c73, RH.Plans.FillM8.r73, RH.Plans.FillM8.c79, RH.Plans.FillM8.r79, RH.Plans.FillM8.c83, RH.Plans.FillM8.r83, RH.Plans.FillM8.c89, RH.Plans.FillM8.r89, RH.Plans.FillM8.c97, RH.Plans.FillM8.r97, RH.Plans.FillM8.c101, RH.Plans.FillM8.r101, RH.Plans.FillM8.c103, RH.Plans.FillM8.r103, RH.Plans.FillM8.c107, RH.Plans.FillM8.good107, RH.Plans.FillM8.r107, RH.Plans.FillM8.LD107, RH.Plans.FillM8.c109, RH.Plans.FillM8.r109, RH.Plans.FillM8.c113, RH.Plans.FillM8.r113, RH.Plans.FillM8.c127, RH.Plans.FillM8.r127, RH.Plans.FillM8.c131, RH.Plans.FillM8.r131, RH.Plans.FillM8.c137, RH.Plans.FillM8.r137, RH.Plans.FillM8.c139, RH.Plans.FillM8.r139, RH.Plans.FillM8.c149, RH.Plans.FillM8.r149, RH.Plans.FillM8.c151, RH.Plans.FillM8.r151, RH.Plans.FillM8.c157, RH.Plans.FillM8.r157, RH.Plans.FillM8.c163, RH.Plans.FillM8.r163, RH.Plans.FillM8.c167, RH.Plans.FillM8.good167, RH.Plans.FillM8.r167, RH.Plans.FillM8.c173, RH.Plans.FillM8.r173, RH.Plans.FillM8.c179, RH.Plans.FillM8.r179, RH.Plans.FillM8.c181, RH.Plans.FillM8.r181, RH.Plans.FillM8.c191, RH.Plans.FillM8.r191, RH.Plans.FillM8.c193, RH.Plans.FillM8.r193, RH.Plans.FillM8.c197, RH.Plans.FillM8.r197, RH.Plans.FillM8.c199, RH.Plans.FillM8.r199, RH.Plans.FillM8.c211, RH.Plans.FillM8.r211, RH.Plans.FillM8.c223, RH.Plans.FillM8.r223, RH.Plans.FillM8.c227, RH.Plans.FillM8.good227, RH.Plans.FillM8.r227, RH.Plans.FillM8.LD227, RH.Plans.FillM8.c229, RH.Plans.FillM8.r229, RH.Plans.FillM8.c233, RH.Plans.FillM8.r233, RH.Plans.FillM8.c239, RH.Plans.FillM8.r239, RH.Plans.FillM8.c241, RH.Plans.FillM8.r241, RH.Plans.FillM8.c251, RH.Plans.FillM8.r251, RH.Plans.FillM8.c257, RH.Plans.FillM8.r257, RH.Plans.FillM8.c263, RH.Plans.FillM8.good263, RH.Plans.FillM8.r263, RH.Plans.FillM8.LD263, RH.Plans.FillM8.c269, RH.Plans.FillM8.r269, RH.Plans.FillM8.c271, RH.Plans.FillM8.r271, RH.Plans.FillM8.c277, RH.Plans.FillM8.r277, RH.Plans.FillM8.c281, RH.Plans.FillM8.r281, RH.Plans.FillM8.c283, RH.Plans.FillM8.r283, RH.Plans.FillM8.c293, RH.Plans.FillM8.good293, RH.Plans.FillM8.r293, RH.Plans.FillM8.LD293, RH.Plans.FillM8.levelPrimes, RH.CascadeBridge.CascadeLevel.rescale, RH.Plans.FillM8.BrandtCert.rescale_pos, RH.Plans.FillM8.BrandtCert.normLevel, RH.Plans.FillM8.N23, RH.Plans.FillM8.N67, RH.Plans.FillM8.N107, RH.Plans.FillM8.N167, RH.Plans.FillM8.Map23.emb, RH.Plans.FillM8.Map23.s, RH.Plans.FillM8.Map23.K23, RH.Plans.FillM8.Map23.K67, RH.Plans.FillM8.Map23.B23T, RH.Plans.FillM8.Map23.B67T, RH.Plans.FillM8.Map23.x23, RH.Plans.FillM8.Map23.x67, RH.Plans.FillM8.Map23.q23, RH.Plans.FillM8.Map23.q67, RH.Plans.FillM8.Map23.lam, RH.Plans.FillM8.Map23.α, RH.Plans.FillM8.Map23.fr67, RH.Plans.FillM8.Deg501.formC, RH.Plans.FillM8.Deg501.formC_apply, RH.Plans.FillM8.Deg501.pull, RH.EsTower.LevelData.KC, RH.EsTower.LevelData.KC_eq, RH.EsTower.LevelData.KC_symm, RH.EsTower.LevelData.KC_fr, RH.EsTower.LevelData.BKC, RH.EsTower.LevelData.KC_form, RH.EsTower.LevelData.toCascadeLevelC, RH.Plans.FillM8.BrandtCert.GoodW, RH.Plans.FillM8.BrandtCert.toLevelDataW, RH.Plans.FillM8.Deg501.c501, RH.Plans.FillM8.Deg501.deg501, RH.Plans.FillM8.Deg501.good501, RH.Plans.FillM8.Deg501.LD501, RH.Plans.FillM8.Deg501.N501, RH.Plans.FillM8.Deg501.C167, RH.Plans.FillM8.Deg501.m167, RH.Plans.FillM8.Deg501.m501, RH.Plans.FillM8.Deg501.B167, RH.Plans.FillM8.Deg501.B501, RH.Plans.FillM8.Deg501.e501, RH.CascadeBridge.CascadeLevel.scaleForm, RH.Plans.FillM8.Deg501.towerLevel, RH.Plans.FillM8.Deg501.c835, RH.Plans.FillM8.Deg501.deg835, RH.Plans.FillM8.Deg501.good835
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_CascadeBridge
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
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

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The number of supersingular `j`-invariants in characteristic `q` (Deuring–Eichler), `q ≥ 5` prime. -/
def ssCount (q : ℕ) : ℕ := q / 12 + (if q % 12 = 1 then 0 else if q % 12 = 11 then 2 else 1)

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- Integer data of one level: the Brandt matrix `B₂(q)`, the masses `12/|Aut|`, the Fricke involution. -/
structure BrandtCert (n : ℕ) where
  B : Fin n → Fin n → ℤ
  mass : Fin n → ℤ
  fr : Fin n → Fin n

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- Build the entries from rows (missing entries are `0`); used so the data files stay compact. (A plain function type,
not `Matrix`, so that `Decidable (∀ i j, ...)` is found.) -/
def mkMat (n : ℕ) (rows : List (List ℤ)) : Fin n → Fin n → ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- **The decidable checks at level `q`**: dimension = number of supersingular classes; Eichler's mass formula
`Σ 12/|Aut| = (q-1)/2`; masses positive; entries nonnegative; row sums `ℓ + 1 = 3`; mass-self-adjointness
`m_i B_ij = m_j B_ji`; the Fricke involution is an involution, preserves masses and is a symmetry of `B`. -/
abbrev BrandtCert.Good {n : ℕ} (c : BrandtCert n) (q : ℕ) : Prop :=
  n = ssCount q ∧
  2 * ∑ i, c.mass i = (q : ℤ) - 1 ∧
  (∀ i, 0 < c.mass i) ∧
  (∀ i j, 0 ≤ c.B i j) ∧
  (∀ i, ∑ j, c.B i j = 3) ∧
  (∀ i j, c.mass i * c.B i j = c.mass j * c.B j i) ∧
  (∀ i, c.fr (c.fr i) = i) ∧
  (∀ i, c.mass (c.fr i) = c.mass i) ∧
  (∀ i j, c.B (c.fr i) (c.fr j) = c.B i j)

end

end RH.FillM8

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_mass_sum (hg : c.Good q) : 2 * ∑ i, c.mass i = (q : ℤ) - 1 := hg.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_pos (hg : c.Good q) : ∀ i, 0 < c.mass i := hg.2.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_nonneg (hg : c.Good q) : ∀ i j, 0 ≤ c.B i j := hg.2.2.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_row (hg : c.Good q) : ∀ i, ∑ j, c.B i j = 3 := hg.2.2.2.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_sa (hg : c.Good q) : ∀ i j, c.mass i * c.B i j = c.mass j * c.B j i := hg.2.2.2.2.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_invol (hg : c.Good q) : ∀ i, c.fr (c.fr i) = i := hg.2.2.2.2.2.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_mass_fr (hg : c.Good q) : ∀ i, c.mass (c.fr i) = c.mass i := hg.2.2.2.2.2.2.2.1

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem good_B_fr (hg : c.Good q) : ∀ i j, c.B (c.fr i) (c.fr j) = c.B i j := hg.2.2.2.2.2.2.2.2

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem nonempty (hq : q.Prime) (hg : c.Good q) : Nonempty (Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := c.good_mass_sum hg
  simp at this
  have := hq.two_le
  omega

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- **`LevelData q` from a good certificate**: `ι = Fin n`, `m` = the masses, `B_2` = the Brandt matrix, `primes = {2}`. -/
noncomputable def toLevelData (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) : LevelData (Fin n) where
  q := q
  m := fun i => (c.mass i : ℝ)
  B := fun _ => (Matrix.of c.B).map (Int.cast : ℤ → ℝ)
  primes := {2}
  ℓ₀ := 2
  ℓ₀_mem := Set.mem_singleton 2
  facts :=
    { q_prime := hq
      primes_prime := fun ℓ hℓ => by
        rw [Set.mem_singleton_iff.mp hℓ]; exact ⟨Nat.prime_two, fun h => hq2 h.symm⟩
      m_pos := fun i => by exact_mod_cast c.good_pos hg i
      nonneg := fun ℓ _ i j => by
        simp only [Matrix.map_apply, Matrix.of_apply]; exact_mod_cast c.good_nonneg hg i j
      rowSum := fun ℓ hℓ i => by
        rw [Set.mem_singleton_iff.mp hℓ]
        have h : ((∑ j, c.B i j : ℤ) : ℝ) = 3 := by exact_mod_cast c.good_row hg i
        push_cast at h
        simp only [Matrix.map_apply, Matrix.of_apply]
        rw [h]; norm_num
      selfAdj := fun ℓ _ i j => by
        simp only [Matrix.map_apply, Matrix.of_apply]; exact_mod_cast c.good_sa hg i j }
  fr := c.fr
  fr_invol := c.good_invol hg
  m_fr := fun i => by simp only [c.good_mass_fr hg i]
  B_fr := fun ℓ _ i j => by simp only [Matrix.map_apply, Matrix.of_apply, c.good_B_fr hg i j]
  B_comm := fun ℓ _ => rfl

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- **The cascade level at `q`**, with `hodge` proved (Perron–Frobenius, no Ramanujan, no Eichler–Shimura). -/
noncomputable def cascadeLevel (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) : CascadeLevel :=
  have := c.nonempty hq hg
  (c.toLevelData hq hq2 hg).toCascadeLevel

end

end RH.FillM8.BrandtCert

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The rational `LDLᵀ` certificate of one level. -/
structure RamCert (n : ℕ) where
  L : Matrix (Fin n) (Fin n) ℚ
  D : Fin n → ℚ

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- Unit lower triangular `L` from its strictly lower part (row `i` lists the entries `L i 0 … L i (i-1)`). -/
def mkLow (n : ℕ) (rows : List (List ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if j.val < i.val then (rows.getD i.val []).getD j.val 0 else if j = i then 1 else 0

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- `N = s · M (8 − B²) + m mᵀ`, `s = Σ m`. -/
def BrandtCert.Ncert {n : ℕ} (c : BrandtCert n) : Matrix (Fin n) (Fin n) ℚ :=
  (∑ i, (c.mass i : ℚ)) • (diagonal (fun i => (c.mass i : ℚ)) *
    ((8 : ℚ) • 1 - (Matrix.of c.B).map (Int.cast : ℤ → ℚ) * (Matrix.of c.B).map (Int.cast : ℤ → ℚ)))
  + vecMulVec (fun i => (c.mass i : ℚ)) (fun i => (c.mass i : ℚ))

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The decidable check: `N = L D Lᵀ` over `ℚ` with `D ≥ 0`. -/
abbrev RamCert.Good {n : ℕ} (r : RamCert n) (c : BrandtCert n) : Prop :=
  c.Ncert = r.L * diagonal r.D * r.Lᵀ ∧ ∀ i, 0 ≤ r.D i

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- **What "a proved level at `q`" means here**: integer data `c` passing the kernel checks (`Good`), an exact `LDLᵀ`
Ramanujan certificate `r` passing its kernel check, and a `CascadeLevel` at `q` (Hecke primes `{2}`) of dimension `n` with
`hodge` and `pos` proved. -/
def LevelBundle (q : ℕ) : Prop :=
  ∃ (n : ℕ) (c : BrandtCert n) (r : RamCert n), c.Good q ∧ r.Good c ∧ n = ssCount q ∧
    ∃ CL : CascadeLevel, CL.level = q ∧ CL.primes = {2} ∧ Module.finrank ℝ CL.V = n ∧
      HodgeHyp CL.B CL.H ∧ 0 < CL.B CL.H CL.H

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c11 : BrandtCert 2 := ⟨mkMat 2 [[0, 3], [2, 1]],
  ![2, 3], ![0, 1]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r11 : RamCert 2 := ⟨mkLow 2 [[], [(-1)]],
  ![24, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c13 : BrandtCert 1 := ⟨mkMat 1 [[3]],
  ![6], ![0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r13 : RamCert 1 := ⟨mkLow 1 [[]],
  ![0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c17 : BrandtCert 2 := ⟨mkMat 2 [[0, 3], [1, 2]],
  ![2, 6], ![0, 1]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r17 : RamCert 2 := ⟨mkLow 2 [[], [(-1)]],
  ![84, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c19 : BrandtCert 2 := ⟨mkMat 2 [[2, 1], [2, 1]],
  ![6, 3], ![0, 1]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r19 : RamCert 2 := ⟨mkLow 2 [[], [(-1)]],
  ![144, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c23 : BrandtCert 3 := ⟨mkMat 3 [[0, 0, 3], [0, 1, 2], [1, 1, 1]],
  ![2, 3, 6], ![0, 1, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good23 : c23.Good 23 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r23 : RamCert 3 := ⟨mkLow 3 [[], [(-10/19)], [(-9/19), (-1)]],
  ![114, (2706/19), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

noncomputable def LD23 : LevelData (Fin 3) := c23.toLevelData (by norm_num) (by norm_num) good23

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c29 : BrandtCert 3 := ⟨mkMat 3 [[0, 3, 0], [1, 0, 2], [0, 2, 1]],
  ![2, 6, 6], ![0, 1, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r29 : RamCert 3 := ⟨mkLow 3 [[], [(1/12)], [(-13/12), (-1)]],
  ![144, 119, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c31 : BrandtCert 3 := ⟨mkMat 3 [[1, 1, 1], [1, 2, 0], [2, 0, 1]],
  ![6, 6, 3], ![0, 1, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r31 : RamCert 3 := ⟨mkLow 3 [[], [(-13/22)], [(-9/22), (-1)]],
  ![396, (1845/11), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c37 : BrandtCert 3 := ⟨mkMat 3 [[1, 1, 1], [1, 0, 2], [1, 2, 0]],
  ![6, 6, 6], ![0, 2, 1]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r37 : RamCert 3 := ⟨mkLow 3 [[], [(-1/2)], [(-1/2), (-1)]],
  ![576, 216, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c41 : BrandtCert 4 := ⟨mkMat 4 [[0, 3, 0, 0], [1, 0, 0, 2], [0, 0, 2, 1], [0, 2, 1, 0]],
  ![2, 6, 6, 6], ![0, 1, 2, 3]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r41 : RamCert 4 := ⟨mkLow 4 [[], [(1/17)], [(1/17), (-29/22)], [(-19/17), (7/22), (-1)]],
  ![204, (2640/17), (1380/11), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c43 : BrandtCert 4 := ⟨mkMat 4 [[1, 2, 0, 0], [1, 0, 1, 1], [0, 1, 0, 2], [0, 1, 2, 0]],
  ![3, 6, 6, 6], ![0, 1, 3, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r43 : RamCert 4 := ⟨mkLow 4 [[], [(-1/3)], [(-1/3), (-1/2)], [(-1/3), (-1/2), (-1)]],
  ![324, 504, 252, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c47 : BrandtCert 5 := ⟨mkMat 5 [[0, 0, 0, 0, 3], [0, 2, 1, 0, 0], [0, 1, 1, 0, 1], [0, 0, 0, 1, 2], [1, 0, 1, 1, 0]],
  ![2, 6, 6, 3, 6], ![0, 1, 2, 3, 4]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good47 : c47.Good 47 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r47 : RamCert 5 := ⟨mkLow 5 [[], [(2/39)], [(-7/13), (-105/127)], [(-22/39), (7/127), (-157/323)], [(2/39), (-29/127), (-166/323), (-1)]],
  ![234, (5842/13), (44574/127), (63066/323), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

noncomputable def LD47 : LevelData (Fin 5) := c47.toLevelData (by norm_num) (by norm_num) good47

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c53 : BrandtCert 5 := ⟨mkMat 5 [[0, 3, 0, 0, 0], [1, 0, 0, 1, 1], [0, 0, 1, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0]],
  ![2, 6, 6, 6, 6], ![0, 1, 2, 4, 3]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r53 : RamCert 5 := ⟨mkLow 5 [[], [(1/22)], [(1/22), (-39/71)], [(-6/11), (-16/71), (-1/2)], [(-6/11), (-16/71), (-1/2), (-1)]],
  ![264, (5538/11), (47112/71), 546, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c59 : BrandtCert 6 := ⟨mkMat 6 [[0, 3, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0], [0, 0, 1, 0, 0, 2], [0, 1, 0, 0, 0, 2], [0, 1, 0, 0, 2, 0], [0, 0, 1, 2, 0, 0]],
  ![2, 6, 3, 6, 6, 6], ![0, 1, 2, 3, 4, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r59 : RamCert 6 := ⟨mkLow 6 [[], [(2/49)], [(1/49), (5/157)], [(-27/49), (12/157), (-37/50)], [(-27/49), (-86/157), (7/100), (-13/16)], [(2/49), (-88/157), (-33/100), (-3/16), (-1)]],
  ![294, (27318/49), (69600/157), (5568/25), (609/4), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c61 : BrandtCert 5 := ⟨mkMat 5 [[1, 0, 0, 1, 1], [0, 2, 1, 0, 0], [0, 1, 0, 1, 1], [1, 0, 1, 0, 1], [1, 0, 1, 1, 0]],
  ![6, 6, 6, 6, 6], ![0, 1, 2, 4, 3]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r61 : RamCert 5 := ⟨mkLow 5 [[], [(1/26)], [(-9/26), (-45/83)], [(-9/26), (-19/83), (-1/2)], [(-9/26), (-19/83), (-1/2), (-1)]],
  ![936, (7470/13), (54360/83), 630, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c67 : BrandtCert 6 := ⟨mkMat 6 [[1, 2, 0, 0, 0, 0], [1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 2, 0], [0, 0, 0, 2, 0, 1], [0, 1, 1, 0, 1, 0]],
  ![3, 6, 6, 6, 6, 6], ![0, 1, 5, 4, 3, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good67 : c67.Good 67 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r67 : RamCert 6 := ⟨mkLow 6 [[], [(-5/14)], [(-5/14), (-8/27)], [(1/28), (-11/54), (-1/244)], [(1/28), (-11/54), (-163/244), (1/491)], [(-5/14), (-8/27), (-20/61), (-492/491), (-1)]],
  ![504, (5346/7), (2684/3), (145827/244), (97416/491), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c71 : BrandtCert 7 := ⟨mkMat 7 [[0, 0, 0, 3, 0, 0, 0], [0, 0, 1, 1, 1, 0, 0], [0, 2, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 2], [0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 2, 1, 0]],
  ![2, 6, 3, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r71 : RamCert 7 := ⟨mkLow 7 [[], [(-33/59)], [(1/59), (-53/215)], [(2/59), (12/215), (-186/499)], [(2/59), (12/215), (-186/499), (-581/1415)], [(-33/59), (-16/43), (-50/499), (-403/1415), (-1009/1112)], [(2/59), (-106/215), (-77/499), (-431/1415), (-103/1112), (-1)]],
  ![354, (45150/59), (20958/43), (297150/499), (140112/283), (227115/556), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c73 : BrandtCert 6 := ⟨mkMat 6 [[0, 1, 1, 0, 0, 1], [1, 2, 0, 0, 0, 0], [1, 0, 0, 1, 0, 1], [0, 0, 1, 0, 2, 0], [0, 0, 0, 2, 0, 1], [1, 0, 1, 0, 1, 0]],
  ![6, 6, 6, 6, 6, 6], ![0, 1, 5, 4, 3, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r73 : RamCert 6 := ⟨mkLow 6 [[], [(-11/31)], [(-5/31), (-35/78)], [(-5/31), (-2/39), (-2/353)], [(-5/31), (-2/39), (-236/353), (1/356)], [(-5/31), (-35/78), (-115/353), (-357/356), (-1)]],
  ![1116, (16848/31), (12708/13), (230688/353), (19278/89), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c79 : BrandtCert 7 := ⟨mkMat 7 [[0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 0, 0, 1, 1], [1, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0]],
  ![6, 6, 6, 6, 3, 6, 6], ![0, 1, 2, 3, 4, 6, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r79 : RamCert 7 := ⟨mkLow 7 [[], [(-11/54)], [(-11/54), (-55/269)], [(1/27), (-98/269), (-319/1284)], [(-2/9), (-6/269), (-305/1284), (-1555/5383)], [(-11/54), (-55/269), (-55/214), (-1914/5383), (-1/2)], [(-11/54), (-55/269), (-55/214), (-1914/5383), (-1/2), (-1)]],
  ![972, (3497/3), (300456/269), (209937/214), (2156076/5383), 819, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c83 : BrandtCert 8 := ⟨mkMat 8 [[0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 2, 1, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 2, 1, 0, 0], [0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 1, 0, 1, 0]],
  ![2, 6, 6, 6, 6, 3, 6, 6], ![0, 1, 2, 3, 4, 5, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r83 : RamCert 8 := ⟨mkLow 8 [[], [(-13/23)], [(-13/23), (-16/53)], [(2/69), (2/53), (-47/58)], [(2/69), (-21/53), (-5/29), (-2/37)], [(1/69), (1/53), (3/58), (7/74), (-8/31)], [(2/69), (-19/106), (-1/29), (-77/148), (-23/62), (-1/2)], [(2/69), (-19/106), (-1/29), (-77/148), (-23/62), (-1/2), (-1)]],
  ![414, (26076/23), (28536/53), (12136/29), (30504/37), (17466/31), 861, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c89 : BrandtCert 8 := ⟨mkMat 8 [[0, 0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 1, 2, 0, 0, 0], [0, 0, 2, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 1, 1, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r89 : RamCert 8 := ⟨mkLow 8 [[], [(1/37)], [(1/37), (-69/116)], [(1/37), (5/116), (5/47)], [(1/37), (5/116), (-207/235), (-79/240)], [(1/37), (5/116), (5/47), (-89/240), (-73/241)], [(-21/37), (-31/116), (-39/235), (-3/20), (-84/241), (-1/2)], [(-21/37), (-31/116), (-39/235), (-3/20), (-84/241), (-1/2), (-1)]],
  ![444, (30624/37), (15510/29), (63360/47), (2651/10), (735504/1205), 924, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c97 : BrandtCert 8 := ⟨mkMat 8 [[0, 1, 1, 0, 0, 0, 0, 1], [1, 2, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 1, 2, 0], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 2, 1, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 7, 6, 5, 4, 3, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r97 : RamCert 8 := ⟨mkLow 8 [[], [(-15/41)], [(-7/41), (-49/100)], [(1/41), (7/100), (-77/439)], [(-7/41), (-2/25), (-212/439), (-705/653)], [(-7/41), (-2/25), (-12/439), (61/1306), (1/9)], [(1/41), (7/100), (23/439), (33/653), (283/306), (-52/89)], [(-7/41), (-49/100), (-161/439), (-23/1306), (-623/306), (-37/89), (-1)]],
  ![1476, (28800/41), (31608/25), (376128/439), (88128/653), 1424, (436464/1513), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c101 : BrandtCert 9 := ⟨mkMat 9 [[0, 0, 0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 2, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 8, 7]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r101 : RamCert 9 := ⟨mkLow 9 [[], [(1/42)], [(1/42), (5/131)], [(1/42), (-79/131), (-237/670)], [(1/42), (-79/131), (5/134), (-635/2241)], [(1/42), (5/131), (3/134), (155/2241), (-3917/3830)], [(1/42), (5/131), (-247/670), (-553/747), (-987/3830), (-469/5011)], [(-4/7), (6/131), (-113/670), (-17/747), (537/3830), (-2271/5011), (-1/2)], [(-4/7), (6/131), (-113/670), (-17/747), (537/3830), (-2271/5011), (-1/2), (-1)]],
  ![504, (6550/7), (201000/131), (67230/67), (383000/747), (150330/383), (693600/5011), 1200, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c103 : BrandtCert 9 := ⟨mkMat 9 [[0, 1, 0, 1, 1, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1], [1, 0, 1, 1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 1, 2, 0, 0], [0, 0, 1, 0, 0, 1, 1, 0, 0]],
  ![6, 6, 6, 6, 3, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 8, 7, 6, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r103 : RamCert 9 := ⟨mkLow 9 [[], [(-16/35)], [(-3/14), (-10/79)], [(-3/14), (-45/79), (-195/773)], [(-8/35), (-48/79), (-50/773), (-1549/3003)], [(1/35), (6/79), (-132/773), (-250/1001), (-1095/1282)], [(1/35), (6/79), (-132/773), (23/3003), (227/641), (-3724/5647)], [(1/35), (6/79), (-132/773), (23/3003), (227/641), (122/5647), (-61/1862)], [(1/35), (6/79), (-132/773), (-250/1001), (-1095/1282), (-2045/5647), (-1801/1862), (-1)]],
  ![1260, (24174/35), (118269/79), (918918/773), (130764/1001), (863991/641), (1709316/5647), (826659/931), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c107 : BrandtCert 10 := ⟨mkMat 10 [[0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 1, 0, 0]],
  ![2, 3, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 9, 8, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good107 : c107.Good 107 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r107 : RamCert 10 := ⟨mkLow 10 [[], [(1/89)], [(-51/89), (2/75)], [(2/89), (1/45), (5/171)], [(-51/89), (2/75), (-6/19), (45/797)], [(2/89), (-28/75), (2/57), (33/797), (-179/408)], [(2/89), (1/45), (-65/342), (-443/1594), (-145/544), (-261/604)], [(2/89), (-28/75), (-7/38), (-216/797), (-23/1632), (-41/604), (-823/2333)], [(2/89), (-28/75), (-7/38), (-216/797), (-23/1632), (-41/604), (-219/2333), (-12903/18113)], [(2/89), (1/45), (-65/342), (-443/1594), (-145/544), (-261/604), (-1291/2333), (-5210/18113), (-1)]],
  ![534, (71550/89), (36252/25), (168964/171), (1037952/797), (16006/17), (370947/302), (2879967/2333), (13585596/18113), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

noncomputable def LD107 : LevelData (Fin 10) := c107.toLevelData (by norm_num) (by norm_num) good107

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c109 : BrandtCert 9 := ⟨mkMat 9 [[0, 1, 0, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1, 0, 1], [0, 1, 1, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 1, 0, 1, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 8, 7, 6, 5, 4, 3]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r109 : RamCert 9 := ⟨mkLow 9 [[], [(1/46)], [(1/46), (-87/235)], [(-4/23), (-8/47), (-10/37)], [(-4/23), (6/235), (-193/1036), (-9/166)], [(-4/23), (-8/47), (-45/1036), (-1/2), (-83/2225)], [(-4/23), (-8/47), (-45/1036), (-9/166), (-2487/11125), (-3029/8170)], [(-4/23), (6/235), (-193/1036), (-23/83), (-5269/11125), (-3923/8170), (-52487/165159)], [(-4/23), (-8/47), (-10/37), (-19/166), (-2954/11125), (-609/4085), (-112672/165159), (-1)]],
  ![1656, (38070/23), (335664/235), (53784/37), (901125/581), (529416/445), (26755758/20425), (1405138/2039), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c113 : BrandtCert 10 := ⟨mkMat 10 [[0, 0, 0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 9, 8, 7, 6, 5, 4]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r113 : RamCert 10 := ⟨mkLow 10 [[], [(1/47)], [(1/47), (1/48)], [(1/47), (-89/240), (1/35)], [(1/47), (-7/40), (-6/35), (-1/12)], [(-27/47), (1/40), (-6/35), (1/12), (-59/287)], [(1/47), (-7/40), (-6/35), (-1/2), (-138/287), (-197/600)], [(1/47), (-7/40), (-6/35), (-1/2), (-18/287), (11/1200), (-43/122)], [(-27/47), (1/40), (-6/35), (1/12), (1/287), (-5/8), (-225/793), (-139/470)], [(1/47), (-7/40), (-6/35), (-1/12), (-73/287), (-67/1200), (-577/1586), (-331/470), (-1)]],
  ![564, (80640/47), 1715, (4032/5), (8036/5), (57600/41), (22204/25), (78960/61), (2258508/3055), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c127 : BrandtCert 11 := ⟨mkMat 11 [[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1], [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]],
  ![6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 10, 9, 8, 7, 6, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r127 : RamCert 11 := ⟨mkLow 11 [[], [(1/107)], [(-19/107), (-101/270)], [(2/107), (-17/45), (-66/967)], [(-19/107), (-101/270), (-383/967), (-1297/4561)], [(-19/107), (1/45), (-12/967), (-841/4561), (-2986/8297)], [(2/107), (1/54), (35/967), (-851/4561), (-158/8297), (-8915/35687)], [(-19/107), (1/45), (-282/967), (60/4561), (-2009/16594), (-10178/35687), (-38441/47356)], [(-19/107), (1/45), (-282/967), (60/4561), (-2009/16594), (-1881/35687), (3407/94712), (-66893/117252)], [(2/107), (1/54), (35/967), (-851/4561), (-158/8297), (-618/35687), (-1717/47356), (1249/58626), (-852782/1760351)], [(-19/107), (1/45), (-12/967), (-841/4561), (-2986/8297), (-14095/35687), (-17803/94712), (-5873/13028), (-907569/1760351), (-1)]],
  ![1926, (102060/107), (6769/5), (1724058/967), (6272532/4561), (13489686/8297), (35801136/35687), (11080314/11839), (36967371/26056), (1354540698/1760351), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c131 : BrandtCert 12 := ⟨mkMat 12 [[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0]],
  ![2, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r131 : RamCert 12 := ⟨mkLow 12 [[], [(2/109)], [(1/109), (5/337)], [(2/109), (-208/337), (1/34)], [(2/109), (-99/337), (2/85), (-16/65)], [(2/109), (10/337), (3/170), (1/13), (-15/22)], [(2/109), (-99/337), (2/85), (-16/65), (-21/44), (-4/21)], [(2/109), (10/337), (-161/425), (6/65), (3/44), (2/35), (-177/415)], [(-63/109), (12/337), (9/425), (6/65), (3/44), (-7/15), (-7/415), (89/1539)], [(-63/109), (12/337), (9/425), (6/65), (3/44), (2/35), (-177/415), (-1366/1539), (-491/637)], [(2/109), (10/337), (-161/425), (-28/65), (-1/44), (-8/35), (-27/415), (-131/1539), (-73/637), (-1/2)], [(2/109), (10/337), (-161/425), (-28/65), (-1/44), (-8/35), (-27/415), (-131/1539), (-73/637), (-1/2), (-1)]],
  ![654, (131430/109), (331500/337), (12675/17), 1056, (16380/11), (10790/7), (480168/415), (331240/513), (8520/49), 1560, 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c137 : BrandtCert 12 := ⟨mkMat 12 [[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 11, 10, 9, 8, 7, 6, 5, 4]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r137 : RamCert 12 := ⟨mkLow 12 [[], [(1/57)], [(1/57), (5/176)], [(1/57), (5/176), (3/179)], [(-11/19), (3/88), (-158/895), (3/130)], [(1/57), (-13/44), (-156/895), (-6/35), 0], [(1/57), (5/176), (-161/895), (-23/130), (-5/21), (-7/158)], [(1/57), (-13/44), (4/179), (-159/910), (23/567), (-23/79), (-130/14949)], [(1/57), (-13/44), (4/179), (-159/910), (-107/567), (-11/158), (-7409/14949), (-14029/143632)], [(1/57), (5/176), (-161/895), (-23/130), (-5/567), (-7/158), (-379/1359), (-281281/574528), (-75079/287476)], [(1/57), (-13/44), (-156/895), (-6/35), (-130/567), (-26/79), (-152/1359), (-23903/143632), (-207433/359345), (-727890/1811581)], [(-11/19), (3/88), (-158/895), (3/130), (-71/189), (-35/158), (-523/4983), (-141519/574528), (-33179/205340), (-1083691/1811581), (-1)]],
  ![684, (23936/19), (45645/22), (371280/179), (115668/65), (64464/35), (1016532/553), (78135808/44847), (12217730/8977), (92390631/71869), (7395605268/9057905), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c139 : BrandtCert 12 := ⟨mkMat 12 [[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
  ![6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 11, 10, 9, 8, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r139 : RamCert 12 := ⟨mkLow 12 [[], [(-7/39)], [(2/117), (-37/96)], [(1/117), (1/96), (-45/161)], [(2/117), (1/48), (6/161), (37/1091)], [(-7/39), (-7/32), (-15/161), (-12/1091), (-1016/2769)], [(2/117), (1/48), (6/161), (-446/1091), (-971/5538), (-277/2734)], [(-7/39), (-1/64), (1/46), (35/1091), (-983/5538), (-577/2734), (-189/12371)], [(-7/39), (-7/32), (-9/23), (-147/1091), (67/1846), (-513/2734), (121/12371), (-51965/115521)], [(-7/39), (-7/32), (-9/23), (-147/1091), (67/1846), (-513/2734), (-2613/12371), (-953/38507), (-227793/718885)], [(-7/39), (-1/64), (1/46), (35/1091), (-983/5538), (-577/2734), (-2923/12371), (-11103/38507), (-160824/718885), (-66257/90876)], [(2/117), (1/48), (6/161), (-446/1091), (-971/5538), (-277/2734), (-6767/12371), (-27388/115521), (-330268/718885), (-24619/90876), (-1)]],
  ![2106, (26496/13), (11109/8), (6546/7), (2292732/1091), (754584/923), (2560797/1367), (23912847/12371), (49603065/38507), (1053434592/718885), (6245466/7573), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c149 : BrandtCert 13 := ⟨mkMat 13 [[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 12, 11, 10, 9, 8, 7]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r149 : RamCert 13 := ⟨mkLow 13 [[], [(1/62)], [(1/62), (1/63)], [(1/62), (-17/45), (7/320)], [(1/62), (-17/45), (7/320), (-69/251)], [(1/62), (1/63), (-121/320), (49/753), (7/78)], [(1/62), (1/63), (1/64), (35/753), (5/78), (35/907)], [(1/62), (-19/105), (-57/320), (-133/251), (-74/273), (-44/907), (-239/1530)], [(1/62), (1/63), (-29/160), (14/251), (-209/546), (-79/907), (-386/2295), (-14648/40737)], [(-18/31), (2/105), (3/160), (14/251), (1/13), (-348/907), (-403/2295), (686/40737), (-12803/1442282)], [(-18/31), (2/105), (3/160), (14/251), (1/13), (-348/907), (-403/2295), (686/40737), (-189718/721141), (-4350450/5758327)], [(1/62), (1/63), (-29/160), (14/251), (-209/546), (-79/907), (-386/2295), (-3938/40737), (-312842/721141), (-1538784/5758327), (-7524871/8301618)], [(1/62), (-19/105), (-57/320), (-133/251), (-74/273), (-44/907), (-239/1530), (-7841/13579), (-424359/1442282), (130907/5758327), (-776747/8301618), (-1)]],
  ![744, (69930/31), (47360/21), (83583/80), (242424/251), (67118/65), (2037960/907), (1004846/595), (5769128/3303), (1278348594/721141), (3685918392/5758327), (1339307722/1383603), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c151 : BrandtCert 13 := ⟨mkMat 13 [[0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0]],
  ![6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 12, 11, 10, 9, 8, 7]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r151 : RamCert 13 := ⟨mkLow 13 [[], [(1/127)], [(2/127), (-61/160)], [(2/127), (1/64), (-5/26)], [(-23/127), (-121/320), (-43/754), (1/85)], [(-23/127), (3/160), (-71/377), (-56/255), (-2728/8719)], [(2/127), (-61/160), (-103/377), (-112/255), (-781/8719), (-18365/108881)], [(2/127), (1/64), (15/754), (1/51), (-2185/8719), (-29945/108881), (-12075/355816)], [(-23/127), (3/160), (9/377), (-46/255), (-128/8719), (-7241/108881), (-35295/88954), (-8644/1613135)], [(-23/127), (3/160), (-71/377), (-4/255), (-292/8719), (-8072/108881), (-24653/355816), (-3319/1613135), (-3536541/6801709)], [(-23/127), (3/160), (-71/377), (-4/255), (-292/8719), (-8072/108881), (-24653/355816), (-71827/322627), (-318915/6801709), (-9544510/24225607)], [(-23/127), (3/160), (9/377), (-46/255), (-128/8719), (-7241/108881), (-35295/88954), (-72892/322627), (-1272610/6801709), (-4112232/24225607), (-21766858/31612649)], [(2/127), (1/64), (15/754), (1/51), (-2185/8719), (-29945/108881), (-12075/355816), (-877577/1613135), (-1673643/6801709), (-10568865/24225607), (-9845791/31612649), (-1)]],
  ![2286, (144000/127), (16965/8), (57375/26), (784710/493), (16332150/8719), (160117200/108881), (362955375/177908), (612153810/322627), (10901523150/6801709), (42677076150/24225607), (26729126550/31612649), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c157 : BrandtCert 13 := ⟨mkMat 13 [[2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r157 : RamCert 13 := ⟨mkLow 13 [[], [(-5/8)], [(1/40), (1/31)], [(1/40), (1/31), (-24/131)], [(-3/10), (-12/31), (23/786), (-18/107)], [(1/40), (-7/31), (8/393), (8/321), (-142/2617)], [(1/40), (1/31), (-24/131), (-24/107), (-6/2617), (585/19079)], [(1/40), (1/31), (-24/131), (-24/107), (-6/2617), (585/19079), (-44843/50552)], [(1/40), (1/31), (-24/131), (-13/642), (102/2617), (-6805/38158), (-451/12638), (-59572/129649)], [(1/40), (1/31), (-24/131), (-13/642), (102/2617), (523/19079), (-2389/50552), (-11945/129649), (-569605/1087272)], [(1/40), (-7/31), (8/393), (-41/107), (-1642/2617), (-1701/38158), (-5691/50552), (-79007/129649), (-50443/362424), (-596037/3719327)], [(-3/10), (-12/31), (23/786), (23/642), (-1127/2617), (-9191/19079), (2697/25276), (26970/129649), (22099/1087272), (910903/3719327), (-3512255/5319424)], [(1/40), (1/31), (-24/131), (-13/642), (102/2617), (-7328/19079), (-1219/50552), (-6095/129649), (-129479/362424), (-4034193/3719327), (-1807169/5319424), (-1)]],
  ![1440, (3627/2), (367848/155), (300456/131), (204126/107), (5952648/2617), (23658336/19079), (15168933/12638), (19570896/9973), (48351251/60404), (2489490432/3719327), (906081813/1329856), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c163 : BrandtCert 14 := ⟨mkMat 14 [[1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]],
  ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r163 : RamCert 14 := ⟨mkLow 14 [[], [(-13/34)], [(1/68), (1/42)], [(-13/34), (-5/63), (-38/213)], [(1/68), (1/42), (1/71), (23/963)], [(1/68), (-31/126), (-38/213), (-31/963), (322/8863)], [(1/68), (-31/126), (-38/213), (-31/963), (322/8863), (-5689/82941)], [(1/68), (1/42), (1/71), (-190/963), (265/8863), (1346/82941), (673/38626)], [(1/68), (1/42), (-27/71), (-53/963), (302/8863), (-22346/82941), (-194671/386260), (1387/62948)], [(1/68), (-31/126), (4/213), (-206/963), (338/8863), (-20725/82941), (-5171/96565), (-40115/94422), (-201862/1759927)], [(1/68), (-31/126), (4/213), (7/963), (-5509/8863), (-375/27647), (-44283/193130), (-2649/15737), (-213328/1759927), (-2821401/18011086)], [(1/68), (1/42), (-13/71), (-76/321), (318/8863), (-37382/82941), (-751/13795), (-294/15737), (-653584/1759927), (-4323783/18011086), (-3014625/56786947)], [(-13/34), (-5/63), (4/213), (-277/963), (-2528/8863), (404/82941), (-80921/386260), (-4631/188844), (-877013/1759927), (-2576659/18011086), (-18178093/56786947), (-12735171/15431314)], [(1/68), (1/42), (1/71), (23/963), (-2693/8863), (2576/82941), (92/2759), (-6069/15737), (185860/1759927), (-8289243/18011086), (-35594229/56786947), (-2696143/15431314), (-1)]],
  ![1224, (30618/17), (17253/7), (156006/71), (159534/107), (20154663/8863), (62574120/27647), (45889092/19313), (427662261/314740), (2917795932/1759927), (13799228121/9005543), (29998474416/56786947), (7582675032/7715657), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c167 : BrandtCert 15 := ⟨mkMat 15 [[0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 13, 12, 11]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good167 : c167.Good 167 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r167 : RamCert 15 := ⟨mkLow 15 [[], [(2/139)], [(2/139), (-43/235)], [(2/139), (2/141), (5/288)], [(1/139), (1/141), (5/576), (1/146)], [(2/139), (-43/235), (-23/1152), (5/292), (-559/1470)], [(-81/139), (4/235), (1/48), (6/365), (-8/21), (-385/3726)], [(-81/139), (4/235), (1/48), (-66/365), (2/105), (203/3726), (-162349/347219)], [(2/139), (2/141), (5/288), (-139/365), (-278/735), (-913/1863), (-42026/347219), (-61759/633104)], [(2/139), (-43/235), (-23/1152), (5/292), (5/294), (-1595/3726), (775/347219), (-631451/1266208), (-362295/2079866)], [(2/139), (-43/235), (-43/192), (-129/730), (17/735), (-121/3726), (17147/347219), (-333985/1266208), (-209285/2079866), (-564301/1187075)], [(2/139), (-43/235), (-43/192), (3/146), (1/49), (-25/621), (-96990/347219), (-89335/1266208), (-10675/2079866), (-1228943/5935375), (-98329/767035)], [(2/139), (2/141), (-215/1152), (-263/1460), (29/1470), (149/3726), (16607/347219), (177/316552), (-371734/1039933), (-327992/5935375), (-570377/1534070), (-4845577/16351102)], [(2/139), (2/141), (-215/1152), (-263/1460), (29/1470), (149/3726), (16607/347219), (177/316552), (-371734/1039933), (-327992/5935375), (-570377/1534070), (-505201/8175551), (-37846549/55414486)], [(2/139), (-43/235), (-43/192), (3/146), (1/49), (-25/621), (-96990/347219), (-89335/1266208), (-10675/2079866), (-1228943/5935375), (-98329/767035), (-10495123/16351102), (-17567937/55414486), (-1)]],
  ![834, (351090/139), (573696/235), (30295/12), (183015/146), (309258/245), (28819177/18630), (630571584/347219), (258943317/158276), (1477908375/2079866), (458380116/237415), (8142848796/3835175), (13798207014/8175551), (59783689611/55414486), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c173 : BrandtCert 15 := ⟨mkMat 15 [[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 14, 13, 12, 11, 10, 9, 8, 7]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r173 : RamCert 15 := ⟨mkLow 15 [[], [(1/72)], [(1/72), (1/73)], [(1/72), (1/73), (5/224)], [(1/72), (-139/365), (1/32), (21/1135)], [(1/72), (1/73), (-141/224), (5/227), (175/2644)], [(1/72), (-139/365), (1/32), (21/1135), (-761/2644), (525/10153)], [(1/72), (1/73), (-17/56), (-204/1135), (161/2644), (-3985/10153), (1323/20947)], [(-7/12), (6/365), (3/112), (18/1135), (63/1322), (30/923), (-8767/41894), (-40933/209751)], [(1/72), (-67/365), (3/112), (-206/1135), (-307/2644), (35/781), (-6890/20947), (-15508/69917), (-561750/1742011)], [(1/72), (1/73), (5/224), (-209/1135), (-1009/2644), (-2139/10153), (-523/20947), (-5853/69917), (32226/1742011), (-417109/6297534)], [(1/72), (1/73), (5/224), (-209/1135), (-1009/2644), (-2139/10153), (-523/20947), (-139853/419502), (-49640/1742011), (-913123/6297534), (-17390149/27315809)], [(1/72), (-67/365), (3/112), (-206/1135), (-307/2644), (35/781), (-6890/20947), (11687/419502), (-60382/1742011), (-516128/1049589), (-1861428/27315809), (-32925331/114744959)], [(-7/12), (6/365), (3/112), (18/1135), (63/1322), (30/923), (-8767/41894), (7623/139834), (-1112637/1742011), (-1694225/6297534), (914287/27315809), (4964761/114744959), (-195756539/363583518)], [(1/72), (1/73), (-17/56), (-204/1135), (161/2644), (-3985/10153), (1323/20947), (-104173/419502), (10172/1742011), (-176309/6297534), (-8978519/27315809), (-86784389/114744959), (-167826979/363583518), (-1)]],
  ![864, (15695/6), (115584/73), (146415/56), (1364304/1135), (1309737/661), (21617304/10153), (216463032/104735), (149812946/69917), (3249527544/1742011), (2349159574/1049589), (29604199422/27315809), (187609095288/114744959), (44094284726/60597253), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c179 : BrandtCert 16 := ⟨mkMat 16 [[0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 14, 13, 12, 11, 10]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r179 : RamCert 16 := ⟨mkLow 16 [[], [(2/149)], [(2/149), (5/303)], [(-87/149), (2/101), (24/929)], [(-87/149), (2/101), (24/929), (-700/2087)], [(1/149), (-24/101), (15/929), (27/2087), (81/2074)], [(2/149), (5/303), (20/929), (36/2087), (-1979/2074), (14/263)], [(2/149), (5/303), (-586/929), (60/2087), (90/1037), (25/789), (5/61)], [(2/149), (5/303), (-283/929), (-881/2087), (-278/1037), (38/789), (-52/427), (-12/55)], [(2/149), (5/303), (-283/929), (48/2087), (72/1037), (20/789), (4/61), (-17/55), (-119/356)], [(2/149), (-139/606), (25/929), (45/2087), (135/2074), (-203/2367), (-207/854), (-74/165), (-23/1068), (-11/371)], [(2/149), (-139/606), (25/929), (45/2087), (135/2074), (-203/2367), (-207/854), (7/66), (10/267), (-66/371), (-1003/14240)], [(2/149), (5/303), (20/929), (-857/4174), (-121/1037), (-965/2367), (-12/427), (7/66), (-745/2136), (-31/106), (119/14240), (-16697/63429)], [(2/149), (5/303), (20/929), (-857/4174), (-121/1037), (-965/2367), (-12/427), (7/66), (-745/2136), (-31/106), (119/14240), (-819/21143), (-305259/422495)], [(2/149), (-139/606), (25/929), (45/2087), (135/2074), (-203/2367), (-207/854), (7/66), (10/267), (-66/371), (-2171/7120), (-23014/63429), (-74798/422495), (-698299/800138)], [(2/149), (-139/606), (25/929), (45/2087), (135/2074), (-203/2367), (-207/854), (-74/165), (-23/1068), (-11/371), (-9133/14240), (-7087/21143), (-42438/422495), (-101839/800138), (-1)]],
  ![894, (323604/149), (165362/101), (2228916/929), (2215032/2087), (1263978/1037), (456036/263), (58740/61), (760416/385), 2226, (2534720/1113), (190287/80), (37602055/21143), (427273692/422495), (415677882/400069), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c181 : BrandtCert 15 := ⟨mkMat 15 [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r181 : RamCert 15 := ⟨mkLow 15 [[], [(1/76)], [(1/76), (-147/233)], [(1/76), (5/233), (25/896)], [(1/76), (5/233), (25/896), (11/907)], [(1/76), (-71/233), (-355/896), (-781/4535), (7/255)], [(-7/38), (6/233), (15/448), (-166/907), (77/4590), (-1/513)], [(-7/38), (6/233), (-29/128), (91/4535), (-8/45), (-17/342), (-690/72601)], [(1/76), (5/233), (25/896), (-841/4535), (-841/4590), (-1/513), (-1271/72601), (-19872/1970231)], [(-7/38), (6/233), (15/448), (66/4535), (-841/4590), (49/1026), (-16655/72601), (-542407/1970231), (-224017/9290640)], [(-7/38), (6/233), (15/448), (66/4535), (-841/4590), (49/1026), (-1265/72601), (-102661/1970231), (-2054963/4645320), (-3955802/38225881)], [(1/76), (5/233), (25/896), (-841/4535), (-841/4590), (-1/513), (-16661/72601), (-828/67939), (-2565427/9290640), (-22084949/38225881), (-17697407/71246978)], [(-7/38), (6/233), (-29/128), (91/4535), (-8/45), (-17/57), (-720/72601), (-665066/1970231), (-2586/193555), (-5757456/38225881), (-12992055/35623489), (-28115897/89250355)], [(-7/38), (6/233), (15/448), (-166/907), (77/4590), (-257/1026), (-19769/72601), (-46501/1970231), (-2183213/9290640), (-3578971/38225881), (-60872425/142493956), (-92957179/178500710), (-260328047/503546238)], [(1/76), (-71/233), (-355/896), (-781/4535), (7/255), (-28/57), (-15570/72601), (-569712/1970231), (-83929/9290640), (-2848703/38225881), (5741503/142493956), (-29311737/178500710), (-243218191/503546238), (-1)]],
  ![2736, (31455/19), (483840/233), (612225/224), (2478600/907), (36936/17), (145202/57), (177320790/72601), (5016945600/1970231), (344032929/154844), (76946736240/38225881), (48195191700/35623489), (27191496852/17850071), (25718709495/27974791), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c191 : BrandtCert 17 := ⟨mkMat 17 [[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]],
  ![2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 15, 14, 13]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r191 : RamCert 17 := ⟨mkLow 17 [[], [(1/159)], [(2/159), (1/80)], [(-31/53), (-153/400), (-153/245)], [(2/159), (1/80), (1/49), (155/2362)], [(2/159), (1/80), (1/49), (155/2362), (25/2387)], [(2/159), (1/80), (1/49), (155/2362), (25/2387), (-377/2010)], [(2/159), (1/80), (-15/49), (-305/1181), (-2092/11935), (59/2412), (295/9798)], [(-31/53), (3/200), (6/245), (-887/1181), (398/11935), (-221/1340), (-663/3266), (-4809/109841)], [(2/159), (-77/200), (6/245), (-152/1181), (-430/2387), (79/4020), (79/3266), (-27720/109841), (-2823/111598)], [(2/159), (-77/200), (6/245), (-152/1181), (212/11935), (-2281/6030), (-271/4899), (2559/109841), (-25625/167397), (-141614/245505)], [(2/159), (1/80), (-15/49), (-305/1181), (54/2387), (-2117/12060), (-107/9798), (-64165/219682), (-18097/111598), (-30116/245505), (-249141/545476)], [(2/159), (1/80), (1/49), (155/2362), (-657/1705), (-553/3015), (-101/4899), (-9861/219682), (2822/167397), (-32347/245505), (-189727/545476), (-4149687/12307559)], [(2/159), (1/80), (1/49), (155/2362), (25/2387), (25/2412), (-1885/9798), (7375/219682), (-110765/334794), (2978/49101), (-11865/545476), (-3279933/12307559), (-1485388/21665075)], [(2/159), (1/80), (1/49), (155/2362), (-2237/11935), (5/402), (-310/1633), (-50233/219682), (-2449/334794), (-11868/81835), (-41439/545476), (-799003/12307559), (-18694299/43330150), (-80625229/275610904)], [(2/159), (1/80), (1/49), (155/2362), (-2237/11935), (5/402), (-310/1633), (-50233/219682), (-2449/334794), (-11868/81835), (-41439/545476), (-799003/12307559), (-18694299/43330150), (-3907501/68902726), (-642137248/930902947)], [(2/159), (1/80), (1/49), (155/2362), (25/2387), (25/2412), (-1885/9798), (7375/219682), (-110765/334794), (2978/49101), (-11865/545476), (-3279933/12307559), (-1485388/21665075), (-179355671/275610904), (-288765699/930902947), (-1)]],
  ![954, (76000/53), (13965/8), (269268/245), (3401475/1181), (6874200/2387), (186162/67), (4173958/1633), (190832580/109841), (69968925/55799), (10364044/16367), (1169218105/545476), (24698185500/12307559), (10473214352/4333015), (265307339895/137805452), (1124742397605/930902947), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c193 : BrandtCert 16 := ⟨mkMat 16 [[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r193 : RamCert 16 := ⟨mkLow 16 [[], [(1/81)], [(1/81), (-38/205)], [(-5/27), (3/205), (-187/1002)], [(-5/27), (3/205), (-187/1002), (-283/4727)], [(-5/27), (3/205), (3/167), (-96/4727), (-24/1111)], [(1/81), (-38/205), (-23/1002), (-935/4727), (13/5555), (79/3202)], [(1/81), (-38/205), (-23/1002), (67/4727), (67/4444), (103/3202), (-2525/10747)], [(1/81), (1/82), (5/334), (3/163), (87/4444), (42/1601), (1440/75229), (3909/198641)], [(1/81), (1/82), (-395/1002), (-1289/4727), (-1289/4444), (29/1601), (-19590/75229), (-52507/198641), (518033/14046661)], [(1/81), (-38/205), (-23/1002), (67/4727), (67/4444), (-2119/3202), (-125/10747), (-45923/198641), (-2379580/14046661), (-47634/850355)], [(1/81), (-38/205), (-38/167), (-120/4727), (-5327/22220), (45/1601), (-234/6839), (-6853/198641), (-2452330/14046661), (-2184955/8163408), (-551500/1368791)], [(-5/27), (3/205), (3/167), (-1098/4727), (-763/22220), (-155/3202), (-1971/75229), (-82393/198641), (386328/14046661), (-1368029/5102130), (-190984/1368791), (-25650776/227559239)], [(-5/27), (3/205), (3/167), (-1098/4727), (-549/2222), (-179/3202), (-17935/75229), (-5810/198641), (-2383042/14046661), (-3843273/13605680), (-186381/2737582), (-45632757/227559239), (-91796241/170869999)], [(-5/27), (3/205), (3/167), (-96/4727), (-5207/22220), (-633/1601), (1626/75229), (7235/198641), (-2447752/14046661), (-1598689/40817040), (-647721/2737582), (-105678191/227559239), (-102501139/341739998), (-141323263/353112547)], [(1/81), (-38/205), (-23/1002), (67/4727), (67/4444), (103/3202), (-2525/10747), (-16299/198641), (-5288318/14046661), (-3533093/40817040), (-209256/1368791), (-50597515/227559239), (-55646377/341739998), (-211789284/353112547), (-1)]],
  ![2916, (26240/9), (577152/205), (453792/167), (12798720/4727), (1844352/1111), (21665952/8005), (28604304/10747), (4045438368/1390487), (23510615040/14046661), (1576847232/850355), (2730710868/1368791), (196842238848/227559239), (305089240608/170869999), (498442055328/353112547), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c197 : BrandtCert 17 := ⟨mkMat 17 [[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r197 : RamCert 17 := ⟨mkLow 17 [[], [(1/82)], [(1/82), (5/251)], [(1/82), (5/251), (3/254)], [(1/82), (5/251), (3/254), (3/257)], [(1/82), (-77/251), (-231/1270), (-231/1285), (1/50)], [(1/82), (-77/251), (-231/1270), (23/1285), (23/1300), (-23/74)], [(1/82), (5/251), (3/254), (-239/1285), (-239/1300), (-53/222), (-989/20074)], [(-24/41), (6/251), (9/635), (18/1285), (-239/1300), (7/222), (805/20074), (-629473/2679809)], [(1/82), (5/251), (-118/635), (18/1285), (-239/1300), (-1/74), (-228/10037), (-63786/2679809), (-2964161/10870448)], [(1/82), (5/251), (3/254), (-239/1285), (9/650), (-2/111), (-4419/20074), (-100835/2679809), (-2419983/10870448), (-4258517/15964981)], [(1/82), (5/251), (3/254), (-239/1285), (9/650), (-2/111), (391/20074), (-673385/2679809), (-446099/10870448), (93055/15964981), (-4680744/16597871)], [(1/82), (5/251), (-118/635), (18/1285), (-239/1300), (-53/222), (-1951/20074), (-216781/2679809), (-326371/10870448), (-14699443/47894943), (-3295341/33195742), (-4640202/17682415)], [(-24/41), (6/251), (9/635), (18/1285), (-239/1300), (7/222), (805/20074), (-27253/2679809), (-4578933/10870448), (-1986503/15964981), (-3129437/33195742), (-9067987/35364830), (-84138639/193005277)], [(1/82), (5/251), (3/254), (-239/1285), (-239/1300), (-1/74), (-2152/10037), (-18906/243619), (-349085/10870448), (-550047/15964981), (-11044741/33195742), (-2357556/17682415), (-29340264/193005277), (-317234379/483469183)], [(1/82), (-77/251), (-231/1270), (23/1285), (23/1300), (-19/222), (-7291/20074), (-627245/2679809), (-64371/5435224), (-1669846/47894943), (-5192383/66391484), (-20343789/70729660), (-84978403/386010554), (-211319457/966938366), (-505977119/1346709066)], [(1/82), (-77/251), (-231/1270), (-231/1285), (1/50), (-14/111), (-2665/20074), (-133085/2679809), (171463/5435224), (-11419618/47894943), (-7537087/66391484), (-851773/14145932), (-74074345/386010554), (-121150151/966938366), (-840731947/1346709066), (-1)]],
  ![984, (73794/41), (746760/251), (377790/127), (764400/257), (65268/25), (5901756/2405), (131310641/50185), (6391823424/2679809), (7040556621/2717612), (39038192592/15964981), (41589040080/16597871), (37829034292/17682415), (284279879604/193005277), (791864930808/483469183), (356651940274/224451511), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c199 : BrandtCert 17 := ⟨mkMat 17 [[2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 15, 14, 13, 12, 11, 10, 9]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r199 : RamCert 17 := ⟨mkLow 17 [[], [(-31/101)], [(-31/101), (-62/241)], [(2/101), (-93/482), (-19/537)], [(2/101), (4/241), (4/179), (84/5237)], [(-64/101), (-155/482), (-112/537), (-1321/5237), (-4373/26471)], [(1/101), (2/241), (-229/1074), (4/5237), (263/26471), (-3354/71369)], [(2/101), (4/241), (4/179), (84/5237), (-4951/26471), (-26238/71369), (-140878/329077)], [(2/101), (4/241), (-217/1074), (46/5237), (406/26471), (-1051/71369), (-166377/329077), (-138729/1017133)], [(2/101), (-93/482), (-19/537), (-1207/5237), (504/26471), (-13171/71369), (-2820/329077), (-25386/1017133), (23789/4299622)], [(2/101), (4/241), (-217/1074), (46/5237), (406/26471), (-1051/71369), (-3377/47011), (2149/1017133), (-1229537/4299622), (-4087519/19439737)], [(2/101), (4/241), (4/179), (84/5237), (-4951/26471), (233/71369), (1224/47011), (-359772/1017133), (-522100/2149811), (407478/19439737), (-3399428/83912193)], [(2/101), (4/241), (4/179), (-990/5237), (-4867/26471), (-6374/71369), (6980/329077), (-56193/1017133), (100137/4299622), (-9310263/19439737), (-8594048/27970731), (-12459900/355041083)], [(2/101), (4/241), (4/179), (-990/5237), (-4867/26471), (-6374/71369), (6980/329077), (-56193/1017133), (100137/4299622), (-711019/19439737), (610877/27970731), (-95060877/355041083), (-146816669/1145613212)], [(2/101), (4/241), (4/179), (84/5237), (-4951/26471), (233/71369), (1224/47011), (-359772/1017133), (-522100/2149811), (407478/19439737), (-281965/1035953), (-151831503/355041083), (-539392147/1145613212), (-905243661/4939940773)], [(2/101), (4/241), (-217/1074), (46/5237), (406/26471), (-1051/71369), (-3377/47011), (2149/1017133), (-1229537/4299622), (212103/19439737), (-28638710/83912193), (-105352867/355041083), (-30536729/286403303), (-1394470612/4939940773), (-7502588453/11285386587)], [(2/101), (-93/482), (-19/537), (-1207/5237), (504/26471), (-13171/71369), (-2820/329077), (-25386/1017133), (23789/4299622), (-6357995/19439737), (-5085377/83912193), (9664064/355041083), (-84314370/286403303), (-2640226500/4939940773), (-3782798134/11285386587), (-1)]],
  ![1818, (286308/101), (637956/241), (518463/179), (15723774/5237), (42393186/26471), (97735869/71369), (604177002/329077), (2553975468/1017133), (5773601889/2149811), (49843842642/19439737), (7810903826/3107859), (680494247928/355041083), (1467162409581/572806606), (6703519632678/4939940773), (558767720918/417977281), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c211 : BrandtCert 18 := ⟨mkMat 18 [[0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]],
  ![6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r211 : RamCert 18 := ⟨mkLow 18 [[], [(1/177)], [(2/177), (1/89)], [(2/177), (-172/445), (-86/225)], [(2/177), (1/89), (-14/75), (-33/331)], [(2/177), (1/89), (-14/75), (-33/331), (-317/1338)], [(-11/59), (6/445), (1/75), (12/331), (25/1338), (25/1021)], [(-11/59), (6/445), (1/75), (12/331), (25/1338), (25/1021), (-131/4974)], [(2/177), (1/89), (-14/75), (-291/662), (-103/2007), (-875/3063), (167/4974), (1/29)], [(2/177), (1/89), (1/90), (10/331), (-85/446), (-255/1021), (37/1658), (-4419/24215), (-14/227)], [(2/177), (1/89), (1/90), (10/331), (-85/446), (-32/1021), (43/2487), (86/4843), (-172/681), (-1371805/5017233)], [(-11/59), (-171/445), (7/450), (-31/331), (109/8028), (109/6126), (-17/829), (-102/4843), (1/681), (116995/5017233), (-2895495/14348354)], [(-11/59), (-171/445), (7/450), (-31/331), (109/8028), (109/6126), (-17/829), (-5484/24215), (7/681), (-6779/385941), (372905/14348354), (-24107967/41126509)], [(2/177), (1/89), (1/90), (10/331), (-85/446), (-32/1021), (-935/4974), (-935/4843), (14/681), (-347185/5017233), (-264976/7174177), (1080742/123379527), (-1985559/4911860)], [(2/177), (1/89), (1/90), (10/331), (-85/446), (-255/1021), (-455/2487), (424/24215), (-72/227), (-170601/1672411), (-973079/7174177), (-74026/123379527), (5695773/112972780), (-18881371/59542759)], [(2/177), (1/89), (-14/75), (-291/662), (-103/2007), (-875/3063), (-427/2487), (704/24215), (-61/227), (-488546/1672411), (-2953874/21522531), (-8826568/370138581), (-1057765/67783668), (-53858605/178628277), (-1389699158/3589408647)], [(-11/59), (6/445), (1/75), (12/331), (25/1338), (25/1021), (-192/829), (-1152/4843), (14/227), (-23710/1672411), (-1391166/7174177), (-37712896/123379527), (-9357303/22594556), (-12375055/59542759), (-455290984/1196469549), (-2372312397/5769505642)], [(-11/59), (6/445), (1/75), (12/331), (25/1338), (25/1021), (-192/829), (-1152/4843), (-44/227), (-426180/1672411), (-6897109/21522531), (-34221770/370138581), (-36676859/169459170), (-31000394/178628277), (-833836537/3589408647), (-3397193245/5769505642), (-1)]],
  ![3186, (93450/59), (283500/89), (9268/5), (1011528/331), (643230/223), (3133620/1021), (2542575/829), (71505/29), (105361893/37909), (4519731510/1672411), (38864551005/14348354), (71172851400/41126509), (1250397939/491186), (3015103263480/1369483457), (1615461579760/1196469549), (4074748159860/2884752821), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c223 : BrandtCert 19 := ⟨mkMat 19 [[0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]],
  ![6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 17, 18, 16, 15, 14, 13, 12, 11, 10, 9, 7, 8]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r223 : RamCert 19 := ⟨mkLow 19 [[], [(1/75)], [(-6/25), (-72/379)], [(-7/30), (5/379), (-71/795)], [(-7/30), (5/379), (-71/795), (-1883/4477)], [(1/75), (-71/379), (-144/265), (-3216/4477), (-8387/19330)], [(1/75), (4/379), (19/795), (112/4477), (-4029/19330), (-24149/38483)], [(1/75), (-71/379), (-1/15), (106/4477), (212/9665), (-74/1327), (145/39236)], [(1/75), (4/379), (19/795), (112/4477), (-4029/19330), (-4819/38483), (-49805/156944), (989/63520)], [(1/75), (-71/379), (-1/15), (106/4477), (212/9665), (-74/1327), (145/39236), (-281/9528), (19780/1122813)], [(-7/30), (5/379), (-71/795), (-293/4477), (-586/9665), (-5192/38483), (-2849/78472), (-3679/19056), (-11570/1122813), (39848/3201329)], [(1/75), (4/379), (19/795), (112/4477), (224/9665), (3568/38483), (-15653/78472), (-3625/19056), (-38110/1122813), (57823/3201329), (-333164/14611631)], [(1/75), (4/379), (19/795), (112/4477), (224/9665), (3568/38483), (7177/156944), (947/63520), (-215501/1122813), (100475/3201329), (374291/14611631), (2350163/205320887)], [(1/75), (4/379), (19/795), (112/4477), (224/9665), (3568/38483), (7177/156944), (-75631/190560), (15497/374271), (729/168491), (-4026062/14611631), (-101775545/205320887), (29588635/996127534)], [(1/75), (4/379), (19/795), (112/4477), (224/9665), (3568/38483), (-15653/78472), (1493/95280), (-550226/1122813), (130805/3201329), (215813/14611631), (-8393798/205320887), (-482993383/996127534), (179778139/2736847539)], [(-7/30), (5/379), (-71/795), (-293/4477), (-586/9665), (-5192/38483), (-2849/78472), (1223/95280), (-15526/1122813), (-2172356/3201329), (-3900290/14611631), (36246/1816999), (-166105367/996127534), (-116463565/2736847539), (-651782747/7224331874)], [(1/75), (-71/379), (-1/15), (106/4477), (212/9665), (-74/1327), (145/39236), (-1869/7940), (7912/374271), (-200532/3201329), (-6899471/14611631), (-8070759/205320887), (17483296/498063767), (-8702630/22250793), (444137748/3612165937), (-1450998798/7087589665)], [(1/75), (-71/379), (-1/15), (106/4477), (212/9665), (-74/1327), (145/39236), (-281/9528), (19780/1122813), (-1289923/3201329), (159392/14611631), (3216780/205320887), (-192649895/498063767), (40888466/912282513), (-4795729233/7224331874), (-5221418673/7087589665), (-24738799/70150396)], [(1/75), (4/379), (19/795), (112/4477), (-4029/19330), (-4819/38483), (-49805/156944), (989/63520), (-133889/374271), (118680/3201329), (-202140/14611631), (-96743526/205320887), (-26284221/996127534), (-205822669/304094171), (-1332547695/3612165937), (-415172194/7087589665), (-45411597/70150396), (-1)]],
  ![2700, (84138/25), (529470/379), (496947/265), (347940/121), (12814839/9665), (104524704/38483), (31728240/9809), (373896729/127040), (236898346/124757), (9731346246/3201329), (45581236914/14611631), (663420937644/205320887), (911370230487/498063767), (534600558676/304094171), (7080502075335/3612165937), (4531855882392/7087589665), (18109329543/35075198), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c227 : BrandtCert 20 := ⟨mkMat 20 [[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 18, 17, 15, 16, 13, 14, 12, 11, 10]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good227 : c227.Good 227 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r227 : RamCert 20 := ⟨mkLow 20 [[], [(2/189)], [(-37/63), (12/577)], [(2/189), (10/577), (-559/1291)], [(-37/63), (12/577), (-440/1291), (-193/1037)], [(1/189), (5/577), (9/1291), (-310/1037), (-71/1993)], [(2/189), (-179/577), (24/1291), (2/61), (68/1993), (70/2213)], [(2/189), (-368/577), (30/1291), (5/122), (85/1993), (175/4426), (-626/5253)], [(2/189), (-179/577), (24/1291), (2/61), (68/1993), (70/2213), (-462/1751), (-7512/39139)], [(2/189), (10/577), (18/1291), (3/122), (51/1993), (105/4426), (67/5253), (871/39139), (603/27917)], [(2/189), (10/577), (18/1291), (3/122), (51/1993), (105/4426), (-693/3502), (-381/39139), (-15581/55834), (469/16978)], [(2/189), (10/577), (18/1291), (3/122), (-935/3986), (17/2213), (106/5253), (1378/39139), (-33415/167502), (-12756/42445), (-19031/76801)], [(2/189), (10/577), (-541/2582), (-437/1037), (-264/1993), (-389/2213), (178/5253), (-8192/39139), (350/27917), (3763/84890), (2651/76801), (221271/9465611)], [(2/189), (10/577), (18/1291), (3/122), (51/1993), (-944/2213), (-2009/10506), (74/39139), (-2857/83751), (-2558/8489), (-19115/76801), (-1119485/9465611), (330233/18770092)], [(2/189), (10/577), (18/1291), (3/122), (-935/3986), (17/2213), (106/5253), (-9128/39139), (-298/27917), (2539/84890), (-15839/76801), (-3102942/9465611), (-1353091/37540184), (-1649371/24081784)], [(2/189), (10/577), (18/1291), (3/122), (51/1993), (-944/2213), (-2009/10506), (74/39139), (-2857/83751), (-2558/8489), (-2137/76801), (-548555/9465611), (34863/4692523), (-26955103/36122676), (-16791598/382678227)], [(2/189), (10/577), (18/1291), (3/122), (-935/3986), (17/2213), (106/5253), (-9128/39139), (-298/27917), (2539/84890), (1139/76801), (-227982/9465611), (-11421535/37540184), (2844839/72245352), (-136970693/382678227), (17329567/193203536)], [(2/189), (10/577), (-541/2582), (-437/1037), (-264/1993), (-389/2213), (178/5253), (-8192/39139), (350/27917), (3763/84890), (-14327/76801), (-349659/9465611), (-2358990/4692523), (-406711/9030669), (-145853464/382678227), (-1158193/12075221), (-21286464/60023863)], [(2/189), (10/577), (18/1291), (3/122), (-935/3986), (17/2213), (106/5253), (1378/39139), (-33415/167502), (-12756/42445), (-2053/76801), (-3787639/9465611), (118258/4692523), (-1016339/9030669), (-67956248/382678227), (-63186461/193203536), (-20917093/60023863), (-563199/1240448)], [(2/189), (10/577), (18/1291), (3/122), (51/1993), (105/4426), (-693/3502), (-381/39139), (-15581/55834), (469/16978), (-8089/76801), (-550620/9465611), (-972384/4692523), (-201978/3010223), (-5035408/127559409), (-64407777/96601768), (-17820306/60023863), (-677249/1240448), (-1)]],
  ![1134, (130402/63), (1750596/577), (2812344/1291), (2702508/1037), (3000828/1993), (7123068/2213), (4422707/1751), (113566356/39139), (57555420/27917), (26035539/8489), (1069614043/384005), (25452244752/9465611), (12245587164/4692523), (129727918953/48163568), (174655996544/127559409), (61044268671/24150442), (70645994496/60023863), (265118679/155056), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

noncomputable def LD227 : LevelData (Fin 20) := c227.toLevelData (by norm_num) (by norm_num) good227

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c229 : BrandtCert 19 := ⟨mkMat 19 [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r229 : RamCert 19 := ⟨mkLow 19 [[], [(1/96)], [(1/96), (5/293)], [(1/96), (-187/293), (5/296)], [(1/96), (5/293), (3/296), (25/1127)], [(1/96), (-91/293), (1/74), (-164/1127), (9/569)], [(-3/16), (6/293), (9/740), (30/1127), (33/2845), (27/1330)], [(-3/16), (6/293), (-55/296), (5/161), (-105/569), (18/665), (-73/3237)], [(1/96), (5/293), (-139/740), (30/1127), (-1061/5690), (-253/1330), (22/1079), (-4296/73121)], [(1/96), (5/293), (3/296), (-271/1127), (-1047/5690), (-29/2660), (43/2158), (-34587/146242), (-23764/659251)], [(1/96), (5/293), (3/296), (-271/1127), (8/569), (-607/2660), (47/2158), (4653/146242), (-14365/659251), (-1841975/57994693)], [(-3/16), (6/293), (-55/296), (5/161), (77/5690), (9/380), (-217/498), (-11089/146242), (-8934/659251), (951957/57994693), (1054002/26518829)], [(-3/16), (6/293), (-55/296), (5/161), (77/5690), (9/380), (-161/6474), (-9629/146242), (-14510/659251), (549037/57994693), (-50168553/265188290), (-4477852/12373219)], [(1/96), (5/293), (3/296), (-271/1127), (8/569), (-1/70), (-1273/3237), (1151/73121), (18854/659251), (-14470990/57994693), (-10342457/265188290), (-45132223/98985752), (-71683747/496711757)], [(1/96), (5/293), (3/296), (-271/1127), (-1047/5690), (-299/1330), (2/83), (-663/73121), (-189057/659251), (-5412522/57994693), (-41718459/132594145), (6132383/98985752), (-9402668/496711757), (-603030133/11645094581)], [(1/96), (5/293), (-139/740), (30/1127), (-1061/5690), (9/380), (35/2158), (-41853/146242), (-199150/659251), (-19029865/57994693), (507971/26518829), (-4502339/98985752), (-31210820/496711757), (-1113374823/11645094581), (-3395808589/20581421491)], [(-3/16), (6/293), (-55/296), (5/161), (-105/569), (18/665), (-73/3237), (-23989/73121), (-197794/659251), (-6167760/57994693), (4250266/132594145), (-12501885/98985752), (-69695858/496711757), (-1089266169/11645094581), (-16716089073/41162842982), (-32969457955/67662730244)], [(-3/16), (6/293), (9/740), (30/1127), (33/2845), (-103/532), (-149/6474), (-2759/146242), (-13703/659251), (854215/57994693), (-122775499/265188290), (-1878577/98985752), (-313608779/496711757), (-1720953997/11645094581), (-9997496739/41162842982), (-1193612058/16915682561), (-9021648906/19753873297)], [(1/96), (-91/293), (1/74), (-164/1127), (9/569), (-377/1330), (-584/3237), (2308/73121), (-16828/659251), (-13426790/57994693), (-4517025/53037658), (-5280295/98985752), (-1109885/496711757), (-7118469459/11645094581), (-3828819996/20581421491), (-29918824057/67662730244), (-10732224391/19753873297), (-1)]],
  ![3456, (16701/8), (1012320/293), (192717/74), (3891960/1127), (1819440/569), (116532/35), (16671588/5395), (225463842/73121), (9917092503/3296255), (181388790360/57994693), (67706254368/26518829), (169875420894/61866095), (1991311173351/993423514), (28155384599688/11645094581), (46281307486896/20581421491), (23645386336509/16915682561), (18786733862778/19753873297), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c233 : BrandtCert 20 := ⟨mkMat 20 [[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r233 : RamCert 20 := ⟨mkLow 20 [[], [(1/97)], [(1/97), (1/98)], [(1/97), (1/98), (1/99)], [(1/97), (1/98), (1/99), (5/302)], [(1/97), (-27/70), (7/495), (7/302), (21/1525)], [(1/97), (1/98), (1/99), (-47/151), (-282/1525), (23/936)], [(1/97), (1/98), (-31/165), (-93/302), (23/1525), (23/936), (-5711/21433)], [(1/97), (1/98), (1/99), (5/302), (-287/1525), (-1399/6552), (-5087/21433), (-18925/455938)], [(1/97), (1/98), (-31/165), (3/151), (-284/1525), (7/312), (-453/21433), (-8593/32567), (-75852/2010515)], [(1/97), (-46/245), (-92/495), (7/302), (21/1525), (-463/6552), (529/21433), (-113257/455938), (69/402103), (-375195/4412786)], [(1/97), (-46/245), (2/165), (3/151), (18/1525), (-287/936), (575/21433), (-45245/227969), (-98646/2010515), (-320587/1260796), (-2286357/19318690)], [(-57/97), (3/245), (2/165), (3/151), (18/1525), (1/52), (414/21433), (207/7861), (-403912/2010515), (11313/630398), (-1939513/9659345), (-258154/88807097)], [(-57/97), (3/245), (2/165), (3/151), (18/1525), (1/52), (-4266/21433), (-16549/455938), (-61231/2010515), (15773/4412786), (163178/9659345), (-122233421/532842582), (-135353997/364876856)], [(1/97), (-46/245), (2/165), (3/151), (18/1525), (-287/936), (575/21433), (575/15722), (-535659/2010515), (32027/1260796), (-728851/19318690), (-37484072/266421291), (-52534765/182438428), (-517971538/3835648867)], [(1/97), (-46/245), (-92/495), (7/302), (21/1525), (-463/6552), (-4151/21433), (-34647/455938), (-93987/2010515), (-419443/8825572), (-6183119/19318690), (-32444063/266421291), (-18321089/364876856), (-1388296039/3835648867), (-2207502541/14012497786)], [(1/97), (1/98), (-31/165), (3/151), (-284/1525), (7/312), (-453/21433), (-453/15722), (-4379/154655), (-2357199/4412786), (-715328/9659345), (-24805293/177614194), (3211817/364876856), (-50035071/3835648867), (-1802473886/7006248893), (-16134122524/95062767063)], [(1/97), (1/98), (1/99), (5/302), (-287/1525), (-1399/6552), (-407/21433), (4815/227969), (-611856/2010515), (-63106/2206393), (70207/9659345), (-57892533/177614194), (-1963945/45609607), (-1452347526/3835648867), (-267231173/1000892699), (-23818573639/95062767063), (-75008911097/284358266842)], [(1/97), (1/98), (-31/165), (-93/302), (23/1525), (23/936), (-1031/21433), (-25666/227969), (18632/2010515), (-16249/315199), (-484881/9659345), (-2156411/177614194), (3256363/182438428), (53881752/3835648867), (-3161836375/14012497786), (-38097260849/95062767063), (-161675851759/284358266842), (-249264874519/753278324228)], [(1/97), (1/98), (1/99), (-47/151), (-282/1525), (23/936), (-1967/21433), (-17805/227969), (-91422/2010515), (-403953/8825572), (-4307689/19318690), (-7320628/266421291), (-100145223/364876856), (-480880445/3835648867), (-648487338/7006248893), (-17012810051/95062767063), (-23836751993/142179133421), (-504013449709/753278324228), (-1)]],
  ![1164, (341040/97), (172260/49), (70064/33), (530700/151), (4560192/1525), (621557/195), (317332848/107165), (24126180/7861), (6142598112/2010515), (6722904120/2206393), (185429218536/67615415), (253954291776/88807097), (111233817143/45609607), (9752698459056/3835648867), (16540921468962/7006248893), (65971117907344/31687589021), (262140856831344/142179133421), (327896137547097/188319581057), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c239 : BrandtCert 21 := ⟨mkMat 21 [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]],
  ![2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 19, 18, 17, 16, 15]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r239 : RamCert 21 := ⟨mkLow 21 [[], [(1/199)], [(2/199), (-97/250)], [(2/199), (1/100), (15/668)], [(2/199), (1/100), (15/668), (-1271/6745)], [(2/199), (1/100), (15/668), (-1271/6745), (-881/19354)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (-18184/94127)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (1170/94127), (-182729/457976)], [(2/199), (1/100), (15/668), (-1271/6745), (-881/19354), (-21997/94127), (-14977/457976), (5081/1956337)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (1170/94127), (5525/457976), (31915/1956337), (29861/1796934)], [(-117/199), (-193/500), (-329/668), (7/355), (399/9677), (2394/94127), (595/24104), (65303/1956337), (305501/8984670), (158669/9062215)], [(-117/199), (3/250), (9/334), (-1258/6745), (-3774/9677), (-3290/94127), (5381/457976), (52635/1956337), (-407203/8984670), (167141/9062215), (-12789563/31040650)], [(2/199), (-97/250), (-41/334), (18/1349), (-6475/9677), (-142/94127), (2447/114494), (-390660/1956337), (-6721/8984670), (212423/9062215), (-3403497/31040650), (-17537461/72184231)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (1170/94127), (5525/457976), (-426061/1956337), (25731/1497445), (-1690152/9062215), (1251131/31040650), (30151221/505289617), (-71974141/139855898)], [(2/199), (1/100), (-485/668), (25/1349), (375/9677), (-17104/94127), (-50843/228988), (-150962/1956337), (-122021/4492335), (-1577908/9062215), (-1471967/6208130), (-24882185/505289617), (-18520191/139855898), (-1183322281/2091010451)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (1170/94127), (-44301/228988), (-608790/1956337), (-1863901/8984670), (170963/9062215), (1749083/31040650), (-128270197/505289617), (-23272799/139855898), (-315380577/2091010451), (-131261955/637697354)], [(2/199), (1/100), (15/668), (-1271/6745), (-881/19354), (-2643/94127), (3207/457976), (34689/1956337), (-54633/1497445), (-336642/1812443), (-3870031/15520325), (-80617592/505289617), (-6899433/69927949), (-123886120/2091010451), (-8274792/45549811), (-12684140/349611309)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (-18184/94127), (-12659/457976), (2307/1956337), (-133897/528510), (-1653947/9062215), (810768/15520325), (2141368/72184231), (885063/9989707), (-14577388/2091010451), (-35869817/318848677), (-109178114/349611309), (-415867745/1496412022)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (-18184/94127), (-12659/457976), (2307/1956337), (-133897/528510), (-1653947/9062215), (810768/15520325), (2141368/72184231), (885063/9989707), (-14577388/2091010451), (-35869817/318848677), (-6026164/116537103), (-26786148/748206011), (-2633798416/5446412059)], [(2/199), (1/100), (15/668), (-1271/6745), (-881/19354), (-2643/94127), (3207/457976), (34689/1956337), (-54633/1497445), (-336642/1812443), (-3870031/15520325), (-80617592/505289617), (-6899433/69927949), (-123886120/2091010451), (-8274792/45549811), (-12684140/349611309), (-135838163/213773146), (-1414662193/5446412059), (-9301214447/18940384178)], [(2/199), (1/100), (15/668), (13/1349), (195/9677), (1170/94127), (-44301/228988), (-608790/1956337), (-1863901/8984670), (170963/9062215), (1749083/31040650), (-128270197/505289617), (-23272799/139855898), (-315380577/2091010451), (-131261955/637697354), (-65662141/116537103), (-5436060/106886573), (-1397951450/5446412059), (-9639169731/18940384178), (-1)]],
  ![1194, (357000/199), (238476/125), (2407965/668), (13818756/6745), (33603339/9677), (326994864/94127), (698412309/228988), (6415054380/1956337), (63435505/17617), (4432604820/1812443), (180388393269/77601625), (14265301596/10312033), (106641533001/69927949), (3187211375292/2091010451), (124811237313/45549811), (356146061236/116537103), (277767015009/106886573), (13523434303092/5446412059), (9924710524701/9470192089), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c241 : BrandtCert 20 := ⟨mkMat 20 [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r241 : RamCert 20 := ⟨mkLow 20 [[], [(1/101)], [(1/101), (1/102)], [(1/101), (1/102), (1/103)], [(1/101), (1/102), (1/103), (-201/520)], [(1/101), (1/102), (1/103), (-201/520), (-367/2233)], [(1/101), (1/102), (-97/515), (3/260), (6/319), (-2023/4864)], [(-19/101), (-19/102), (7/515), (7/520), (7/319), (245/4864), (3031/109219)], [(1/101), (-16/85), (6/515), (3/260), (6/319), (105/2432), (2598/109219), (-232495/511492)], [(1/101), (1/102), (1/103), (1/104), (5/319), (175/4864), (-22155/109219), (2380/127873), (17200/585737)], [(-19/101), (1/85), (-96/515), (7/520), (-471/2233), (-61/2432), (-3038/109219), (-4351/255746), (171146/9957529), (33767/2843420)], [(1/101), (-16/85), (-96/515), (7/520), (7/319), (245/4864), (-26153/109219), (-4561/255746), (-353246/9957529), (-134795/568684), (-279895/12781583)], [(-19/101), (1/85), (6/515), (-97/520), (-97/319), (-581/2432), (-2702/109219), (-5223/511492), (-2279459/9957529), (6503/284342), (-3935710/12781583), (9346031/450636991)], [(-19/101), (1/85), (6/515), (-97/520), (-97/319), (-581/2432), (-2702/109219), (-5223/511492), (16353/585737), (-537907/2843420), (-1106403/12781583), (-21880865/901273982), (-203285681/796514507)], [(1/101), (-16/85), (-96/515), (7/520), (7/319), (245/4864), (-1833/109219), (-12153/511492), (-446341/9957529), (31507/2843420), (-3084457/12781583), (-41923699/128753426), (-45311483/796514507), (-8958665/1978792851)], [(-19/101), (1/85), (-96/515), (7/520), (-471/2233), (-61/2432), (-3038/109219), (-4351/255746), (171146/9957529), (33767/2843420), (-4278937/12781583), (-245836201/901273982), (-185675454/796514507), (-2799201269/5936378553), (-861913247/3919242570)], [(1/101), (1/102), (1/103), (1/104), (5/319), (175/4864), (2165/109219), (-51365/255746), (-6078090/9957529), (4380/142171), (309980/12781583), (2167506/450636991), (-637750879/1593029014), (-27883624/659597617), (-735831017/2612828380), (-5861988381/29047680746)], [(1/101), (-16/85), (6/515), (3/260), (6/319), (105/2432), (2598/109219), (-14057/511492), (-504821/9957529), (-561457/1421710), (361414/12781583), (-60958035/450636991), (40232358/796514507), (-209763174/659597617), (-34541901/522565676), (-6562605285/29047680746), (-5859707909/69931730118)], [(-19/101), (-19/102), (7/515), (7/520), (7/319), (245/4864), (3031/109219), (-71911/255746), (-1859930/9957529), (-507817/2843420), (-225433/12781583), (-36942932/450636991), (-101520647/1593029014), (-442206610/5936378553), (-612391301/7838485140), (-5291473661/29047680746), (-26102659939/69931730118), (-400321204799/484595276717)], [(1/101), (1/102), (-97/515), (3/260), (6/319), (-2023/4864), (-61021/109219), (21217/511492), (651665/9957529), (-126239/1421710), (-542142/12781583), (-23902309/128753426), (-32838484/796514507), (-176424499/1978792851), (-925548593/2612828380), (-1618801917/4149668678), (-6328227045/11655288353), (-84274071918/484595276717), (-1)]],
  ![3636, (367200/101), (61800/17), (374400/103), (40194/13), (3502080/2233), (982971/304), (368274240/109219), (358471044/127873), (2047262400/585737), (460136988/142171), (648917267040/217286911), (1146980890080/450636991), (2137096279080/796514507), (1881236433600/659597617), (232381445968/130641419), (25175422842480/14523840373), (29075716603020/11655288353), (401900765618520/484595276717), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c251 : BrandtCert 22 := ⟨mkMat 22 [[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 20, 19, 18, 17, 16, 15, 14]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r251 : RamCert 22 := ⟨mkLow 22 [[], [(-123/209)], [(2/209), (6/467)], [(2/209), (6/467), (-445/1423)], [(2/209), (6/467), (22/1423), (44/3379)], [(2/209), (6/467), (-912/1423), (-401/3379), (286/10291)], [(2/209), (6/467), (22/1423), (-1379/3379), (242/10291), (-1592/38347)], [(2/209), (6/467), (22/1423), (44/3379), (154/10291), (-19724/38347), (-173/62262)], [(2/209), (6/467), (22/1423), (44/3379), (154/10291), (858/38347), (473/20754), (2739/64100)], [(-123/209), (-160/467), (36/1423), (72/3379), (252/10291), (1404/38347), (43/1153), (2241/32050), (3942/322909)], [(2/209), (6/467), (-445/1423), (-890/3379), (264/10291), (-7350/38347), (-4603/31131), (-4541/32050), (7458/322909), (10170/210863)], [(2/209), (6/467), (22/1423), (44/3379), (154/10291), (858/38347), (473/20754), (-7098/16025), (-123052/322909), (8334/210863), (1216/438239)], [(1/209), (3/467), (11/1423), (22/3379), (77/10291), (429/38347), (-9232/31131), (1283/64100), (2673/322909), (3645/210863), (-9943/438239), (8238/208129)], [(2/209), (6/467), (22/1423), (44/3379), (154/10291), (858/38347), (473/20754), (-7098/16025), (5148/322909), (7020/210863), (-214393/438239), (-145882/208129), (3401/115393)], [(2/209), (-197/934), (28/1423), (56/3379), (196/10291), (-9199/38347), (505/31131), (-1253/6410), (-58130/322909), (-32317/632589), (-9702/438239), (-96359/416258), (9213/230786), (-1401/8660)], [(2/209), (6/467), (22/1423), (-1335/6758), (-3181/10291), (-81/38347), (-25207/62262), (2023/64100), (6413/322909), (-270439/1265178), (-32654/438239), (44633/416258), (-18533/115393), (9211/155880), (2341/54557)], [(2/209), (6/467), (22/1423), (44/3379), (154/10291), (858/38347), (473/20754), (2739/64100), (-61691/322909), (-299257/1265178), (19323/438239), (-27425/208129), (-95765/230786), (1957/77940), (-1736/54557), (-2326448/7336601)], [(2/209), (-197/934), (28/1423), (56/3379), (-3183/10291), (1378/38347), (2279/62262), (4399/64100), (3869/322909), (-1159/17097), (-169053/876478), (36091/416258), (2412/115393), (-21949/51960), (-3202/54557), (-437127/7336601), (522247/56198591)], [(2/209), (-197/934), (28/1423), (56/3379), (-3183/10291), (1378/38347), (2279/62262), (4399/64100), (3869/322909), (-1159/17097), (-169053/876478), (36091/416258), (2412/115393), (-21949/51960), (-16192/54557), (-352851/7336601), (254999/56198591), (-124670745/215665958)], [(2/209), (6/467), (22/1423), (44/3379), (154/10291), (858/38347), (473/20754), (2739/64100), (-61691/322909), (-299257/1265178), (19323/438239), (-27425/208129), (-95765/230786), (1957/77940), (-1736/54557), (-362396/7336601), (-41860927/56198591), (3419265/107832979), (10694222/158483119)], [(2/209), (6/467), (22/1423), (-1335/6758), (-3181/10291), (-81/38347), (-25207/62262), (2023/64100), (6413/322909), (-270439/1265178), (-32654/438239), (44633/416258), (-18533/115393), (9211/155880), (2341/54557), (-4447711/7336601), (-13244174/56198591), (-19619053/215665958), (-104873789/475449357), (-1860072/1988359)], [(2/209), (-197/934), (28/1423), (56/3379), (196/10291), (-9199/38347), (505/31131), (-1253/6410), (-58130/322909), (-32317/632589), (-9702/438239), (-96359/416258), (9213/230786), (-1401/8660), (-36373/54557), (589932/7336601), (-1870736/56198591), (-39107345/107832979), (-402658234/475449357), (-128287/1988359), (-1)]],
  ![1254, (700500/209), (1067250/467), (5068500/1423), (7718250/3379), (28760250/10291), (93393000/38347), (16025000/10377), (4843635/1282), (948883500/322909), (657358500/210863), (624387000/438239), (346179000/208129), (233820000/115393), (1363925/433), (917075125/327342), (21074471625/7336601), (161749468500/56198591), (178293508875/107832979), (244568157000/158483119), (313486000/1988359), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c257 : BrandtCert 22 := ⟨mkMat 22 [[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r257 : RamCert 22 := ⟨mkLow 22 [[], [(1/107)], [(1/107), (5/326)], [(1/107), (5/326), (-91/235)], [(1/107), (5/326), (3/329), (5/336)], [(1/107), (5/326), (3/329), (5/336), (1/113)], [(1/107), (5/326), (3/329), (5/336), (1/113), (1/114)], [(1/107), (5/326), (3/329), (5/336), (1/113), (-221/570), (-221/347)], [(1/107), (-51/163), (4/329), (5/252), (4/339), (2/171), (20/1041), (310/7941)], [(-63/107), (3/163), (-44/235), (-11/36), (28/1695), (14/855), (28/1041), (434/7941), (-21415/112894)], [(1/107), (5/326), (3/329), (-55/252), (4/339), (2/171), (20/1041), (310/7941), (-22103/112894), (-230445/2090981)], [(1/107), (-51/163), (4/329), (5/252), (-316/1695), (-158/855), (26/1041), (-638/7941), (-5333/112894), (62543/2090981), (1139579/67438796)], [(1/107), (5/326), (3/329), (5/336), (-107/565), (-107/570), (7/347), (-1106/2647), (1554/56447), (3164/56513), (654493/16859699), (-27015620/294143837)], [(1/107), (5/326), (3/329), (5/336), (-107/565), (1/95), (6/347), (93/2647), (774/56447), (58308/2090981), (325983/16859699), (-6946120/294143837), (-81115639/300988718)], [(1/107), (5/326), (-311/1645), (-19/252), (4/339), (2/171), (-322/1041), (-2695/15882), (1385/56447), (-83820/2090981), (-3558824/16859699), (7394628/294143837), (-18395261/1203954872), (4804349/195783680)], [(1/107), (5/326), (-311/1645), (-19/252), (4/339), (2/171), (-322/1041), (-2695/15882), (1385/56447), (-83820/2090981), (401571/67438796), (6255049/294143837), (-162207131/601977436), (-5669973/137048576), (-1001154170/1660337767)], [(1/107), (5/326), (3/329), (5/336), (-107/565), (1/95), (6/347), (93/2647), (-23049/56447), (-720312/2090981), (-5322352/16859699), (-8776136/294143837), (25485665/1203954872), (-9331087/1370485760), (-78586203/1660337767), (312579315/60509966663)], [(1/107), (5/326), (3/329), (5/336), (-107/565), (-107/570), (7/347), (-1106/2647), (1554/56447), (3164/56513), (-12018895/67438796), (-25876041/294143837), (-254889149/1203954872), (-95374943/1370485760), (-501015147/1660337767), (-25928209057/60509966663), (-5476801940/13632461981)], [(1/107), (-51/163), (4/329), (5/252), (-316/1695), (-158/855), (26/1041), (-638/7941), (-14578/56447), (-44532/2090981), (-508025/16859699), (-180483904/294143837), (-44109317/300988718), (-6549947/97891840), (57338238/1660337767), (1904858830/60509966663), (-44470923473/190854467734), (-8940596413/21612703255)], [(1/107), (5/326), (3/329), (-55/252), (4/339), (2/171), (20/1041), (310/7941), (860/56447), (-123370/2090981), (-17210727/67438796), (9393643/294143837), (-235564925/1203954872), (-67404527/274097152), (-88479015/1660337767), (-32166687739/60509966663), (-20699802505/190854467734), (-30063573713/64838109765), (-152275399993/520027311311)], [(-63/107), (3/163), (-44/235), (-11/36), (28/1695), (14/855), (28/1041), (434/7941), (1204/56447), (-1188764/2090981), (-6507011/67438796), (15412627/294143837), (12354798/150494359), (-56220141/342621440), (-130614596/1660337767), (-9325023192/60509966663), (-22772149823/95427233867), (-8646999938/64838109765), (-6603148028/520027311311), (-1658211224591/4118804753410)], [(1/107), (-51/163), (4/329), (5/252), (4/339), (2/171), (20/1041), (310/7941), (-6221/112894), (29095/2090981), (391587/67438796), (-83501963/294143837), (1471125/300988718), (-294553993/685242880), (82173126/1660337767), (4692515180/60509966663), (-247443925/13632461981), (138850625/12967621953), (-361148763290/520027311311), (-2460593528819/4118804753410), (-1)]],
  ![1284, (250368/107), (631680/163), (774144/235), (27120/7), (437760/113), (44416/19), (4065792/1735), (28900864/7941), (802936704/282235), (51792995328/14636867), (56475616704/16859699), (924637341696/294143837), (526266531840/150494359), (4981013301/1529560), (23235827198592/11622364369), (146576231219712/60509966663), (24897834149760/13632461981), (199690487543424/151288922785), (1054414016872960/520027311311), (2739642835823232/2059402376705), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c263 : BrandtCert 23 := ⟨mkMat 23 [[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good263 : c263.Good 263 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r263 : RamCert 23 := ⟨mkLow 23 [[], [(-43/73)], [(2/219), (-69/326)], [(2/219), (2/163), (56/3761)], [(2/219), (2/163), (56/3761), (-3595/18971)], [(2/219), (-69/326), (-1129/3761), (280/18971), (840/27157)], [(-43/73), (-56/163), (-264/3761), (292/18971), (876/27157), (-9640/122077)], [(2/219), (2/163), (56/3761), (166/18971), (-17975/54314), (2800/122077), (-107957/474574)], [(2/219), (2/163), (56/3761), (166/18971), (-17975/54314), (2800/122077), (7060/237287), (-591259/2148228)], [(2/219), (2/163), (56/3761), (166/18971), (498/27157), (1960/122077), (4942/237287), (9241/537057), (337268/18824797)], [(1/219), (1/163), (-950/3761), (139/18971), (417/27157), (-7193/122077), (-3313/237287), (10657/1074114), (306058/18824797), (-18087568/94824203)], [(2/219), (2/163), (56/3761), (-3595/18971), (-10785/27157), (3360/122077), (8472/237287), (-2593/39782), (-1769958/18824797), (-17301277/94824203), (-34612009/65229400)], [(2/219), (2/163), (56/3761), (166/18971), (498/27157), (1960/122077), (-112193/474574), (-545567/2148228), (-986419/18824797), (-36055804/94824203), (-10208109/65229400), (-33473981/234590719)], [(2/219), (2/163), (56/3761), (166/18971), (498/27157), (-25197/122077), (-121833/474574), (-68633/2148228), (-234461/1107341), (1836918/94824203), (111713/97844100), (3713078/234590719), (-8523277/143425980)], [(2/219), (-69/326), (-151/3761), (-3537/18971), (-2251/54314), (-4975/122077), (-16904/237287), (-14369/2148228), (140183/18824797), (1479800/94824203), (-14729/19568820), (-8886470/234590719), (911939/286851960), (-1514343/209319698)], [(2/219), (2/163), (56/3761), (166/18971), (498/27157), (1960/122077), (4942/237287), (9241/537057), (-3959188/18824797), (1037486/94824203), (6252097/195688200), (-63145309/234590719), (-17498893/860555880), (-14974699/627959094), (-1793344339/8712657084)], [(2/219), (2/163), (-922/3761), (222/18971), (666/27157), (-6213/122077), (-842/237287), (-72463/358038), (-707826/18824797), (1504078/94824203), (-2415751/24461025), (-4167224/234590719), (-9115891/172111176), (-9974045/627959094), (6787492/2178164271), (1468764748/229050509693)], [(2/219), (2/163), (56/3761), (-3595/18971), (-2599/54314), (-24637/122077), (1534/237287), (5329/716076), (156795/18824797), (-17548059/94824203), (-4404037/48922050), (-28072444/234590719), (-106265249/286851960), (-8254467/209319698), (-181854430/726054757), (-15355514580/229050509693), (-2050086667/209535928900)], [(2/219), (2/163), (56/3761), (-3595/18971), (-2599/54314), (-24637/122077), (1534/237287), (5329/716076), (156795/18824797), (-17548059/94824203), (-4404037/48922050), (-28072444/234590719), (-106265249/286851960), (-56063127/209319698), (-104001655/2904219028), (-5919897549/229050509693), (-14862204107/1047679644500), (-244626643233/756719163035)], [(2/219), (2/163), (-922/3761), (222/18971), (666/27157), (-6213/122077), (-842/237287), (-72463/358038), (-707826/18824797), (1504078/94824203), (-2415751/24461025), (-4167224/234590719), (-9115891/172111176), (-9974045/627959094), (-928363657/4356328542), (-61567243790/229050509693), (-138297270846/261919911125), (-83749321296/756719163035), (-558707241278/6105241284371)], [(2/219), (2/163), (56/3761), (166/18971), (498/27157), (1960/122077), (4942/237287), (9241/537057), (-3959188/18824797), (1037486/94824203), (6252097/195688200), (-63145309/234590719), (-17498893/860555880), (-158400679/627959094), (19225964/2178164271), (-75169528300/229050509693), (-224849691977/1047679644500), (-39920931163/756719163035), (-866834189539/6105241284371), (-5799423316063/16491139737742)], [(2/219), (-69/326), (-151/3761), (-3537/18971), (-2251/54314), (-4975/122077), (-16904/237287), (-14369/2148228), (140183/18824797), (1479800/94824203), (-14729/19568820), (-8886470/234590719), (911939/286851960), (-1514343/209319698), (-215883884/726054757), (-12284453700/229050509693), (-224422823127/1047679644500), (-110667649013/756719163035), (-5318125183453/12210482568742), (-6387503032957/16491139737742), (-1775025872675/3113245979287)], [(2/219), (2/163), (56/3761), (166/18971), (498/27157), (-25197/122077), (-121833/474574), (-68633/2148228), (-234461/1107341), (1836918/94824203), (111713/97844100), (3713078/234590719), (-8523277/143425980), (-38766131/104659849), (-13629087/1452109514), (-60222636522/229050509693), (-2010540857/104767964450), (-55550923666/151343832607), (-4041274523655/12210482568742), (-2152106694361/8245569868871), (-1338220106612/3113245979287), (-1)]],
  ![1314, (256236/73), (492691/163), (14911206/3761), (42690804/18971), (95952522/27157), (373015164/122077), (844253604/237287), (2466048407/716076), (74531823558/18824797), (153810925200/94824203), (92194152567/32614700), (676396921680/234590719), (13710440219/3984055), (380452692668/104659849), (30005616769783/8712657084), (823476200577000/229050509693), (59478126214551/20953592890), (9597439299031212/3783595815175), (12962035833865212/6105241284371), (20799596387616447/8245569868871), (4540584496317801/3113245979287), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

noncomputable def LD263 : LevelData (Fin 23) := c263.toLevelData (by norm_num) (by norm_num) good263

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c269 : BrandtCert 23 := ⟨mkMat 23 [[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r269 : RamCert 23 := ⟨mkLow 23 [[], [(1/112)], [(1/112), (-219/565)], [(1/112), (1/113), (35/1292)], [(1/112), (1/113), (35/1292), (11/1303)], [(1/112), (1/113), (35/1292), (11/1303), (55/3964)], [(1/112), (-219/565), (-403/1292), (21/1303), (105/3964), (105/4019)], [(1/112), (1/113), (35/1292), (11/1303), (55/3964), (-7763/12057), (525/16312)], [(1/112), (1/113), (35/1292), (11/1303), (55/3964), (55/4019), (315/16312), (3225/184807)], [(1/112), (1/113), (35/1292), (11/1303), (55/3964), (55/4019), (315/16312), (3225/184807), (1419/186226)], [(1/112), (1/113), (35/1292), (-2529/6515), (-2529/3964), (341/12057), (651/16312), (6665/184807), (14663/931130), (14663/565773)], [(-33/56), (6/565), (21/646), (66/6515), (33/1982), (66/4019), (189/8156), (3870/184807), (-176293/931130), (3311/188591), (7161/199162)], [(1/112), (1/113), (35/1292), (-1237/6515), (33/1982), (-3766/12057), (483/16312), (-27679/184807), (13029/931130), (4343/188591), (-727647/8563966), (1675/67491)], [(1/112), (-107/565), (-46/323), (16/1303), (20/991), (80/4019), (-5753/16312), (-5973/26401), (1890/93113), (-167326/565773), (659215/8563966), (21265/607419), (119959/12908124)], [(1/112), (1/113), (35/1292), (-1237/6515), (33/1982), (66/4019), (189/8156), (3870/184807), (-176293/931130), (-13561/43521), (-3579173/8563966), (-20983/1417311), (-180109/4302708), (-4246395/444317711)], [(1/112), (1/113), (35/1292), (11/1303), (-312/991), (220/12057), (-3599/16312), (5875/184807), (-85941/465565), (88/3471), (-720623/4281983), (-118966/472437), (9921/358559), (-10649808/444317711), (-3228632/42372219)], [(1/112), (1/113), (-265/646), (18/1303), (45/1982), (90/4019), (-473/8156), (-43086/184807), (3219/186226), (5365/188591), (498945/8563966), (-883145/4251933), (17267/6454062), (-153947770/444317711), (610679765/11948965758), (-1390399/42162714)], [(1/112), (1/113), (-265/646), (18/1303), (45/1982), (90/4019), (-473/8156), (-43086/184807), (3219/186226), (5365/188591), (498945/8563966), (5365/202473), (-244967/1075677), (-40735308/444317711), (276134915/5974482879), (904862/21081357), (-9966677236/22379640517)], [(1/112), (1/113), (35/1292), (11/1303), (-312/991), (220/12057), (-3599/16312), (5875/184807), (-85941/465565), (88/3471), (-720623/4281983), (-74884/4251933), (285131/12908124), (-14690093/444317711), (-868692893/11948965758), (-58623817/84325428), (-163317565/22379640517), (2701419190/37981000927)], [(1/112), (1/113), (35/1292), (-1237/6515), (33/1982), (66/4019), (189/8156), (3870/184807), (-176293/931130), (-13561/43521), (-3579173/8563966), (-20983/1417311), (-180109/4302708), (-120419511/444317711), (-749122541/1327662862), (-94529/780791), (-328397139/22379640517), (4076630905/75962001854), (-62161538702/175458790667)], [(1/112), (-107/565), (-46/323), (16/1303), (20/991), (80/4019), (-5753/16312), (-5973/26401), (1890/93113), (-167326/565773), (659215/8563966), (21265/607419), (119959/12908124), (-136547869/444317711), (-1629423901/5974482879), (-1057624/21081357), (-4074912268/22379640517), (-38194504583/75962001854), (-20047956692/175458790667), (-12768906597/25724787661)], [(1/112), (1/113), (35/1292), (-1237/6515), (33/1982), (-3766/12057), (483/16312), (-27679/184807), (13029/931130), (4343/188591), (-727647/8563966), (-890285/4251933), (-3667321/6454062), (11597702/444317711), (-52844086/663831431), (-93839/4684746), (-6785870400/22379640517), (-11677831559/37981000927), (9723327892/175458790667), (-132412640890/694569266847), (-5544610467/10719972556)], [(-33/56), (6/565), (21/646), (66/6515), (33/1982), (66/4019), (189/8156), (3870/184807), (-176293/931130), (3311/188591), (7161/199162), (-574309/1417311), (-823321/4302708), (25321341/444317711), (-380604017/11948965758), (-10411531/84325428), (-1060465909/22379640517), (-11945651719/37981000927), (-102972623165/175458790667), (-217396147838/694569266847), (-5175362089/10719972556), (-1)]],
  ![1344, (113565/28), (1038768/565), (1309515/323), (3187056/1303), (2423457/991), (13114848/4019), (12382069/4078), (748628520/184807), (227440746/93113), (2295142888/942955), (1709277066/497905), (1153125744/322457), (29769286637/9681093), (9606968469432/3110223977), (45198429408/14124073), (2998871829278/990823779), (61073449490616/22379640517), (70534433848134/37981000927), (279216845272494/175458790667), (34475431740096/25724787661), (31157973211028/24119938251), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c271 : BrandtCert 23 := ⟨mkMat 23 [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]],
  ![6, 6, 6, 6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r271 : RamCert 23 := ⟨mkLow 23 [[], [(2/227)], [(2/227), (-217/1145)], [(2/227), (2/229), (5/464)], [(1/227), (1/229), (5/928), (-227/1170)], [(2/227), (-444/1145), (-187/2784), (1/78), (105/5431)], [(-43/227), (-43/229), (-215/928), (17/1170), (119/5431), (-6387/69440)], [(2/227), (2/229), (-1085/5568), (5/468), (175/10862), (-1/1085), (-128/3501)], [(2/227), (2/229), (-1085/5568), (-439/2340), (-5413/10862), (521/69440), (-8081/304587), (-15635/39939)], [(2/227), (2/229), (5/464), (1/117), (-2270/5431), (-14943/69440), (221/101529), (320/13313), (-1346439/12733808)], [(-43/227), (12/1145), (3/232), (2/195), (84/5431), (-15051/69440), (-27743/101529), (-9248/13313), (-2460723/12733808), (-14734993/43260099)], [(2/227), (-217/1145), (-157/5568), (5/468), (175/10862), (-5447/17360), (-19652/304587), (181/39939), (215465/12733808), (-2697773/43260099), (-15351187/104950144)], [(2/227), (2/229), (5/464), (1/117), (70/5431), (207/13888), (-7115/33843), (90/13313), (-3268023/12733808), (-369229/43260099), (-15817079/104950144), (-2738311/456928157)], [(-43/227), (12/1145), (3/232), (2/195), (84/5431), (621/34720), (-7402/304587), (836/39939), (389923/12733808), (1188737/43260099), (-1225771/52475072), (7968650/456928157), (22106311/2079259086)], [(-43/227), (12/1145), (3/232), (-22/117), (-370/5431), (27/1240), (-5992/304587), (1040/39939), (-36041/795863), (-12803024/43260099), (-9780491/52475072), (-2674614/456928157), (-11824165/693086362), (-223839165/10077370423)], [(2/227), (2/229), (5/464), (1/117), (70/5431), (207/13888), (5405/304587), (782/39939), (348589/12733808), (993295/43260099), (7380341/104950144), (-198800859/456928157), (22426424/1039629543), (168766780/10077370423), (1132468619/43071844697)], [(2/227), (2/229), (-1085/5568), (-439/2340), (-733/10862), (103/34720), (-3242/101529), (-623/13313), (-1572621/12733808), (-574559/43260099), (-6674623/104950144), (1692337/456928157), (-23861633/1039629543), (-1895724976/10077370423), (-299469612/6153120671), (5305484212/180549128637)], [(2/227), (2/229), (-1085/5568), (-439/2340), (-733/10862), (103/34720), (-3242/101529), (-623/13313), (-1572621/12733808), (-574559/43260099), (-6674623/104950144), (1692337/456928157), (-23861633/1039629543), (9659690/530387917), (-11949818542/43071844697), (-37380375031/180549128637), (-257133945223/795530583571)], [(2/227), (2/229), (5/464), (1/117), (70/5431), (207/13888), (5405/304587), (782/39939), (348589/12733808), (993295/43260099), (7380341/104950144), (11099429/456928157), (-406598687/2079259086), (-4040432987/10077370423), (627448406/43071844697), (5104389289/180549128637), (-233566963100/795530583571), (-213664730109/2880476811367)], [(-43/227), (12/1145), (3/232), (-22/117), (-370/5431), (27/1240), (-5992/304587), (1040/39939), (-36041/795863), (-12803024/43260099), (-9780491/52475072), (-2674614/456928157), (-11824165/693086362), (-2303098251/10077370423), (-17616217006/43071844697), (7541294879/180549128637), (-268361063869/795530583571), (-872507726265/2880476811367), (-2407821984225/10550345765212)], [(-43/227), (12/1145), (3/232), (2/195), (84/5431), (621/34720), (-7402/304587), (836/39939), (389923/12733808), (1188737/43260099), (-1225771/52475072), (-96981494/456928157), (3228000/346543181), (-282531054/10077370423), (-11252666179/43071844697), (-100019308748/180549128637), (14473717201/795530583571), (-1328811729309/2880476811367), (20116286573/10550345765212), (-10357112452573/24019912507873)], [(2/227), (2/229), (5/464), (1/117), (70/5431), (207/13888), (-7115/33843), (90/13313), (-3268023/12733808), (-369229/43260099), (-15817079/104950144), (-15384065/65275451), (-186996054/346543181), (191138130/10077370423), (-1242892146/43071844697), (-55228777018/180549128637), (-19522560973/795530583571), (-392525136010/2880476811367), (-244243354904/2637586441303), (-3846575625252/24019912507873), (-30485482670716/45029321913767)], [(2/227), (-217/1145), (-157/5568), (5/468), (175/10862), (-5447/17360), (-19652/304587), (181/39939), (215465/12733808), (-2697773/43260099), (-15351187/104950144), (-67822563/456928157), (-235309856/1039629543), (-1875183010/10077370423), (-673880565/43071844697), (-1957278740/60183042879), (-31419767607/795530583571), (-72967489674/2880476811367), (-1796416661986/2637586441303), (-9816224430048/24019912507873), (-14543839243051/45029321913767), (-1)]],
  ![4086, (927450/227), (902016/229), (236925/58), (48879/26), (18748800/5431), (24671547/6944), (1797255/778), (1146042720/386077), (17520340095/6366904), (28336538880/14420033), (185055903585/52475072), (1684199859660/456928157), (1360445007105/346543181), (34888194204570/10077370423), (146244794195970/43071844697), (71597752521390/20061014293), (2333186217207270/795530583571), (8545780069821720/2880476811367), (9728064565688565/5275172882606), (36473750750151270/24019912507873), (57168642062841930/45029321913767), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c277 : BrandtCert 23 := ⟨mkMat 23 [[0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r277 : RamCert 23 := ⟨mkLow 23 [[], [(1/116)], [(1/116), (1/117)], [(1/116), (1/117), (1/118)], [(1/116), (1/117), (-56/295), (6/359)], [(-11/58), (2/195), (3/295), (6/359), (9/727)], [(1/116), (-37/195), (3/295), (6/359), (9/727), (-3419/17664)], [(-11/58), (2/195), (3/295), (6/359), (-1687/8724), (-233/8832), (830/82621)], [(-11/58), (-22/117), (7/590), (7/359), (21/1454), (-475/17664), (-95/2849), (-48198/201505)], [(1/116), (1/117), (-56/295), (6/359), (-251/8724), (75/5888), (45/2849), (33727/4634615), (-30747/147929)], [(1/116), (-37/195), (3/295), (6/359), (9/727), (-3419/17664), (-23363/82621), (11952/926923), (-215/5101), (6322/528915)], [(1/116), (1/117), (1/118), (5/359), (15/1454), (15/1472), (36/2849), (522/40301), (-93140/443787), (-3887437/15867450), (13151/1135605)], [(1/116), (1/117), (-56/295), (6/359), (-251/8724), (75/5888), (45/2849), (33727/4634615), (587/30606), (-218602/7933725), (-238163/1135605), (-10830782/51837109)], [(1/116), (1/117), (-56/295), (-112/359), (-221/8724), (95/5888), (57/2849), (-187543/926923), (-150/5101), (-84593/2644575), (11333/378535), (117936/51837109), (-340492074/1387358443)], [(1/116), (1/117), (1/118), (-113/359), (10/727), (-3395/17664), (-97/407), (65772/4634615), (1028/147929), (354389/15867450), (-227849/2271210), (1302497/51837109), (10481114/1387358443), (-1623603521/5668957478)], [(1/116), (-37/195), (3/295), (6/359), (9/727), (9/736), (-2280/82621), (-39888/201505), (-35738/443787), (-3415339/15867450), (-41413/1135605), (-2907497/51837109), (-11594358/1387358443), (-800236300/2834478739), (-2165763831/33247026962)], [(1/116), (1/117), (-56/295), (6/359), (-341/1454), (-3365/17664), (-1853/82621), (-182046/4634615), (2891/887574), (-263446/7933725), (-298769/1135605), (604024/51837109), (-120740483/1387358443), (-165244495/2834478739), (-11006794303/33247026962), (-5946336269/135138268527)], [(-11/58), (-22/117), (7/590), (7/359), (21/1454), (-475/17664), (-95/2849), (-117102/4634615), (-45543/147929), (-348164/7933725), (-66976/1135605), (-3057194/51837109), (-3667410/1387358443), (43952297/5668957478), (-16650869675/66494053924), (-8628376075/90092179018), (-182799508281/489177630616)], [(-11/58), (2/195), (3/295), (6/359), (9/727), (-511/17664), (-17095/82621), (-24228/926923), (-39485/887574), (2959/352610), (-44027/151414), (541515/51837109), (-363024819/1387358443), (-247479889/5668957478), (-3045544039/33247026962), (-1367714243/45046089509), (-73258934919/489177630616), (-87238621549/186087328221)], [(1/116), (-37/195), (3/295), (6/359), (-1687/8724), (87/5888), (-2019/82621), (-1108969/4634615), (-77711/887574), (-43097/5289150), (-26093/757070), (-11509353/51837109), (-60428979/1387358443), (-156503340/2834478739), (564824119/66494053924), (-100956526655/270276537054), (-10340632153/122294407654), (-286417516664/1674785953989), (-168357974932/1152224083341)], [(-11/58), (2/195), (3/295), (6/359), (9/727), (-691/2944), (-2850/82621), (-155328/4634615), (-41147/887574), (-363799/1763050), (-35623/757070), (-13752993/51837109), (-73992021/1387358443), (-12508302/2834478739), (-2716300043/66494053924), (-28336484323/90092179018), (-47838639627/489177630616), (-320084973557/1674785953989), (-3459879409/14585114979), (-13764731975111/23244696795637)], [(1/116), (1/117), (-56/295), (-230/359), (-191/8724), (5/256), (-15663/82621), (83707/4634615), (361/15303), (-3659887/15867450), (-64163/2271210), (-1727131/51837109), (-57892702/1387358443), (-1095370331/5668957478), (-4104024940/16623513481), (-4848137804/45046089509), (-40344930273/244588815308), (-218466247826/1674785953989), (-590755497703/1152224083341), (-3685993151693/23244696795637), (-79183275113/139053753952)], [(1/116), (1/117), (1/118), (5/359), (-875/2181), (45/2944), (54/2849), (-64612/926923), (95/30606), (-3509/5289150), (20899/757070), (-10618131/51837109), (-366006711/1387358443), (-238735580/2834478739), (1160595781/66494053924), (-3079214795/90092179018), (-63228158631/489177630616), (-21556540667/558261984663), (-13308904155/128024898149), (-5793971668833/23244696795637), (-59870478839/139053753952), (-1)]],
  ![4176, (121095/29), (54280/13), (148626/59), (7223472/1795), (14625792/3635), (247863/64), (319788435/82621), (734911272/201505), (571228200/147929), (125370792/35261), (7153521042/1892675), (191455465134/51837109), (4693896791784/1387358443), (9176179441512/2834478739), (55947243170178/16623513481), (135013026050016/45046089509), (346680692475723/122294407654), (159006923501058/62029109407), (1069256052599302/384074694447), (40566429747924864/23244696795637), (28643015569023/34763438488), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c281 : BrandtCert 24 := ⟨mkMat 24 [[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r281 : RamCert 24 := ⟨mkLow 24 [[], [(1/117)], [(1/117), (1/118)], [(1/117), (1/118), (5/359)], [(1/117), (1/118), (5/359), (5/364)], [(1/117), (1/118), (5/359), (5/364), (3/367)], [(1/117), (1/118), (5/359), (5/364), (-713/1835), (21/1850)], [(1/117), (1/118), (5/359), (-703/1092), (5/367), (1/74), (25/1131)], [(1/117), (1/118), (5/359), (5/364), (3/367), (3/370), (5/377), (25/1424)], [(1/117), (-229/590), (7/359), (1/52), (21/1835), (21/1850), (7/377), (35/1424), (11/1025)], [(1/117), (1/118), (5/359), (5/364), (3/367), (-176/925), (6/377), (-347/1424), (-1333/7175), (51/1166)], [(1/117), (-56/295), (6/359), (3/182), (18/1835), (9/925), (-1724/7917), (115/4272), (-4019/21525), (-236/1749), (-1293/90899)], [(1/117), (1/118), (5/359), (5/364), (-349/1835), (-349/1850), (-593/7917), (115/4272), (253/21525), (23/636), (-3861/181798), (938257/253961038)], [(1/117), (-56/295), (6/359), (-341/1092), (23/1835), (-172/925), (2/87), (-13/89), (16/1025), (-149/1166), (-4578/90899), (-3067659/126980519), (-37677844/2360299565)], [(1/117), (1/118), (-113/359), (5/273), (-344/1835), (23/1850), (-347/1131), (25/712), (22/1435), (-915/2332), (435/10694), (-18230205/253961038), (-90658251/2360299565), (95852491/10036386974)], [(-23/39), (3/295), (6/359), (3/182), (18/1835), (9/925), (6/377), (-347/1424), (13/1025), (91/2332), (-47299/181798), (6036555/253961038), (35057253/2360299565), (-113366584/5018193487), (315349026/5398980757)], [(1/117), (1/118), (-113/359), (5/273), (4/367), (2/185), (20/1131), (25/1068), (-4052/21525), (23/636), (-3861/181798), (-62327447/253961038), (-462641547/2360299565), (199658157/10036386974), (-2946537683/37792865299), (690359449/21102676584)], [(1/117), (1/118), (-113/359), (5/273), (4/367), (2/185), (20/1131), (25/1068), (-4052/21525), (23/636), (-3861/181798), (-5061077/253961038), (8680803/472059913), (147109050/5018193487), (-11882248282/37792865299), (-1543731865/7034225528), (-76794257319/602307194261)], [(-23/39), (3/295), (6/359), (3/182), (18/1835), (9/925), (6/377), (-347/1424), (13/1025), (91/2332), (-6489/181798), (6851145/253961038), (-462104339/2360299565), (-143928531/10036386974), (1428751067/37792865299), (-2445281221/5275669146), (-145759920044/602307194261), (-27637522003/294983291163)], [(1/117), (1/118), (-113/359), (5/273), (-344/1835), (23/1850), (-347/1131), (25/712), (22/1435), (-915/2332), (435/10694), (-18230205/253961038), (-90658251/2360299565), (95852491/10036386974), (-22425456545/37792865299), (157674513/1758556382), (-218514055308/602307194261), (-150294032479/589966582326), (-9179202961/431052517345)], [(1/117), (-56/295), (6/359), (-341/1092), (23/1835), (-172/925), (2/87), (-13/89), (16/1025), (-149/1166), (-4578/90899), (-31700844/126980519), (-543723406/2360299565), (-4219970359/10036386974), (-525561429/37792865299), (-170653695/7034225528), (-1532128287/19429264331), (1330393861/53633325666), (-107780274701/862105034690), (-37632462281/348300196128)], [(1/117), (1/118), (5/359), (5/364), (-349/1835), (-349/1850), (-593/7917), (115/4272), (253/21525), (23/636), (-3861/181798), (938257/253961038), (-687232891/2360299565), (-2586366629/10036386974), (-2207930777/37792865299), (-622764349/2637834573), (-20861237104/602307194261), (-690984664411/2359866329304), (-221669887469/862105034690), (-180262440847/464400261504), (-54268426185/154637294924)], [(1/117), (-56/295), (6/359), (3/182), (18/1835), (9/925), (-1724/7917), (115/4272), (-4019/21525), (-236/1749), (-1293/90899), (-44818591/126980519), (11259084/2360299565), (-2701592159/10036386974), (-4204422491/37792865299), (69155677/1918425144), (-71301384869/602307194261), (-188033542957/589966582326), (-84841652/86210503469), (-505807671595/696600392256), (-55265503109/143591773858), (-1838229475838/3225101744339)], [(1/117), (1/118), (5/359), (5/364), (3/367), (-176/925), (6/377), (-347/1424), (-1333/7175), (51/1166), (-51936/90899), (-2851065/126980519), (-75323388/2360299565), (-843377367/10036386974), (394728237/5398980757), (-189143595/879278191), (-21580362720/602307194261), (-51002839003/786622109768), (-256724025039/431052517345), (309731730343/1393200784512), (-531078250081/2010284834012), (-1386872268501/3225101744339), (-1)]],
  ![1404, (165200/39), (150780/59), (917280/359), (55050/13), (1554000/367), (665028/185), (1196160/377), (753375/178), (391776/205), (2181576/583), (1015844152/272697), (495662908650/126980519), (1686113011632/472059913), (15873003425580/5018193487), (17726248330560/5398980757), (3011535971305/879278191), (1982287716615360/602307194261), (241389409713200/98327763721), (117028865899008/86210503469), (17589992297605/7256254086), (48376526165085/22091042132), (33131979986175420/41926322676407), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c283 : BrandtCert 24 := ⟨mkMat 24 [[2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]],
  ![6, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r283 : RamCert 24 := ⟨mkLow 24 [[], [(1/143)], [(-45/143), (4/359)], [(-45/143), (4/359), (-226/851)], [(-92/143), (5/359), (-103/851), (-103/625)], [(2/143), (-140/359), (12/851), (12/625), (33/1123)], [(2/143), (3/359), (10/851), (2/125), (-285/1123), (7/342)], [(2/143), (-140/359), (12/851), (12/625), (33/1123), (-97/1026), (7/411)], [(2/143), (3/359), (10/851), (2/125), (55/2246), (17/1368), (7/548), (20/1899)], [(2/143), (3/359), (10/851), (-791/3750), (-24/1123), (-55/216), (19/1644), (-8/1899), (1571/69184)], [(2/143), (3/359), (10/851), (2/125), (55/2246), (-134/513), (-157/822), (-4/633), (1407/69184), (-146199/3822437)], [(2/143), (3/359), (-339/1702), (-83/1875), (-24/1123), (13/684), (1/137), (-380/1899), (-44065/69184), (55945/3822437), (908101/35204363)], [(2/143), (3/359), (10/851), (-791/3750), (-673/2246), (37/1368), (-25/548), (-365/1899), (1063/34592), (-959806/3822437), (111419/35204363), (-569807/17205728)], [(2/143), (3/359), (-339/1702), (-83/1875), (-24/1123), (13/684), (1/137), (31/1899), (1271/69184), (-808271/3822437), (342723/35204363), (-4816135/15055012), (-4811128/69546891)], [(2/143), (3/359), (10/851), (2/125), (55/2246), (17/1368), (-107/548), (3/211), (1107/69184), (65973/3822437), (-971629/35204363), (7749907/240880192), (2527735/139093782), (58535125/2075753689)], [(2/143), (3/359), (10/851), (2/125), (55/2246), (17/1368), (7/548), (-391/1899), (265/17296), (-777348/3822437), (142696/35204363), (-1600899/60220048), (-23030254/69546891), (-17945759/34028749), (1406433934/40179592663)], [(2/143), (3/359), (-339/1702), (-83/1875), (-24/1123), (13/684), (-55/274), (38/1899), (779/34592), (31354/3822437), (-822850/35204363), (-870861/34411456), (-1188959/139093782), (-85034642/2075753689), (-17677772573/40179592663), (2576121118/121019447925)], [(2/143), (3/359), (10/851), (-791/3750), (-673/2246), (37/1368), (-25/548), (46/1899), (41/1504), (-125902/3822437), (455065/35204363), (2261417/120440096), (-8645529/23182297), (-63912699/2075753689), (-157808824/819991687), (-18461569819/121019447925), (-57514224641/447102458777)], [(2/143), (3/359), (-339/1702), (-83/1875), (-24/1123), (13/684), (1/137), (31/1899), (1271/69184), (21937/3822437), (-7009753/35204363), (-1483299/60220048), (137170/69546891), (-83880001/2075753689), (361729080/40179592663), (-31220942/8067963195), (-140984311920/447102458777), (-16339876448/404752208561)], [(2/143), (3/359), (10/851), (2/125), (55/2246), (-134/513), (7/411), (-430/1899), (-5357/17296), (-970668/3822437), (-1743568/35204363), (-17198313/34411456), (-14100371/139093782), (-5670833/34028749), (227733557/5739941809), (-38242457134/121019447925), (20292270874/447102458777), (-22785889907/809504417122), (17972410483/1729961787414)], [(2/143), (3/359), (10/851), (-791/3750), (-24/1123), (-55/216), (19/1644), (-8/1899), (1571/69184), (-328603/3822437), (-9106864/35204363), (522573/17205728), (-4271809/69546891), (-14414939/2075753689), (-7842835796/40179592663), (-2973292321/121019447925), (-169614226544/447102458777), (-180865267859/404752208561), (-285633786581/1729961787414), (-35581337453/348245335453)], [(2/143), (3/359), (10/851), (2/125), (55/2246), (17/1368), (-107/548), (3/211), (1107/69184), (65973/3822437), (-8616503/35204363), (1366587/34411456), (2666041/139093782), (1105363/34028749), (-1576415497/40179592663), (7703904233/121019447925), (-28879009238/447102458777), (265983086/21302747819), (-450318262610/864980893707), (453514971002/4527189360889), (-112649668766/462924623009)], [(2/143), (-140/359), (12/851), (12/625), (33/1123), (-97/1026), (7/411), (-63/211), (45/2162), (-22176/3822437), (-7952362/35204363), (-292989/7527506), (-2804624/69546891), (23070419/2075753689), (-7788573876/40179592663), (-9533132738/121019447925), (-38234273707/447102458777), (-258874832779/809504417122), (-168656882721/576653929138), (-891876495147/4527189360889), (-241866486519/462924623009), (-1696769733793/1784225304831)], [(2/143), (3/359), (10/851), (2/125), (-285/1123), (7/342), (-34/137), (14/633), (-10533/34592), (75354/3822437), (-940838/35204363), (-1314391/8602864), (-3781882/69546891), (-536931983/2075753689), (-131951494/5739941809), (-61620707134/121019447925), (-32168683601/447102458777), (-71770381545/404752208561), (-55693237933/1729961787414), (-3626270449855/4527189360889), (-108408467724/462924623009), (-87455571038/1784225304831), (-1)]],
  ![2574, (303714/143), (1439892/359), (3172500/851), (1900116/625), (3471984/1123), (77268/19), (535518/137), (1625824/633), (11467311/2944), (14891445549/3822437), (2167921728/749029), (29418334893/8602864), (585362540298/162276079), (16995967696449/4151507378), (102382452944550/40179592663), (42027631125038/13446605325), (1369681473770424/447102458777), (1463547672152244/404752208561), (638333699885349/288326964569), (783268462131228/348245335453), (6037818431548104/6018020099117), (551701802921484/594741768277), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def c293 : BrandtCert 25 := ⟨mkMat 25 [[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

theorem good293 : c293.Good 293 := by decide +kernel

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

def r293 : RamCert 25 := ⟨mkLow 25 [[], [(1/122)], [(1/122), (1/123)], [(1/122), (1/123), (5/374)], [(1/122), (1/123), (5/374), (3/377)], [(1/122), (1/123), (5/374), (3/377), (-739/1900)], [(1/122), (1/123), (5/374), (3/377), (3/380), (5/387)], [(1/122), (1/123), (5/374), (3/377), (3/380), (5/387), (-253/392)], [(1/122), (1/123), (5/374), (3/377), (3/380), (5/387), (5/392), (25/1479)], [(1/122), (-39/205), (-117/374), (23/1885), (23/1900), (23/1161), (23/1176), (115/4437), (253/22350)], [(1/122), (1/123), (-59/187), (4/377), (-357/1900), (-599/8127), (25/1176), (125/4437), (-2081/11175), (-15266/305309)], [(-36/61), (2/205), (3/187), (18/1885), (9/950), (2/129), (3/196), (10/493), (-1413/7450), (5313/305309), (-11749829/46438494)], [(1/122), (-39/205), (3/187), (18/1885), (9/950), (2/129), (3/196), (10/493), (-1413/7450), (-8097/305309), (-3682/146033), (-35588970/927088141)], [(1/122), (1/123), (5/374), (3/377), (-181/950), (-362/1161), (25/1176), (-1051/4437), (7/447), (8050/305309), (-1935955/46438494), (2046305/132441163), (102539647/4320694072)], [(1/122), (1/123), (5/374), (-359/1885), (9/950), (-1774/8127), (23/1176), (115/4437), (253/22350), (-61231/305309), (-125551/15479498), (20017953/927088141), (13313247/1080173518), (-835448956/18200492267)], [(1/122), (-39/205), (3/187), (-356/1885), (21/1900), (7/387), (1/56), (-7/29), (51/3725), (-73422/305309), (130067/7739749), (4424034/132441163), (-117036353/4320694072), (-4729710293/18200492267), (-1109097266/13510257999)], [(1/122), (1/123), (5/374), (-359/1885), (9/950), (2/129), (-123/392), (-223/1479), (101/7450), (6969/305309), (1407637/46438494), (4193419/132441163), (-103621777/540086759), (-69186608/18200492267), (-202004672/13510257999), (-611108399/8708048414)], [(1/122), (1/123), (5/374), (-359/1885), (9/950), (2/129), (-123/392), (-223/1479), (101/7450), (6969/305309), (1407637/46438494), (4193419/132441163), (98113925/4320694072), (-4492420327/18200492267), (-10246059602/40530773997), (-8069771491/52248290484), (-41350213763/111495382386)], [(1/122), (-39/205), (3/187), (-356/1885), (21/1900), (7/387), (1/56), (-7/29), (51/3725), (-6372/305309), (657356/23219247), (4266454/132441163), (-11431203/540086759), (-516445144/18200492267), (-728888303/27020515998), (-3644586373/8708048414), (-1726390308/18582563731), (-47926362579/216520615384)], [(1/122), (1/123), (5/374), (-359/1885), (9/950), (-1774/8127), (23/1176), (115/4437), (253/22350), (5819/305309), (157657/46438494), (-213277577/927088141), (43250747/4320694072), (-872183969/18200492267), (-12046832488/40530773997), (-1375316209/26124145242), (-14306957558/55747691193), (-298563599453/1082603076920), (-211776865813/1542949869633)], [(1/122), (1/123), (5/374), (3/377), (-181/950), (-362/1161), (25/1176), (-1051/4437), (7/447), (8050/305309), (-1935955/46438494), (2046305/132441163), (-412274247/2160347036), (-3300438446/18200492267), (-3933094831/81061547994), (-1141603756/13062072621), (-16167302470/55747691193), (-25803951811/108260307692), (-690877639958/1542949869633), (-16353094441825/52876358507473)], [(1/122), (-39/205), (3/187), (18/1885), (9/950), (2/129), (3/196), (10/493), (-1413/7450), (-8097/305309), (-3682/146033), (-35588970/927088141), (-2168922915/4320694072), (-3602916543/18200492267), (97066743/9006838666), (-1812031885/17416096828), (-3254361507/37165127462), (-413251734909/1082603076920), (-280229529349/1542949869633), (-7749634229546/52876358507473), (-8036391610571/13405767820324)], [(-36/61), (2/205), (3/187), (18/1885), (9/950), (2/129), (3/196), (10/493), (-1413/7450), (-61737/305309), (-799162/23219247), (-406214474/927088141), (-51685185/1080173518), (691243700/18200492267), (-19270114855/81061547994), (-1567462387/52248290484), (2865652681/111495382386), (-4096619993/541301538460), (9336964058/514316623211), (-9038614756839/52876358507473), (-615991234117/30162977595729), (-5439000848048/23636823802703)], [(1/122), (1/123), (-59/187), (4/377), (-357/1900), (-599/8127), (25/1176), (125/4437), (-2081/11175), (-82316/305309), (-9105353/23219247), (-119199340/927088141), (-184276613/4320694072), (-921172889/18200492267), (-2237535527/40530773997), (-1368844745/26124145242), (2163389159/55747691193), (4760647331/108260307692), (16186907098/514316623211), (-1131427349460/52876358507473), (-11350542664541/120651910382916), (-5488573270815/23636823802703), (-386674431514687/604990016710426)], [(1/122), (-39/205), (-117/374), (23/1885), (23/1900), (23/1161), (23/1176), (115/4437), (253/22350), (-29941/305309), (-4452455/15479498), (-285426315/927088141), (-24487803/540086759), (448187208/18200492267), (3033276/643345619), (-528685129/17416096828), (1244115601/37165127462), (87470355123/1082603076920), (-436637447981/1542949869633), (-18603587729803/52876358507473), (-958607730188/3351441955081), (-12709249683840/23636823802703), (-218315585195739/604990016710426), (-1)]],
  ![1464, (269370/61), (109208/41), (825630/187), (1664400/377), (1779813/475), (114464/43), (323901/98), (2175400/493), (44575114/11175), (40680120744/10685815), (135354868586/38698745), (3784928007072/927088141), (3985907806473/1080173518), (71009916042744/18200492267), (15256500821328/4503419333), (16278325828356/4354024207), (158060049230320/55747691193), (337906021449627/108260307692), (7719948342091058/2571583116055), (105691073495434416/52876358507473), (5176464412791957/3351441955081), (176657084879444392/70910471408109), (517685822049891702/302495008355213), 0]⟩

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

noncomputable def LD293 : LevelData (Fin 25) := c293.toLevelData (by norm_num) (by norm_num) good293

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The primes `q` with a proved level in this file (all primes `11 ≤ q ≤ 293`). -/
def levelPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower

/-- **Rescale the photon of a cascade level** by `c > 0`: same space, form, Fricke and Hecke; `H := c • H`. -/
noncomputable def _root_.RH.CascadeBridge.CascadeLevel.rescale (L : CascadeLevel) (c : ℝ) (hc : 0 < c) :
    CascadeLevel where
  V := L.V
  B := L.B
  H := c • L.H
  F := L.F
  T := L.T
  level := L.level
  level_prime := L.level_prime
  primes := L.primes
  primes_prime := L.primes_prime
  symm := L.symm
  pos := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos hc (mul_pos hc L.pos)
  hodge := fun D hD => by
    simp only [map_smul, smul_eq_mul] at hD
    exact L.hodge D ((mul_eq_zero.mp hD).resolve_left hc.ne')
  F_invol := L.F_invol
  F_isom := L.F_isom
  F_H := by rw [map_smul, L.F_H]
  T_selfAdj := L.T_selfAdj
  T_F := L.T_F
  T_H := fun p hp => by rw [map_smul, L.T_H p hp, smul_comm]

end

end RH.FillM8

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

theorem rescale_pos (hq : q.Prime) : 0 < (166 : ℝ) / ((q : ℝ) - 1) := by
  have : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  exact div_pos (by norm_num) (by linarith)

end

end RH.FillM8.BrandtCert

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- **The normalised level at `q`**: the photon rescaled by `166/(q − 1)`. -/
noncomputable def normLevel (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) : CascadeLevel :=
  (c.cascadeLevel hq hq2 hg).rescale (166 / ((q : ℝ) - 1)) (rescale_pos hq)

end

end RH.FillM8.BrandtCert

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower

noncomputable def N23 : CascadeLevel := c23.normLevel (by norm_num) (by norm_num) good23

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower

noncomputable def N67 : CascadeLevel := c67.normLevel (by norm_num) (by norm_num) good67

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower

noncomputable def N107 : CascadeLevel := c107.normLevel (by norm_num) (by norm_num) good107

end

end RH.FillM8

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower

noncomputable def N167 : CascadeLevel := c167.normLevel (by norm_num) (by norm_num) good167

end

end RH.FillM8

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8
variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  (B : LinearMap.BilinForm ℝ V) (B' : LinearMap.BilinForm ℝ V') {n : ℕ}
  (x : Fin n → V) (x' : Fin n → V') (q α : Fin n → ℝ)

noncomputable def emb : V →ₗ[ℝ] V' := ∑ k, ((α k / q k) • B (x k)).smulRight (x' k)

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def s : ℝ := Real.sqrt 5

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def K23 : Matrix (Fin 3) (Fin 3) ℝ := !![-1/2, 1, 3/2; 1, 1/3, 4/3; 3/2, 4/3, 2/3]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def K67 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/3, 4/3, 1, 1, 1, 1; 4/3, 1/2, 7/6, 1, 1, 7/6; 1, 7/6, 1/2, 7/6, 1, 7/6;
     1, 1, 7/6, 1/2, 4/3, 1; 1, 1, 1, 4/3, 1/2, 7/6; 1, 7/6, 7/6, 1, 7/6, 1/2]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

def B23T : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 3; 0, 1, 2; 1, 1, 1]ᵀ

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

def B67T : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 2, 0, 0, 0, 0; 1, 0, 1, 0, 0, 1; 0, 1, 0, 1, 0, 1; 0, 0, 1, 0, 2, 0; 0, 0, 0, 2, 0, 1; 0, 1, 1, 0, 1, 0]ᵀ

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def x23 : Fin 3 → Fin 3 → ℝ := ![![2, 3, 6], ![3 + 3 * s, -9 - 3 * s, 6], ![3 - 3 * s, -9 + 3 * s, 6]]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def x67 : Fin 3 → Fin 6 → ℝ :=
  ![![1, 2, 2, 2, 2, 2], ![-12/5 * s, -6 + 18/5 * s, 6, -3 - 3/5 * s, -3 - 3/5 * s, 6],
    ![12/5 * s, -6 - 18/5 * s, 6, -3 + 3/5 * s, -3 + 3/5 * s, 6]]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def q23 : Fin 3 → ℝ := ![121, -195 - 57 * s, -195 + 57 * s]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def q67 : Fin 3 → ℝ := ![121, -162 + 42 * s, -162 - 42 * s]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def lam : Fin 3 → ℝ := ![3, (-1 + s) / 2, (-1 - s) / 2]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable def α : Fin 3 → ℝ := ![1, Real.sqrt (5 / 2 + s), Real.sqrt (5 / 2 - s)]

end

end RH.FillM8.Map23

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

def fr67 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

end

end RH.FillM8.Map23

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `c`-scaled Hodge form `c (Σ x)(Σ y) − x · Lap y`. -/
noncomputable def formC (c μ : ℝ) (m : ι → ℝ) (B : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (c • Jm - lap m μ B)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem formC_apply (c μ : ℝ) (m : ι → ℝ) (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    formC c μ m B x y = c * ((∑ i, x i) * (∑ j, y j)) - x ⬝ᵥ (lap m μ B *ᵥ y) := by
  have hJ : (c • (Jm : Matrix ι ι ℝ)) *ᵥ y = fun _ => c * ∑ j, y j := by
    ext i; simp [Jm, mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum]
  rw [formC, Matrix.toBilin'_apply', Matrix.sub_mulVec, dotProduct_sub, hJ]
  congr 1
  simp only [dotProduct]; rw [← Finset.sum_mul]; ring

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The pullback along a fibre map** on mass-weighted vectors: `(pull x)_c = m3_c · x_{a c} / m1_{a c}`. -/
noncomputable def pull (a : κ → ι) (m1 : ι → ℝ) (m3 : κ → ℝ) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun x c := m3 c / m1 (a c) * x (a c)
  map_add' x y := by funext c; simp [mul_add]
  map_smul' r x := by funext c; simp; ring

end

end RH.FillM8.Deg501

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

/-- The `c`-scaled kernel `c J − Lap`. -/
noncomputable def KC (c : ℝ) : Matrix ι ι ℝ := c • Jm - lap L.m L.μ (L.B L.ℓ₀)

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

theorem KC_eq (c : ℝ) (i j : ι) : L.KC c i j = L.K i j + (c - 1) := by
  simp only [KC, K, Matrix.sub_apply, Matrix.smul_apply, Jm, Matrix.of_apply, smul_eq_mul, mul_one]; ring

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

theorem KC_symm (c : ℝ) (i j : ι) : L.KC c i j = L.KC c j i := by rw [KC_eq, KC_eq, L.K_symm]

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

theorem KC_fr (c : ℝ) (i j : ι) : L.KC c (L.fr i) (L.fr j) = L.KC c i j := by rw [KC_eq, KC_eq, L.K_fr]

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

theorem BKC (c : ℝ) (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) : L.B ℓ * L.KC c = L.KC c * (L.B ℓ)ᵀ := by
  have hJ : L.B ℓ * Jm = Jm * (L.B ℓ)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Jm, Matrix.of_apply, mul_one, one_mul, Matrix.transpose_apply]
    rw [L.facts.rowSum ℓ hℓ i, L.facts.rowSum ℓ hℓ j]
  have hK := L.BK ℓ hℓ
  have hE : L.KC c = L.K + (c - 1) • Jm := by
    ext i j; rw [KC_eq]; simp [Jm, Matrix.add_apply, Matrix.smul_apply]
  rw [hE, Matrix.mul_add, Matrix.add_mul, hK, Matrix.mul_smul, Matrix.smul_mul, hJ]

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

theorem KC_form (c : ℝ) (x y : ι → ℝ) :
    Matrix.toBilin' (L.KC c) x y = RH.FillM8.Deg501.formC c L.μ L.m (L.B L.ℓ₀) x y := rfl

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LevelData ι)

/-- **The cascade level with the `c`-scaled Hodge form** `c J − Lap` (`c > 0`): same space, photon, Fricke and Hecke as
`toCascadeLevel` (which is `c = 1`); `HodgeHyp` by the same Perron–Frobenius argument. -/
noncomputable def toCascadeLevelC [Nonempty ι] (c : ℝ) (hc : 0 < c) : CascadeLevel where
  V := ι → ℝ
  B := Matrix.toBilin' (L.KC c)
  H := L.m
  F := LinearMap.funLeft ℝ ℝ L.fr
  T := fun ℓ => Matrix.toLin' (L.B ℓ)ᵀ
  level := L.q
  level_prime := L.facts.q_prime
  primes := L.primes
  primes_prime := L.facts.primes_prime
  symm := fun a b => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']; exact bil_swap (L.KC c) (L.KC_symm c) a b
  pos := by
    rw [KC_form, RH.FillM8.Deg501.formC_apply, lap_mulVec_m L.m L.facts.m_pos _ L.μ L.rowSum0,
      dotProduct_zero, sub_zero]
    exact mul_pos hc (mul_pos L.sum_m_pos L.sum_m_pos)
  hodge := fun D hD => by
    rw [KC_form, RH.FillM8.Deg501.formC_apply, lap_mulVec_m L.m L.facts.m_pos _ L.μ L.rowSum0,
      dotProduct_zero, sub_zero] at hD
    have hs : ∑ i, D i = 0 := by
      rcases mul_eq_zero.mp hD with h | h
      · exact absurd h hc.ne'
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h L.sum_m_pos.ne'
    rw [KC_form, RH.FillM8.Deg501.formC_apply, hs]
    have := lap_psd L.m L.facts.m_pos (L.B L.ℓ₀) L.μ (L.facts.nonneg L.ℓ₀ L.ℓ₀_mem) L.rowSum0
      (L.facts.selfAdj L.ℓ₀ L.ℓ₀_mem) D
    simp only [zero_mul, mul_zero, zero_sub]
    linarith
  F_invol := fun v => by ext i; simp [LinearMap.funLeft_apply, L.fr_invol i]
  F_isom := fun a b => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    exact bil_perm L.fr L.fr_invol (L.KC c) (L.KC_fr c) a b
  F_H := by ext i; simp [LinearMap.funLeft_apply, L.m_fr i]
  T_selfAdj := fun ℓ hℓ a b => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    simp only [Matrix.toLin'_apply]
    have e1 : ((L.B ℓ)ᵀ *ᵥ a) ⬝ᵥ (L.KC c *ᵥ b) = a ⬝ᵥ ((L.B ℓ * L.KC c) *ᵥ b) := by
      rw [Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
    have e2 : a ⬝ᵥ (L.KC c *ᵥ ((L.B ℓ)ᵀ *ᵥ b)) = a ⬝ᵥ ((L.KC c * (L.B ℓ)ᵀ) *ᵥ b) := by
      rw [Matrix.mulVec_mulVec]
    rw [e1, e2, L.BKC c ℓ hℓ]
  T_F := L.toCascadeLevel.T_F
  T_H := L.toCascadeLevel.T_H

end

end RH.EsTower.LevelData

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- Brandt facts without the prime-level class count and mass formula (for an Eichler level). -/
abbrev _root_.RH.FillM8.BrandtCert.GoodW {n : ℕ} (c : BrandtCert n) : Prop :=
  (∀ i, 0 < c.mass i) ∧
  (∀ i j, 0 ≤ c.B i j) ∧
  (∀ i, ∑ j, c.B i j = 3) ∧
  (∀ i j, c.mass i * c.B i j = c.mass j * c.B j i) ∧
  (∀ i, c.fr (c.fr i) = i) ∧
  (∀ i, c.mass (c.fr i) = c.mass i) ∧
  (∀ i j, c.B (c.fr i) (c.fr j) = c.B i j)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- `LevelData` from Eichler-level data; `q` is the ramified prime (its Atkin–Lehner involution is `fr`). -/
noncomputable def _root_.RH.FillM8.BrandtCert.toLevelDataW {n : ℕ} (c : BrandtCert n) {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hg : c.GoodW) : LevelData (Fin n) where
  q := q
  m := fun i => (c.mass i : ℝ)
  B := fun _ => (Matrix.of c.B).map (Int.cast : ℤ → ℝ)
  primes := {2}
  ℓ₀ := 2
  ℓ₀_mem := Set.mem_singleton 2
  facts :=
    { q_prime := hq
      primes_prime := fun ℓ hℓ => by
        rw [Set.mem_singleton_iff.mp hℓ]; exact ⟨Nat.prime_two, fun h => hq2 h.symm⟩
      m_pos := fun i => by exact_mod_cast hg.1 i
      nonneg := fun ℓ _ i j => by
        simp only [Matrix.map_apply, Matrix.of_apply]; exact_mod_cast hg.2.1 i j
      rowSum := fun ℓ hℓ i => by
        rw [Set.mem_singleton_iff.mp hℓ]
        have h : ((∑ j, c.B i j : ℤ) : ℝ) = 3 := by exact_mod_cast hg.2.2.1 i
        push_cast at h
        simp only [Matrix.map_apply, Matrix.of_apply]
        rw [h]; norm_num
      selfAdj := fun ℓ _ i j => by
        simp only [Matrix.map_apply, Matrix.of_apply]; exact_mod_cast hg.2.2.2.1 i j }
  fr := c.fr
  fr_invol := hg.2.2.2.2.1
  m_fr := fun i => by simp only [hg.2.2.2.2.2.1 i]
  B_fr := fun ℓ _ i j => by simp only [Matrix.map_apply, Matrix.of_apply, hg.2.2.2.2.2.2 i j]
  B_comm := fun ℓ _ => rfl

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

def c501 : BrandtCert 56 := ⟨mkMat 56 [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  ![0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 16, 17, 19, 18, 20, 21, 23, 22, 24, 25, 27, 26, 28, 29, 31, 30, 32, 33, 35, 34, 36, 37, 39, 38, 54, 52, 53, 55, 50, 48, 49, 51, 45, 46, 44, 47, 41, 42, 40, 43]⟩

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The degeneracy map `a : (E, C) ↦ E` from the level-`167·3` classes to the level-167 classes (indices of `c167`). -/
def deg501 : Fin 56 → Fin 15 := ![0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14]

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

theorem good501 : c501.GoodW := by decide +kernel

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The level-`167·3` data as `LevelData` (ramified prime 167). -/
noncomputable def LD501 : LevelData (Fin 56) := c501.toLevelDataW (q := 167) (by norm_num) (by norm_num) good501

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- **The level-`167·3` cascade level**: form `¼ J − Lap`, photon `½ m₅₀₁`. -/
noncomputable def N501 : CascadeLevel := (LD501.toCascadeLevelC (1 / 4) (by norm_num)).rescale (1 / 2) (by norm_num)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The level-167 cascade level of FillM8 (form `J − Lap`, photon `m₁₆₇`). -/
noncomputable def C167 : CascadeLevel := c167.cascadeLevel (by norm_num) (by norm_num) good167

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable abbrev m167 : Fin 15 → ℝ := fun i => (c167.mass i : ℝ)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable abbrev m501 : Fin 56 → ℝ := fun i => (c501.mass i : ℝ)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable abbrev B167 : Matrix (Fin 15) (Fin 15) ℝ := (Matrix.of c167.B).map (Int.cast : ℤ → ℝ)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

noncomputable abbrev B501 : Matrix (Fin 56) (Fin 56) ℝ := (Matrix.of c501.B).map (Int.cast : ℤ → ℝ)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The map `e = ½ · pull`. -/
noncomputable def e501 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 56 → ℝ) := (1 / 2 : ℝ) • pull deg501 m167 m501

end

end RH.FillM8.Deg501

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge

/-- **Scale the Hodge form of a cascade level** by `d > 0`: every field (`HodgeHyp` included) is kept. -/
noncomputable def _root_.RH.CascadeBridge.CascadeLevel.scaleForm (L : CascadeLevel) (d : ℝ) (hd : 0 < d) :
    CascadeLevel where
  V := L.V
  B := d • L.B
  H := L.H
  F := L.F
  T := L.T
  level := L.level
  level_prime := L.level_prime
  primes := L.primes
  primes_prime := L.primes_prime
  symm := fun a b => by simp only [LinearMap.smul_apply, L.symm a b]
  pos := by simp only [LinearMap.smul_apply, smul_eq_mul]; exact mul_pos hd L.pos
  hodge := fun D hD => by
    simp only [LinearMap.smul_apply, smul_eq_mul] at hD ⊢
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (L.hodge D ((mul_eq_zero.mp hD).resolve_left hd.ne'))
  F_invol := L.F_invol
  F_isom := fun a b => by simp only [LinearMap.smul_apply, L.F_isom a b]
  F_H := L.F_H
  T_selfAdj := fun p hp a b => by simp only [LinearMap.smul_apply, L.T_selfAdj p hp a b]
  T_F := L.T_F
  T_H := L.T_H

end

end RH.FillM8

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- **The tower level at `167·N`** from Eichler-level data `c` of index `ψ` over 167: form `ψ⁻² J − ψ⁻¹ Lap`, photon `m`. -/
noncomputable def towerLevel {n : ℕ} [NeZero n] (c : BrandtCert n) (hg : c.GoodW) (ψ : ℝ) (hψ : 0 < ψ) :
    CascadeLevel :=
  ((c.toLevelDataW (q := 167) (by norm_num) (by norm_num) hg).toCascadeLevelC (1 / ψ) (by positivity)).scaleForm
    (1 / ψ) (by positivity)

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- Level `167·5` (`gen_167N.sage 5`, `l167x5.json`): 84 classes `(E, C₅)`. -/
def c835 : BrandtCert 84 := ⟨mkMat 84 [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  ![1, 0, 7, 4, 3, 6, 5, 2, 9, 8, 11, 10, 13, 12, 16, 17, 14, 15, 19, 18, 21, 20, 23, 22, 27, 28, 29, 24, 25, 26, 31, 30, 35, 34, 33, 32, 38, 39, 36, 37, 41, 40, 44, 46, 42, 47, 43, 45, 51, 50, 49, 48, 53, 52, 56, 57, 54, 55, 59, 58, 80, 79, 81, 78, 82, 83, 73, 75, 72, 76, 77, 74, 68, 66, 71, 67, 69, 70, 63, 61, 60, 62, 64, 65]⟩

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The degeneracy map `(E, C₅) ↦ E` into the level-167 classes. -/
def deg835 : Fin 84 → Fin 15 := ![0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14]

end

end RH.FillM8.Deg501

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

theorem good835 : c835.GoodW := by decide +kernel

end

end RH.FillM8.Deg501
