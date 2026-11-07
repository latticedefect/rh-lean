-- GENERATED definitions from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.E, RH.Plans.SheetSwap.lam, RH.Plans.SheetSwap.no_sqrt5, RH.Plans.SheetSwap.instFactForallNeRatHPowOfNatHAddHMul_plans, RH.Plans.SheetSwap.K5, RH.Plans.SheetSwap.r5, RH.Plans.SheetSwap.sigma, RH.Plans.SheetSwap.gold5, RH.Plans.SheetSwap.SheetPair, RH.Plans.SheetSwap.sigmaMat, RH.Plans.SheetSwap.castZ, RH.Plans.SheetSwap.Xa, RH.Plans.SheetSwap.Bplane, RH.Plans.SheetSwap.iota, RH.Plans.SheetSwap.castV, RH.Plans.SheetSwap.iotaK, RH.Plans.SheetSwap.Bk, RH.Plans.SheetSwap.Xb, RH.Plans.SheetSwap.sigmaV, RH.Plans.SheetSwap.comp, RH.Plans.SheetSwap.GD.imageSum, RH.Plans.SheetSwap.GD.gR, RH.Plans.SheetSwap.GD.resA, RH.Plans.SheetSwap.GD.resB, RH.Plans.SheetSwap.GD.resolvent, RH.Plans.SheetSwap.contrib, RH.Plans.SheetSwap.Uf, RH.Plans.SheetSwap.Vf, RH.Plans.SheetSwap.R5, RH.Plans.SheetSwap.sqrt5_lift_prop, RH.Plans.SheetSwap.evR, RH.Plans.SheetSwap.rho, RH.Plans.SheetSwap.jK, RH.Plans.SheetSwap.evK, RH.Plans.SheetSwap.Z5, RH.Plans.SheetSwap.z5, RH.Plans.SheetSwap.z5_prim, RH.Plans.SheetSwap.z5_pow_five, RH.Plans.SheetSwap.frobHom, RH.Plans.SheetSwap.frobHom_z5, RH.Plans.SheetSwap.frobHom_ext, RH.Plans.SheetSwap.sig2, RH.Plans.SheetSwap.gX, RH.Plans.SheetSwap.sq5, RH.Plans.SheetSwap.E10, RH.Plans.SheetSwap.parExp, RH.Plans.SheetSwap.perpExp, RH.Plans.SheetSwap.eigG
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_GoldenFive
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Action.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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
import Vendor.FLT.Definitions.Def_CyclotomicUniv_Base

namespace RH.SheetSwap

section
open Matrix
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- The sheet idempotent `E(t) = (½ + t/10)·1 + (t/5)·X`. -/
def E (t : K) (X : A) : A := (1 / 2 + t / 10 : K) • (1 : A) + (t / 5 : K) • X

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- The eigenvalue of `X` on the sheet `t`: `(t − 1)/2`. -/
def lam (t : K) : K := (t - 1) / 2

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

theorem no_sqrt5 : ∀ r : ℚ, r ^ 2 ≠ 5 + 0 * r := by
  intro r h
  have h5 : (r : ℝ) ^ 2 = 5 := by
    have : r ^ 2 = 5 := by simpa using h
    exact_mod_cast this
  have : Real.sqrt 5 = |(r : ℝ)| := by
    rw [← h5, Real.sqrt_sq_eq_abs]
  exact Nat.prime_five.irrational_sqrt ⟨|r|, by rw [Rat.cast_abs, ← this]; norm_num⟩

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 5 + 0 * r) := ⟨no_sqrt5⟩

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- `ℚ(√5)`, Mathlib's `QuadraticAlgebra ℚ 5 0` (`ω² = 5`); a field by `no_sqrt5`. -/
abbrev K5 : Type := QuadraticAlgebra ℚ 5 0

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- `√5 ∈ ℚ(√5)`. -/
noncomputable abbrev r5 : K5 := QuadraticAlgebra.omega

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- **The sheet swap as an honest Galois action**: the nontrivial `ℚ`-algebra automorphism `√5 ↦ −√5` of `ℚ(√5)`
(Mathlib's quadratic conjugation `star`). -/
noncomputable def sigma : K5 ≃ₐ[ℚ] K5 :=
  AlgEquiv.ofRingEquiv (f := (starRingAut : K5 ≃+* K5)) (fun q => by
    ext <;> simp [starRingAut])

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
variable {A : Type*} [Ring A] [Algebra K5 A]

/-- `φ = (1 + √5)/2` in `ℚ(√5)`. -/
noncomputable def gold5 : K5 := (1 + r5) / 2

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
variable {A : Type*} [Ring A] [Algebra K5 A]

/-- A sheet pair: `X² = 1 − X` and `F` a σ-semilinear ring endomorphism fixing `X` give two complementary
idempotents `E(√5)`, `E(−√5)` with `X`-eigenvalues `1/φ`, `−φ`, exchanged by `F`. -/
structure SheetPair (F : A →+* A) (X : A) : Prop where
  idem_pos : E r5 X * E r5 X = E r5 X
  idem_neg : E (-r5) X * E (-r5) X = E (-r5) X
  orth_pn : E r5 X * E (-r5) X = 0
  orth_np : E (-r5) X * E r5 X = 0
  sum_one : E r5 X + E (-r5) X = 1
  eig_pos : X * E r5 X = gold5⁻¹ • E r5 X
  eig_neg : X * E (-r5) X = (-gold5) • E (-r5) X
  swap_pos : F (E r5 X) = E (-r5) X
  swap_neg : F (E (-r5) X) = E r5 X

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Galois action on `M_n(ℚ(√5)) = M_n(ℚ) ⊗ ℚ(√5)`: `σ` on every entry. -/
noncomputable def sigmaMat : Matrix n n K5 →+* Matrix n n K5 := (sigma : K5 →+* K5).mapMatrix

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Integer matrices, viewed over `ℚ(√5)`. -/
def castZ : Matrix n n ℤ →+* Matrix n n K5 := (Int.castRingHom K5).mapMatrix

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- `goldE8 = C⁶ + C⁻⁶` over `ℚ(√5)`. -/
def Xa : Matrix (Fin 8) (Fin 8) K5 := castZ goldE8

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- The matrix of `B₂(167)` on the invariant plane `span{gold1, gold2}`, in the basis `(gold1, gold2)`. -/
def Bplane : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- The golden span as a map `ℤ² → ℤ¹⁵`. -/
def iota (v : Fin 2 → ℤ) : Fin 15 → ℤ := v 0 • gold1 + v 1 • gold2

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- `ℤ`-vectors viewed over `ℚ(√5)`. -/
def castV {m : Type*} (v : m → ℤ) : m → K5 := fun i => ((v i : ℤ) : K5)

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- The golden span over `ℚ(√5)`. -/
def iotaK (v : Fin 2 → K5) : Fin 15 → K5 := v 0 • castV gold1 + v 1 • castV gold2

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- `B₂(167)` over `ℚ(√5)`, and the plane matrix. -/
def Bk : Matrix (Fin 15) (Fin 15) K5 := castZ brandt167

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

def Xb : Matrix (Fin 2) (Fin 2) K5 := castZ Bplane

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- `σ` on vectors, entrywise. -/
noncomputable def sigmaV {m : Type*} (v : m → K5) : m → K5 := fun i => sigma (v i)

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix

/-- The companion matrix of `x² − T x + 1`. -/
def comp (T : K5) : Matrix (Fin 2) (Fin 2) K5 := !![0, -1; 1, T]

end

end RH.SheetSwap

namespace RH.SheetSwap.GD

section
open Matrix
open Real
open scoped goldenRatio

noncomputable def imageSum (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n, Real.cosh (x/2) / (Real.cosh x - Real.cos (2*π*k/n))

end

end RH.SheetSwap.GD

namespace RH.SheetSwap.GD

section
open Matrix
open Real
open scoped goldenRatio

/-- `goldE8` over `ℝ` (as in `GoldenDigamma`, on the sealed `goldE8`). -/
noncomputable def gR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix RH.Thesis.GoldenFive.goldE8

end

end RH.SheetSwap.GD

namespace RH.SheetSwap.GD

section
open Matrix
open Real
open scoped goldenRatio

/-- The resolvent coefficients: `(c - G/2)⁻¹ = a + bG` on any `G` with `G² = 1 - G`. -/
noncomputable def resA (c : ℝ) : ℝ := (2 * c + 1) / (2 * (c ^ 2 + c / 2 - 1 / 4))

end

end RH.SheetSwap.GD

namespace RH.SheetSwap.GD

section
open Matrix
open Real
open scoped goldenRatio

noncomputable def resB (c : ℝ) : ℝ := 1 / (2 * (c ^ 2 + c / 2 - 1 / 4))

end

end RH.SheetSwap.GD

namespace RH.SheetSwap.GD

section
open Matrix
open Real
open scoped goldenRatio

/-- The explicit resolvent of `G / 2` at `c`. -/
noncomputable def resolvent (c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  resA c • (1 : Matrix (Fin 8) (Fin 8) ℝ) + resB c • gR

end

end RH.SheetSwap.GD

namespace RH.SheetSwap

section
open Matrix

/-- The contribution of the sheet `t` to the order-5 image sum: `cosh(x/2)/10 · tr(resolvent · E(t))`. -/
noncomputable def contrib (t x : ℝ) : ℝ :=
  Real.cosh (x / 2) / 10 * (GD.resolvent (Real.cosh x) * E t GD.gR).trace

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix

/-- `U` and `V` of `GoldenDigamma.imageSum_five_orbits`. -/
noncomputable def Uf (x : ℝ) : ℝ :=
  Real.cosh (x / 2) * ((Real.cosh x + 1 / 4) / (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4))

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix

noncomputable def Vf (x : ℝ) : ℝ :=
  Real.cosh (x / 2) * (1 / (4 * (Real.cosh x ^ 2 + Real.cosh x / 2 - 1 / 4)))

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- `ℚ(√5) ⊗ ℝ`, as `QuadraticAlgebra ℝ 5 0` (`≅ ℝ ⊕ ℝ`: the two real embeddings). -/
abbrev R5 : Type := QuadraticAlgebra ℝ 5 0

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

theorem sqrt5_lift_prop : Real.sqrt 5 * Real.sqrt 5 = (5 : ℝ) • (1 : ℝ) + (0 : ℝ) • Real.sqrt 5 := by
  simp

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- Evaluation `√5 ↦ √5`. -/
noncomputable def evR : R5 →ₐ[ℝ] ℝ := QuadraticAlgebra.lift ⟨Real.sqrt 5, sqrt5_lift_prop⟩

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- The orbit element `ρ = (2/5)(U + V·√5)` of the order-5 image sum. -/
noncomputable def rho (x : ℝ) : R5 := ⟨2 / 5 * Uf x, 2 / 5 * Vf x⟩

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- The base change `ℚ(√5) → ℚ(√5) ⊗ ℝ` intertwines the Galois swap `σ` with the conjugation `star`. -/
noncomputable def jK : K5 →ₐ[ℚ] R5 :=
  QuadraticAlgebra.lift ⟨(QuadraticAlgebra.omega : R5), by
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [Rat.smul_def]⟩

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open scoped QuadraticAlgebra

/-- The real embedding `ℚ(√5) → ℝ`, `√5 ↦ √5`. -/
noncomputable def evK : K5 →+* ℝ := (evR.toRingHom).comp jK.toRingHom

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- FLT's `ℤ[ζ₅]`. -/
abbrev Z5 : Type := CyclotomicUniv.R₀ 5

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- FLT's `ζ₀ 5`. -/
noncomputable abbrev z5 : Z5 := CyclotomicUniv.ζ₀ 5

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

theorem z5_prim : IsPrimitiveRoot z5 5 := CyclotomicUniv.isPrimitiveRoot_ζ₀ 5

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

theorem z5_pow_five : z5 ^ 5 = 1 := z5_prim.pow_eq_one

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- `ζ ↦ ζ^a` for `a` coprime to 5, as a ring endomorphism of `ℤ[ζ₅]`. -/
noncomputable def frobHom (a : ℕ) (ha : Nat.Coprime a 5) : Z5 →+* Z5 :=
  AdjoinRoot.lift (AdjoinRoot.of (cyclotomic 5 ℤ)) (z5 ^ a) (by
    have h := (z5_prim.pow_of_coprime a ha).isRoot_cyclotomic (by norm_num)
    have e : AdjoinRoot.of (cyclotomic 5 ℤ) = Int.castRingHom Z5 := RingHom.ext_int _ _
    rwa [Polynomial.eval₂_eq_eval_map, e, map_cyclotomic_int])

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

theorem frobHom_z5 (a : ℕ) (ha : Nat.Coprime a 5) : frobHom a ha z5 = z5 ^ a := AdjoinRoot.lift_root _

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

theorem frobHom_ext (f g : Z5 →+* Z5) (h : f z5 = g z5) : f = g := by
  have := AdjoinRoot.algHom_ext (f := cyclotomic 5 ℤ) (g₁ := f.toIntAlgHom) (g₂ := g.toIntAlgHom) h
  exact RingHom.ext fun x => DFunLike.congr_fun this x

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- **Frobenius at 2**: `σ₂ : ζ ↦ ζ²`, a ring automorphism of `ℤ[ζ₅]` (inverse `ζ ↦ ζ³`). -/
noncomputable def sig2 : Z5 ≃+* Z5 :=
  RingEquiv.ofRingHom (frobHom 2 (by norm_num)) (frobHom 3 (by norm_num))
    (frobHom_ext _ _ (by
      simp only [RingHom.comp_apply, RingHom.id_apply, frobHom_z5]
      rw [map_pow, frobHom_z5, ← pow_mul, show 3 * 2 = 1 + 5 * 1 by norm_num, pow_add, pow_mul, z5_pow_five]; simp))
    (frobHom_ext _ _ (by
      simp only [RingHom.comp_apply, RingHom.id_apply, frobHom_z5]
      rw [map_pow, frobHom_z5, ← pow_mul, show 2 * 3 = 1 + 5 * 1 by norm_num, pow_add, pow_mul, z5_pow_five]; simp))

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- The golden element `X = ζ + ζ⁴ = 2cos(2π/5) = 1/φ`. -/
noncomputable def gX : Z5 := z5 + z5 ^ 4

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- `√5 = 1 + 2X` in `ℤ[ζ₅]`. -/
noncomputable def sq5 : Z5 := 1 + 2 * gX

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open Polynomial CyclotomicUniv

/-- Denominator-free sheets: `10·E(t)(X) = (5 + t) + 2tX` for the scalar `X`. -/
noncomputable def E10 (t x : Z5) : Z5 := (5 + t) + 2 * t * x

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- The exponents of the E₈ Coxeter element. -/
def parExp : Finset ℕ := {1, 11, 19, 29}

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

def perpExp : Finset ℕ := {7, 13, 17, 23}

end

end RH.SheetSwap

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- The eigenvalue of `G = C⁶ + C²⁴` on the `k`-line, in `ℤ[ζ₅]`: `ζ₅^{6k} + ζ₅^{24k}`. -/
noncomputable def eigG (k : ℕ) : Z5 := z5 ^ (6 * k) + z5 ^ (24 * k)

end

end RH.SheetSwap
