-- GENERATED definitions from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (lines 1-473: the four Anthropic FLT files pasted verbatim, namespaces QuaternionAlgebra and Submodule) :: QuaternionAlgebra.nrd, QuaternionAlgebra.trd, QuaternionAlgebra.nrd_mk, QuaternionAlgebra.trd_mk, QuaternionAlgebra.nrd_zero, QuaternionAlgebra.nrd_one, QuaternionAlgebra.nrd_neg, QuaternionAlgebra.nrd_star, QuaternionAlgebra.nrd_coe, QuaternionAlgebra.mul_star_eq_coe_nrd, QuaternionAlgebra.star_mul_eq_coe_nrd, QuaternionAlgebra.add_star_eq_coe_trd
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTQuat = config preamble + lines 1-473 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

def nrd (x : ℍ[R, a, b]) : R :=
  x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

def trd (x : ℍ[R, a, b]) : R := 2 * x.re

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem nrd_mk (x₀ x₁ x₂ x₃ : R) :
    nrd (⟨x₀, x₁, x₂, x₃⟩ : ℍ[R, a, b]) = x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2 := rfl

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem trd_mk (x₀ x₁ x₂ x₃ : R) :
    trd (⟨x₀, x₁, x₂, x₃⟩ : ℍ[R, a, b]) = 2 * x₀ := rfl

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem nrd_zero : nrd (0 : ℍ[R, a, b]) = 0 := by simp [nrd]

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem nrd_one : nrd (1 : ℍ[R, a, b]) = 1 := by simp [nrd]

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem nrd_neg (x : ℍ[R, a, b]) : nrd (-x) = nrd x := by simp [nrd]

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem nrd_star (x : ℍ[R, a, b]) : nrd (star x) = nrd x := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x; simp only [star_mk, nrd_mk]; ring

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

@[simp] theorem nrd_coe (r : R) : nrd ((r : R) : ℍ[R, a, b]) = r ^ 2 := by simp [nrd]

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

theorem mul_star_eq_coe_nrd (x : ℍ[R, a, b]) : x * star x = ((nrd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_mul_mk, nrd_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

theorem star_mul_eq_coe_nrd (x : ℍ[R, a, b]) : star x * x = ((nrd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_mul_mk, nrd_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

end

end QuaternionAlgebra

namespace QuaternionAlgebra

section
open Quaternion
variable {R : Type*} [CommRing R] {a b : R}

theorem add_star_eq_coe_trd (x : ℍ[R, a, b]) : x + star x = ((trd x : R) : ℍ[R, a, b]) := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  ext <;> simp only [star_mk, mk_add_mk, trd_mk, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

end

end QuaternionAlgebra
