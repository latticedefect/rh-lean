-- GENERATED definitions from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.Band.cosPoly, RH.Thesis.CC.Band.gam, RH.Thesis.CC.Band.Dn, RH.Thesis.CC.Band.mom, RH.Thesis.CC.Band.qform, RH.Thesis.CC.Band.Lam, RH.Thesis.CC.Band.bco, RH.Thesis.CC.Band.cT, RH.Thesis.CC.Band.ppoly, RH.Thesis.CC.Band.bq, RH.Thesis.CC.Band.cq, RH.Thesis.CC.Band.gq, RH.Thesis.CC.Band.LamQ, RH.Thesis.CC.Band.thetaq, RH.Thesis.CC.Band.theta8, RH.Thesis.CC.Band.kappaq, RH.Thesis.CC.Band.thetaq17, RH.Thesis.CC.Band.theta17, RH.Thesis.CC.Band.termKq, RH.Thesis.CC.Band.sumKq, RH.Thesis.CC.Band.phi17
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Thesis.CC.Band

open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real
variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}
open RH.Thesis MeasureTheory Real
open RH.Thesis
open RH.Thesis MeasureTheory Real Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction
open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction
open MeasureTheory Set Real

/-- Taylor polynomial of cosine: `Σ_{m<M} (-1)^m x^{2m}/(2m)!`. -/
noncomputable def cosPoly (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)

/-- `∫_{-a}^{a} w^{2k} = 2 a^{2k+1}/(2k+1)`. -/
noncomputable def gam (a : ℝ) (k : ℕ) : ℝ := 2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

variable {M : ℕ} {c : ℕ → ℕ → ℝ}

/-- `D_n(w) = Σ_m c_{mn} w^{2m}`. -/
noncomputable def Dn (M : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, c m n * w ^ (2 * m)

/-- Moments over the support interval. -/
noncomputable def mom (h : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ := ∫ v in Icc (-a) a, h v * v ^ (2 * n)

/-- The quadratic form `Σ c_{mn} μ_m μ_n`. -/
noncomputable def qform (h : ℝ → ℝ) (a : ℝ) (M : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, mom h a n * ∑ m ∈ Finset.range M, c m n * mom h a m

/-- The Hilbert–Schmidt number `∫∫ P²`. -/
noncomputable def Lam (a : ℝ) (M : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M, gam a (n + n') *
    ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, c m n * c m' n' * gam a (m + m')

/-- Cosine coefficient `(-1)^m/(2m)!`. -/
noncomputable def bco (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((2 * m).factorial : ℝ)

/-- The kernel coefficients `c_{mn}(T) = b_m b_n T^{2m+2n+1}/(2m+2n+1)`. -/
noncomputable def cT (T : ℝ) (m n : ℕ) : ℝ := bco m * bco n * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℝ))

/-- The Taylor polynomial `p(τ) = Σ b_m τ^{2m} μ_m`. -/
noncomputable def ppoly (h : ℝ → ℝ) (a : ℝ) (M : ℕ) (τ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, bco m * τ ^ (2 * m) * mom h a m

variable {h : ℝ → ℝ} {a : ℝ}
open RH.Thesis

/-- Rational versions of the coefficients, for certification by kernel computation. -/
def bq (m : ℕ) : ℚ := (-1 : ℚ) ^ m / ((2 * m).factorial : ℚ)

def cq (T : ℚ) (m n : ℕ) : ℚ := bq m * bq n * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℚ))

def gq (a : ℚ) (k : ℕ) : ℚ := 2 * a ^ (2 * k + 1) / (2 * (k : ℚ) + 1)

def LamQ (a : ℚ) (M : ℕ) (T : ℚ) : ℚ :=
  ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M, gq a (n + n') *
    ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, cq T m n * cq T m' n' * gq a (m + m')

open RH.Thesis

/-- Rounded-up band constants for level `8/5` (rational). -/
def thetaq : ℕ → ℚ
  | 1 => 149 / 1000
  | 2 => 293 / 1000
  | 3 => 426 / 1000
  | 4 => 545 / 1000
  | 5 => 649 / 1000
  | 6 => 735 / 1000
  | 7 => 805 / 1000
  | 8 => 859 / 1000
  | 9 => 901 / 1000
  | 10 => 934 / 1000
  | 11 => 959 / 1000
  | 12 => 981 / 1000
  | _ => 1

noncomputable def theta8 (j : ℕ) : ℝ := (thetaq j : ℝ)

open RH.Thesis

def kappaq : ℕ → ℚ
  | 0 => (-5390 : ℚ) / 1000
  | 1 => (-3350 : ℚ) / 1000
  | 2 => (-2043 : ℚ) / 1000
  | 3 => (-1499 : ℚ) / 1000
  | 4 => (-1180 : ℚ) / 1000
  | 5 => (-948 : ℚ) / 1000
  | 6 => (-763 : ℚ) / 1000
  | 7 => (-607 : ℚ) / 1000
  | 8 => (-473 : ℚ) / 1000
  | 9 => (-354 : ℚ) / 1000
  | 10 => (-249 : ℚ) / 1000
  | 11 => (-153 : ℚ) / 1000
  | 12 => (-66 : ℚ) / 1000
  | 13 => (14 : ℚ) / 1000
  | 14 => (88 : ℚ) / 1000
  | 15 => (157 : ℚ) / 1000
  | 16 => (222 : ℚ) / 1000
  | 17 => (282 : ℚ) / 1000
  | 18 => (339 : ℚ) / 1000
  | 19 => (394 : ℚ) / 1000
  | 20 => (445 : ℚ) / 1000
  | 21 => (493 : ℚ) / 1000
  | 22 => (540 : ℚ) / 1000
  | 23 => (584 : ℚ) / 1000
  | 24 => (627 : ℚ) / 1000
  | _ => 0

def thetaq17 : ℕ → ℚ
  | 1 => 85 / 1000
  | 2 => 168 / 1000
  | 3 => 250 / 1000
  | 4 => 328 / 1000
  | 5 => 403 / 1000
  | 6 => 474 / 1000
  | 7 => 540 / 1000
  | 8 => 601 / 1000
  | 9 => 656 / 1000
  | 10 => 706 / 1000
  | 11 => 751 / 1000
  | 12 => 790 / 1000
  | 13 => 825 / 1000
  | 14 => 855 / 1000
  | 15 => 880 / 1000
  | 16 => 902 / 1000
  | 17 => 921 / 1000
  | 18 => 938 / 1000
  | 19 => 953 / 1000
  | 20 => 966 / 1000
  | 21 => 978 / 1000
  | 22 => 991 / 1000
  | 23 => 1000 / 1000
  | 24 => 1000 / 1000
  | _ => 1

noncomputable def theta17 (j : ℕ) : ℝ := (thetaq17 j : ℝ)

def termKq (n : ℕ) (τ : ℚ) : ℚ :=
  1 / ((n : ℚ) + 1 / 4) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)

def sumKq (N : ℕ) (τ : ℚ) : ℚ := ∑ n ∈ Finset.range N, termKq n τ

noncomputable def phi17 (j : ℕ) : ℝ :=
  if (kappaq j : ℝ) < 0 then ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * kappaq j
  else (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 * kappaq j

end RH.Thesis.CC.Band
