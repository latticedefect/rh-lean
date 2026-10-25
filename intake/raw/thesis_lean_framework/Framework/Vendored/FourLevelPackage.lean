import Mathlib.Data.Nat.Basic

/-! # Four-Level Framework Package

Encodes the four-level framework tower (vacuum, electron, muon, tau)
together with the prime selecting each level and the class number of
the corresponding supersingular Brandt module.

The primes {167, 197, 263, 349} and class numbers {15, 17, 23, 29}
are computation-grade integer facts from the Sage Brandt pipeline.
-/

namespace Framework

/-- The four framework levels. -/
inductive FrameworkLevel
  | vacuum
  | electron
  | muon
  | tau
  deriving DecidableEq, Repr

open FrameworkLevel

/-- Prime associated to each framework level. -/
def primeOf : FrameworkLevel → ℕ
  | vacuum   => 167
  | electron => 197
  | muon     => 263
  | tau      => 349

/-- Class number of the Brandt module at each framework level. -/
def classNumber : FrameworkLevel → ℕ
  | vacuum   => 15
  | electron => 17
  | muon     => 23
  | tau      => 29

theorem classNumber_vacuum : classNumber vacuum = 15 := by decide

theorem classNumber_electron : classNumber electron = 17 := by decide

theorem classNumber_muon : classNumber muon = 23 := by decide

theorem classNumber_tau : classNumber tau = 29 := by decide

theorem primeOf_vacuum : primeOf vacuum = 167 := by decide

theorem primeOf_electron : primeOf electron = 197 := by decide

theorem primeOf_muon : primeOf muon = 263 := by decide

theorem primeOf_tau : primeOf tau = 349 := by decide

end Framework
