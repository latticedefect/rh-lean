import ProjectedKernel

/- Development API v1. Definitions only; no new proof is claimed here.
   Endpoint types are pinned in the reviewed V303 scope packet. -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

def splitPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun p => p.1 + p.2 ≤ L)

def rho (a b : ℕ) : ℝ :=
  min (Real.sqrt ((a + b : ℕ) : ℝ)) ((min a b : ℕ) : ℝ)

def splitRow (a b d : ℕ) : ℝ :=
  (((a + b) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - ((b / d : ℕ) : ℝ)

def totalVariation (L : ℕ) (k : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range L, |k (n + 1) - k n|

def ktildeZeroExt (x w : ℕ) (n : ℕ) : ℝ :=
  if n ∈ V282.blk (x : ℝ) (w : ℝ) then V298.ktilde (x : ℝ) (w : ℝ) n else 0

def prefixInd (j n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ j then 1 else 0

def prefixRow (a b n : ℕ) : ℝ :=
  prefixInd (a + b) n - prefixInd a n - prefixInd b n

def RepBounded (L : ℕ) (B : ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ c : ℕ × ℕ → ℝ,
    (∀ p ∉ splitPairs L, c p = 0) ∧
    (∀ n : ℕ, ∑ p ∈ splitPairs L, c p * prefixRow p.1 p.2 n = g n) ∧
    ∑ p ∈ splitPairs L, rho p.1 p.2 * |c p| ≤ B

def mobiusLift (L : ℕ) (k : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 L, V295.muAF m * k (m * n)

end DesertTargetAudit.UnequalSplit
