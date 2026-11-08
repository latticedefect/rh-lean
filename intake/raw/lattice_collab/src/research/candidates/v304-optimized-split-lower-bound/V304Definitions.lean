import UnequalSplitDictionary
import UnequalSplitActualKernel
import ProjectedContinuum

/-! V304 development API: definitions only. No proof or acceptance claim. -/
noncomputable section
open Finset
namespace DesertTargetAudit.V304
open UnequalSplit

def ColumnRep (L : ℕ) (c : ℕ × ℕ → ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∑ p ∈ splitPairs L, c p * splitRow p.1 p.2 d = k d

def DualAdmissible (F : ℝ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    |F (a + b : ℕ) - F a - F b| ≤ rho a b

def dualValue (L : ℕ) (k : ℕ → ℝ) (F : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 L, mobiusLift L k n * (F n - F (n - 1 : ℕ))

def smoothKernel (x : ℕ) (u : ℝ) : ℝ :=
  ((∑ n ∈ V282.blk (x : ℝ) 2, (n : ℝ) ^ (-(1 / 2 : ℝ))) -
    Real.sqrt u * (∑ n ∈ V282.blk (x : ℝ) 2, (1 : ℝ) / n)) / u -
    V298.b (x : ℝ) 2 * (Real.log u - V298.logMean (x : ℝ) 2)

def eta : ℝ := V298.Continuum.kappa 2 1

def smallScale : ℝ :=
  min (1 / 1024) ((eta / (256 * (V298.J0 + 1))) ^ (2 / 3 : ℝ))

def scaleCut (x : ℕ) : ℕ := ⌊smallScale * (x : ℝ) ^ (1 / 3 : ℝ)⌋₊

def evenSquarefree (M : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 M).filter (fun m => Even m ∧ Squarefree m)

def center (x m : ℕ) : ℕ := (x - 1) / m

def radius (x m : ℕ) : ℝ := Real.sqrt (center x m : ℝ) / 8

def tent (x m : ℕ) (t : ℝ) : ℝ :=
  -V295.muAF m / 4 * max (radius x m - |t - (center x m : ℝ)|) 0

def test (x M : ℕ) (t : ℝ) : ℝ := ∑ m ∈ evenSquarefree M, tent x m t

end DesertTargetAudit.V304
