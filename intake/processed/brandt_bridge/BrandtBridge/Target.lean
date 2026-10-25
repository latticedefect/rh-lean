import Mathlib

/-!
# The abstract target of the Brandt probe

OpenAI's probe is built against one specific Hecke L-function: the one of an ideal character `η`. The clean port
replaces that object by the bare data the probe actually uses, so that the row family, the sieve and the two clauses
can be stated without OpenAI's `Character`/`signal`/`HeckeZeroSupremum.beta`.
-/

namespace BrandtBridge

/-- **An abstract target L-function** for the probe. No axioms, no relations among the fields: whatever links them
(the signal is the inverse Mellin transform of `1/L`, `beta` the zero supremum of `L`) is a hypothesis of the
theorem that uses it. -/
structure Target where
  /-- The coefficient sequence of the target L-function (OpenAI: `normFiberCoeff (idealCoeff η)`). -/
  a : ℕ → ℂ
  /-- `signal c x`: the Gaussian-smoothed inverse Mellin transform of `1/L` at offset `c`
  (OpenAI: `HeckeSignal.signal η 1 c x`). -/
  signal : ℝ → ℝ → ℂ
  /-- The zero supremum of the target L-function (OpenAI: `HeckeZeroSupremum.beta`). -/
  beta : ℝ

end BrandtBridge

#print axioms BrandtBridge.Target
