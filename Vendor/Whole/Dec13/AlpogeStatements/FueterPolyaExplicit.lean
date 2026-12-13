import Mathlib

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

-- PORT: their `theorem statement : Statement` is left out, proof absent upstream (an open claim, used as a hypothesis)

end FueterPolyaExplicit

end Alpoge  -- PORT: see the namespace line
