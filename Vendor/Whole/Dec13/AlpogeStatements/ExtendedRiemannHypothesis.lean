import Mathlib

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

-- PORT: their `theorem statement : Statement` is left out, proof absent upstream (an open claim, used as a hypothesis)

end ExtendedRiemannHypothesis

end Alpoge  -- PORT: see the namespace line
