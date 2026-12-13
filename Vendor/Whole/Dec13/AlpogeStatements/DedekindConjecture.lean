import Mathlib

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DedekindConjecture

open NumberField

def Quotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s

def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s

def Statement : Prop := Quotient ∧ Compositum

-- PORT: their `theorem statement : Statement` is left out, proof absent upstream (an open claim, used as a hypothesis)

end DedekindConjecture

end Alpoge  -- PORT: see the namespace line
