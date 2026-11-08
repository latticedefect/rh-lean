import SymmetricPricing

/-! Independent literal definitions and typed acceptance surface for G/L + SG/SL.
No mathematical supplier is introduced; each endpoint is an application of the
frozen candidate with the independently stated intended type. -/
open Finset
namespace V294Review
open DesertTargetAudit

noncomputable def expectedBlock (x w : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈w*x⌉₊
noncomputable def expectedWindow (x : ℝ) : ℕ := ⌈4*x⌉₊ - 1
noncomputable def expectedEdges (x w : ℝ) : Finset (ℕ × ℕ) :=
  (expectedBlock x w ×ˢ expectedBlock x w).filter
    (fun q : ℕ × ℕ => q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2)
noncomputable def expectedWeight (m n : ℕ) : ℝ :=
  (Real.sqrt n - Real.sqrt m) / ((m : ℝ)*n)
noncomputable def expectedMass (g : ℕ → ℝ) (x w : ℝ) : ℝ :=
  ∑ q ∈ expectedEdges x w, (g q.1 + g q.2) * expectedWeight q.1 q.2
noncomputable def expectedLocalization (x w : ℝ) : ℝ :=
  (Real.sqrt w - 1) / Real.sqrt x *
    ((w-1) * Real.log (w*x) * (1+Real.log (w*x)) + w*Real.log (w*x))
noncomputable def expectedCoeff (x w : ℝ) (n : ℕ) : ℝ :=
  if n ∈ expectedBlock x w then
    ∑ m ∈ (expectedBlock x w).filter (fun m => m ≠ n ∧ 1 < Nat.gcd m n),
      |Real.sqrt m - Real.sqrt n| / ((n : ℝ)*m)
  else 0
noncomputable def expectedSmall (x : ℝ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.floor (Real.sqrt x))).filter Nat.Prime
noncomputable def expectedPartners (x : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (expectedWindow x)).filter
    (fun r => Nat.Prime r ∧ p*r ∈ expectedBlock (2*x) 2)
noncomputable def expectedDeficit (g : ℕ → ℝ) (p : ℕ) : ℝ := Real.log p - g p
noncomputable def expectedGraph (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ expectedSmall x,
    (((expectedPartners x p).card : ℝ)*expectedDeficit g p +
      ∑ r ∈ expectedPartners x p, expectedDeficit g r)/(p : ℝ)
noncomputable def expectedSymmetric (x : ℝ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (((expectedPartners x p).card : ℝ)*expectedDeficit g p +
      ∑ r ∈ expectedPartners x p, expectedDeficit g r)/(p : ℝ)
noncomputable def expectedBudget (x : ℝ) : ℝ :=
  512*(1-1/Real.sqrt 2)*((Real.log (4*x))^2+3*Real.log (4*x))

theorem literalBlock : V287.blk = expectedBlock := rfl
theorem literalWindow : V291.windowN = expectedWindow := rfl
theorem literalEdges : V288.edgeSet = expectedEdges := rfl
theorem literalWeight : V288.pairWeight = expectedWeight := rfl
theorem literalMass : V288.endpointMass = expectedMass := rfl
theorem literalLocalization : V288.localizationR = expectedLocalization := rfl
theorem literalCoeff : V291.endpointCoeff = expectedCoeff := rfl
theorem literalSmall : V294.smallPrimes = expectedSmall := rfl
theorem literalPartners : V294.partners = expectedPartners := rfl
theorem literalDeficit : V294.deficit = expectedDeficit := rfl
theorem literalGraph : V294.graphDeficit = expectedGraph := rfl
theorem literalSymmetric : V294.symmetricDeficit = expectedSymmetric := rfl
theorem literalBudget : V294.graphBudget = expectedBudget := rfl

theorem completePartnerInterval {x : ℝ} (hx : 256 ≤ x) {p r : ℕ} (hp : 2 ≤ p) :
    r ∈ expectedPartners x p ↔ Nat.Prime r ∧
      2*x/(p : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < 4*x/(p : ℝ) :=
  V294.mem_partners_real_iff hx hp

theorem bothOrientationsAndSquares (x : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ expectedWindow x) (n : ℕ) :
    ((P.sigma (expectedPartners x)).filter (fun e => e.1*e.2=n)).card ≤ 2 :=
  V294.symmetric_product_fiber_card_le_two x P hP n

theorem acceptedE {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ expectedBlock x 2) (hnp : ¬ Nat.Prime n) :
    1/(256*Real.sqrt 2*(n.minFac : ℝ)*Real.sqrt x) ≤ expectedCoeff x 2 n :=
  V291.endpointCoeff_composite_lower hx hn hnp

section Rows
variable {x : ℝ} (hx : 256 ≤ x) (g : ℕ → ℝ)
  (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
  (hgB : ∀ n, 1 ≤ n → n ≤ expectedWindow x → g n ≤ Real.log n)
  (hW : ∀ m, (expectedWindow x+1)/2 ≤ m → m ≤ expectedWindow x →
    ∑ d ∈ Nat.divisors m, g d = Real.log m)

include hx hg0 hgB hW

theorem squareRow {p : ℕ} (hp : Nat.Prime p)
    (hpp : p*p ∈ expectedBlock (2*x) 2) :
    g (p*p) = Real.log p + expectedDeficit g p :=
  V294.prime_square_row hx g hg0 hgB hW hp hpp

theorem squareAndDistinctPrice {p r : ℕ} (hp : Nat.Prime p)
    (hpN : p ≤ expectedWindow x) (hr : r ∈ expectedPartners x p) :
    expectedDeficit g p + expectedDeficit g r ≤ g (p*r) :=
  V294.prime_pair_deficit_le_row hx g hg0 hgB hW hp hpN hr

theorem G1 : expectedGraph x g ≤ 512*Real.sqrt x*expectedMass g (2*x) 2 :=
  V294.graphDeficit_le_endpointMass hx g hg0 hgB hW

theorem G2 (hJB : expectedMass g (2*x) 2 ≤ expectedLocalization (2*x) 2) :
    expectedGraph x g ≤ expectedBudget x :=
  V294.graphDeficit_le_graphBudget hx g hg0 hgB hW hJB

theorem L (hJB : expectedMass g (2*x) 2 ≤ expectedLocalization (2*x) 2)
    (u : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hPrice : ∀ p ∈ expectedSmall x,
      (p : ℝ)*max (-u p) 0 ≤ M*((expectedPartners x p).card : ℝ)) :
    (∑ p ∈ expectedSmall x, u p*g p) ≤
      (∑ p ∈ expectedSmall x, u p*Real.log p) + M*expectedBudget x :=
  V294.signed_lowPrime_pricing hx g hg0 hgB hW hJB u M hM hPrice

theorem SG1 (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ expectedWindow x) :
    expectedSymmetric x P g ≤ 1024*Real.sqrt x*expectedMass g (2*x) 2 :=
  V294.symmetricDeficit_le_endpointMass hx P hP g hg0 hgB hW

theorem SG2 (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ expectedWindow x)
    (hJB : expectedMass g (2*x) 2 ≤ expectedLocalization (2*x) 2) :
    expectedSymmetric x P g ≤ 2*expectedBudget x :=
  V294.symmetricDeficit_le_graphBudget hx P hP g hg0 hgB hW hJB

theorem SL (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ expectedWindow x)
    (hJB : expectedMass g (2*x) 2 ≤ expectedLocalization (2*x) 2)
    (u : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hPrice : ∀ p ∈ P,
      (p : ℝ)*max (-u p) 0 ≤ M*((expectedPartners x p).card : ℝ)) :
    (∑ p ∈ P, u p*g p) ≤
      (∑ p ∈ P, u p*Real.log p) + 2*M*expectedBudget x :=
  V294.signed_symmetric_pricing hx P hP g hg0 hgB hW hJB u M hM hPrice
end Rows
end V294Review
