import Mathlib
set_option maxHeartbeats 4000000
-- PORT of Prove2me closure of ConnesGreen_weil_re_ge_overlap_shift_energy (inlined; platform Definitions/Theorems imports replaced by inline sections)

-- port helper (same pattern as the platform's p2m_exact_reverting): revert the context, then elaborate the term against the goal
open Lean Elab Tactic Meta in
elab "port_exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "port_exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

-- ===== Definitions.Def_ConnesRZ_weil_defs =====
section Def_1

open Complex MeasureTheory

noncomputable section

namespace ConnesRZ

/-- Test functions on the idele class group component `ℝ*₊`, written additively via
`u = e^t`: smooth, compactly supported, complex valued functions on `ℝ`. -/
def IsTest (g : ℝ → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g

/-- Connes (12): `ĥ(z) = ∫_{C_k} h(u) |u|^z d*u`, written in the coordinate `u = e^t`
and shifted by `1/2` so that `z` is the variable of the zeta function:
`ĝ(z) = ∫_ℝ g(t) e^{(z - 1/2) t} dt`. -/
def mellinHat (g : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, g t * Complex.exp ((z - 1 / 2) * t)

/-- The involution `h*(u) = conj (h (u⁻¹))`, written additively. -/
def starInv (g : ℝ → ℂ) : ℝ → ℂ := fun t => starRingEnd ℂ (g (-t))

/-- Convolution on the group `ℝ*₊ ≃ ℝ`. -/
def conv (g₁ g₂ : ℝ → ℂ) : ℝ → ℂ := fun t => ∫ s : ℝ, g₁ s * g₂ (t - s)

/-- A zero of the Riemann zeta function in the critical strip. -/
def IsCriticalZero (s : ℂ) : Prop := riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- The multiplicity of `s` as a zero of the Riemann zeta function. -/
def zeroMult (s : ℂ) : ℕ := analyticOrderNatAt riemannZeta s

/-- The finite (non archimedean) part of the Weil distribution: the sum over prime powers
`Σ_{n ≥ 2} Λ(n) n^{-1/2} (g (log n) + g (-log n))`. -/
def primeSum (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (g (Real.log n) + g (-Real.log n))

/-- The archimedean local term of the Weil distribution:
`(1/2π) ∫_ℝ ĝ(1/2 + i r) (Re ψ(1/4 + i r/2) - log π) dr`, where `ψ = Γ'/Γ`. -/
def archTerm (g : ℝ → ℂ) : ℂ :=
  ((1 : ℂ) / (2 * Real.pi)) * ∫ r : ℝ, mellinHat g (1 / 2 + I * r) *
    ((((logDeriv Complex.Gamma (1 / 4 + I * r / 2)).re - Real.log Real.pi : ℝ) : ℂ))

/-- The Weil distribution evaluated at a test function `g`: the arithmetic side of the
explicit formula, namely the two pole terms, minus the prime powers term, plus the
archimedean term. -/
def weilDistribution (g : ℝ → ℂ) : ℂ :=
  mellinHat g 0 + mellinHat g 1 - primeSum g + archTerm g

/-- The spectral side: the sum of `ĝ(ρ)` over the zeros `ρ` of zeta in the critical strip,
each counted with its multiplicity. -/
def zeroSum (g : ℝ → ℂ) : ℂ :=
  ∑' ρ : {s : ℂ // IsCriticalZero s}, (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1

end ConnesRZ

end 
end Def_1

-- ===== Definitions.Def_ConnesGreen_canonical_model =====
section Def_2

set_option autoImplicit false
open Complex MeasureTheory
open scoped BigOperators InnerProductSpace lp ENNReal Classical
noncomputable section

namespace WeilDefect
-- Exact existing native definitions, extracted without changing their bodies.
def realExpMode (freq : ℂ) (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * freq)
def problemOneL (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(iteratedDeriv 2 f x) + (1 / 4 : ℂ) * f x
def problemOneFreq (gamma : ℂ) : ℂ := -Complex.I * gamma
def problemOneGreenDenom (gamma : ℂ) : ℂ := (1 / 4 : ℂ) + gamma ^ 2
def problemOneGreenQ (gamma : ℂ) : ℂ := (problemOneGreenDenom gamma)⁻¹
def dirichletRightReal (t x : ℝ) : ℝ := Real.sinh ((t + x) / 2) / Real.sinh t
def dirichletLeftReal (t x : ℝ) : ℝ := Real.sinh ((t - x) / 2) / Real.sinh t
def dirichletRightBasis (t x : ℝ) : ℂ := Complex.ofRealCLM (dirichletRightReal t x)
def dirichletLeftBasis (t x : ℝ) : ℂ := Complex.ofRealCLM (dirichletLeftReal t x)
def dirichletProblemOneColumn (t : ℝ) (gamma : ℂ) (x : ℝ) : ℂ :=
  let q := problemOneGreenQ gamma
  q * realExpMode (problemOneFreq gamma) x
    + (-q * realExpMode (problemOneFreq gamma) t) * dirichletRightBasis t x
    + (-q * realExpMode (problemOneFreq gamma) (-t)) * dirichletLeftBasis t x
def problemOneDirichletEnergy (t : ℝ) (gamma : ℂ) : ℝ :=
  ∫ x in -t..t, ‖iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x‖ ^ 2
    + (1 / 4 : ℝ) * ‖dirichletProblemOneColumn t gamma x‖ ^ 2
end WeilDefect

namespace ConnesRZFrontier
abbrev CriticalZeros := {s : ℂ // ConnesRZ.IsCriticalZero s}
def mirror (z : ℂ) : ℂ := 1 - (starRingEnd ℂ) z
end ConnesRZFrontier
namespace WeilDefect.ConnesNative
open ConnesRZ ConnesRZFrontier
def SupportedTest (t : ℝ) (g : ℝ → ℂ) : Prop :=
  IsTest g ∧ tsupport g ⊆ Set.Ioo (-t) t
def actualGreenOrdinate (ρ : CriticalZeros) : ℂ := -I * (mirror ρ.1 - 1 / 2)
def actualGreenSource (ρ : CriticalZeros) : ℝ → ℂ :=
  realExpMode (problemOneFreq (actualGreenOrdinate ρ))
end WeilDefect.ConnesNative

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative ConnesRZ ConnesRZFrontier

def windowMeasure (t : ℝ) : Measure ℝ := volume.restrict (Set.Icc (-t) t)
abbrev WindowL2 (t : ℝ) := Lp ℂ 2 (windowMeasure t)
abbrev Ambient (t : ℝ) := PiLp 2 (fun _ : Fin 2 => WindowL2 t)

-- Total extension outside L2; every source/test used in the goal must be proved valid.
def windowL2 (t : ℝ) (f : ℝ → ℂ) : WindowL2 t :=
  if hf : MemLp f 2 (windowMeasure t) then hf.toLp f else 0
def EnergyDomain (t : ℝ) (u : ℝ → ℂ) : Prop :=
  MemLp u 2 (windowMeasure t) ∧ MemLp (iteratedDeriv 1 u) 2 (windowMeasure t)
def energyVector (t : ℝ) (u : ℝ → ℂ) : Ambient t :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then windowL2 t (iteratedDeriv 1 u) else (1 / 2 : ℂ) • windowL2 t u)
def energySubspace (t : ℝ) : Submodule ℂ (Ambient t) :=
  (Submodule.span ℂ (Set.range (fun u : {g : ℝ → ℂ // SupportedTest t g} =>
    energyVector t u.1))).topologicalClosure
abbrev Physical (t : ℝ) := energySubspace t
instance physicalComplete (t : ℝ) : CompleteSpace (Physical t) := by
  unfold Physical energySubspace
  infer_instance

def sourceLoad (t : ℝ) (f : WindowL2 t) : Ambient t :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else (2 : ℂ) • f)
def sourceLift (t : ℝ) (f : WindowL2 t) : Physical t :=
  (energySubspace t).orthogonalProjectionOnto (sourceLoad t f)
def sourceEmbed (t : ℝ) (f : ℝ → ℂ) : Physical t := sourceLift t (windowL2 t f)
def greenColumn (t : ℝ) (ρ : CriticalZeros) : ℝ → ℂ :=
  dirichletProblemOneColumn t (actualGreenOrdinate ρ)
def rawColumn (t : ℝ) (ρ : CriticalZeros) : Physical t :=
  (Real.sqrt (zeroMult ρ.1 : ℝ) : ℂ) • sourceEmbed t (actualGreenSource ρ)
def weightedEnergy (t : ℝ) (ρ : CriticalZeros) : ℝ :=
  (zeroMult ρ.1 : ℝ) * problemOneDirichletEnergy t (actualGreenOrdinate ρ)

def ColumnRealization (t : ℝ) : Prop :=
  ∀ ρ : CriticalZeros,
    MemLp (actualGreenSource ρ) 2 (windowMeasure t) ∧
    EnergyDomain t (greenColumn t ρ) ∧
    energyVector t (greenColumn t ρ) ∈ energySubspace t ∧
    (sourceEmbed t (actualGreenSource ρ) : Ambient t) = energyVector t (greenColumn t ρ) ∧
    ‖sourceEmbed t (actualGreenSource ρ)‖ ^ 2 =
      problemOneDirichletEnergy t (actualGreenOrdinate ρ)
def TestPairing (t : ℝ) : Prop :=
  ∀ g : ℝ → ℂ, SupportedTest t g →
    EnergyDomain t g ∧ MemLp (problemOneL g) 2 (windowMeasure t) ∧
    ∀ ρ : CriticalZeros,
      IntervalIntegrable (fun x => star (greenColumn t ρ x) * problemOneL g x)
        volume (-t) t ∧
      ⟪sourceEmbed t (actualGreenSource ρ), sourceEmbed t (problemOneL g)⟫_ℂ =
        ∫ x in -t..t, star (greenColumn t ρ x) * problemOneL g x

def RawSynthesis (t : ℝ) : Prop :=
  Summable (weightedEnergy t) ∧
  ∃ S : ℓ²(CriticalZeros, ℂ) →L[ℂ] Physical t,
    (∀ u : ℓ²(CriticalZeros, ℂ), Summable (fun ρ => u ρ • rawColumn t ρ)) ∧
    (∀ u, S u = ∑' ρ, u ρ • rawColumn t ρ) ∧
    (∀ ρ, S (lp.single 2 ρ (1 : ℂ)) = rawColumn t ρ) ∧
    (∀ h ρ, (ContinuousLinearMap.adjoint S) h ρ = ⟪rawColumn t ρ, h⟫_ℂ) ∧
    (∀ h, ‖(ContinuousLinearMap.adjoint S) h‖ ^ 2 =
      ∑' ρ, ‖⟪rawColumn t ρ, h⟫_ℂ‖ ^ 2) ∧
    ‖S‖ ^ 2 ≤ ∑' ρ, weightedEnergy t ρ ∧
    (∀ T : ℓ²(CriticalZeros, ℂ) →L[ℂ] Physical t,
      (∀ ρ, T (lp.single 2 ρ (1 : ℂ)) = rawColumn t ρ) → T = S)
end ConnesGreen

end 
end Def_2

-- ===== Definitions.Def_ConnesGreen_arithmetic_mass_budget =====
section Def_3
open Complex MeasureTheory ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace WeilDefect
/-- Prime powers active under the compact-window support inequality log n < 2c. -/
def activePrimePowers (c : ℝ) : Set ℕ :=
  {n | IsPrimePow n ∧ Real.log (n : ℝ) < 2 * c}

/--
WD-T34 arithmetic core: for every fixed real support radius, only finitely many
natural prime powers satisfy the strict compact-window inequality log n < 2c.
-/
theorem wd_t34_active_prime_powers_finite (c : ℝ) :
    (activePrimePowers c).Finite := by
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (Real.exp (2 * c))
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  rcases hn with ⟨hnpp, hnlog⟩
  have hnNat : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hnpp.two_le
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hnexp : (n : ℝ) < Real.exp (2 * c) :=
    (Real.log_lt_iff_lt_exp hnpos).mp hnlog
  have hnNreal : (n : ℝ) < (N : ℝ) := lt_trans hnexp hN
  exact_mod_cast hnNreal


/-- Finite set of active prime powers at support radius c. -/
noncomputable def activePrimePowerFinset (c : ℝ) : Finset ℕ :=
  (wd_t34_active_prime_powers_finite c).toFinset

@[simp]
theorem mem_activePrimePowerFinset
    (c : ℝ) (n : ℕ) :
    n ∈ activePrimePowerFinset c ↔
      IsPrimePow n ∧ Real.log (n : ℝ) < 2 * c := by
  simp [activePrimePowerFinset, activePrimePowers]


end WeilDefect
namespace ConnesRZArithmetic
def explicitPrimeSummand (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (g (Real.log n) + g (-Real.log n))
end ConnesRZArithmetic
namespace Zeta23.EF
def gammaBracket (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi
end Zeta23.EF
namespace ConnesGreen
open WeilDefect
def activePrimeWeight (T : ℝ) : ℝ :=
  ∑ n ∈ activePrimePowerFinset T, ArithmeticFunction.vonMangoldt n / Real.sqrt n

def physicalTestEnergy (g : ℝ → ℂ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv 1 g x‖ ^ 2) + (1 / 4 : ℝ) * (∫ x : ℝ, ‖g x‖ ^ 2)
end ConnesGreen

end 
end Def_3

-- ===== Definitions.Def_ConnesGreen_prime_overlap_loss =====
section Def_4
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen
namespace ConnesGreen
def primeOverlapLoss (T : ℝ) (g : ℝ → ℂ) : ℝ :=
  ∑ n ∈ activePrimePowerFinset T,
    2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
      min (∫ s : ℝ, ‖g s‖ ^ 2)
        (2 * physicalTestEnergy g * max (2 * T - Real.log n) 0)
end ConnesGreen

end 
end Def_4

-- ===== Definitions.Def_Zeta23_Defs =====
section Def_5

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/-! ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/

/-- Paper Fourier transform / h_f :  paperFT f z = ∫ u, f u * exp (I * z * u)  for complex z
([Notation]; [subsec:weil] "h_f(z) := f̂(z) = ∫ f(u)e^{izu} du"). -/
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

/-! ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/

/-- l := log(T/2π)  [Notation]. -/
def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

/-- ℓ₁ := l + 2 log 2 − 1, "so that N(T,2T) = Tℓ₁/2π + O(l)"  [Notation]. -/
def ell1 (T : ℝ) : ℝ := l T + 2 * Real.log 2 - 1

/-- H(λ) := 2 − 1/λ − λ/3  [eq:Fdef]; H(1) = 2/3. -/
def Hfun (x : ℝ) : ℝ := 2 - 1 / x - x / 3

/-- F(λ) := λ / (1 + λ²/3)  [eq:Fdef]; F(1) = 3/4. -/
def Ffun (x : ℝ) : ℝ := x / (1 + x ^ 2 / 3)

/-- D₀ := T^{1/2}  [eq:D0]. -/
def D0 (T : ℝ) : ℝ := Real.sqrt T

/-- I := [T, 2T]  [Notation]. -/
def Iwin (T : ℝ) : Set ℝ := Icc T (2 * T)



/-! ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/

/-- μ(τ) := (1/2π)·Re (Γ'/Γ)(1/4 + iτ/2) − log π /(2π)   [eq:mudef].
Complex.digamma = logDeriv Gamma = Γ'/Γ (Mathlib Gamma/Digamma.lean). -/
def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)

/-- Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π)·Re((X^s − 1)/s),  s = 1/2 + iτ  [eq:Pidef]
("the terms h_k(±i/2) coming from the pole of ζ … rewritten as the density Π_X"). -/
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

/-- P_X(τ) := −(1/π) Σ_{n ≤ X} Λ(n) n^{−1/2} cos(τ log n)  [eq:Pdef]. Sum over n ∈ Finset.Ioc 0 ⌊X⌋₊
(same indexing as Mathlib's Chebyshev.psi; Λ vanishes off prime powers; the n = 1 term is 0). -/
def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)

/-- ν_X := μ + Π_X + P_X  [eq:nudef]. -/
def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

/-! ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/

/-- γ_ρ := (ρ − 1/2)/i = γ − i(β − 1/2), "so that ρ = 1/2 + iγ_ρ, |Im γ_ρ| < 1/2, and γ_ρ ∈ ℝ iff
β = 1/2"  [Notation]. -/
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

/-- The reflection ρ ↦ 1 − ρ̄ (same ordinate γ, mirrored β)  [subsec:weil]. -/
def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

/-- An abstract zero configuration: a set (carrier) of DISTINCT points ρ = β+iγ in the closed
strip 0 ≤ β ≤ 1 (the instances built from the zeros of ζ and of L(s,χ) lie in the open strip) with
multiplicities mult ρ ≥ 1, locally finite in the ordinate, and
invariant under ρ ↦ 1−ρ̄ with equal multiplicity. Paper §4 (after prop:zeroside), verbatim:
"Inequalities (eq:zeroside) hold for every locally finite multiset of points in the strip 0<β<1
that is invariant under ρ ↦ 1−ρ̄ and satisfies N(t+1)−N(t) ≪ log(t+3); they contain no
arithmetic."  [subsec:weil]: "The multiset {(γ_ρ,m_ρ)} is invariant under γ ↦ γ̄ (i.e. ρ ↦ 1−ρ̄;
multiplicities agree …)".  The quantitative local count N(t+1)−N(t) ≤ A₀ log(t+3) is not part of
this structure; it is a field of PaperInputs (H-RvM) in Zeta23/Hypotheses.lean.
Distinct points (the set) and multiplicities (the function) are deliberately separate objects. -/
structure ZeroConfig where
  /-- the set 𝒵 of distinct zeros -/
  carrier : Set ℂ
  /-- multiplicity m_ρ (value irrelevant off carrier) -/
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  /-- local finiteness in the ordinate: finitely many zeros with T₁ < γ ≤ T₂ -/
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

/-- {ρ ∈ 𝒵 : T₁ < γ ≤ T₂}, γ = Im ρ (positive-ordinate window convention of [Results]; NOT |γ|). -/
def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- on-line points: β = 1/2. -/
def onLine : Set ℂ := {ρ | ρ.re = 1 / 2}

/-- simple points: m_ρ = 1. -/
def simple : Set ℂ := {ρ | Z.mult ρ = 1}

/-- N(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} counted WITH multiplicity  [Results]. -/
def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

/-- N_d(T₁,T₂) := same, each distinct point counted once  [Results]. -/
def Nd (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂).ncard

/-- N₀(T₁,T₂) := zeros on the critical line with T₁ < γ ≤ T₂, WITH multiplicity  [Results]. -/
def N0 (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ onLine, Z.mult ρ

/-- N₀*(T₁,T₂) := zeros on the critical line with T₁ < γ ≤ T₂, WITHOUT multiplicity  [Results]. -/
def N0star (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ onLine).ncard

/-- N₀ˢ(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂, β = 1/2, m_ρ = 1}  [Results]. -/
def N0s (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ onLine ∩ Z.simple).ncard

/-- Nˢ(T₁,T₂) := number of simple zeros (any β) with T₁ < γ ≤ T₂  [Results]. -/
def Ns (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ Z.simple).ncard

/-- Summand of Weil's form: m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ))  [eq:Wdef]. -/
def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT f (gammaOf ρ) * (starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))

/-- W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)), "Σ_ρ runs over the DISTINCT nontrivial zeros (of
either sign of γ) and the multiplicity is written explicitly"  [eq:Wdef]. As a tsum over the
subtype of carrier; absolute convergence is part of hypothesis H-EF. -/
def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ

end ZeroConfig

/-! ## 4. The test family  [subsec:family] -/

/-- "Fix once and for all a nondecreasing function ϱ ∈ C³(ℝ) with ϱ = 0 on (−∞,0] and ϱ = 1 on
[1,∞)"  [subsec:family]. -/
structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1

/-- Fixed (T-independent) parameters: the profile ϱ, the exponent λ (lam; X = (T/2π)^λ), and the
ramp width w ([eq:wrange]: 1 ≤ w ≤ L/8; §6 takes w := 1). T is always a separate argument. -/
structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ

/-- Standing assumptions on the fixed parameters: ϱ a taper profile, 0 < λ ≤ 1, w ≥ 1.
(The upper bound w ≤ L/8 of [eq:wrange] depends on T and is stated where used.) -/
structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

namespace Params

variable (P : Params) (T : ℝ)

/-- L := λ·l  [Notation]. -/
def L : ℝ := P.lam * l T

/-- X := e^L = (T/2π)^λ  [Notation]. -/
def X : ℝ := Real.exp (P.L T)

/-- λ₁ := L/ℓ₁ = λ + O(1/l)  [Notation], [eq:ratio]. Not the same as λ. -/
def lam1 : ℝ := P.L T / ell1 T

/-- grid step h := 2π/L  [eq:fk]. -/
def hgrid : ℝ := 2 * Real.pi / P.L T

/-- d := ⌊T/h⌋ = ⌊LT/2π⌋  [eq:fk]. -/
def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

/-- τ_k := T + k h (k ∈ ℤ)  [eq:fk]. -/
def tau (k : ℤ) : ℝ := T + k * P.hgrid T

/-- the taper φ(u) := ϱ((L/2 − |u|)/w)  [eq:phidef]; supp φ = [−L/2, L/2] exactly. -/
def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

/-- a := L⁻¹ ∫ φ²  [eq:abdef]. -/
def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

/-- b := L⁻¹ ∫ φ⁴  [eq:abdef]. -/
def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4

/-- φ̂(z) for complex z (paper convention, = h_φ(z)). -/
def phiHat (z : ℂ) : ℂ := paperFT (fun u => (P.phi T u : ℂ)) z

/-- φ̂ on the real line as a real number ("φ̂ and Φ are real, even, entire"); = Re of phiHat.
That the imaginary part vanishes is proved in Taper.lean, not assumed. -/
def phiHatR (r : ℝ) : ℝ := (P.phiHat T (r : ℂ)).re

/-- Φ := (φ²)^  [eq:PhigA], complex argument. -/
def Phi (z : ℂ) : ℂ := paperFT (fun u => (((P.phi T u) ^ 2 : ℝ) : ℂ)) z

/-- Φ on the real line as a real number; Φ(0) = aL. -/
def PhiR (r : ℝ) : ℝ := (P.Phi T (r : ℂ)).re

/-- (v ⋆ v)(y) := ∫ v(u) v(u+y) du  [eq:PhigA]. -/
def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

/-- g := φ² ⋆ φ²  [eq:PhigA]; Φ² = ĝ on ℝ, g(0) = bL. -/
def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y

/-- A_φ := φ ⋆ φ  [eq:PhigA]; φ̂² = (A_φ)^. -/
def Aphi (y : ℝ) : ℝ := autocorr (P.phi T) y

/-- c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁ (≥ 4)  [eq:phinorms]. -/
def crho : ℝ :=
  4 * (⨆ x : ℝ, |deriv P.ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv P.ϱ) x|

/-- ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))  [eq:psidef]; at r = 0 the paper's value is L (2/0 = ∞), which
Lean's 2/0 = 0 would get wrong, hence the explicit case. -/
def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w * r ^ 2)))

/-- f_k(u) := φ(u) e^{−iτ_k u}  [eq:fk]; h_{f_k}(z) = φ̂(z − τ_k). -/
def fk (k : ℤ) (u : ℝ) : ℂ := (P.phi T u : ℂ) * Complex.exp (-(Complex.I * P.tau T k * u))

/-- ℰ_T := w/L + (l² + X) log l /(T l) + T^{λ/2 − 1}  [thm:traces]. -/
def calE : ℝ :=
  P.w / P.L T + (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) + T ^ (P.lam / 2 - 1)

/-! ### The prime-side matrix (second expression in [eq:Gdef]) -/

/-- G_{kl} via the PRIME side: ∫_ℝ φ̂(τ−τ_k) φ̂(τ−τ_l) ν_X(τ) dτ, X = e^L  [eq:Gdef, 2nd expression],
for arbitrary integer indices k, l. Real-valued. -/
def Gentry (k l : ℤ) : ℝ :=
  ∫ τ : ℝ, P.phiHatR T (τ - P.tau T k) * P.phiHatR T (τ - P.tau T l) * nuX (P.X T) τ

/-- The d×d prime-side matrix G = (G_{kl})_{0≤k,l<d} as a complex matrix (entries are real;
complex so that RHLinalg's RCLike lemmas and the zero-side matrix share one type). -/
def Gp : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => (P.Gentry T (k : ℤ) (l : ℤ) : ℂ)

/-- tr G̃ as the real number L⁻¹ Σ_{k<d} G_{kk} (what §5 computes)  [prop:trace]. -/
def trGtilde : ℝ := (P.L T)⁻¹ * ∑ k : Fin (P.d T), P.Gentry T k k

/-- tr G̃² = Σ_{k,l<d} G̃_{kl}² (= ‖G̃‖_F², G real symmetric)  [sec:prime intro]. -/
def trGtildeSq : ℝ := (P.L T)⁻¹ ^ 2 * ∑ k : Fin (P.d T), ∑ l : Fin (P.d T), P.Gentry T k l ^ 2

/-- scaling to tilde units M ↦ M/L  [eq:Gdef], [eq:AE]  (G̃, Ã, Ẽ). -/
def tilde {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.L T)⁻¹ : ℂ) • M

/-- scaling to hat units M ↦ M/(aL²)  [eq:hatunits]  (Ĝ, Â, Ê). Not to be mixed with tilde
units. -/
def hat {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.a T * P.L T ^ 2)⁻¹ : ℂ) • M

end Params

/-! ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig

/-- zero-side summand m_ρ φ̂(γ_ρ − τ_k) φ̂(γ_ρ − τ_l). -/
def Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ) (k l : ℤ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * P.phiHat T (gammaOf ρ - P.tau T k) * P.phiHat T (gammaOf ρ - P.tau T l)

/-- G_{kl} := W(f_k,f_l) = Σ_ρ m_ρ φ̂(γ_ρ−τ_k) φ̂(γ_ρ−τ_l)  [eq:Gdef, 1st expression] (zero side;
tsum over all distinct zeros). H-EF gives Z.Gz P T = P.Gp T. -/
def Gz (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑' ρ : Z.carrier, Z.Gsummand P T k l ρ

/-- 𝒵(I') := distinct zeros with ordinate γ ∈ I' = (T−D₀, 2T+D₀]  [§4 Block structure]. -/
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)

/-- A_{kl} := Σ_{ρ : γ ∈ I'} m_ρ φ̂(γ_ρ−τ_k) φ̂(γ_ρ−τ_l)  [eq:AE] (a FINITE sum, finsum). -/
def Az (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ

/-- E := G − A  [eq:AE] (the tail: zeros with γ ∉ I', INCLUDING negative ordinates). -/
def Ez (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  Z.Gz P T - Z.Az P T

/-- 𝒮₁: β = 1/2 and m_ρ = 1, within 𝒵(I'). s₁ := #𝒮₁  [§4 Block structure]. -/
def S1 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ Z.simple
/-- 𝒮₂: β = 1/2 and m_ρ ≥ 2, within 𝒵(I'). s₂ := #𝒮₂. -/
def S2 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ {ρ | 2 ≤ Z.mult ρ}
/-- off-line points of 𝒵(I') (β ≠ 1/2); 𝒫 = unordered pairs {ρ, 1−ρ̄} of these, #offLine = 2p. -/
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}

/-- s₁ := #𝒮₁. -/
def s1 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S1 T).ncard
/-- s₂ := #𝒮₂. -/
def s2 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S2 T).ncard
/-- p := number of unordered off-line pairs {ρ,1−ρ̄} in 𝒵(I'); #offLine = 2p. -/
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2

/-- N(I') := N(T−D₀, 2T+D₀)  [eq:Ncount]. -/
def NIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N (T - D0 T) (2 * T + D0 T)
/-- N_on(I') := Σ_{ρ ∈ 𝒮₁ ∪ 𝒮₂} m_ρ  [§4]. -/
def NonIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N0 (T - D0 T) (2 * T + D0 T)

end ZeroConfig

end Zeta23

end 
end Def_5

-- ===== Definitions.Def_Zeta23_Hypotheses =====
section Def_6

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
axiom declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/-! ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/

/-- **H-EF** [prop:EF]/[eq:EF], verbatim: "Let f,g ∈ C_c²(ℝ) with supp f, supp g ⊂ [−L/2, L/2]. Then
    W(f,g) = ∫_ℝ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,   X = e^L."
where [eq:Wdef] "W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)) … converges absolutely; here and below
Σ_ρ runs over the distinct nontrivial zeros (of either sign of γ) and the multiplicity is written
explicitly", h_f = paperFT f, and ν_X = μ + Π_X + P_X is Zeta23.nuX [eq:mudef]–[eq:nudef].
Source: Weil 1952 via [IK04, Theorem 5.12]; the paper's Appendix A [app:EF] derives this exact
normalisation from the literature form [eq:EFstd]. Zeta23/ExplicitFormula.lean proves
(literature form) → ExplicitFormulaPaper.
Shape notes: (i) quantified over every L > 0 (so X = e^L > 1 as the paper requires); (ii) the support
hypothesis is carried explicitly (without it the statement is false); (iii) the
absolute convergence of W and of the right-hand integral ("all integrals absolutely convergent",
App. A) are asserted as part of the package, since Lean's tsum/integral of a non-convergent
expression is 0; (iv) C_c² is rendered as ContDiff ℝ 2 + tsupport ⊆ [−L/2, L/2] (compact). -/
def ExplicitFormulaPaper (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)

/-! ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/

/-- **H-RvM**.
* main [eq:RvM], verbatim: "By the Riemann–von Mangoldt formula, with l := log(T/2π),
  N(T,2T) = (T/2π)(l + 2 log 2 − 1) + O(log T)."  (ell1 T = l T + 2 log 2 − 1.) Source: [Tit86, Thm 9.4].
* local_count [prop:tail]: "Let A₀ ≥ 1 be an absolute constant such that N(t+1) − N(t) ≤ A₀ log(t+3)
  for all t ≥ 0" — "classical [Tit86, Theorem 9.2]".
  Deviation (deliberate): stated two-sided, for all real t with
  log(|t|+3), i.e. also for windows of negative ordinate. The paper's proof of prop:tail bounds the
  zeros with γ ≤ 0 using the γ ↦ −γ symmetry of the zero set, which it states in [subsec:weil] but
  which is not a field of ZeroConfig; the two-sided local count is an equally classical consequence
  of [Tit86, 9.2] + that symmetry and removes the extra seam obligation. -/
structure RiemannVonMangoldt (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

/-! ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/

/-- **H-cheb** [lem:cheb], verbatim: "For x ≥ 2,
  Σ_{n≤x} Λ(n) ≪ x,  Σ_{n≤x} Λ(n)/√n ≤ 3√x (x ≥ x₀),  Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,
  Σ_{n≤x} Λ(n)² ≪ x log x,                                                          [eq:cheb1]
  Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),  Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).
                                                                                    [eq:cheb2]"
Source: [MV07, §2.2] (Chebyshev, Mertens; partial summation). Sums are over n ∈ Finset.Ioc 0 ⌊x⌋₊
(Mathlib's Chebyshev.psi indexing); Λ = ArithmeticFunction.vonMangoldt; the n = 1 terms vanish
(Λ 1 = 0; in cheb1c Lean reads 0/0 as 0). Each ≪ / O(·) is an ∃ C; cheb1b keeps the paper's
literal constant 3 with threshold x₀. Zeta23/Chebyshev.lean proves these fields. -/
structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤ C * Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * Real.log x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C * Real.log x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C * Real.log x ^ 2

/-! ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/

/-- The weighted ("generalised") Hilbert inequality with constant C [lem:MV], verbatim:
"Let λ_1,…,λ_R be distinct real numbers, δ_r := min_{s≠r} |λ_r − λ_s|, and x_r, z_r ∈ ℂ. Then
  |Σ_{r≠s} x_r conj(z_s)/(λ_r − λ_s)| ≤ (3π/2) (Σ_r |x_r|²/δ_r)^{1/2} (Σ_r |z_r|²/δ_r)^{1/2}."
Source: [MV74, Theorem 2] for z = x (the paper citation); the bilinear form is derived in the paper by a
3-line operator-norm argument. "Any absolute constant in place of 3π/2 would suffice below."
Shape notes: index set = any Fintype ι with DecidableEq; distinctness = injectivity of freq; instead
of δ_r := min_{s≠r}|λ_r−λ_s| (undefined for R = 1) we allow ANY admissible weights 0 < δ_r ≤
|λ_r − λ_s| (s ≠ r) — equivalent to the paper's statement since the right side is antitone in δ.
The bilinear (x,z) form is assumed directly (it is what prop:PP/prop:cross consume). -/
def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ r, ‖x r‖ ^ 2 / δ r) * Real.sqrt (∑ r, ‖z r‖ ^ 2 / δ r)

/-! ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/

/-- **H-Γ** [eq:mufacts], verbatim: "μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1,
  μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²),  μ'(τ) ≪ |τ|⁻¹  (|τ| ≥ 1)"
("(eq:mufacts) is Stirling's formula and Re Γ'/Γ(σ+it) = −γ_E + Σ_{n≥0}(1/(n+1) − (n+σ)/((n+σ)²+t²))"),
and the pure-Γ halves of [eq:muints]:
  "∫_T^{2T} μ(τ) dτ = Tℓ₁/(2π) + O(1/T)",   "∫_T^{2T} μ(τ)² dτ = (Tℓ₁²/4π²)(1 + O(l⁻²))".
(The remaining clause of [eq:muints], "= N(T,2T) + O(l)", is [eq:RvM] and is NOT restated here.)
Source: Stirling for Γ'/Γ (e.g. [MV07, App. C]). This structure only STATES the facts; they are
proved in Zeta23/GammaFacts/Complete.lean (`gammaFacts : GammaFacts`, via the digamma series and a
vertical-line Stirling estimate in Zeta23/GammaFacts/*). "increasing" is rendered as MonotoneOn on [0,∞)
(nondecreasing), which is all prop:trace's Riemann-sum comparison uses. -/
structure GammaFacts : Prop where
  even : ∀ τ : ℝ, mu (-τ) = mu τ
  smooth : ContDiff ℝ ∞ mu
  monotoneOn : MonotoneOn mu (Ici 0)
  mu_zero_le : ∀ τ : ℝ, mu 0 ≤ mu τ
  neg_one_lt_mu_zero : -1 < mu 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv mu τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2

/-! ## The bundle -/

/-- The published analytic inputs of the paper ([thm:A]: "besides these it uses only Weil's explicit
formula, Stirling's formula for Γ'/Γ, the Riemann–von Mangoldt formula (eq:RvM) and the bound
N(t+1)−N(t) ≪ log(t+3)" + "Chebyshev–Mertens estimates … and the Montgomery–Vaughan generalised
Hilbert inequality"), stated for an abstract zero configuration Z. Every headline theorem takes
(H : PaperInputs Z) explicitly. -/
structure PaperInputs (Z : ZeroConfig) : Prop where
  /-- H-EF  [prop:EF]/[eq:EF] -/
  EF : ExplicitFormulaPaper Z
  /-- H-RvM [eq:RvM] + local count [prop:tail] -/
  RvM : RiemannVonMangoldt Z
  /-- H-cheb [lem:cheb] -/
  cheb : ChebyshevMertens
  /-- H-MV [lem:MV], ∃ absolute constant -/
  MV : ∃ C : ℝ, 0 < C ∧ MVHilbert C
  /-- H-Γ [eq:mufacts] + Γ-halves of [eq:muints] -/
  Gamma : GammaFacts

end Zeta23

end 
end Def_6

-- ===== Definitions.Def_Zeta23_Statement =====
section Def_7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement.lean — the statement layer.

Canonical text: the paper, §1 [Results], [eq:trivialchain], [thm:A], [thm:B], [thm:C].

It (1) defines nontrivial zeros, multiplicity (via analyticOrderAt) and the six counting functions of
§1 directly against Mathlib; (2) packages the "seam" facts needed to view them as an abstract
Zeta23.ZeroConfig (structure ZetaSeam — classical facts about ζ, established from Mathlib elsewhere in
the repository, not paper inputs); (3) states Theorems A, B, C in ε-form (fixed λ ∈ (0,1) with
constant H(λ), F(λ), then the 2/3, 1/2, 3/4 liminf wrappers via λ → 1⁻);
(4) proves the sanity anchors connecting to Mathlib's RiemannHypothesis and [eq:trivialchain].
-/

open scoped BigOperators ComplexConjugate
open Complex Set

noncomputable section

namespace Zeta23

/-! ## 1. Nontrivial zeros and multiplicity, against Mathlib -/

/-- ρ is a nontrivial zero of ζ: "ρ = β + iγ runs over the nontrivial zeros of ζ(s)" [Results],
rendered as ζ(ρ) = 0 with 0 < Re ρ < 1 (the critical strip). Mathlib's RiemannHypothesis phrases
"nontrivial" as "not of the form −2(n+1) and ≠ 1"; every strip zero is nontrivial in that sense
(lemma IsNontrivialZero.not_trivial below); the converse (all such zeros lie in the open strip) is
classical (nonvanishing on Re s ≥ 1 and, via the functional equation, on Re s ≤ 0) and is not
needed for the statements. -/
def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- m_ρ, "the multiplicity of ρ" [Results]: the order of vanishing of ζ at ρ, via Mathlib's
analyticOrderAt (ℕ∞-valued; toNat sends ⊤ to 0, so 1 ≤ zeroMult ρ encodes BOTH "ζ is not locally
identically zero at ρ" and "ρ is a zero" — see ZetaSeam.one_le_mult). -/
def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

/-- {ρ nontrivial zero : T₁ < γ ≤ T₂}, γ = Im ρ  [Results] (positive-ordinate window; NOT |γ|). -/
def zerosIn (T₁ T₂ : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- N(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} "(counted with multiplicity)"  [Results]. -/
def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ

/-- N_d(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} "(each distinct point counted once)"  [Results]. -/
def Ndist (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂).ncard

/-- N₀(T₁,T₂) := "the number of zeros on the critical line with T₁ < γ ≤ T₂ counted with …
multiplicity"  [Results]. -/
def N0 (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2}, zeroMult ρ

/-- N₀*(T₁,T₂) := same "without multiplicity"  [Results]. This is what Theorem A bounds. -/
def N0star (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2}).ncard

/-- N₀ˢ(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂, β = 1/2, m_ρ = 1}  [Results]. -/
def N0simple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMult ρ = 1}).ncard

/-- Nˢ(T₁,T₂) := "the number of simple zeros" with T₁ < γ ≤ T₂  [Results]. -/
def Nsimple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | zeroMult ρ = 1}).ncard

/-! ## 2. The seam: ζ's zeros as an abstract ZeroConfig -/

/-- Classical facts about ζ needed to instantiate Zeta23.ZeroConfig; these are established from
Mathlib elsewhere in the repository (identity theorem + ζ(2) ≠ 0 for one_le_mult; functional equation
riemannZeta_one_sub / completedRiemannZeta_one_sub + Γ-nonvanishing + conjugation symmetry at the
level of analyticOrderAt for the reflection facts; isolated zeros + the pole at 1 for finiteness),
and are not inputs of the paper. Paper [subsec:weil]: "The multiset {(γ_ρ,m_ρ)} is invariant under
γ ↦ γ̄ (i.e. ρ ↦ 1−ρ̄; multiplicities agree because conj ξ(conj s) = ξ(s) = ξ(1−s))". -/
structure ZetaSeam : Prop where
  /-- H-fin: at a nontrivial zero the analytic order is finite and ≥ 1. -/
  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ
  /-- H-symm (set): ρ ↦ 1 − conj ρ preserves nontrivial zeros. -/
  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)
  /-- H-symm (multiplicity). -/
  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ
  /-- local finiteness: finitely many nontrivial zeros with T₁ < γ ≤ T₂. -/
  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

/-- The nontrivial zeros of ζ with their multiplicities, as an abstract zero configuration.
carrier := {ρ | IsNontrivialZero ρ} exactly, mult := zeroMult exactly (seam requirement: H-EF's
W then ranges over exactly the nontrivial zeros weighted by exactly the analytic order). -/
def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)




end seam_rfl

/-! ## 3. Sanity anchors (connection to Mathlib's existing statement of RH) -/

/-- A strip zero is a "nontrivial zero" in the sense inlined in Mathlib's RiemannHypothesis:
not a trivial zero −2(n+1) (those have real part ≤ −2) and not the pole 1. -/
lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2




/-! ## 4. Theorems A, B, C

The headline theorems Zeta23.thmA, thmA_cumulative, thmA_lam, thmB, thmB_cumulative, thmB_lam, thmC,
thmC_cumulative, thmC_lam are proved in Zeta23/Final.lean (their types display the full trust base:
literature explicit formula, Riemann–von Mangoldt, Montgomery–Vaughan, Γ-facts), on top of the
versions Zeta23.thmA_of_traces etc. in Zeta23/Main.lean (thm:traces as an explicit hypothesis). This file
stays light (definitions + anchors) so that it can be read and imported cheaply.

Paper [thm:A], verbatim: "Let 0 < λ ≤ 1 be fixed. There are constants c(λ) > 0 and T₀(λ) such that
for all T ≥ T₀(λ)   N₀*(T,2T) ≥ (H(λ) − c(λ) loglogT/logT) N(T,2T),
and for λ < 1 the factor loglog T may be omitted. In particular
  liminf_{T→∞} N₀*(T,2T)/N(T,2T) ≥ 2/3,   liminf_{T→∞} N₀*(T)/N(T) ≥ 2/3".
Formal target: the ε-forms, for each fixed λ ∈ (0,1) with constant
H(λ) (resp. 2F(λ)−1, F(λ)), which absorb c(λ)/log T; then the 2/3 (resp. 1/2, 3/4) forms via
sup_{λ<1} H(λ) = H(1) = 2/3 etc. The effective c(λ) forms are not stated. -/




end Zeta23

end 
end Def_7

-- ===== Definitions.Def_Zeta23_ZetaReflect =====
section Def_8

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ZetaReflect.lean — the two reflection seam obligations of ZetaSeam.

Paper [subsec:weil], verbatim: "The multiset {(γ_ρ, m_ρ)} is invariant under
γ ↦ γ̄ (i.e. ρ ↦ 1 − ρ̄; multiplicities agree because conj ξ(conj s) = ξ(s) =
ξ(1−s))".  These are CLASSICAL facts about ζ, not paper inputs.

Contents:
  • riemannZeta_conj : ζ(s̄) = ζ(s)̄ for s ≠ 1 (Schwarz reflection: Dirichlet
    series on Re s > 1 + the identity theorem on ℂ∖{1});
  • analyticOrderAt_conj_conj : vanishing order is invariant under z ↦ z̄
    conjugation of a function (general lemma);
  • analyticOrderAt_zeta_one_sub : order transport through the functional
    equation ζ(1−s) = 2(2π)^{−s}Γ(s)cos(πs/2)·ζ(s) (prefactor nonvanishing in
    the strip);
  • zeta_reflect_zero, zeta_mult_reflect : the ZetaSeam field shapes.
-/

open Complex
open scoped ComplexConjugate

namespace Zeta23

/-! ### 1. Schwarz reflection for ζ -/

private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp

/-- **Schwarz reflection for ζ**: ζ(s̄) = ζ(s)̄ away from the pole. -/
theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]

/-! ### 2. Vanishing order under conjugation -/

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

/-- The vanishing order of z ↦ conj (f (conj z)) at conj w equals that of f at w. -/
theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

/-- Order of ζ is conjugation-symmetric away from the pole. -/
theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

/-! ### 3. Order transport through the functional equation -/

/-- The prefactor of [riemannZeta_one_sub]: E(s) = 2(2π)^{−s} Γ(s) cos(πs/2). -/
private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos

private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3

/-- Order transport through the functional equation: for w in the open strip,
ord_{1−w} ζ = ord_w ζ. -/
theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]

/-! ### 4. The ZetaSeam reflection fields -/

/-- H-symm (set): ρ ↦ 1 − ρ̄ maps nontrivial zeros to nontrivial zeros. -/
theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  · -- ζ(reflect ρ) = 0
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  · -- 0 < re
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · -- re < 1
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

/-- H-symm (multiplicity): m_{1−ρ̄} = m_ρ. -/
theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]

end Zeta23

end Def_8

-- ===== Definitions.Def_ConnesGreen_actual_pair_columns =====
section Def_9
set_option autoImplicit false
open Complex ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical
noncomputable section
namespace ConnesRZFrontier
/-- The same actual zeta-zero reflection, with its analytic proof supplied by the existing seam. -/
def reflectedZero (ρ : CriticalZeros) : CriticalZeros :=
  ⟨mirror ρ.1, Zeta23.zeta_reflect_zero ρ.1 ρ.2⟩
@[simp] theorem reflectedZero_val (ρ : CriticalZeros) :
    (reflectedZero ρ).1 = mirror ρ.1 := rfl
@[simp] theorem reflectedZero_involutive (ρ : CriticalZeros) :
    reflectedZero (reflectedZero ρ) = ρ := by
  apply Subtype.ext
  simp [reflectedZero, mirror]
end ConnesRZFrontier
namespace WeilDefect.ConnesNative
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def weightedGreenColumn (v : CriticalZeros → H) (ρ : CriticalZeros) : H :=
  (Real.sqrt (zeroMult ρ.1 : ℝ) : ℂ) • v ρ
def positiveGreenColumn (v : CriticalZeros → H) (ρ : CriticalZeros) : H :=
  (1 / 2 : ℂ) • (weightedGreenColumn v ρ + weightedGreenColumn v (reflectedZero ρ))
def negativeGreenColumn (v : CriticalZeros → H) (ρ : CriticalZeros) : H :=
  (1 / 2 : ℂ) • (weightedGreenColumn v ρ - weightedGreenColumn v (reflectedZero ρ))
end WeilDefect.ConnesNative

end 
end Def_9

-- ===== Solution of ConnesGreen.energyGraph_no_derivative_only =====
section
set_option autoImplicit false
open Complex MeasureTheory Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical
noncomputable section
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

private theorem continuous_window_memLp (t : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (windowMeasure t) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_Icc

private theorem supported_energyDomain (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    EnergyDomain t g :=
  ⟨continuous_window_memLp _ _ hg.1.1.continuous,
    continuous_window_memLp _ _ (hg.1.1.continuous_iteratedDeriv 1 (by simp))⟩

instance windowMeasure_finite (t : ℝ) : IsFiniteMeasure (windowMeasure t) := by
  unfold windowMeasure
  infer_instance

theorem windowL2_inner (t : ℝ) (f g : ℝ → ℂ)
    (hf : MemLp f 2 (windowMeasure t)) (hg : MemLp g 2 (windowMeasure t)) :
    ⟪windowL2 t f, windowL2 t g⟫_ℂ =
      ∫ x, star (f x) * g x ∂windowMeasure t := by
  simp only [windowL2, dif_pos hf, dif_pos hg, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

/-- A smooth dual probe of the energy graph; this is not a replacement for
the original admissible-test class or a change to the physical carrier. -/
def derivativeProbe (t : ℝ) (φ : ℝ → ℂ) : Ambient t :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then windowL2 t φ else (2 : ℂ) • windowL2 t (iteratedDeriv 1 φ))

theorem supported_endpoints_zero (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    g t = 0 ∧ g (-t) = 0 := by
  constructor <;> by_contra hn
  · exact (lt_irrefl t) (hg.2 (subset_tsupport g hn)).2
  · exact (lt_irrefl (-t)) (hg.2 (subset_tsupport g hn)).1

theorem derivativeProbe_inner_energy (t : ℝ) (ht : 0 < t)
    (φ g : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hg : SupportedTest t g) :
    ⟪derivativeProbe t φ, energyVector t g⟫_ℂ = 0 := by
  have hφd : Continuous (iteratedDeriv 1 φ) :=
    hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hgd : Continuous (iteratedDeriv 1 g) :=
    hg.1.1.continuous_iteratedDeriv 1 (by simp)
  have hφlp := continuous_window_memLp t φ hφ.continuous
  have hφdlp := continuous_window_memLp t _ hφd
  have hglp := (supported_energyDomain t g hg).1
  have hgdlp := (supported_energyDomain t g hg).2
  have hb := supported_endpoints_zero t g hg
  have hip := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := -t) (b := t) (u := fun x => star (φ x)) (v := g)
    (u' := fun x => star (iteratedDeriv 1 φ x)) (v' := iteratedDeriv 1 g)
    hφ.continuous.star.continuousOn hg.1.1.continuous.continuousOn
    (fun x _ => by simpa [iteratedDeriv_one] using
      (hφ.differentiable (by norm_num) x).hasDerivAt.star)
    (fun x _ => by simpa [iteratedDeriv_one] using
      (hg.1.1.differentiable (by simp) x).hasDerivAt)
    (hφd.star.intervalIntegrable _ _) (hgd.intervalIntegrable _ _)
  simp only [hb.1, hb.2, mul_zero, sub_zero] at hip
  have hi1 : Integrable (fun x => star (φ x) * iteratedDeriv 1 g x)
      (windowMeasure t) := (hφ.continuous.star.mul hgd).integrableOn_Icc
  have hi2 : Integrable (fun x => star (iteratedDeriv 1 φ x) * g x)
      (windowMeasure t) := (hφd.star.mul hg.1.1.continuous).integrableOn_Icc
  have hsum : (∫ x, star (φ x) * iteratedDeriv 1 g x +
      star (iteratedDeriv 1 φ x) * g x ∂windowMeasure t) = 0 := by
    unfold windowMeasure
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
    convert hip using 1
    congr 1
    ext x
    ring
  have hinner : ⟪derivativeProbe t φ, energyVector t g⟫_ℂ =
      ⟪windowL2 t φ, windowL2 t (iteratedDeriv 1 g)⟫_ℂ +
      ⟪windowL2 t (iteratedDeriv 1 φ), windowL2 t g⟫_ℂ := by
    simp [derivativeProbe, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
      inner_smul_left, inner_smul_right, map_ofNat]
  rw [hinner, windowL2_inner t φ _ hφlp hgdlp,
    windowL2_inner t _ g hφdlp hglp, ← integral_add hi1 hi2]
  exact hsum

/-- Integration by parts is a closed linear constraint, so it survives the
span and completion in the exact published energySubspace definition. -/
theorem derivativeProbe_inner_physical (t : ℝ) (ht : 0 < t)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (h : Physical t) :
    ⟪derivativeProbe t φ, (h : Ambient t)⟫_ℂ = 0 := by
  let K : Submodule ℂ (Ambient t) := (ℂ ∙ derivativeProbe t φ)ᗮ
  have hs : energySubspace t ≤ K := by
    unfold energySubspace
    apply Submodule.topologicalClosure_minimal _ _
      (ℂ ∙ derivativeProbe t φ).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      (derivativeProbe_inner_energy t ht φ g hφ hg)
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hs h.2)

/-- RG-1a closed on the prescribed carrier. Smooth probes are used only to
test the first coordinate; the physical carrier is never replaced. -/
theorem energyGraph_no_derivative_only (t : ℝ) (ht : 0 < t) :
    ∀ h : Physical t, (h : Ambient t) 1 = 0 → h = 0 := by
  intro h hh
  have hfirst : (h : Ambient t) 0 = 0 := by
    apply (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := windowMeasure t)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).eq_zero_of_inner_right ℂ
    intro φ
    have hip := derivativeProbe_inner_physical t ht φ (φ.smooth 1) h
    have hlp : windowL2 t φ = φ.toLp 2 (windowMeasure t) := by
      simp only [windowL2, dif_pos (φ.memLp 2 (windowMeasure t)), SchwartzMap.toLp]
    simpa [derivativeProbe, PiLp.inner_apply, Fin.sum_univ_two, hh, hlp] using hip
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [hfirst, hh]

end ConnesGreen

theorem Sol_10_solution (t : ℝ) (ht : 0 < t) :
    ∀ h : ConnesGreen.Physical t, (h : ConnesGreen.Ambient t) 1 = 0 → h = 0 :=
  ConnesGreen.energyGraph_no_derivative_only t ht

end 
end

-- ----- statement stub ConnesGreen.energyGraph_no_derivative_only -----
section



end

-- ===== Solution of ConnesGreen.sourceLift_dense =====
section

set_option autoImplicit false
open Complex MeasureTheory
open scoped BigOperators InnerProductSpace lp ENNReal Classical
noncomputable section
namespace ConnesGreen

/-- The original source loading, now with its linear and continuity facts. -/
def sourceLoadCLM (t : ℝ) : WindowL2 t →L[ℂ] Ambient t where
  toFun := sourceLoad t
  map_add' f g := by
    ext i
    simp [sourceLoad, smul_add]
    split_ifs <;> simp
  map_smul' c f := by
    ext i
    simp [sourceLoad, smul_smul, mul_comm]
  cont := by
    unfold sourceLoad
    apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => WindowL2 t)).symm.continuous.comp
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [hi, if_pos rfl]
      exact continuous_const
    · simp only [if_neg hi]
      fun_prop

def sourceLiftCLM (t : ℝ) : WindowL2 t →L[ℂ] Physical t :=
  (energySubspace t).orthogonalProjectionOnto.comp (sourceLoadCLM t)

theorem sourceLiftCLM_apply (t : ℝ) (f : WindowL2 t) :
    sourceLiftCLM t f = sourceLift t f := rfl

/-- The projected source detects exactly the second L2 coordinate. -/
theorem sourceLift_inner (t : ℝ) (f : WindowL2 t) (h : Physical t) :
    ⟪sourceLift t f, h⟫_ℂ = (2 : ℂ) * ⟪f, (h : Ambient t) 1⟫_ℂ := by
  rw [sourceLift, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp [sourceLoad, PiLp.inner_apply, Fin.sum_univ_two, inner_smul_left,
    map_ofNat]

theorem sourceLift_annihilator_iff (t : ℝ) (h : Physical t) :
    (∀ f : WindowL2 t, ⟪sourceLift t f, h⟫_ℂ = 0) ↔
      (h : Ambient t) 1 = 0 := by
  simp only [sourceLift_inner, mul_eq_zero, (by norm_num : (2 : ℂ) ≠ 0), false_or]
  constructor
  · intro hh
    exact inner_self_eq_zero.mp (hh ((h : Ambient t) 1))
  · intro hh f
    simp [hh]

/-- RG-1 is exactly the closability obstruction: the completed admissible
energy graph has no nonzero derivative-only vector. Neither implication
assumes density, a weak-derivative theorem, or a surrogate carrier. -/
theorem sourceLift_dense_iff_no_derivative_only (t : ℝ) :
    DenseRange (sourceLift t) ↔
      ∀ h : Physical t, (h : Ambient t) 1 = 0 → h = 0 := by
  have hd : DenseRange (sourceLift t) ↔
      (sourceLiftCLM t).range.topologicalClosure = ⊤ := by
    change Dense (Set.range (sourceLift t)) ↔ _
    rw [dense_iff_closure_eq]
    change closure (Set.range (sourceLift t)) = Set.univ ↔ _
    change closure (↑(sourceLiftCLM t).range : Set (Physical t)) = Set.univ ↔ _
    rw [← Submodule.topologicalClosure_coe]
    exact SetLike.coe_set_eq (p := (sourceLiftCLM t).range.topologicalClosure)
      (q := (⊤ : Submodule ℂ (Physical t)))
  rw [hd, Submodule.topologicalClosure_eq_top_iff]
  constructor
  · intro hh h hc
    have hm : h ∈ (sourceLiftCLM t).rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨f, rfl⟩
      exact (sourceLift_annihilator_iff t h).mpr hc f
    simpa [hh] using hm
  · intro hh
    apply eq_bot_iff.mpr
    intro h hm
    apply hh h
    apply (sourceLift_annihilator_iff t h).mp
    intro f
    exact ((sourceLiftCLM t).range.mem_orthogonal h).mp hm _ ⟨f, rfl⟩

end ConnesGreen

theorem Sol_11_solution (t : ℝ) (ht : 0 < t) : DenseRange (ConnesGreen.sourceLift t) :=
  (ConnesGreen.sourceLift_dense_iff_no_derivative_only t).mpr
    (ConnesGreen.energyGraph_no_derivative_only t ht)

end 
end

-- ----- statement stub ConnesGreen.sourceLift_dense -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.sourceLift_dense (t : ℝ) (ht : 0 < t) : DenseRange (ConnesGreen.sourceLift t) := by port_exact_reverting @Sol_11_solution

end

-- ===== Solution of ConnesGreen.supported_source_pairing =====
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology Interval ComplexConjugate
noncomputable section
namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology
theorem hasDerivAt_realExpMode (freq : ℂ) (x : ℝ) :
    HasDerivAt (realExpMode freq) (freq * realExpMode freq x) x := by
  have hcomplex :
      HasDerivAt
        (fun z : ℂ => Complex.exp (z * freq))
        (freq * Complex.exp ((x : ℂ) * freq))
        (x : ℂ) := by
    have h :=
      hasDerivAt_exp_smul_const' (𝕂 := ℂ) (𝔸 := ℂ) freq (x : ℂ)
    simpa [← Complex.exp_eq_exp_ℂ, smul_eq_mul] using h
  change HasDerivAt
    (fun y : ℝ => Complex.exp ((y : ℂ) * freq))
    (freq * Complex.exp ((x : ℂ) * freq))
    x
  exact hcomplex.comp_ofReal

theorem iteratedDeriv_realExpMode (k : ℕ) (freq : ℂ) :
    iteratedDeriv k (realExpMode freq) =
      fun x : ℝ => freq ^ k * realExpMode freq x := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h :=
        (hasDerivAt_realExpMode freq x).const_mul (freq ^ k)
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h.deriv

theorem contDiffAt_const_mul_realExpMode
    (k : ℕ) (c freq : ℂ) (x : ℝ) :
    ContDiffAt ℝ k (fun y : ℝ => c * realExpMode freq y) x := by
  change ContDiffAt ℝ k (fun y => c * Complex.exp (Complex.ofRealCLM y * freq)) x
  fun_prop

noncomputable def problemOneDenominator (freq : ℂ) : ℂ :=
  (1 / 4 : ℂ) - freq ^ 2

theorem problemOneL_realExpMode (freq : ℂ) (x : ℝ) :
    problemOneL (realExpMode freq) x =
      problemOneDenominator freq * realExpMode freq x := by
  simp [problemOneL, problemOneDenominator, iteratedDeriv_realExpMode]
  ring

theorem problemOneL_const_mul
    (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    problemOneL (fun y => c * f y) x =
      c * problemOneL f x := by
  simp [problemOneL, iteratedDeriv_const_mul_field]
  ring

theorem problemOneL_const_mul_realExpMode
    (c freq : ℂ) (x : ℝ) :
    problemOneL (fun y => c * realExpMode freq y) x =
      c * problemOneDenominator freq * realExpMode freq x := by
  rw [problemOneL_const_mul, problemOneL_realExpMode]
  ring

theorem problemOneL_add
    (f g : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    problemOneL (f + g) x =
      problemOneL f x + problemOneL g x := by
  simp [problemOneL, iteratedDeriv_add hf hg]
  ring

theorem problemOneDenominator_problemOneFreq (gamma : ℂ) :
    problemOneDenominator (problemOneFreq gamma) =
      problemOneGreenDenom gamma := by
  simp [problemOneDenominator, problemOneFreq, problemOneGreenDenom, mul_pow, Complex.I_sq]

theorem dirichletRightReal_neg (t : ℝ) :
    dirichletRightReal t (-t) = 0 := by
  simp [dirichletRightReal]

theorem dirichletLeftReal_pos (t : ℝ) :
    dirichletLeftReal t t = 0 := by
  simp [dirichletLeftReal]

theorem dirichletRightReal_pos
    (t : ℝ) (ht : t ≠ 0) :
    dirichletRightReal t t = 1 := by
  have hs : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  simp [dirichletRightReal, hs]

theorem dirichletLeftReal_neg
    (t : ℝ) (ht : t ≠ 0) :
    dirichletLeftReal t (-t) = 1 := by
  have hs : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  simp [dirichletLeftReal, hs]

theorem dirichletRightBasis_neg (t : ℝ) :
    dirichletRightBasis t (-t) = 0 := by
  simp [dirichletRightBasis, dirichletRightReal_neg]

theorem dirichletLeftBasis_pos (t : ℝ) :
    dirichletLeftBasis t t = 0 := by
  simp [dirichletLeftBasis, dirichletLeftReal_pos]

theorem dirichletRightBasis_pos
    (t : ℝ) (ht : t ≠ 0) :
    dirichletRightBasis t t = 1 := by
  simp [dirichletRightBasis, dirichletRightReal_pos t ht]

theorem dirichletLeftBasis_neg
    (t : ℝ) (ht : t ≠ 0) :
    dirichletLeftBasis t (-t) = 1 := by
  simp [dirichletLeftBasis, dirichletLeftReal_neg t ht]

theorem hasDerivAt_dirichletRightReal
    (t x : ℝ) :
    HasDerivAt
      (dirichletRightReal t)
      (Real.cosh ((t + x) / 2) / (2 * Real.sinh t))
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t + y) / 2) (1 / 2 : ℝ) x := by
    simpa only [Pi.add_apply, id_eq, zero_add] using
      ((hasDerivAt_const x t).add (hasDerivAt_id x)).div_const 2
  have h := hinner.sinh.div_const (Real.sinh t)
  have he : Real.cosh ((t + x) / 2) * (1 / 2) / Real.sinh t =
      Real.cosh ((t + x) / 2) / (2 * Real.sinh t) := by ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletRightReal_deriv
    (t x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        Real.cosh ((t + y) / 2) / (2 * Real.sinh t))
      ((1 / 4 : ℝ) * dirichletRightReal t x)
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t + y) / 2) (1 / 2 : ℝ) x := by
    simpa only [Pi.add_apply, id_eq, zero_add] using
      ((hasDerivAt_const x t).add (hasDerivAt_id x)).div_const 2
  have h := hinner.cosh.div_const (2 * Real.sinh t)
  have he : (Real.sinh ((t + x) / 2) * (1 / 2)) / (2 * Real.sinh t) =
      (1 / 4 : ℝ) * dirichletRightReal t x := by
    unfold dirichletRightReal
    ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletLeftReal
    (t x : ℝ) :
    HasDerivAt
      (dirichletLeftReal t)
      (-Real.cosh ((t - x) / 2) / (2 * Real.sinh t))
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t - y) / 2) (-1 / 2 : ℝ) x := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using
      ((hasDerivAt_const x t).sub (hasDerivAt_id x)).div_const 2
  have h := hinner.sinh.div_const (Real.sinh t)
  have he : Real.cosh ((t - x) / 2) * (-1 / 2) / Real.sinh t =
      -Real.cosh ((t - x) / 2) / (2 * Real.sinh t) := by ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletLeftReal_deriv
    (t x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        -Real.cosh ((t - y) / 2) / (2 * Real.sinh t))
      ((1 / 4 : ℝ) * dirichletLeftReal t x)
      x := by
  have hinner : HasDerivAt (fun y : ℝ => (t - y) / 2) (-1 / 2 : ℝ) x := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using
      ((hasDerivAt_const x t).sub (hasDerivAt_id x)).div_const 2
  have h := hinner.cosh.neg.div_const (2 * Real.sinh t)
  have he : (-(Real.sinh ((t - x) / 2) * (-1 / 2))) / (2 * Real.sinh t) =
      (1 / 4 : ℝ) * dirichletLeftReal t x := by
    unfold dirichletLeftReal
    ring
  rw [he] at h
  exact h

theorem hasDerivAt_dirichletRightBasis
    (t x : ℝ) :
    HasDerivAt
      (dirichletRightBasis t)
      ((Real.cosh ((t + x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ)
      x := by
  change HasDerivAt
    (fun y : ℝ => (dirichletRightReal t y : ℂ))
    ((Real.cosh ((t + x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) x
  exact (hasDerivAt_dirichletRightReal t x).ofReal_comp

theorem hasDerivAt_dirichletLeftBasis
    (t x : ℝ) :
    HasDerivAt
      (dirichletLeftBasis t)
      ((-Real.cosh ((t - x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ)
      x := by
  change HasDerivAt
    (fun y : ℝ => (dirichletLeftReal t y : ℂ))
    ((-Real.cosh ((t - x) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) x
  exact (hasDerivAt_dirichletLeftReal t x).ofReal_comp

theorem iteratedDeriv_two_dirichletRightBasis
    (t x : ℝ) :
    iteratedDeriv 2 (dirichletRightBasis t) x =
      (1 / 4 : ℂ) * dirichletRightBasis t x := by
  have h1 :
      deriv (dirichletRightBasis t) =
        fun y : ℝ =>
          ((Real.cosh ((t + y) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) := by
    funext y
    exact (hasDerivAt_dirichletRightBasis t y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h2 :=
    (hasDerivAt_dirichletRightReal_deriv t x).ofReal_comp
  simpa [dirichletRightBasis] using h2.deriv

theorem iteratedDeriv_two_dirichletLeftBasis
    (t x : ℝ) :
    iteratedDeriv 2 (dirichletLeftBasis t) x =
      (1 / 4 : ℂ) * dirichletLeftBasis t x := by
  have h1 :
      deriv (dirichletLeftBasis t) =
        fun y : ℝ =>
          ((-Real.cosh ((t - y) / 2) / (2 * Real.sinh t) : ℝ) : ℂ) := by
    funext y
    exact (hasDerivAt_dirichletLeftBasis t y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h2 :=
    (hasDerivAt_dirichletLeftReal_deriv t x).ofReal_comp
  simpa [dirichletLeftBasis] using h2.deriv

theorem problemOneL_dirichletRightBasis (t x : ℝ) :
    problemOneL (dirichletRightBasis t) x = 0 := by
  rw [problemOneL, iteratedDeriv_two_dirichletRightBasis]
  ring

theorem problemOneL_dirichletLeftBasis (t x : ℝ) :
    problemOneL (dirichletLeftBasis t) x = 0 := by
  rw [problemOneL, iteratedDeriv_two_dirichletLeftBasis]
  ring

theorem dirichletProblemOneColumn_pos
    (t : ℝ) (gamma : ℂ) (ht : t ≠ 0) :
    dirichletProblemOneColumn t gamma t = 0 := by
  simp [dirichletProblemOneColumn,
    dirichletRightBasis_pos t ht, dirichletLeftBasis_pos]

theorem dirichletProblemOneColumn_neg
    (t : ℝ) (gamma : ℂ) (ht : t ≠ 0) :
    dirichletProblemOneColumn t gamma (-t) = 0 := by
  simp [dirichletProblemOneColumn,
    dirichletRightBasis_neg, dirichletLeftBasis_neg t ht]

theorem contDiffAt_dirichletRightBasis
    (k : ℕ) (t x : ℝ) :
    ContDiffAt ℝ k (dirichletRightBasis t) x := by
  have hreal : ContDiffAt ℝ k (dirichletRightReal t) x := by
    unfold dirichletRightReal
    fun_prop
  have hcoe :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  change ContDiffAt ℝ k
    (Complex.ofRealCLM ∘ dirichletRightReal t) x
  exact hcoe

theorem contDiffAt_dirichletLeftBasis
    (k : ℕ) (t x : ℝ) :
    ContDiffAt ℝ k (dirichletLeftBasis t) x := by
  have hreal : ContDiffAt ℝ k (dirichletLeftReal t) x := by
    unfold dirichletLeftReal
    fun_prop
  have hcoe :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  change ContDiffAt ℝ k
    (Complex.ofRealCLM ∘ dirichletLeftReal t) x
  exact hcoe

theorem problemOneL_dirichletProblemOneColumn
    (t x : ℝ) (gamma : ℂ)
    (hden : problemOneGreenDenom gamma ≠ 0) :
    problemOneL (dirichletProblemOneColumn t gamma) x =
      realExpMode (problemOneFreq gamma) x := by
  let q := problemOneGreenQ gamma
  let f0 : ℝ → ℂ :=
    fun y => q * realExpMode (problemOneFreq gamma) y
  let fR : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) t) * dirichletRightBasis t y
  let fL : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) (-t)) * dirichletLeftBasis t y
  have hq :
      q * problemOneDenominator (problemOneFreq gamma) = 1 := by
    dsimp [q, problemOneGreenQ]
    rw [problemOneDenominator_problemOneFreq]
    exact inv_mul_cancel₀ hden
  have hf0 : ContDiffAt ℝ 2 f0 x := by
    simpa [f0] using
      contDiffAt_const_mul_realExpMode 2 q (problemOneFreq gamma) x
  have hfR : ContDiffAt ℝ 2 fR x := by
    exact (contDiff_const.contDiffAt.mul
      (contDiffAt_dirichletRightBasis 2 t x))
  have hfL : ContDiffAt ℝ 2 fL x := by
    exact (contDiff_const.contDiffAt.mul
      (contDiffAt_dirichletLeftBasis 2 t x))
  have hcol :
      dirichletProblemOneColumn t gamma = f0 + fR + fL := by
    funext y
    rfl
  rw [hcol]
  rw [problemOneL_add (f0 + fR) fL x (hf0.add hfR) hfL]
  rw [problemOneL_add f0 fR x hf0 hfR]
  have h0 :
      problemOneL f0 x =
        realExpMode (problemOneFreq gamma) x := by
    rw [show f0 =
      fun y => q * realExpMode (problemOneFreq gamma) y by rfl]
    rw [problemOneL_const_mul_realExpMode, hq, one_mul]
  have hR : problemOneL fR x = 0 := by
    rw [show fR =
      fun y => (-q * realExpMode (problemOneFreq gamma) t) *
        dirichletRightBasis t y by rfl]
    rw [problemOneL_const_mul, problemOneL_dirichletRightBasis, mul_zero]
  have hL : problemOneL fL x = 0 := by
    rw [show fL =
      fun y => (-q * realExpMode (problemOneFreq gamma) (-t)) *
        dirichletLeftBasis t y by rfl]
    rw [problemOneL_const_mul, problemOneL_dirichletLeftBasis, mul_zero]
  rw [h0, hR, hL, add_zero, add_zero]

theorem contDiff_dirichletProblemOneColumn
    (t : ℝ) (gamma : ℂ) :
    ContDiff ℝ 2 (dirichletProblemOneColumn t gamma) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let q := problemOneGreenQ gamma
  let f0 : ℝ → ℂ :=
    fun y => q * realExpMode (problemOneFreq gamma) y
  let fR : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) t) *
        dirichletRightBasis t y
  let fL : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) (-t)) *
        dirichletLeftBasis t y
  have hf0 : ContDiffAt ℝ 2 f0 x := by
    simpa [f0] using
      contDiffAt_const_mul_realExpMode 2 q (problemOneFreq gamma) x
  have hfR : ContDiffAt ℝ 2 fR x := by
    exact
      (contDiff_const.contDiffAt.mul
        (contDiffAt_dirichletRightBasis 2 t x))
  have hfL : ContDiffAt ℝ 2 fL x := by
    exact
      (contDiff_const.contDiffAt.mul
        (contDiffAt_dirichletLeftBasis 2 t x))
  have hcol :
      dirichletProblemOneColumn t gamma = f0 + fR + fL := by
    funext y
    rfl
  rw [hcol]
  exact (hf0.add hfR).add hfL

end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect
def dirichletTestAnalysis (t : ℝ) (γ : ℂ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in -t..t,
    star (iteratedDeriv 1 (dirichletProblemOneColumn t γ) x) * iteratedDeriv 1 g x +
      (1 / 4 : ℂ) * star (dirichletProblemOneColumn t γ x) * g x

theorem dirichletTestAnalysis_eq_source (t : ℝ) (_ht : 0 < t)
    (γ : ℂ) (hden : problemOneGreenDenom γ ≠ 0)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    dirichletTestAnalysis t γ g =
      ∫ x in -t..t, star (realExpMode (problemOneFreq γ) x) * g x := by
  let F := dirichletProblemOneColumn t γ
  let dF := iteratedDeriv 1 F
  let ddF := iteratedDeriv 2 F
  let dg := iteratedDeriv 1 g
  have hF : ContDiff ℝ 2 F := contDiff_dirichletProblemOneColumn t γ
  have hdF : Continuous dF := hF.continuous_iteratedDeriv 1 (by norm_num)
  have hddF : Continuous ddF := hF.continuous_iteratedDeriv 2 (by norm_num)
  have hgc : Continuous g := hg.1.1.continuous
  have hdg : Continuous dg := hg.1.1.continuous_iteratedDeriv 1 (by simp)
  have hgder : ∀ x, HasDerivAt g (dg x) x := by
    intro x
    simpa [dg, iteratedDeriv_one] using
      (hg.1.1.differentiable (by simp) x).hasDerivAt
  have hFder : ∀ x, HasDerivAt dF (ddF x) x := by
    intro x
    have h := (hF.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
    simpa [dF, ddF, iteratedDeriv_succ] using h
  have hb : g t = 0 ∧ g (-t) = 0 := by
    constructor <;> by_contra hn
    · have h := hg.2 (subset_tsupport g hn)
      exact (lt_irrefl t) h.2
    · have h := hg.2 (subset_tsupport g hn)
      exact (lt_irrefl (-t)) h.1
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -t) (b := t) (u := fun x => star (dF x)) (v := g)
    (u' := fun x => star (ddF x)) (v' := dg)
    hdF.star.continuousOn hgc.continuousOn
    (fun x _ => (hFder x).star) (fun x _ => hgder x)
    (hddF.star.intervalIntegrable (-t) t) (hdg.intervalIntegrable (-t) t)
  simp only [hb.1, hb.2, mul_zero, sub_zero, zero_sub] at hip
  have hmass : IntervalIntegrable (fun x => (1 / 4 : ℂ) * star (F x) * g x)
      volume (-t) t :=
    ((continuous_const.mul hF.continuous.star).mul hgc).intervalIntegrable _ _
  have hdd : IntervalIntegrable (fun x => star (ddF x) * g x) volume (-t) t :=
    (hddF.star.mul hgc).intervalIntegrable _ _
  have hgrad : IntervalIntegrable (fun x => star (dF x) * dg x) volume (-t) t :=
    (hdF.star.mul hdg).intervalIntegrable _ _
  have hsrc : ∀ x, star (realExpMode (problemOneFreq γ) x) * g x =
      -(star (ddF x) * g x) + (1 / 4 : ℂ) * star (F x) * g x := by
    intro x
    have h := (problemOneL_dirichletProblemOneColumn t x γ hden).symm
    change realExpMode (problemOneFreq γ) x = -ddF x + (1 / 4 : ℂ) * F x at h
    rw [h]
    simp
    ring
  unfold dirichletTestAnalysis
  change (∫ x in -t..t, star (dF x) * dg x + (1 / 4 : ℂ) * star (F x) * g x) = _
  rw [intervalIntegral.integral_add hgrad hmass, hip]
  rw [intervalIntegral.integral_congr (fun x _ => hsrc x)]
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using
    (intervalIntegral.integral_add hdd.neg hmass).symm

theorem reflected_ordinate_denominator_ne_zero (z : ℂ) (hz : IsCriticalZero z) :
    problemOneGreenDenom (-I * (mirror z - 1 / 2)) ≠ 0 := by
  have hfactor : problemOneGreenDenom (-I * (mirror z - 1 / 2)) =
      star z * (1 - star z) := by
    simp [problemOneGreenDenom, mirror, mul_pow, Complex.I_sq]
    ring
  rw [hfactor]
  apply mul_ne_zero
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [hz.2.1]
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [hz.2.2]

theorem dirichlet_source_pairing_eq_analysis (t : ℝ) (ht : 0 < t)
    (γ : ℂ) (g : ℝ → ℂ) (hg : IsTest g) :
    (∫ x in -t..t, star (dirichletProblemOneColumn t γ x) * problemOneL g x) =
      dirichletTestAnalysis t γ g := by
  let F := dirichletProblemOneColumn t γ
  let dF := iteratedDeriv 1 F
  let dg := iteratedDeriv 1 g
  let ddg := iteratedDeriv 2 g
  have hF := contDiff_dirichletProblemOneColumn t γ
  have hdF : Continuous dF := hF.continuous_iteratedDeriv 1 (by norm_num)
  have hdg : Continuous dg := hg.1.continuous_iteratedDeriv 1 (by simp)
  have hddg : Continuous ddg := hg.1.continuous_iteratedDeriv 2 (by norm_cast <;> simp)
  have hFder : ∀ x, HasDerivAt F (dF x) x := by
    intro x
    simpa [dF, iteratedDeriv_one] using (hF.differentiable (by norm_num) x).hasDerivAt
  have hgder : ∀ x, HasDerivAt dg (ddg x) x := by
    intro x
    simpa [dg, ddg, iteratedDeriv_succ] using
      (hg.1.differentiable_iteratedDeriv 1 (by simp) x).hasDerivAt
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -t) (b := t) (u := fun x => star (F x)) (v := dg)
    (u' := fun x => star (dF x)) (v' := ddg)
    hF.continuous.star.continuousOn hdg.continuousOn
    (fun x _ => (hFder x).star) (fun x _ => hgder x)
    (hdF.star.intervalIntegrable (-t) t) (hddg.intervalIntegrable (-t) t)
  have hb : F t = 0 ∧ F (-t) = 0 :=
    ⟨dirichletProblemOneColumn_pos t γ ht.ne', dirichletProblemOneColumn_neg t γ ht.ne'⟩
  simp only [hb.1, hb.2, star_zero, zero_mul, sub_zero, zero_sub] at hip
  have hmass : IntervalIntegrable (fun x => (1 / 4 : ℂ) * star (F x) * g x)
      volume (-t) t :=
    ((continuous_const.mul hF.continuous.star).mul hg.1.continuous).intervalIntegrable _ _
  have hdd : IntervalIntegrable (fun x => star (F x) * ddg x) volume (-t) t :=
    (hF.continuous.star.mul hddg).intervalIntegrable _ _
  have hgrad : IntervalIntegrable (fun x => star (dF x) * dg x) volume (-t) t :=
    (hdF.star.mul hdg).intervalIntegrable _ _
  have heq : ∀ x, star (F x) * problemOneL g x =
      -(star (F x) * ddg x) + (1 / 4 : ℂ) * star (F x) * g x := by
    intro x
    simp [problemOneL, ddg]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => heq x)]
  have hadd := intervalIntegral.integral_add hdd.neg hmass
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hadd
  rw [hadd, hip, neg_neg]
  exact (intervalIntegral.integral_add hgrad hmass).symm

theorem problemOneL_supported (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    SupportedTest t (problemOneL g) := by
  have hd : iteratedDeriv 2 g = deriv (deriv g) := by
    simp [iteratedDeriv_succ, iteratedDeriv_one]
  have hs : tsupport (iteratedDeriv 2 g) ⊆ tsupport g := by
    rw [hd]
    exact tsupport_deriv_subset.trans tsupport_deriv_subset
  have hcompact : HasCompactSupport (iteratedDeriv 2 g) := by
    rw [hd]
    exact hg.1.2.deriv.deriv
  have hts : tsupport (problemOneL g) ⊆ tsupport g := by
    apply closure_minimal ?_ (isClosed_tsupport g)
    intro x hx
    by_contra hn
    have h0 := image_eq_zero_of_notMem_tsupport hn
    have h2 := image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))
    exact hx (by simp [problemOneL, h0, h2])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hder : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 g) := by
      rw [hd]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg.1.1).2).2
    exact hder.neg.add (contDiff_const.mul hg.1.1)
  · exact hcompact.neg.add hg.1.2.mul_left
  · exact hts.trans hg.2

end WeilDefect.ConnesNative

namespace ConnesGreen






end ConnesGreen
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative








theorem actual_source_memLp (t : ℝ) (ρ : CriticalZeros) :
    MemLp (actualGreenSource ρ) 2 (windowMeasure t) := by
  apply continuous_window_memLp
  unfold actualGreenSource realExpMode
  fun_prop

theorem greenColumn_energyDomain (t : ℝ) (ρ : CriticalZeros) :
    EnergyDomain t (greenColumn t ρ) := by
  have hc : ContDiff ℝ 2 (greenColumn t ρ) :=
    contDiff_dirichletProblemOneColumn t (actualGreenOrdinate ρ)
  exact ⟨continuous_window_memLp _ _ hc.continuous,
    continuous_window_memLp _ _ (hc.continuous_iteratedDeriv 1 (by norm_num))⟩






theorem supported_L_memLp (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    MemLp (problemOneL g) 2 (windowMeasure t) := by
  apply continuous_window_memLp
  exact (problemOneL_supported t g hg).1.1.continuous

theorem supported_energy_mem (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    energyVector t g ∈ energySubspace t := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨g, hg⟩, rfl⟩

theorem supported_Green_product_integrable (t : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest t g) (ρ : CriticalZeros) :
    IntervalIntegrable (fun x => star (greenColumn t ρ x) * problemOneL g x)
      volume (-t) t := by
  have hc : Continuous (greenColumn t ρ) :=
    (contDiff_dirichletProblemOneColumn t (actualGreenOrdinate ρ)).continuous
  exact (hc.star.mul (problemOneL_supported t g hg).1.1.continuous).intervalIntegrable _ _

end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative







































































































end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

theorem windowL2_L (t : ℝ) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    windowL2 t (problemOneL g) = -windowL2 t (iteratedDeriv 2 g) +
      (1 / 4 : ℂ) • windowL2 t g := by
  have hf := continuous_window_memLp t _
    (hg.1.1.continuous_iteratedDeriv 2 (by norm_cast <;> simp))
  have hh := (supported_energyDomain t g hg).1
  change windowL2 t (-iteratedDeriv 2 g + (1 / 4 : ℂ) • g) = _
  simp only [windowL2, dif_pos hf, dif_pos hh,
    dif_pos (hf.neg.add (hh.const_smul (1 / 4 : ℂ))),
    MemLp.toLp_add, MemLp.toLp_neg, MemLp.toLp_const_smul]
  rfl

theorem sourceLoad_L_sub_energy_orthogonal (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    sourceLoad t (windowL2 t (problemOneL g)) - energyVector t g ∈ (energySubspace t)ᗮ := by
  let D := sourceLoad t (windowL2 t (problemOneL g)) - energyVector t g
  have hi : ∀ u : ℝ → ℂ, SupportedTest t u → ⟪energyVector t u, D⟫_ℂ = 0 := by
    intro u hu
    have hder : ContDiff ℝ 1 (iteratedDeriv 1 g) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp
        (hg.1.1.of_le (by norm_cast <;> simp)) |>.2
    have hip := derivativeProbe_inner_energy t ht (iteratedDeriv 1 g) u hder hu
    have hid : iteratedDeriv 1 (iteratedDeriv 1 g) = iteratedDeriv 2 g := by
      simp [iteratedDeriv_succ, iteratedDeriv_one]
    have hip' : ⟪windowL2 t (iteratedDeriv 1 g), windowL2 t (iteratedDeriv 1 u)⟫_ℂ +
        ⟪windowL2 t (iteratedDeriv 2 g), windowL2 t u⟫_ℂ = 0 := by
      simpa [derivativeProbe, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
        inner_smul_left, inner_smul_right, map_ofNat,
        iteratedDeriv_succ, iteratedDeriv_one] using hip
    have hc := congrArg (starRingEnd ℂ) hip'
    simp only [map_add, map_zero, inner_conj_symm] at hc
    have hex : ⟪energyVector t u, D⟫_ℂ =
        -(⟪windowL2 t (iteratedDeriv 1 u), windowL2 t (iteratedDeriv 1 g)⟫_ℂ +
          ⟪windowL2 t u, windowL2 t (iteratedDeriv 2 g)⟫_ℂ) := by
      simp [D, sourceLoad, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
        inner_sub_right, windowL2_L t g hg, inner_add_right, inner_neg_right,
        inner_smul_left, inner_smul_right, map_ofNat]
      ring
    rw [hex, hc, neg_zero]
  have hs : energySubspace t ≤ (ℂ ∙ D)ᗮ := by
    unfold energySubspace
    apply Submodule.topologicalClosure_minimal _ _ (ℂ ∙ D).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact hi u hu
  apply (energySubspace t).mem_orthogonal D |>.mpr
  intro u hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hu)

/-- The computed source embedding of Lg is exactly the original energy image
of g, in the same completed physical carrier. -/
theorem sourceEmbed_L (t : ℝ) (ht : 0 < t) (g : ℝ → ℂ) (hg : SupportedTest t g) :
    sourceEmbed t (problemOneL g) =
      (⟨energyVector t g, supported_energy_mem t g hg⟩ : Physical t) := by
  let e : Physical t := ⟨energyVector t g, supported_energy_mem t g hg⟩
  have hz := (energySubspace t).orthogonalProjectionOnto_eq_zero_iff.mpr
    (sourceLoad_L_sub_energy_orthogonal t ht g hg)
  change (energySubspace t).orthogonalProjectionOnto
    (sourceLoad t (windowL2 t (problemOneL g)) - (e : Ambient t)) = 0 at hz
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hz
  exact sub_eq_zero.mp hz

theorem source_pairing_eq_original_integral (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) (ρ : CriticalZeros) :
    ⟪sourceEmbed t (actualGreenSource ρ), sourceEmbed t (problemOneL g)⟫_ℂ =
      ∫ x in -t..t, star (greenColumn t ρ x) * problemOneL g x := by
  rw [sourceEmbed_L t ht g hg]
  change ⟪sourceLift t (windowL2 t (actualGreenSource ρ)),
    (⟨energyVector t g, supported_energy_mem t g hg⟩ : Physical t)⟫_ℂ = _
  rw [sourceLift_inner]
  have he : (energyVector t g) 1 = (1 / 2 : ℂ) • windowL2 t g := by
    simp [energyVector]
  rw [he, inner_smul_right]
  have hm : (2 : ℂ) * ((1 / 2 : ℂ) *
      ⟪windowL2 t (actualGreenSource ρ), windowL2 t g⟫_ℂ) =
      ⟪windowL2 t (actualGreenSource ρ), windowL2 t g⟫_ℂ := by ring
  rw [hm, windowL2_inner t _ _ (actual_source_memLp t ρ)
    (supported_energyDomain t g hg).1]
  unfold windowMeasure
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
  have hd : problemOneGreenDenom (actualGreenOrdinate ρ) ≠ 0 :=
    reflected_ordinate_denominator_ne_zero ρ.1 ρ.2
  rw [greenColumn, dirichlet_source_pairing_eq_analysis t ht _ g hg.1,
    dirichletTestAnalysis_eq_source t ht (actualGreenOrdinate ρ) hd g hg]
  rfl

/-- RG-3 closed independently of the remaining RG-2 column membership and
metric theorem. The source representative is exactly Lg. -/
theorem supported_source_pairing (t : ℝ) (ht : 0 < t) : TestPairing t := by
  intro g hg
  exact ⟨supported_energyDomain t g hg, supported_L_memLp t g hg,
    fun ρ => ⟨supported_Green_product_integrable t g hg ρ,
      source_pairing_eq_original_integral t ht g hg ρ⟩⟩

end ConnesGreen

theorem Sol_12_solution (t : ℝ) (ht : 0 < t) : ConnesGreen.TestPairing t :=
  ConnesGreen.supported_source_pairing t ht

end 
end

-- ----- statement stub ConnesGreen.supported_source_pairing -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical



end

-- ===== Solution of ConnesGreen.columnRealization_iff_membership =====
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology Interval ComplexConjugate
noncomputable section
namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology









































































































































































































































































































































































end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect






















































































































































end WeilDefect.ConnesNative

namespace ConnesGreen






end ConnesGreen
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative













































end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative







































































































end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative
































































































end ConnesGreen

namespace WeilDefect
noncomputable def problemOneDirichletEnergyComplex
    (t : ℝ) (gamma : ℂ) : ℂ :=
  ∫ x in -t..t,
    star (iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x) *
        iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x
      + (1 / 4 : ℂ) *
        star (dirichletProblemOneColumn t gamma x) *
        dirichletProblemOneColumn t gamma x


theorem problemOneDirichletEnergyComplex_eq_ofReal
    (t : ℝ) (gamma : ℂ) :
    problemOneDirichletEnergyComplex t gamma
      =
    (problemOneDirichletEnergy t gamma : ℂ) := by
  unfold problemOneDirichletEnergyComplex problemOneDirichletEnergy
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  have hstar (z : ℂ) :
      star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.star_def] using Complex.conj_mul' z
  change
    star (iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x) *
          iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x
        + (1 / 4 : ℂ) *
          star (dirichletProblemOneColumn t gamma x) *
          dirichletProblemOneColumn t gamma x
      =
    ((‖iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x‖ ^ 2
        + (1 / 4 : ℝ) *
          ‖dirichletProblemOneColumn t gamma x‖ ^ 2 : ℝ) : ℂ)
  rw [hstar (iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x)]
  rw [mul_assoc, hstar (dirichletProblemOneColumn t gamma x)]
  push_cast
  rfl


end WeilDefect

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative
theorem windowL2_L_of_contDiff (t : ℝ) (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g) :
    windowL2 t (problemOneL g) = -windowL2 t (iteratedDeriv 2 g) +
      (1 / 4 : ℂ) • windowL2 t g := by
  have hf := continuous_window_memLp t _
    (hg.continuous_iteratedDeriv 2 (by simp))
  have hh := continuous_window_memLp t g hg.continuous
  change windowL2 t (-iteratedDeriv 2 g + (1 / 4 : ℂ) • g) = _
  simp only [windowL2, dif_pos hf, dif_pos hh,
    dif_pos (hf.neg.add (hh.const_smul (1 / 4 : ℂ))),
    MemLp.toLp_add, MemLp.toLp_neg, MemLp.toLp_const_smul]
  rfl

theorem sourceLoad_L_sub_energy_orthogonal_of_contDiff (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g) :
    sourceLoad t (windowL2 t (problemOneL g)) - energyVector t g ∈ (energySubspace t)ᗮ := by
  let D := sourceLoad t (windowL2 t (problemOneL g)) - energyVector t g
  have hi : ∀ u : ℝ → ℂ, SupportedTest t u → ⟪energyVector t u, D⟫_ℂ = 0 := by
    intro u hu
    have hder : ContDiff ℝ 1 (iteratedDeriv 1 g) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp
        hg |>.2
    have hip := derivativeProbe_inner_energy t ht (iteratedDeriv 1 g) u hder hu
    have hid : iteratedDeriv 1 (iteratedDeriv 1 g) = iteratedDeriv 2 g := by
      simp [iteratedDeriv_succ, iteratedDeriv_one]
    have hip' : ⟪windowL2 t (iteratedDeriv 1 g), windowL2 t (iteratedDeriv 1 u)⟫_ℂ +
        ⟪windowL2 t (iteratedDeriv 2 g), windowL2 t u⟫_ℂ = 0 := by
      simpa [derivativeProbe, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
        inner_smul_left, inner_smul_right, map_ofNat,
        iteratedDeriv_succ, iteratedDeriv_one] using hip
    have hc := congrArg (starRingEnd ℂ) hip'
    simp only [map_add, map_zero, inner_conj_symm] at hc
    have hex : ⟪energyVector t u, D⟫_ℂ =
        -(⟪windowL2 t (iteratedDeriv 1 u), windowL2 t (iteratedDeriv 1 g)⟫_ℂ +
          ⟪windowL2 t u, windowL2 t (iteratedDeriv 2 g)⟫_ℂ) := by
      simp [D, sourceLoad, energyVector, PiLp.inner_apply, Fin.sum_univ_two,
        inner_sub_right, windowL2_L_of_contDiff t g hg, inner_add_right, inner_neg_right,
        inner_smul_left, inner_smul_right, map_ofNat]
      ring
    rw [hex, hc, neg_zero]
  have hs : energySubspace t ≤ (ℂ ∙ D)ᗮ := by
    unfold energySubspace
    apply Submodule.topologicalClosure_minimal _ _ (ℂ ∙ D).isClosed_orthogonal
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact hi u hu
  apply (energySubspace t).mem_orthogonal D |>.mpr
  intro u hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hu)


theorem greenColumn_L (t : ℝ) (ρ : CriticalZeros) :
    problemOneL (greenColumn t ρ) = actualGreenSource ρ := by
  funext x
  exact problemOneL_dirichletProblemOneColumn t x _
    (reflected_ordinate_denominator_ne_zero ρ.1 ρ.2)

theorem greenColumn_weak_equation (t : ℝ) (ht : 0 < t) (ρ : CriticalZeros) :
    sourceLoad t (windowL2 t (actualGreenSource ρ)) - energyVector t (greenColumn t ρ)
      ∈ (energySubspace t)ᗮ := by
  rw [← greenColumn_L t ρ]
  exact sourceLoad_L_sub_energy_orthogonal_of_contDiff t ht _
    (contDiff_dirichletProblemOneColumn t (actualGreenOrdinate ρ))

theorem greenColumn_energy_inner (t : ℝ) (ht : 0 < t) (ρ : CriticalZeros) :
    ⟪energyVector t (greenColumn t ρ), energyVector t (greenColumn t ρ)⟫_ℂ =
      (problemOneDirichletEnergy t (actualGreenOrdinate ρ) : ℂ) := by
  let F := greenColumn t ρ
  have hc : ContDiff ℝ 2 F := contDiff_dirichletProblemOneColumn t _
  have hfd := hc.continuous_iteratedDeriv 1 (by norm_num)
  have hf := (greenColumn_energyDomain t ρ).1
  have hdf := (greenColumn_energyDomain t ρ).2
  have hi1 : Integrable (fun x => star (iteratedDeriv 1 F x) * iteratedDeriv 1 F x)
      (windowMeasure t) := (hfd.star.mul hfd).integrableOn_Icc
  have hi2 : Integrable (fun x => star (F x) * F x) (windowMeasure t) :=
    (hc.continuous.star.mul hc.continuous).integrableOn_Icc
  have he : ⟪energyVector t F, energyVector t F⟫_ℂ =
      ⟪windowL2 t (iteratedDeriv 1 F), windowL2 t (iteratedDeriv 1 F)⟫_ℂ +
      (1 / 4 : ℂ) * ⟪windowL2 t F, windowL2 t F⟫_ℂ := by
    simp only [energyVector, PiLp.inner_apply, Fin.sum_univ_two,
      ite_true, (by decide : (1 : Fin 2) ≠ 0), ite_false,
      inner_smul_left, inner_smul_right, map_div₀, map_one, map_ofNat]
    ring
  rw [he, windowL2_inner t _ _ hdf hdf, windowL2_inner t _ _ hf hf,
    ← integral_const_mul, ← integral_add hi1 (hi2.const_mul (1 / 4 : ℂ))]
  rw [← problemOneDirichletEnergyComplex_eq_ofReal]
  unfold windowMeasure problemOneDirichletEnergyComplex
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -t ≤ t)]
  congr 1
  ext x
  dsimp [F, greenColumn]
  ring

theorem greenColumn_energy_norm (t : ℝ) (ht : 0 < t) (ρ : CriticalZeros) :
    ‖energyVector t (greenColumn t ρ)‖ ^ 2 =
      problemOneDirichletEnergy t (actualGreenOrdinate ρ) := by
  have h := congrArg Complex.re (greenColumn_energy_inner t ht ρ)
  change RCLike.re ⟪energyVector t (greenColumn t ρ), energyVector t (greenColumn t ρ)⟫_ℂ =
    problemOneDirichletEnergy t (actualGreenOrdinate ρ) at h
  rw [← @norm_sq_eq_re_inner ℂ _ _ _] at h
  exact h

theorem greenColumn_projection_iff_membership (t : ℝ) (ht : 0 < t)
    (ρ : CriticalZeros) :
    (sourceEmbed t (actualGreenSource ρ) : Ambient t) = energyVector t (greenColumn t ρ) ↔
      energyVector t (greenColumn t ρ) ∈ energySubspace t := by
  constructor
  · intro h
    rw [← h]
    exact (sourceEmbed t (actualGreenSource ρ)).2
  · intro hm
    let e : Physical t := ⟨energyVector t (greenColumn t ρ), hm⟩
    have hz := (energySubspace t).orthogonalProjectionOnto_eq_zero_iff.mpr
      (greenColumn_weak_equation t ht ρ)
    change (energySubspace t).orthogonalProjectionOnto
      (sourceLoad t (windowL2 t (actualGreenSource ρ)) - (e : Ambient t)) = 0 at hz
    rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hz
    exact congrArg (fun x : Physical t => (x : Ambient t)) (sub_eq_zero.mp hz)

theorem columnRealization_iff_membership (t : ℝ) (ht : 0 < t) :
    ColumnRealization t ↔
      ∀ ρ : CriticalZeros, energyVector t (greenColumn t ρ) ∈ energySubspace t := by
  constructor
  · intro hc ρ
    exact (hc ρ).2.2.1
  · intro hm ρ
    have hp := (greenColumn_projection_iff_membership t ht ρ).mpr (hm ρ)
    refine ⟨actual_source_memLp t ρ, greenColumn_energyDomain t ρ, hm ρ, hp, ?_⟩
    change ‖(sourceEmbed t (actualGreenSource ρ) : Ambient t)‖ ^ 2 = _
    rw [hp]
    exact greenColumn_energy_norm t ht ρ


end ConnesGreen

theorem Sol_13_solution (t : ℝ) (ht : 0 < t) :
    ConnesGreen.ColumnRealization t ↔
      ∀ ρ : ConnesRZFrontier.CriticalZeros,
        ConnesGreen.energyVector t (ConnesGreen.greenColumn t ρ) ∈ ConnesGreen.energySubspace t :=
  ConnesGreen.columnRealization_iff_membership t ht

end 
end

-- ----- statement stub ConnesGreen.columnRealization_iff_membership -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical


end

-- ===== Solution of ConnesGreen.actual_column_energy_membership =====
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology Interval ComplexConjugate
noncomputable section
namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology









































































































































































































































































































































































end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect






















































































































































end WeilDefect.ConnesNative

namespace ConnesGreen






end ConnesGreen
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative













































end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative







































































































end ConnesGreen

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative
































































































end ConnesGreen

namespace WeilDefect






































end WeilDefect

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative






































































































































end ConnesGreen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set Filter ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology
noncomputable section
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

def windowCutoff (t ε x : ℝ) : ℝ :=
  Real.smoothTransition ((t - x) / ε - 1) * Real.smoothTransition ((t + x) / ε - 1)

def cutoffColumn (t ε : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ := windowCutoff t ε x • F x

theorem windowCutoff_smooth (t ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (windowCutoff t ε) := by
  unfold windowCutoff
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const ε |>.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.add contDiff_id).div_const ε |>.sub contDiff_const))

theorem windowCutoff_bounds (t ε x : ℝ) : 0 ≤ windowCutoff t ε x ∧ windowCutoff t ε x ≤ 1 := by
  unfold windowCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem windowCutoff_zero_right (t ε x : ℝ) (hε : 0 < ε) (hx : t - ε ≤ x) :
    windowCutoff t ε x = 0 := by
  unfold windowCutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  · simp
  · have h : (t - x) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    linarith

theorem windowCutoff_zero_left (t ε x : ℝ) (hε : 0 < ε) (hx : x ≤ -t + ε) :
    windowCutoff t ε x = 0 := by
  unfold windowCutoff
  rw [Real.smoothTransition.zero_of_nonpos (x := (t + x) / ε - 1)]
  · simp
  · have h : (t + x) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    linarith

theorem windowCutoff_one (t ε x : ℝ) (hε : 0 < ε)
    (hl : -t + 2 * ε ≤ x) (hr : x ≤ t - 2 * ε) : windowCutoff t ε x = 1 := by
  unfold windowCutoff
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le]
  · simp
  · have : 2 ≤ (t + x) / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith
  · have : 2 ≤ (t - x) / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith

theorem cutoffColumn_tsupport (t ε : ℝ) (hε : 0 < ε) (F : ℝ → ℂ) :
    tsupport (cutoffColumn t ε F) ⊆ Icc (-t + ε) (t - ε) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra hn
    have hz := windowCutoff_zero_left t ε x hε (le_of_not_ge hn)
    exact hx (by simp [cutoffColumn, hz])
  · by_contra hn
    have hz := windowCutoff_zero_right t ε x hε (le_of_not_ge hn)
    exact hx (by simp [cutoffColumn, hz])

theorem cutoffColumn_supported (t ε : ℝ) (hε : 0 < ε) (F : ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : SupportedTest t (cutoffColumn t ε F) := by
  refine ⟨⟨(windowCutoff_smooth t ε).smul hF, ?_⟩, ?_⟩
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (cutoffColumn_tsupport t ε hε F)
  · intro x hx
    have hh := cutoffColumn_tsupport t ε hε F hx
    constructor <;> linarith [hh.1, hh.2]

theorem cutoffColumn_hasDerivAt (t ε : ℝ) (F : ℝ → ℂ)
    (hF : Differentiable ℝ F) (x : ℝ) :
    HasDerivAt (cutoffColumn t ε F)
      (deriv (windowCutoff t ε) x • F x + windowCutoff t ε x • deriv F x) x := by
  change HasDerivAt (fun y => windowCutoff t ε y • F y) _ x
  convert ((windowCutoff_smooth t ε).differentiable (by simp) x).hasDerivAt.smul
    (hF x).hasDerivAt using 1 <;> first | rfl | exact add_comm _ _

theorem transition_deriv_zero_left (x : ℝ) (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  simpa using he.deriv_eq

theorem transition_deriv_zero_right (x : ℝ) (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  simpa using he.deriv_eq

theorem transition_deriv_bounded : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ A := by
  have hd : Continuous (deriv Real.smoothTransition) := by
    simpa only [iteratedDeriv_one] using
      (Real.smoothTransition.contDiff (n := 2)).continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hd.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun x => ?_⟩
  by_cases hl : x < 0
  · rw [transition_deriv_zero_left x hl, abs_zero]
    exact le_max_right _ _
  by_cases hr : 1 < x
  · rw [transition_deriv_zero_right x hr, abs_zero]
    exact le_max_right _ _
  exact (hA x ⟨le_of_not_gt hl, le_of_not_gt hr⟩).trans (le_max_left _ _)

theorem windowCutoff_hasDerivAt (t ε x : ℝ) :
    HasDerivAt (windowCutoff t ε)
      (deriv Real.smoothTransition ((t - x) / ε - 1) * (-1 / ε) *
          Real.smoothTransition ((t + x) / ε - 1) +
       Real.smoothTransition ((t - x) / ε - 1) *
          (deriv Real.smoothTransition ((t + x) / ε - 1) * (1 / ε))) x := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  change HasDerivAt (fun y => Real.smoothTransition ((t - y) / ε - 1) *
    Real.smoothTransition ((t + y) / ε - 1)) _ x
  convert ((hd _).hasDerivAt.comp x
    (((hasDerivAt_id x).const_sub t).div_const ε |>.sub_const 1)).mul
    ((hd _).hasDerivAt.comp x
      (((hasDerivAt_id x).const_add t).div_const ε |>.sub_const 1)) using 1 <;>
    first | rfl | ring

theorem windowCutoff_deriv_zero (t ε x : ℝ) (hε : 0 < ε)
    (hl : -t + 2 * ε < x) (hr : x < t - 2 * ε) : deriv (windowCutoff t ε) x = 0 := by
  rw [(windowCutoff_hasDerivAt t ε x).deriv]
  have hl' : 1 < (t + x) / ε - 1 := by
    have : 2 < (t + x) / ε := (lt_div_iff₀ hε).mpr (by linarith)
    linarith
  have hr' : 1 < (t - x) / ε - 1 := by
    have : 2 < (t - x) / ε := (lt_div_iff₀ hε).mpr (by linarith)
    linarith
  rw [transition_deriv_zero_right _ hl', transition_deriv_zero_right _ hr']
  ring

theorem greenColumn_smooth (t : ℝ) (ρ : CriticalZeros) :
    ContDiff ℝ (⊤ : ℕ∞) (greenColumn t ρ) := by
  apply contDiff_infty.mpr
  intro n
  change ContDiff ℝ n (dirichletProblemOneColumn t (actualGreenOrdinate ρ))
  let gamma := actualGreenOrdinate ρ
  rw [contDiff_iff_contDiffAt]
  intro x
  let q := problemOneGreenQ gamma
  let f0 : ℝ → ℂ :=
    fun y => q * realExpMode (problemOneFreq gamma) y
  let fR : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) t) *
        dirichletRightBasis t y
  let fL : ℝ → ℂ :=
    fun y =>
      (-q * realExpMode (problemOneFreq gamma) (-t)) *
        dirichletLeftBasis t y
  have hf0 : ContDiffAt ℝ n f0 x := by
    simpa [f0] using
      contDiffAt_const_mul_realExpMode n q (problemOneFreq gamma) x
  have hfR : ContDiffAt ℝ n fR x := by
    exact
      (contDiff_const.contDiffAt.mul
        (contDiffAt_dirichletRightBasis n t x))
  have hfL : ContDiffAt ℝ n fL x := by
    exact
      (contDiff_const.contDiffAt.mul
        (contDiffAt_dirichletLeftBasis n t x))
  have hcol :
      dirichletProblemOneColumn t gamma = f0 + fR + fL := by
    funext y
    rfl
  rw [hcol]
  exact (hf0.add hfR).add hfL


theorem endpoint_norm_bounds (t M : ℝ) (ht : 0 < t) (F : ℝ → ℂ)
    (hF : Differentiable ℝ F) (hM : ∀ x ∈ Icc (-t) t, ‖deriv F x‖ ≤ M)
    (hl : F (-t) = 0) (hr : F t = 0) (x : ℝ) (hx : x ∈ Icc (-t) t) :
    ‖F x‖ ≤ M * (t - x) ∧ ‖F x‖ ≤ M * (t + x) := by
  have hp := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hF y) hM (convex_Icc (-t) t)
    (right_mem_Icc.mpr (by linarith : -t ≤ t)) hx
  have hn := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hF y) hM (convex_Icc (-t) t)
    (left_mem_Icc.mpr (by linarith : -t ≤ t)) hx
  constructor
  · simpa [hr, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2)] using hp
  · simpa [hl, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : 0 ≤ t + x), add_comm] using hn

theorem transition_scaled_product_bound (A M ε s : ℝ) (a : ℂ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hε : 0 < ε)
    (hD : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ A)
    (ha : ‖a‖ ≤ M * s) :
    |deriv Real.smoothTransition (s / ε - 1) / ε| * ‖a‖ ≤ 2 * A * M := by
  by_cases hh : 1 < s / ε - 1
  · rw [transition_deriv_zero_right _ hh]
    simp only [zero_div, abs_zero, zero_mul]
    positivity
  · have hdist : s ≤ 2 * ε := by
      have : s / ε ≤ 2 := by linarith [le_of_not_gt hh]
      exact (div_le_iff₀ hε).mp this
    have hn : ‖a‖ / ε ≤ 2 * M := by
      apply (div_le_iff₀ hε).mpr
      exact ha.trans (by nlinarith [mul_le_mul_of_nonneg_left hdist hM])
    calc
      _ = |deriv Real.smoothTransition (s / ε - 1)| * (‖a‖ / ε) := by
        rw [abs_div, abs_of_pos hε]
        ring
      _ ≤ A * (2 * M) := mul_le_mul (hD _) hn (by positivity) hA
      _ = _ := by ring

theorem cutoff_derivative_boundary_bound (t ε A M : ℝ) (ht : 0 < t) (hε : 0 < ε)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ A)
    (F : ℝ → ℂ) (hF : Differentiable ℝ F)
    (hMF : ∀ x ∈ Icc (-t) t, ‖deriv F x‖ ≤ M) (hl : F (-t) = 0) (hr : F t = 0)
    (x : ℝ) (hx : x ∈ Icc (-t) t) :
    ‖deriv (windowCutoff t ε) x • F x‖ ≤ 4 * A * M := by
  have hb := endpoint_norm_bounds t M ht F hF hMF hl hr x hx
  have h1 := transition_scaled_product_bound A M ε (t - x) (F x) hA hM hε hD hb.1
  have h2 := transition_scaled_product_bound A M ε (t + x) (F x) hA hM hε hD hb.2
  let a := deriv Real.smoothTransition ((t - x) / ε - 1) * (-1 / ε)
  let b := Real.smoothTransition ((t + x) / ε - 1)
  let c := Real.smoothTransition ((t - x) / ε - 1)
  let d := deriv Real.smoothTransition ((t + x) / ε - 1) * (1 / ε)
  have ha : |a| * ‖F x‖ ≤ 2 * A * M := by simpa [a, div_eq_mul_inv] using h1
  have hd : |d| * ‖F x‖ ≤ 2 * A * M := by simpa [d, div_eq_mul_inv] using h2
  have hab : |a * b| * ‖F x‖ ≤ 2 * A * M := by
    calc
      _ = |b| * (|a| * ‖F x‖) := by rw [abs_mul]; ring
      _ ≤ 1 * (2 * A * M) := mul_le_mul
        (by simpa [b, abs_of_nonneg (Real.smoothTransition.nonneg _)] using Real.smoothTransition.le_one ((t + x) / ε - 1))
        ha (by positivity) (by norm_num)
      _ = _ := one_mul _
  have hcd : |c * d| * ‖F x‖ ≤ 2 * A * M := by
    calc
      _ = |c| * (|d| * ‖F x‖) := by rw [abs_mul]; ring
      _ ≤ 1 * (2 * A * M) := mul_le_mul
        (by simpa [c, abs_of_nonneg (Real.smoothTransition.nonneg _)] using Real.smoothTransition.le_one ((t - x) / ε - 1))
        hd (by positivity) (by norm_num)
      _ = _ := one_mul _
  rw [norm_smul, Real.norm_eq_abs, (windowCutoff_hasDerivAt t ε x).deriv]
  change |a * b + c * d| * ‖F x‖ ≤ _
  have hh := mul_le_mul_of_nonneg_right (abs_add_le (a * b) (c * d)) (norm_nonneg (F x))
  nlinarith

end ConnesGreen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set Filter ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology
noncomputable section
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

def cutoffScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n := by unfold cutoffScale; positivity

theorem cutoffScale_tendsto : Tendsto cutoffScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cutoff_eventually_identity (t x : ℝ) (hx : x ∈ Ioo (-t) t) :
    ∀ᶠ n : ℕ in atTop,
      windowCutoff t (cutoffScale n) x = 1 ∧ deriv (windowCutoff t (cutoffScale n)) x = 0 := by
  have hl : ∀ᶠ n in atTop, cutoffScale n < (t + x) / 2 :=
    cutoffScale_tendsto.eventually (gt_mem_nhds (by linarith [hx.1] : 0 < (t + x) / 2))
  have hr : ∀ᶠ n in atTop, cutoffScale n < (t - x) / 2 :=
    cutoffScale_tendsto.eventually (gt_mem_nhds (by linarith [hx.2] : 0 < (t - x) / 2))
  filter_upwards [hl, hr] with n hn hm
  exact ⟨windowCutoff_one t _ x (cutoffScale_pos n) (by linarith) (by linarith),
    windowCutoff_deriv_zero t _ x (cutoffScale_pos n) (by linarith) (by linarith)⟩

theorem window_ae_interior (t : ℝ) : ∀ᵐ x ∂windowMeasure t, x ∈ Ioo (-t) t := by
  unfold windowMeasure
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [volume.ae_ne (-t), volume.ae_ne t] with x hl hr hx
  exact ⟨lt_of_le_of_ne hx.1 hl.symm, lt_of_le_of_ne hx.2 hr⟩

theorem windowL2_sub (t : ℝ) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    windowL2 t (fun x => f x - g x) = windowL2 t f - windowL2 t g := by
  have hfl := continuous_window_memLp t f hf
  have hgl := continuous_window_memLp t g hg
  have hsg : MemLp (fun x => f x - g x) 2 (windowMeasure t) := hfl.sub hgl
  simp only [windowL2, dif_pos hfl, dif_pos hgl, dif_pos hsg]
  exact MemLp.toLp_sub hfl hgl

theorem windowL2_norm_sq (t : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    ‖windowL2 t f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂windowMeasure t := by
  rw [@norm_sq_eq_re_inner ℂ]
  change (⟪windowL2 t f, windowL2 t f⟫_ℂ).re = _
  rw [windowL2_inner t f f (continuous_window_memLp t f hf) (continuous_window_memLp t f hf)]
  have he : (∫ x, star (f x) * f x ∂windowMeasure t) =
      ((∫ x, ‖f x‖ ^ 2 ∂windowMeasure t : ℝ) : ℂ) := by
    trans ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂windowMeasure t
    · apply integral_congr_ae
      exact Eventually.of_forall (fun x => by simpa [RCLike.star_def] using Complex.conj_mul' (f x))
    · exact integral_complex_ofReal
  rw [he]
  rfl

/-- Dominated convergence in the original restricted-window L2 class. -/
theorem windowL2_tendsto_of_dominated (t B : ℝ) (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hb : ∀ n x, x ∈ Icc (-t) t → ‖f n x - g x‖ ≤ B)
    (hl : ∀ x ∈ Ioo (-t) t, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => windowL2 t (f n)) atTop (𝓝 (windowL2 t g)) := by
  have hi := tendsto_integral_of_dominated_convergence (μ := windowMeasure t)
    (F := fun n x => ‖f n x - g x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => B ^ 2)
    (fun n => ((hf n).sub hg).norm.pow 2 |>.aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) (by
      filter_upwards [window_ae_interior t] with x hx
      have hc : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
      simpa using ((hl x hx).sub hc).norm.pow 2)
  · have hs : Tendsto (fun n => ‖windowL2 t (f n) - windowL2 t g‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun n => ‖windowL2 t (f n) - windowL2 t g‖ ^ 2) =
          (fun n => ∫ x, ‖f n x - g x‖ ^ 2 ∂windowMeasure t) := by
        ext n
        rw [← windowL2_sub t _ _ (hf n) hg]
        exact windowL2_norm_sq t (fun x => f n x - g x) ((hf n).sub hg)
      rw [heq]
      simpa only [integral_zero] using hi
    have hn := hs.sqrt
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hn
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb n x hx) 2

theorem cutoffColumn_norm_le (t ε : ℝ) (F : ℝ → ℂ) (x : ℝ) :
    ‖cutoffColumn t ε F x‖ ≤ ‖F x‖ := by
  rw [cutoffColumn, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (windowCutoff_bounds t ε x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (windowCutoff_bounds t ε x).2

/-- Original smooth endpoint-zero columns are limits of original strictly
supported tests in both energy coordinates. -/
theorem smooth_dirichlet_energy_mem (t : ℝ) (ht : 0 < t) (F : ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hl : F (-t) = 0) (hr : F t = 0) :
    energyVector t F ∈ energySubspace t := by
  have hdiff := hF.differentiable (by simp)
  have hdcont : Continuous (deriv F) := by
    simpa only [iteratedDeriv_one] using hF.continuous_iteratedDeriv 1 (by simp)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-t) t) hdcont.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMF : ∀ x ∈ Icc (-t) t, ‖deriv F x‖ ≤ M :=
    fun x hx => (hM₀ x hx).trans (le_max_left _ _)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-t) t) hF.continuous.continuousOn
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCF : ∀ x ∈ Icc (-t) t, ‖F x‖ ≤ C :=
    fun x hx => (hC₀ x hx).trans (le_max_left _ _)
  obtain ⟨A, hA, hDA⟩ := transition_deriv_bounded
  let fn := fun n => cutoffColumn t (cutoffScale n) F
  have hfn : ∀ n, SupportedTest t (fn n) :=
    fun n => cutoffColumn_supported t _ (cutoffScale_pos n) F hF
  have hfun : Tendsto (fun n => windowL2 t (fn n)) atTop (𝓝 (windowL2 t F)) := by
    apply windowL2_tendsto_of_dominated t (2 * C) fn F (fun n => (hfn n).1.1.continuous)
      hF.continuous
    · intro n x hx
      exact (norm_sub_le _ _).trans (by
        have hh := (cutoffColumn_norm_le t (cutoffScale n) F x).trans (hCF x hx)
        linarith [hCF x hx])
    · intro x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventually_identity t x hx] with n hn
      simp only [fn, cutoffColumn, hn.1, one_smul]
  have hderiv : Tendsto (fun n => windowL2 t (deriv (fn n))) atTop
      (𝓝 (windowL2 t (deriv F))) := by
    apply windowL2_tendsto_of_dominated t (4 * A * M + 2 * M) (fun n => deriv (fn n))
      (deriv F) (fun n => by
        simpa only [iteratedDeriv_one] using (hfn n).1.1.continuous_iteratedDeriv 1 (by simp)) hdcont
    · intro n x hx
      rw [(cutoffColumn_hasDerivAt t (cutoffScale n) F hdiff x).deriv]
      have hb := cutoff_derivative_boundary_bound t (cutoffScale n) A M ht
        (cutoffScale_pos n) hA hM hDA F hdiff hMF hl hr x hx
      have hc : ‖windowCutoff t (cutoffScale n) x • deriv F x‖ ≤ M :=
        (cutoffColumn_norm_le t (cutoffScale n) (deriv F) x).trans (hMF x hx)
      calc
        _ ≤ ‖deriv (windowCutoff t (cutoffScale n)) x • F x +
            windowCutoff t (cutoffScale n) x • deriv F x‖ + ‖deriv F x‖ := norm_sub_le _ _
        _ ≤ ‖deriv (windowCutoff t (cutoffScale n)) x • F x‖ +
            ‖windowCutoff t (cutoffScale n) x • deriv F x‖ + ‖deriv F x‖ :=
          by
            have ha := norm_add_le (deriv (windowCutoff t (cutoffScale n)) x • F x)
              (windowCutoff t (cutoffScale n) x • deriv F x)
            linarith
        _ ≤ _ := by linarith [hMF x hx]
    · intro x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventually_identity t x hx] with n hn
      rw [(cutoffColumn_hasDerivAt t (cutoffScale n) F hdiff x).deriv, hn.1, hn.2]
      simp
  have he : Tendsto (fun n => energyVector t (fn n)) atTop (𝓝 (energyVector t F)) := by
    have hp : Tendsto
        (fun n => fun i : Fin 2 => if i = 0 then windowL2 t (deriv (fn n)) else
          (1 / 2 : ℂ) • windowL2 t (fn n)) atTop
        (𝓝 (fun i : Fin 2 => if i = 0 then windowL2 t (deriv F) else
          (1 / 2 : ℂ) • windowL2 t F)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · simpa using hderiv
      · simpa using tendsto_const_nhds.smul hfun
    simpa only [Function.comp_def, energyVector, iteratedDeriv_one] using
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => WindowL2 t)).continuousAt.tendsto.comp hp
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto he
    (Eventually.of_forall (fun n => supported_energy_mem t (fn n) (hfn n)))

theorem actual_column_energy_membership (t : ℝ) (ht : 0 < t) :
    ∀ ρ : CriticalZeros, energyVector t (greenColumn t ρ) ∈ energySubspace t := by
  intro ρ
  exact smooth_dirichlet_energy_mem t ht _ (greenColumn_smooth t ρ)
    (dirichletProblemOneColumn_neg t _ ht.ne') (dirichletProblemOneColumn_pos t _ ht.ne')


end ConnesGreen

theorem Sol_14_solution (t : ℝ) (ht : 0 < t) :
    ∀ ρ : ConnesRZFrontier.CriticalZeros,
      ConnesGreen.energyVector t (ConnesGreen.greenColumn t ρ) ∈ ConnesGreen.energySubspace t :=
  ConnesGreen.actual_column_energy_membership t ht

end 
end 
end 
end

-- ----- statement stub ConnesGreen.actual_column_energy_membership -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical


end

-- ===== Solution of ConnesGreen.actual_column_realization =====
section
set_option autoImplicit false

theorem Sol_15_solution (t : ℝ) (ht : 0 < t) : ConnesGreen.ColumnRealization t :=
  (ConnesGreen.columnRealization_iff_membership t ht).mpr
    (ConnesGreen.actual_column_energy_membership t ht)

end

-- ----- statement stub ConnesGreen.actual_column_realization -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.actual_column_realization (t : ℝ) (ht : 0 < t) : ConnesGreen.ColumnRealization t := by port_exact_reverting @Sol_15_solution

end

-- ===== Definitions.Def_Zeta23_LinAlg_PosIndex =====
section Def_16

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were written first as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper, by the
paper's authors, and are incorporated here unchanged; they have no upstream outside this project (see README
§ Provenance and attribution).
-/

/-!
# Positive index of a Hermitian matrix

For a Hermitian matrix `A` over `𝕜 = ℝ` or `ℂ`, the *positive index*
`n₊(A)` is the number of strictly positive eigenvalues. By Sylvester's law
of inertia this equals the maximal dimension of a subspace on which the
Hermitian form `x ↦ xᴴ A x` is positive definite.

This file defines `posIndex` via the eigenvalue count, together with the
real-valued trace `rtrace` and squared Frobenius norm `frobSq` needed for
the rank–trace inequality (paper §3, `lem:ranktrace`).
-/

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive index `n₊(A)` of a Hermitian matrix: the number of strictly
positive eigenvalues. Equivalently (Sylvester's law of inertia), the maximal
dimension of a subspace on which the form `x ↦ xᴴAx` is positive definite. -/
def posIndex {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ :=
  #{i | 0 < hA.eigenvalues i}





/-- Real part of the trace. For a Hermitian matrix this is the full trace,
since the trace of a Hermitian matrix is real. -/
def rtrace (A : Matrix n n 𝕜) : ℝ := RCLike.re A.trace

/-- Squared Frobenius norm, `‖A‖_F² = Re tr(AᴴA) = ∑ᵢⱼ |Aᵢⱼ|²`. -/
def frobSq (A : Matrix n n 𝕜) : ℝ := RCLike.re (Aᴴ * A).trace


section Reindex

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

/-- The canonical equivalence `Fin (card n) ≃ n` under which
`eigenvalues (e k) = eigenvalues₀ k`. -/
def eigEquiv : Fin (Fintype.card n) ≃ n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)




end Reindex


end RHLinalg

end 
end Def_16

-- ===== Definitions.Def_Zeta23_LinAlg_HermitianPosPart =====
section Def_17

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were written first as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper, by the
paper's authors, and are incorporated here unchanged; they have no upstream outside this project (see README
§ Provenance and attribution).
-/

/-!
# Positive and negative parts of a Hermitian matrix

For a Hermitian matrix `Q` with spectral decomposition `Q = U diag(λ) Uᴴ`,
define `Q₊ := U diag(λ⁺) Uᴴ` and `Q₋ := U diag(λ⁻) Uᴴ` where
`λ⁺ = max(λ,0)`, `λ⁻ = max(−λ,0)`.

Then `Q = Q₊ − Q₋`, both are PSD, `Q₊ Q₋ = 0`, and `rank Q₊ = n₊(Q)`.

This is equivalent to the CFC `Q⁺`/`Q⁻` via `Matrix.IsHermitian.cfc_eq`, but
the direct spectral construction keeps the eigenvalue bookkeeping explicit,
which is what the rank–trace proof needs.
-/

noncomputable section

open Matrix Finset Unitary
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Apply a real function to a Hermitian matrix via its spectral decomposition:
`specMap hA f := U diag(f ∘ λ) Uᴴ`. (This is `Matrix.IsHermitian.cfc`, reproduced
here to keep imports light and bookkeeping explicit.) -/
def specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
    (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)))











section PosNegPart

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

/-- Positive part `A₊ := U diag(λ⁺) Uᴴ`. -/
def hermPosPart : Matrix n n 𝕜 := specMap hA (·⁺)

/-- Negative part `A₋ := U diag(λ⁻) Uᴴ`. -/
def hermNegPart : Matrix n n 𝕜 := specMap hA (·⁻)













end PosNegPart

end RHLinalg

end 
end Def_17

-- ===== Definitions.Def_Zeta23_LinAlg_Sylvester =====
section Def_18

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were written first as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper, by the
paper's authors, and are incorporated here unchanged; they have no upstream outside this project (see README
§ Provenance and attribution).
-/

/-!
# Sylvester's law of inertia for Hermitian matrices (subspace bound)

We prove the key inequality: any subspace `W ⊆ 𝕜ⁿ` on which the Hermitian
form `x ↦ Re(xᴴAx)` is positive definite has dimension at most
`posIndex hA`.

The proof is short: `A = A₊ − A₋` with both parts PSD (`HermitianPosPart`).
If `A₊ · x = 0` for `x ∈ W ∖ {0}`, then `xᴴAx = −xᴴA₋x ≤ 0`, contradicting
positive-definiteness on `W`. So `(A₊ *ᵥ ·)|_W` is injective, hence
`dim W ≤ rank A₊ = posIndex hA`.

This is the engine behind `lem:inertia`: pulling back a Hermitian form
cannot increase its positive index.
-/

noncomputable section

open Matrix Finset Submodule
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian form `x ↦ Re(star x ⬝ (A *ᵥ x))` associated to a matrix. -/
def hermForm (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ (A *ᵥ x))

/-- `W` is a subspace on which `hermForm A` is positive definite. -/
def PosDefOn (A : Matrix n n 𝕜) (W : Submodule 𝕜 (n → 𝕜)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < hermForm A x














end RHLinalg

end 
end Def_18

-- ===== Definitions.Def_Zeta23_LinAlg_VonNeumann =====
section Def_19

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were written first as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper, by the
paper's authors, and are incorporated here unchanged; they have no upstream outside this project (see README
§ Provenance and attribution).
-/

/-!
# Von Neumann's trace inequality

For Hermitian `A, B` with eigenvalues sorted in decreasing order
`a₀ ≥ a₁ ≥ …` and `b₀ ≥ b₁ ≥ …`,

  `Re tr(AB) ≤ ∑ᵢ aᵢ bᵢ`.

## Proof outline

Diagonalise `A = Uₐ Dₐ Uₐᴴ` and `B = Uᵦ Dᵦ Uᵦᴴ`. Setting `W := Uₐᴴ Uᵦ`
(unitary), a direct calculation gives

  `tr(AB) = tr(Dₐ W Dᵦ Wᴴ) = ∑ₖₗ aₖ · ‖Wₖₗ‖² · bₗ`.

The matrix `Sₖₗ := ‖Wₖₗ‖²` is doubly stochastic over `ℝ` (rows and columns
of a unitary matrix are unit vectors). By **Birkhoff–von Neumann**
(`exists_eq_sum_perm_of_mem_doublyStochastic`) every doubly stochastic
matrix is a convex combination of permutation matrices: `S = ∑_σ w_σ P_σ`.
For each permutation `σ`, `∑ₖ aₖ b_{σ k} ≤ ∑ₖ aₖ bₖ` by the **rearrangement
inequality** (`Monovary.sum_mul_comp_perm_le_sum_mul`), since both `a` and
`b` are antitone (hence monovary). Averaging over `σ` with weights `w_σ`
gives the result.
-/

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise squared-norm `‖Wᵢⱼ‖²` of a matrix, as a real matrix. -/
def normSqMatrix (W : Matrix n n 𝕜) : Matrix n n ℝ :=
  Matrix.of fun i j => ‖W i j‖ ^ 2

section Bilinear



end Bilinear

section Rearrangement



end Rearrangement


end RHLinalg

end 
end Def_19

-- ===== Definitions.Def_Zeta23_Assembly_Inputs =====
section Def_20

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
  Part of the Zeta23 formalization of the paper
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
  Bracketed labels ([prop:cross], [eq:Msplit], …) and section numbers (§5.4, …) refer to that paper.
-/

/-!
# Interfaces consumed by `Zeta23/Assembly.lean` from `ZeroSide.lean` (prop:block) and `Tail.lean` (prop:tail)
This small file exists so that `ZeroSide.lean` / `Tail.lean` can *prove*
`∀ᶠ T, BlockInputs Z P T` / `TailInputs Z P T (θ₀ T)` without importing all of `Assembly.lean`, and
`Main.lean`  can plug those proofs into `Assembly.thmA_abstract`.
Every field is a statement announced by the producing file; docstrings quote the paper labels.
-/

noncomputable section

open Matrix RHLinalg
open scoped ComplexOrder

namespace Zeta23
namespace Assembly

variable (Z : ZeroConfig) (P : Params) (T : ℝ)

/-- `N(I′∖I) := N(T−D₀,T) + N(2T,2T+D₀)` (the paper prop:zeroside), as a natural number. -/
def NII : ℕ := Z.N (T - D0 T) T + Z.N (2 * T) (2 * T + D0 T)

/-- **Inputs from prop:block + [eq:Ncount] at height `T`** (the paper `prop:block`:
"(i) `n₊(Ã) ≤ s₁+s₂+p` and `rank(Ã) ≤ s₁+s₂+2p = #𝒵(I′)`.
 (ii) `Â = P+Q` with `P,Q` real symmetric, `P ⪰ 0`, `rank P ≤ s₁+s₂`, `tr P ≤ N_on(I′)`, and `n₊(Q) ≤ p`";
[eq:Ncount]: "`N(I′) ≥ s₁+2s₂+2p`" and "`N(I′) ≥ N_on(I′)+2p`"), produced by `ZeroSide.lean`.
Units: `Ã = P.tilde T (Z.Az P T)` [eq:AE], `Â = P.hat T (Z.Az P T)` [eq:hatunits].
`p` (number of off-line pairs in `𝒵(I′)`) is existentially quantified since only the displayed
inequalities involving it are consumed downstream. -/
structure BlockInputs : Prop where
  /-- prop:block(ii) in hat units + "`N_on(I′) + 2p ≤ N(I′)`" -/
  hat : ∃ (Pm Qm : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ) (p : ℕ)
      (_ : Pm.PosSemidef) (hQm : Qm.IsHermitian),
      P.hat T (Z.Az P T) = Pm + Qm ∧ Pm.rank ≤ Z.s1 T + Z.s2 T ∧
      rtrace Pm ≤ (Z.NonIprime T : ℝ) ∧ posIndex hQm ≤ p ∧
      (Z.NonIprime T : ℝ) + 2 * p ≤ Z.NIprime T
  /-- prop:block(i) in tilde units + "`N(I′) ≥ s₁ + 2s₂ + 2p`" [eq:Ncount] -/
  tilde : ∃ (p : ℕ) (hAt : (P.tilde T (Z.Az P T)).IsHermitian),
      posIndex hAt ≤ Z.s1 T + Z.s2 T + p ∧ (P.tilde T (Z.Az P T)).rank ≤ (Z.ZIprime T).ncard ∧
      (Z.s1 T : ℝ) + 2 * Z.s2 T + 2 * p ≤ Z.NIprime T

/-- **Inputs from prop:tail at height `T`** (the paper `prop:tail`: "`‖Ẽ‖ ≤ θ₀ := 4A₀C₁²X^{1/2}
log(4T)/D₀²` … Moreover the trace norm satisfies `‖Ê‖₁ ≤ θ₀/(aL) ≤ 2θ₀/L`"), produced by
`Tail.lean` with `B = traceNorm Ê`.  Units: `Ẽ = P.tilde T (Z.Ez P T)`, `Ê = P.hat T (Z.Ez P T)`. -/
structure TailInputs (θ₀ : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ₀
  /-- lem:weyl's hypothesis: every eigenvalue of `Ẽ` is at most `θ₀` in absolute value
  (this is `‖Ẽ‖ ≤ θ₀` for the operator norm of a Hermitian matrix) -/
  tilde : ∃ hEt : (P.tilde T (Z.Ez P T)).IsHermitian, ∀ i, |hEt.eigenvalues i| ≤ θ₀
  /-- `|tr Ê| ≤ ‖Ê‖₁`, `‖Ê‖_F ≤ ‖Ê‖₁`, `‖Ê‖₁ ≤ θ₀/(aL)` -/
  hat : ∃ B : ℝ, 0 ≤ B ∧ |rtrace (P.hat T (Z.Ez P T))| ≤ B ∧
      frobSq (P.hat T (Z.Ez P T)) ≤ B ^ 2 ∧ B ≤ θ₀ / (P.a T * P.L T)

end Assembly
end Zeta23

end

end Def_20

-- ===== Definitions.Def_Zeta23_Tail_Basic =====
section Def_21

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Tail/Basic.lean — shared elementary definitions for prop:tail (the paper §4.2).
-/

noncomputable section

namespace Zeta23
namespace Tail

/-- Distance from γ to the interval I = [T, 2T] (paper: D := dist(γ, I) in the proof of
[prop:tail]); equals 0 for γ ∈ I, T − γ for γ < T, γ − 2T for γ > 2T. -/
def distI (T γ : ℝ) : ℝ := max 0 (max (T - γ) (γ - 2 * T))




/-- The tail predicate: ordinate γ ∉ I' := (T − D₀, 2T + D₀], D₀ := T^{1/2} [eq:D0].
(Paper: "split the sum [eq:Gdef] over distinct zeros according to whether the ordinate
γ = Re γ_ρ lies in I'"; E is the part with γ ∉ I' [eq:AE]. Note: this includes all
zeros with γ ≤ 0.) -/
def InTail (T γ : ℝ) : Prop := γ ≤ T - Real.sqrt T ∨ 2 * T + Real.sqrt T < γ



/-- Explicit absolute threshold standing in for "T ≥ T₀" in [prop:tail]. Chosen ≥ 256 ≥ 16π²
(using only π ≤ 4) so that log(4T) ≤ 2·log(T/2π) = 2l (used in the "so that
θ₀ ≤ 32A₀‖ϱ″‖₁² l T^{λ/2−1}" clause); the zero-count estimate needs far less. Any larger
absolute constant would also do. -/
def T₀ : ℝ := 300


/-- Local zero-count hypothesis of [prop:tail]: "Let A₀ ≥ 1 be an absolute constant such
that N(t+1) − N(t) ≤ A₀ log(t+3) for all t ≥ 0" [Tit86, Thm 9.2], for an abstract family of
ordinates γ : ι → ℝ with multiplicities m : ι → ℕ. We use the two-sided unit-window form
(all real t, bound A₀·log(|t|+3)) as in PaperInputs.RvM.local: it is
equally classical and covers the zeros with γ ≤ 0 — which are in the tail
(paper: "zeros with γ ≤ 0 have D ≥ T and contribute at most ∑_{j≥0} A₀ log(j+4)(T+j)⁻³",
silently using the γ ↦ −γ symmetry and ζ(σ) ≠ 0 for 0<σ<1) — with no separate seam fact.
Stated for finite sub-families so that no summability is presupposed; instantiated from
ZeroConfig + PaperInputs.RvM.local in Zeta23/Tail.lean (LocalCount.ofWindowCount). -/
structure LocalCount {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (A₀ : ℝ) : Prop where
  one_le : 1 ≤ A₀
  window : ∀ t : ℝ, ∀ s : Finset ι, (∀ ρ ∈ s, t < γ ρ ∧ γ ρ ≤ t + 1) →
    (∑ ρ ∈ s, (m ρ : ℝ)) ≤ A₀ * Real.log (|t| + 3)


end Tail
end Zeta23

end 
end Def_21

-- ===== Definitions.Def_Zeta23_Tail_RankOne =====
section Def_22

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Tail/RankOne.lean — the linear-algebra step of [prop:tail] (the paper §4.2):
eigenvalue bounds for a (possibly infinite) sum of rank-one matrices m_ρ u_ρ u_ρᵀ.


Paper, verbatim (proof of [prop:tail]): "Since E = ∑_{γ∉I'} m_ρ u_ρ u_ρᵀ and
‖uuᵀ‖ = ‖u‖₂², ‖E‖ ≤ ∑_{γ∉I'} m_ρ ‖u_ρ‖₂²  [eq:Enormsum]" … "The trace-norm bound follows
from the same chain, since ‖uuᵀ‖₁ = ‖u‖₂² as well".

Design (avoiding Schatten-norm machinery): the trace norm of a Hermitian
matrix is DEFINED here as traceNorm hE := ∑ᵢ |λᵢ(E)|, and the operator-norm bound is
delivered in the shape RHLinalg.weyl_posIndexAbove_le consumes, namely ∀ i, |λᵢ(E)| ≤ θ.
Both follow from one inequality, traceNorm hE ≤ ∑_ρ c_ρ ‖u_ρ‖₂², proved directly in the
eigenbasis: λᵢ = vᵢ* E vᵢ = ∑_ρ c_ρ ⟨vᵢ,u_ρ⟩⟨v̄ᵢ,u_ρ⟩, |⟨vᵢ,u_ρ⟩⟨v̄ᵢ,u_ρ⟩| ≤ (|⟨vᵢ,u_ρ⟩|² +
|⟨vᵢ,ū_ρ⟩|²)/2, and Parseval ∑ᵢ|⟨vᵢ,w⟩|² = ‖w‖² for the unitary eigenvector matrix.
NOTE u_ρ u_ρᵀ (Matrix.vecMulVec u u), NOT u_ρ u_ρ*: the u_ρ = (φ̂(γ_ρ − τ_k))_k are complex
for off-line zeros and the paper's E is complex-symmetric termwise; Hermitian-ness of the
total (from the ρ ↦ 1−ρ̄ symmetry) is taken as the hypothesis hE.
-/

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace Zeta23
namespace Tail

open RHLinalg

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Trace norm ‖E‖₁ of a Hermitian matrix, DEFINED as ∑ᵢ |λᵢ(E)| (= sum of singular values
for Hermitian E). Paper: "the trace norm ‖Ê‖₁" in [prop:tail]; consumed in
[prop:zeroside-rank] via |tr Ê| ≤ ‖Ê‖₁ and ‖Ê‖_F ≤ ‖Ê‖₁ (both proved below). -/
def traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) : ℝ := ∑ i, |hE.eigenvalues i|









end Tail
end Zeta23

end 
end Def_22

-- ===== Definitions.Def_Zeta23_Tail =====
section Def_23

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Tail.lean — Proposition [prop:tail] (the paper §4.2 "The tail"), assembled for the
concrete objects of Zeta23/Defs.lean.

Paper, verbatim: "Proposition [prop:tail]. Let A₀ ≥ 1 be an absolute constant such that
N(t+1)−N(t) ≤ A₀ log(t+3) for all t ≥ 0. Then for T ≥ T₀,
  ‖Ẽ‖ ≤ θ₀ := 4A₀ C₁² X^{1/2} log(4T)/D₀²,   C₁ := ‖φ″‖₁ = 2‖ϱ″‖₁/w,
so that θ₀ ≤ 32A₀‖ϱ″‖₁² l T^{λ/2−1} ≪ l T^{λ/2−1}. Moreover the trace norm satisfies
‖Ê‖₁ ≤ θ₀/(aL) ≤ 2θ₀/L."
Here E := G − A [eq:AE] is the contribution of the zeros with ordinate γ ∉ I' := (T−D₀, 2T+D₀],
D₀ := T^{1/2} [eq:D0] (including all zeros with γ ≤ 0), Ẽ := E/L,
Ê := E/(aL²) [eq:hatunits].

Structure of the proof (sub-files):
* Zeta23/Tail/RankOne.lean — ‖E‖, ‖E‖₁ ≤ ∑ m_ρ ‖u_ρ‖₂² for E = ∑ m_ρ u_ρ u_ρᵀ  [eq:Enormsum];
* Zeta23/Tail/Grid.lean    — ∑_{k<d} |γ−τ_k|⁻⁴ ≤ L·dist(γ,I)⁻³;
* Zeta23/Tail/Count.lean   — ∑_{γ∉I'} m_ρ dist(γ,I)⁻³ ≤ 4A₀ log(4T)/T, and N(I'∖I) ≪ D₀ l;
* this file              — [eq:hfbound] ⇒ ‖u_ρ k‖ ≤ e^{L/4}C₁|γ−τ_k|⁻², summability of the
  zero-side series entrywise, E = (the series over γ ∉ I'), and the two bounds in the exact
  shapes consumed downstream: ∀ i, |λᵢ(Ẽ)| ≤ θ₀ (for RHLinalg.weyl_posIndexAbove_le) and
  traceNorm Ê ≤ θ₀/(aL) (for [prop:zeroside-rank]).

Hypotheses taken (all proved elsewhere in the repository; none are Lean axioms):
* hloc  — PaperInputs.RvM.local (Hypotheses.lean), two-sided unit-window form;
* hdecay — [eq:hfbound] specialised to f = φ, in the exact shape of
  Zeta23.Params.norm_phiHat_sub_I_mul_le (Taper.lean), with C₁ := P.C1 T = ‖φ″‖₁;
* hEt/hEh — Hermitian-ness of Ẽ, Ê (from the ρ ↦ 1−ρ̄ symmetry).
-/

noncomputable section

open Matrix Finset Complex
open scoped ComplexOrder

namespace Zeta23
namespace Tail

open RHLinalg

/-! ### θ₀ and its size -/

/-- θ₀ := 4 A₀ C₁² X^{1/2} log(4T)/D₀²  [prop:tail], written with K := e^{L/4}·C₁ = X^{1/4}C₁
(so K² = C₁² X^{1/2}) and D₀² = T:  theta0 A₀ K T = 4·A₀·K²·log(4T)/T. -/
def theta0 (A₀ K T : ℝ) : ℝ := 4 * A₀ * K ^ 2 * Real.log (4 * T) / T




/-! ### The local count from PaperInputs.RvM.local -/


/-! ### The vectors u_ρ and their decay from [eq:hfbound] -/

section Concrete

variable (Z : ZeroConfig) (P : Params) (T : ℝ)

/-- u_ρ := (φ̂(γ_ρ − τ_k))_{0≤k<d} ∈ ℂ^d (proof of [prop:tail]; also prop:block's u_ρ). -/
def uvec (ρ : ℂ) : Fin (P.d T) → ℂ := fun k => P.phiHat T (gammaOf ρ - P.tau T k)



variable {P T}




variable {Z}



end Concrete

/-! ### Summability of the zero-side series and E as the series over γ ∉ I' -/

section Series

variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}

/-- Standing hypotheses of [prop:tail], bundled to keep signatures short. -/
structure TailHyp (Z : ZeroConfig) (P : Params) (T A₀ C₁ : ℝ) : Prop where
  hT : T₀ ≤ T
  hL : 2 ≤ P.L T
  hA₀ : 1 ≤ A₀
  /-- PaperInputs.RvM.local (two-sided unit-window local count). -/
  hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
  hC₁ : 0 ≤ C₁
  /-- [eq:hfbound] for f = φ, shape of Zeta23.Params.norm_phiHat_sub_I_mul_le with C₁ := P.C1 T. -/
  hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
    ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2

/-- The set of zeros in the window I' (complement of the tail) is finite (as a subset of the
carrier subtype). -/
lemma finite_notTail (Z : ZeroConfig) (T : ℝ) :
    {ρ : Z.carrier | ¬ InTail T (ρ : ℂ).im}.Finite := by
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt] at hρ
  exact ⟨ρ.2, hρ.1, hρ.2⟩

namespace TailHyp

variable (H : TailHyp Z P T A₀ C₁)
include H


/-- sA := the zeros of 𝒵(I') as a Finset of the carrier subtype. -/
def sA (_ : TailHyp Z P T A₀ C₁) : Finset Z.carrier := (finite_notTail Z T).toFinset


/-- K := e^{L/4} C₁. -/
def K (_ : TailHyp Z P T A₀ C₁) : ℝ := Real.exp (P.L T / 4) * C₁









end TailHyp

/-! ### Proposition [prop:tail] -/


end Series

/-! ### E is Hermitian (real symmetric) — "since ρ and 1−ρ̄ have the same ordinate, both index
sets are invariant under ρ ↦ 1−ρ̄, so A and E are real symmetric" [eq:AE] -/

section Hermitian




variable {P : Params} {T : ℝ}


variable {Z : ZeroConfig} {A₀ C₁ : ℝ}





end Hermitian

/-! ### Exports in the shapes consumed by Zeta23/Assembly.lean (Assembly.TailInputs) -/

section Export

open Filter

variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}







end Export

end Tail
end Zeta23

end 
end Def_23

-- ===== Definitions.Def_Zeta23_FromPNTPlus_EulerMaclaurin =====
section Def_24

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/

@[expose] public section

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2







end 
end Def_24

-- ===== Definitions.Def_Zeta23_FromPNTPlus_Sobolev =====
section Def_25

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Sobolev.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

@[ext] structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas


lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const


end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg


def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul













end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS





end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun



lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]



def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih =>
    have hcoe : (⇑(SchwartzMap.derivCLM ℝ ℂ f) : ℝ → ℂ) = deriv f :=
      funext fun x => SchwartzMap.derivCLM_apply ℝ f x
    rw [iteratedDeriv_succ', ← hcoe]
    exact ih

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)


noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f




end W21
end Def_25

-- ===== Definitions.Def_Zeta23_FromPNTPlus_Fourier =====
section Def_26

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Fourier.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: redirected the intra-project import to Zeta23.FromPNTPlus.Sobolev.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Adjusted for Lean v4.33.0-rc2 / Mathlib 51e6992efd06: `Circle.norm_coe` supplied explicitly to two `simp` calls.
Modified 2026 by Anthropic PBC.
-/

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas











end lemmas








end Def_26

-- ===== Definitions.Def_Zeta23_FromPNTPlus_Rectangle =====
section Def_27

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Rectangle.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
@[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle



end Rectangle

/-- A `RectangleBorder` has corners `z` and `w`. -/
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]









































end Def_27

-- ===== Definitions.Def_Zeta23_FromPNTPlus_ResidueCalcOnRectangles =====
section Def_28

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)





/-- A `RectangleIntegral` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`. -/
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

/-- A `RectangleIntegral'` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`, divided by `2 * π * I`. -/
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

/- An UpperUIntegral is the integral of a function over a |\_| shape. -/

/- A LowerUIntegral is the integral of a function over a |-| shape. -/





/-- A function is `HolomorphicOn` a set if it is complex
  differentiable on that set. -/
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s







def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im




































/-! ## Residue calculus: residues, simple poles, and the rectangle residue theorem

The simple-pole `residue`, `sumResiduesIn`, the `HasSimplePolesOn` scaffold, and the rectangle
residue theorem `RectangleIntegral'_eq_sumResiduesIn`. Extracted from `CH2.lean` as general,
reusable contour-integration lemmas (see issue #1537). -/








-- If two functions `f g : ℂ → ℂ` agree on a `codiscreteWithin R` full set, and `φ : ℝ → ℂ` is
-- an analytic non-constant path mapping `[a,b]` into `R`, then `∫ f(φ x) dx = ∫ g(φ x) dx`.
-- (a.e. agreement along the preimage suffices for interval integrals)

-- Under `HasSimplePolesOn f U`, every point with strictly negative meromorphic order has order
-- exactly -1: the simple-pole hypothesis gives `(-1 : ℤ) ≤ order`, negativity gives `order < 0`,
-- so the only integer fitting both is -1.

-- At a simple pole `p` of `f` inside `U`, the residue of the meromorphic normal form
-- `toMeromorphicNFOn f U` equals the residue of `f`. The two functions agree on a punctured
-- neighborhood of `p` (by definition of the normal form), so their `(z - p) * ·` limits coincide.

-- Non-constancy of horizontal paths `x ↦ x + h * I`.

-- Non-constancy of vertical paths `y ↦ r + y * I`.

-- Helper for horizontal integral congruence on codiscrete set

-- Helper for vertical integral congruence on codiscrete set

-- At the boundary, `f` and its normal-form representative differ only at a discrete set
-- of poles, so their boundary integrals coincide.





-- Since no poles lie on the boundary of the rectangle, the principal part is continuous
-- on the boundary and therefore integrable.



-- The integral of a sum of simple pole terms `c p / (s - p)` along the boundary of the rectangle
-- equals the sum of the coefficients `c p` for all points `p` in the interior.

-- Splits the integral of `fNF` into the integral of its holomorphic part and its principal part.




end Def_28

-- ===== Definitions.Def_Zeta23_FromPNTPlus_StrongPNTPrefix =====
section Def_29

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before JBlaschke/ZeroInequality).
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: kept only a prefix of the file (through `ZerosBound`: the Blaschke-factor /
Borel–Carathéodory bound on zeros in a disk; the remainder of StrongPNT.lean is not ported),
removed the Architect blueprint tooling (import Architect, blueprint_comment blocks,
@[blueprint ...] attributes), dropped the intra-project import of MediumPNT together with the
local notations and the `open ArithmeticFunction` that only the unported remainder used (the two Mathlib
imports previously reached through MediumPNT are imported directly), and added
`import Zeta23.Prelude.InstancePriorities` (this project's instance-priority settings).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory








def SetOfZeros (R : ℝ) (f : ℂ → ℂ) : Set ℂ := {ρ : ℂ | ‖ρ‖ ≤ R ∧ f ρ = 0}

lemma finiteSetOfZeros_mono {r : ℝ} {f : ℂ → ℂ}
    (r_lt_one : r < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) :
    (SetOfZeros r f).Finite := by
  apply Set.Finite.subset finiteZeros
  unfold SetOfZeros
  refine setOf_subset_setOf.mpr ?_
  intro z hz
  exact ⟨by linarith, hz.2⟩

open Classical
noncomputable def ZeroFactor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h1 : AnalyticAt ℂ f z then
    if h2 : analyticOrderAt f z ≠ ⊤ then
      (h1.analyticOrderAt_ne_top.mp h2).choose z
    else 0
  else 0


noncomputable def Cf (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    if _ : z ∈ SetOfZeros r f then
      ZeroFactor f z / ∏ ρ ∈ (finite_zeros_mono.toFinset \ {z}), (z - ρ) ^ (analyticOrderNatAt f ρ)
    else
      f z / ∏ ρ ∈ (finite_zeros_mono.toFinset), (z - ρ) ^ (analyticOrderNatAt f ρ)
  else 1



noncomputable def BlaschkeB (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    (Cf r f) z * (∏ ρ ∈ finite_zeros_mono.toFinset, (R - z * (conj ρ) / R) ^ (analyticOrderNatAt f ρ))
  else 1








end Def_29

-- ===== Definitions.Def_Zeta23_FromPNTPlus_ZetaBounds =====
section Def_30

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics






local notation (name := riemannzeta) "ζ" => riemannZeta
local notation (name := derivriemannzeta) "ζ'" => deriv riemannZeta





-- Main theorem: if functions agree on a punctured set, their derivatives agree there too

/- New two theorems to be proven -/




-- Alternative cleaner proof using more direct approach


/- The set should be open so that f'(p) = O(1) for all p ∈ U -/








noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation (name := riemannzeta0) "ζ₀" => riemannZeta0


-- move near `Real.differentiableAt_rpow_const_of_ne`







































noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))





-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`





































































-- **Another AlphaProof collaboration (thanks to Thomas Hubert!)**


-- **End collaboration 6/20/25**



/-% ** Bad delimiters on purpose **
Annoying: we have reciprocals of $log |t|$ in the bounds, and we've assumed that $|t|>3$; but we
want to make things uniform in $t$. Let's change to things like $log (|t|+3)$ instead of $log |t|$.
\begin{lemma}[LogLeLog]\label{LogLeLog}\lean{LogLeLog}\leanok
There is a constant $C>0$ so that for all $t>3$,
$$
1/\log t \le C / \log (t + 3).
$$
\end{lemma}
%-/
/-%
\begin{proof}
Write
$$
\log (t + 3) = \log t + \log (1 + 3/t) = \log t + O(1/t).
$$
Then we can bound $1/\log t$ by $C / \log (t + 3)$ for some constant $C>0$.
\end{proof}
%-/


-- **Begin collaboration with the Alpha Proof team! 5/29/25**



-- **End collaboration**





open ArithmeticFunction (vonMangoldt)
local notation (name := zb_Lambda) "Λ" => vonMangoldt
--TODO generalize to any LSeries with nonnegative coefficients



end Def_30

-- ===== Definitions.Def_Zeta23_Statement_Seam =====
section Def_31

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement/Seam.lean — discharging the ζ-seam obligations of Zeta23.ZetaSeam from Mathlib. These are classical facts about riemannZeta, not inputs of the paper:
  * one_le_mult   : at a nontrivial zero the analytic order of ζ is finite and ≥ 1
                    (ζ analytic on ℂ ∖ {1}, which is connected, and ζ(2) ≠ 0 ⇒ identity theorem);
  * finite_window : finitely many nontrivial zeros with T₁ < Im ρ ≤ T₂
                    (zeros of ζ are locally finite on ℂ ∖ {1}; near 1 there are none because of the
                    pole; the closed box [0,1] × [T₁,T₂] is compact).
reflect_zero / mult_reflect (functional equation + conjugation) are proved elsewhere in the
repository.
-/

open Complex Set Filter Topology

noncomputable section

namespace Zeta23

/-- ζ is analytic on ℂ ∖ {1}. -/
lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

/-- ℂ ∖ {1} is connected. -/
lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1

/-- ζ is not locally identically zero anywhere on ℂ ∖ {1}. -/
lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

/-- Seam obligation H-fin. -/
theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega

/-- The zeros of ζ (away from 1) are locally finite on all of ℂ. -/
lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  · -- near the pole there are no zeros at all
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩

/-- Seam obligation: local finiteness of the nontrivial zeros in ordinate windows. -/
theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩

/-- With H-fin and finiteness discharged above, a ZetaSeam needs only the two reflection facts
(functional equation + conjugation symmetry). -/
theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩

end Zeta23

end 
end Def_31

-- ===== Definitions.Def_Zeta23_Statement_SeamClosed =====
section Def_32

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement/SeamClosed.lean — the ζ-seam is closed.
All four fields of Zeta23.ZetaSeam are theorems of Mathlib:
  one_le_mult, finite_window  — Zeta23/Statement/Seam.lean ;
  reflect_zero, mult_reflect  — Zeta23/ZetaReflect.lean (Schwarz reflection
                                 riemannZeta_conj + functional equation at the analyticOrderAt level).
Hence the abstract ZeroConfig of ζ's nontrivial zeros and [eq:trivialchain] are hypothesis-free.
-/

noncomputable section

namespace Zeta23

/-- The ζ-seam, fully discharged: no hypotheses. -/
theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect

/-- The nontrivial zeros of ζ with multiplicities, as an abstract Zeta23.ZeroConfig — hypothesis-free.
carrier = {ρ | IsNontrivialZero ρ}, mult = zeroMult (both rfl). -/
def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam





end Zeta23

end 
end Def_32

-- ===== Definitions.Def_Zeta23_RvM_LocalCount =====
section Def_33

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/LocalCount.lean

H-RvM's local count for Mathlib's ζ:  N(t, t+1] ≤ A₀ log(|t| + 3) for all real t
(= Zeta23.RiemannVonMangoldt.local_count at Z := zetaZeroConfig; [Tit86, Thm 9.2]).

Route (never evaluating ζ left of σ = 0.19, so no Stirling is needed):
 * count only zeros with β ≥ 1/2 and double (Zeta23.ZeroConfig.N_le_two_mul_half, Zeta23/RvM/Halving.lean,
   via the ρ ↦ 1−ρ̄ symmetry);
 * Jensen-type zero count on a disc: the ported PNT+ `ZerosBound` (Zeta23/FromPNTPlus/StrongPNTPrefix.lean,
   Apache-2.0) applied to g(w) := ζ(c₀ + 1.9 w)/ζ(c₀), c₀ := 2 + (t+½)i, r = 0.84, R = 0.95:
   the β ≥ 1/2 part of the window lies in ‖w‖ ≤ 0.84 (1.5² + 0.5² ≤ (1.9·0.84)²), the big disc stays in
   σ ≥ 0.195 and at distance ≥ 1 from the pole for |t| ≥ 4;
 * ζ-growth ‖ζ(s)‖ ≤ C(|Im s|+3)^A on σ ≥ 0.15, ‖s−1‖ ≥ 1 and ‖ζ(2+it)‖ ≥ 1/3
   (Zeta23.RvM.zeta_growth_right / zeta_lower_bound_two, Zeta23/RvM/ZetaGrowth.lean);
 * |t| < 4 by the finite constant N(−4, 5].
-/


open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM


/-- the rescaled function g(z) := ζ(s₀ + c z) · u. -/
def gfun (s₀ c u : ℂ) (z : ℂ) : ℂ := riemannZeta (s₀ + c * z) * u







/-- zeros with β ≥ 1/2 in the window (t, t+1], with multiplicity, as a real number. -/
def NhalfR (t : ℝ) : ℝ := ∑ᶠ ρ ∈ zetaZeroConfig.window t (t + 1) ∩ {ρ | 1/2 ≤ ρ.re}, (zeroMult ρ : ℝ)





end Zeta23.RvM

end 
end Def_33

-- ===== Solution of AnalyticOn.norm_le_of_norm_le_on_sphere =====
section

-- from Zeta23.FromPNTPlus.StrongPNTPrefix
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before JBlaschke/ZeroInequality).
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: kept only a prefix of the file (through `ZerosBound`: the Blaschke-factor /
Borel–Carathéodory bound on zeros in a disk; the remainder of StrongPNT.lean is not ported),
removed the Architect blueprint tooling (import Architect, blueprint_comment blocks,
@[blueprint ...] attributes), dropped the intra-project import of MediumPNT together with the
local notations and the `open ArithmeticFunction` that only the unported remainder used (the two Mathlib
imports previously reached through MediumPNT are imported directly), and added
`import Zeta23.Prelude.InstancePriorities` (this project's instance-priority settings).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory










open Classical












open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory

theorem Sol_34_solution {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hyp_r : r ≤ R)
    (analytic : AnalyticOn ℂ f (Metric.closedBall 0 R))
    (cond : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (wInS : w ∈ Metric.closedBall 0 r) :
    ‖f w‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.closedBall 0 r) Metric.isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.closure_closedBall]
    exact AnalyticOn.differentiableOn
      (AnalyticOn.mono analytic
        (Metric.closedBall_subset_closedBall hyp_r))
  · rw [frontier_closedBall']
    exact cond
  · rw [Metric.closure_closedBall]
    exact wInS

end

-- ----- statement stub AnalyticOn.norm_le_of_norm_le_on_sphere -----
section

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory

theorem AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hyp_r : r ≤ R)
    (analytic : AnalyticOn ℂ f (Metric.closedBall 0 R))
    (cond : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (wInS : w ∈ Metric.closedBall 0 r) :
    ‖f w‖ ≤ C := by port_exact_reverting @Sol_34_solution

end

-- ===== Solution of ZeroFactorization =====
section

-- from Zeta23.FromPNTPlus.StrongPNTPrefix
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before JBlaschke/ZeroInequality).
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: kept only a prefix of the file (through `ZerosBound`: the Blaschke-factor /
Borel–Carathéodory bound on zeros in a disk; the remainder of StrongPNT.lean is not ported),
removed the Architect blueprint tooling (import Architect, blueprint_comment blocks,
@[blueprint ...] attributes), dropped the intra-project import of MediumPNT together with the
local notations and the `open ArithmeticFunction` that only the unported remainder used (the two Mathlib
imports previously reached through MediumPNT are imported directly), and added
`import Zeta23.Prelude.InstancePriorities` (this project's instance-priority settings).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory










open Classical












open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical

theorem Sol_35_solution {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (RleOne : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0)
    (hρ : ρ ∈ SetOfZeros R f) :
    ∃ h_ρ : ℂ → ℂ, AnalyticAt ℂ h_ρ ρ ∧ h_ρ ρ ≠ 0 ∧ ZeroFactor f ρ = h_ρ ρ ∧
      f =ᶠ[nhds ρ] fun z ↦ (z - ρ) ^ analyticOrderNatAt f ρ * h_ρ z := by
  have zero_mem_closedBall : 0 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero, norm_zero]
    exact zero_le_one
  have ρ_mem_closedBall : ρ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero]
    linarith[hρ.1]
  have orderAtZeroIsZero : analyticOrderAt f 0 = 0 := by
    rw[analyticOrderAt_eq_zero]
    exact Or.symm (Decidable.not_or_of_imp fun a a_1 ↦ hf_neq_zero_at_zero a)
  have finiteOrder : analyticOrderAt f ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hfAnalytic (Metric.isPreconnected_closedBall) zero_mem_closedBall ρ_mem_closedBall (lt_top_iff_ne_top.mp ?_)
    rw[orderAtZeroIsZero]
    exact ENat.top_pos
  have AnalyticAt_ρ : AnalyticAt ℂ f ρ := by exact (hfAnalytic ρ ρ_mem_closedBall)
  obtain ⟨h_ρ, h_ρ_neq_zero_at_zero, f_eq⟩ := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose_spec
  set g := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose
  refine ⟨g, h_ρ, h_ρ_neq_zero_at_zero, ?_, f_eq⟩
  simp only [ZeroFactor, AnalyticAt_ρ, ↓reduceDIte, ne_eq, finiteOrder, not_false_eq_true,
    smul_eq_mul, g]

end

-- ----- statement stub ZeroFactorization -----
section

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical

theorem ZeroFactorization {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (RleOne : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0)
    (hρ : ρ ∈ SetOfZeros R f) :
    ∃ h_ρ : ℂ → ℂ, AnalyticAt ℂ h_ρ ρ ∧ h_ρ ρ ≠ 0 ∧ ZeroFactor f ρ = h_ρ ρ ∧
      f =ᶠ[nhds ρ] fun z ↦ (z - ρ) ^ analyticOrderNatAt f ρ * h_ρ z := by port_exact_reverting @Sol_35_solution

end

-- ===== Solution of CfAnalytic =====
section

-- from Zeta23.FromPNTPlus.StrongPNTPrefix
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before JBlaschke/ZeroInequality).
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: kept only a prefix of the file (through `ZerosBound`: the Blaschke-factor /
Borel–Carathéodory bound on zeros in a disk; the remainder of StrongPNT.lean is not ported),
removed the Architect blueprint tooling (import Architect, blueprint_comment blocks,
@[blueprint ...] attributes), dropped the intra-project import of MediumPNT together with the
local notations and the `open ArithmeticFunction` that only the unported remainder used (the two Mathlib
imports previously reached through MediumPNT are imported directly), and added
`import Zeta23.Prelude.InstancePriorities` (this project's instance-priority settings).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory










open Classical



lemma analyticAt_finset_prod_sub_pow (s : Finset ℂ) (g : ℂ → ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun z => ∏ ρ ∈ s, (z - ρ) ^ g ρ) w := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s' hne ih =>
    have : (fun z => ∏ ρ ∈ insert a s', (z - ρ) ^ g ρ) = fun z => (z - a) ^ g a * ∏ ρ ∈ s', (z - ρ) ^ g ρ :=
      funext fun z => Finset.prod_insert hne
    rw [this]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul ih









open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical

theorem Sol_36_solution {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (Cf r f) (Metric.closedBall (0 : ℂ) R) := by
  intro w hw
  unfold Cf
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    by_cases w_in_zeros : w ∈ SetOfZeros r f
    · obtain ⟨h_w, hh_w_analytic, hh_w_w_ne_zero, hh_w_eq⟩ := ZeroFactorization (by linarith) (hfAnalytic.mono (Metric.closedBall_subset_closedBall (by linarith))) hf_neq_zero_at_zero w_in_zeros;
      have h_eq : ∀ᶠ z in nhds w, (if h : z ∈ SetOfZeros r f then ZeroFactor f z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {z}, (z - ρ) ^ analyticOrderNatAt f ρ else f z / ∏ ρ ∈ finite_zeros_mono.toFinset, (z - ρ) ^ analyticOrderNatAt f ρ) = h_w z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {w}, (z - ρ) ^ analyticOrderNatAt f ρ := by
        filter_upwards [ hh_w_eq.2, hh_w_analytic.continuousAt.eventually_ne hh_w_w_ne_zero ] with z hz hz';
        by_cases h : z = w
        · subst h
          rw [dif_pos w_in_zeros]
          congr 1
          exact hh_w_eq.1
        · have z_not_in : z ∉ SetOfZeros r f := by
            intro hmem
            have hfz : f z = 0 := hmem.2
            rw [hz] at hfz
            exact absurd hfz (mul_ne_zero (pow_ne_zero _ (sub_ne_zero_of_ne h)) hz')
          rw [dif_neg z_not_in, hz]
          have hw_mem : w ∈ finite_zeros_mono.toFinset := finite_zeros_mono.mem_toFinset.mpr w_in_zeros
          rw [Finset.prod_eq_prod_diff_singleton_mul hw_mem (fun ρ => (z - ρ) ^ analyticOrderNatAt f ρ)]
          rw [mul_comm ((z - w) ^ analyticOrderNatAt f w) (h_w z)]
          rw [mul_div_mul_right _ _ (pow_ne_zero _ (sub_ne_zero_of_ne h))]
      apply hh_w_analytic.div _ _ |> fun h => h.congr _;
      · use fun z => ∏ ρ ∈ finite_zeros_mono.toFinset \ { w }, ( z - ρ ) ^ analyticOrderNatAt f ρ;
      · exact analyticAt_finset_prod_sub_pow _ _ _
      · simp only [Finset.prod_eq_zero_iff, ne_eq, pow_eq_zero_iff', Finset.mem_sdiff, Finite.mem_toFinset, Finset.mem_singleton, not_exists, not_and,
          Decidable.not_not, and_imp]
        intro x _ h_ne_w
        exact fun h_eq_w => absurd (sub_eq_zero.mp h_eq_w).symm h_ne_w
      · filter_upwards [ h_eq ] with z hz using hz.symm
    · apply AnalyticAt.congr _ _
      · exact fun z => f z / ∏ ρ ∈ finite_zeros_mono.toFinset, ( z - ρ ) ^ analyticOrderNatAt f ρ
      · refine AnalyticAt.div ?_ ?_ ?_
        · exact hfAnalytic w ( Metric.mem_closedBall.mpr <| le_trans hw.out <| by linarith )
        · exact analyticAt_finset_prod_sub_pow _ _ _
        · simp only [ ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
          sub_eq_zero, ↓existsAndEq, true_and, not_and, Decidable.not_not]
          exact fun h => absurd h w_in_zeros
      · filter_upwards [ IsOpen.mem_nhds ( isOpen_compl_iff.mpr finite_zeros_mono.isClosed ) w_in_zeros ] with z hz
        split_ifs with h
        · exact absurd h hz
        · rfl
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticAt_const

end

-- ----- statement stub CfAnalytic -----
section

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical

theorem CfAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (Cf r f) (Metric.closedBall (0 : ℂ) R) := by port_exact_reverting @Sol_36_solution

end

-- ===== Solution of ZerosBound =====
section

-- from Zeta23.FromPNTPlus.StrongPNTPrefix
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before JBlaschke/ZeroInequality).
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: kept only a prefix of the file (through `ZerosBound`: the Blaschke-factor /
Borel–Carathéodory bound on zeros in a disk; the remainder of StrongPNT.lean is not ported),
removed the Architect blueprint tooling (import Architect, blueprint_comment blocks,
@[blueprint ...] attributes), dropped the intra-project import of MediumPNT together with the
local notations and the `open ArithmeticFunction` that only the unported remainder used (the two Mathlib
imports previously reached through MediumPNT are imported directly), and added
`import Zeta23.Prelude.InstancePriorities` (this project's instance-priority settings).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory










open Classical






lemma BlaschkeAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (BlaschkeB r R f) (Metric.closedBall (0 : ℂ) R) := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  unfold BlaschkeB
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    refine AnalyticOnNhd.mul (CfAnalytic r_lt_R R_lt_one hfAnalytic hf_neq_zero_at_zero) (Finset.analyticOnNhd_fun_prod (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset ?_)
    intro w hw
    refine AnalyticOnNhd.fun_pow (AnalyticOnNhd.sub (analyticOnNhd_const) (AnalyticOnNhd.div (AnalyticOnNhd.mul (analyticOnNhd_id) (analyticOnNhd_const)) (analyticOnNhd_const) ?_)) (analyticOrderAt f w).toNat
    intro w' hw'
    exact_mod_cast ne_of_gt R_pos
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticOnNhd_const

lemma BlaschkeOfZero {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    ‖BlaschkeB r R f 0‖ =
      ‖f 0‖ * (∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / ‖ρ‖) ^ (analyticOrderNatAt f ρ)) := by
  have zero_not_zero : ¬(0 ∈ SetOfZeros r f) := by
    apply notMem_setOf_iff.mpr
    simp only [norm_zero, not_and]
    intro r
    exact mem_support.mp hf_neq_zero_at_zero
  unfold BlaschkeB Cf
  simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, zero_not_zero, ↓reduceDIte, zero_sub, zero_mul, zero_div, sub_zero,
    Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow, norm_neg, norm_real, norm_eq_abs]
  rw[div_eq_mul_inv, mul_assoc, abs_of_pos (by linarith)]
  refine (mul_right_inj' (norm_ne_zero_iff.mpr hf_neq_zero_at_zero)).mpr ?_
  rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp only [div_eq_inv_mul, mul_pow, inv_pow]


lemma DiskBound {B r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) (fz_bound : ∀ (z : ℂ), ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖BlaschkeB r R f z‖ ≤ B := by
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  refine AnalyticOn.norm_le_of_norm_le_on_sphere (Std.IsPreorder.le_refl R) (AnalyticOnNhd.analyticOn (BlaschkeAnalytic r_pos r_lt_R R_lt_one finiteZeros hfAnalytic hf_neq_zero_at_zero)) ?_ hz
  intro w hw
  rw[mem_sphere_iff_norm, sub_zero] at hw
  have hw_not_in : ¬(w ∈ SetOfZeros r f) := by
    apply notMem_setOf_iff.mpr
    intro le_r
    linarith
  have Bf_eq_f_at_w : ‖BlaschkeB r R f w‖ = ‖f w‖ := by
    unfold BlaschkeB Cf
    simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, hw_not_in, ↓reduceDIte, Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow]
    rw[div_eq_mul_inv, mul_assoc, mul_right_eq_self₀]
    by_cases fw_normZero : ‖f w‖ = 0
    · exact Or.inr fw_normZero
    · apply Or.inl
      rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro w' hw'_in
      have hfact : (R : ℂ) - w * starRingEnd ℂ w' / R = (conj w - conj w') * w / R := by
        rw[sub_mul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw, ofReal_pow]
        field_simp
      rw [hfact, norm_div, norm_mul, ← map_sub, norm_conj, Complex.norm_real, hw, Real.norm_of_nonneg (le_of_lt R_pos)]
      field_simp
      rw[← div_pow, div_self, one_pow]
      rw[Set.Finite.mem_toFinset] at hw'_in
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hw_not_in (h ▸ hw'_in)))
  rw[Bf_eq_f_at_w]
  exact fz_bound w (le_of_eq hw)



open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical

theorem Sol_37_solution {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤
      1 / Real.log (R / r) * Real.log B := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have hf0_ne_zero : f 0 ≠ 0 := by rw [hf0_eq_one]; exact one_ne_zero
  have blaschke_eq := BlaschkeOfZero r_pos r_lt_one r_lt_R finiteZeros hf0_ne_zero
  rw[hf0_eq_one, norm_one, one_mul] at blaschke_eq
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by simp only [lt_div_iff₀ r_pos, one_mul, r_lt_R])), ← Real.log_pow]
  refine Real.log_le_log (pow_pos (div_pos R_pos r_pos) _) ?_
  calc (R / r) ^ ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ
      = ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / r) ^ analyticOrderNatAt f ρ := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / ‖ρ‖) ^ analyticOrderNatAt f ρ := by
      apply Finset.prod_le_prod
      · intro ρ _
        exact pow_nonneg (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) _
      · intro ρ hρ
        have hρ_mem := (finiteSetOfZeros_mono r_lt_one finiteZeros).mem_toFinset.mp hρ
        refine pow_le_pow_left₀ (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) ?_ _
        refine div_le_div_of_nonneg_left (le_of_lt R_pos) (norm_pos_iff.mpr ?_) (hρ_mem.1)
        rintro rfl
        exact hf0_ne_zero hρ_mem.2
    _ ≤ B := by
      rw[← blaschke_eq]
      exact DiskBound r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
        hf0_ne_zero fz_bound (Metric.mem_closedBall_self (le_of_lt R_pos))

end

-- ----- statement stub ZerosBound -----
section

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical

theorem ZerosBound {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤
      1 / Real.log (R / r) * Real.log B := by port_exact_reverting @Sol_37_solution

end

-- ===== Solution of Zeta23.RvM.analyticOrderNatAt_gfun =====
section

-- from Zeta23.RvM.LocalCount
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/LocalCount.lean

H-RvM's local count for Mathlib's ζ:  N(t, t+1] ≤ A₀ log(|t| + 3) for all real t
(= Zeta23.RiemannVonMangoldt.local_count at Z := zetaZeroConfig; [Tit86, Thm 9.2]).

Route (never evaluating ζ left of σ = 0.19, so no Stirling is needed):
 * count only zeros with β ≥ 1/2 and double (Zeta23.ZeroConfig.N_le_two_mul_half, Zeta23/RvM/Halving.lean,
   via the ρ ↦ 1−ρ̄ symmetry);
 * Jensen-type zero count on a disc: the ported PNT+ `ZerosBound` (Zeta23/FromPNTPlus/StrongPNTPrefix.lean,
   Apache-2.0) applied to g(w) := ζ(c₀ + 1.9 w)/ζ(c₀), c₀ := 2 + (t+½)i, r = 0.84, R = 0.95:
   the β ≥ 1/2 part of the window lies in ‖w‖ ≤ 0.84 (1.5² + 0.5² ≤ (1.9·0.84)²), the big disc stays in
   σ ≥ 0.195 and at distance ≥ 1 from the pole for |t| ≥ 4;
 * ζ-growth ‖ζ(s)‖ ≤ C(|Im s|+3)^A on σ ≥ 0.15, ‖s−1‖ ≥ 1 and ‖ζ(2+it)‖ ≥ 1/3
   (Zeta23.RvM.zeta_growth_right / zeta_lower_bound_two, Zeta23/RvM/ZetaGrowth.lean);
 * |t| < 4 by the finite constant N(−4, 5].
-/


open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM



lemma comp_affine_analyticAt {s₀ c z : ℂ} (h : s₀ + c * z ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => riemannZeta (s₀ + c * z)) z := by
  have hζ : AnalyticAt ℂ riemannZeta (s₀ + c * z) := riemannZeta_analyticOnNhd_compl_one _ h
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) z := by fun_prop
  exact hζ.comp_of_eq haff rfl











end Zeta23.RvM
end
open Complex Set Filter Topology Metric
open Zeta23
open Zeta23.RvM

theorem Sol_38_solution {s₀ c u w : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) (h : s₀ + c * w ≠ 1) :
    analyticOrderNatAt (gfun s₀ c u) w = zeroMult (s₀ + c * w) := by
  unfold analyticOrderNatAt zeroMult gfun
  congr 1
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) w := by fun_prop
  have hcomp : AnalyticAt ℂ (fun z => riemannZeta (s₀ + c * z)) w := comp_affine_analyticAt h
  have hmul : (fun z ↦ riemannZeta (s₀ + c * z) * u) =
      (fun z => riemannZeta (s₀ + c * z)) * fun _ => u := rfl
  rw [hmul, analyticOrderAt_mul hcomp analyticAt_const]
  have hconst : analyticOrderAt (fun _ : ℂ => u) w = 0 :=
    (analyticAt_const).analyticOrderAt_eq_zero.mpr hu
  rw [hconst, add_zero]
  have hderiv : deriv (fun z : ℂ => s₀ + c * z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hc
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) haff hderiv
  simpa [Function.comp_def] using this

end

-- ----- statement stub Zeta23.RvM.analyticOrderNatAt_gfun -----
section

open Complex Set Filter Topology Metric
open Zeta23
open Zeta23.RvM

theorem Zeta23.RvM.analyticOrderNatAt_gfun {s₀ c u w : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) (h : s₀ + c * w ≠ 1) :
    analyticOrderNatAt (gfun s₀ c u) w = zeroMult (s₀ + c * w) := by port_exact_reverting @Sol_38_solution

end

-- ===== Solution of Zeta23.RvM.norm_riemannZeta_sub_one_le =====
section

-- from Zeta23.RvM.ZetaGrowth
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/ZetaGrowth.lean — growth of ζ in vertical strips (consumed by the Landau/Jensen
local zero count and the Backlund S(T) bound).

CONTENT:
* `norm_riemannZeta_le_of_re_pos` — the explicit half-plane bound
      ‖ζ(s)‖ ≤ 1/2 + 1/‖1 − s‖ + ‖s‖ / Re s        (0 < Re s, s ≠ 1),
  from the N = 1 case of the summation-by-parts representation
      ζ(s) = Σ_{n≤N} n^{-s} − N^{1−s}/(1−s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx
  [Tit86, (2.1.4) / §2.1], which is `riemannZeta0` / `Zeta23_Zeta0EqZeta` in the PrimeNumberTheoremAnd
  port Zeta23/FromPNTPlus/ZetaBounds.lean (Apache-2.0, see README § Provenance).
* `riemannZeta_linear_growth` — for every δ > 0:  ‖ζ(σ+it)‖ ≤ (5/2 + δ⁻¹)·|t|  (σ ≥ δ, |t| ≥ 1)
  [Tit86, §5.1: ζ(s) = O(|t|) uniformly in σ ≥ δ], and the ∃-constant corollaries
  (`zeta_growth`, `zeta_growth_quarter`).
* `norm_riemannZeta_sub_one_le` — ‖ζ(s) − 1‖ ≤ π²/6 − 1 for Re s ≥ 2, hence the two-sided bounds
  0 < 2 − π²/6 ≤ ‖ζ(s)‖ ≤ π²/6 there (the Jensen/Landau disc centre 2 + it needs ζ ≠ 0 and a
  lower bound at the centre) [Tit86, §9.2 uses |ζ(2+iT)| ≥ … > 0].
* `analyticOnNhd_riemannZeta` — ζ is analytic on any set avoiding 1 (Mathlib's
  differentiableAt_riemannZeta, repackaged for the Jensen hypotheses).

NOT here: anything for Re s ≤ 0 (that needs the functional equation + Γ-ratio growth, i.e.
Stirling); no consumer in this repository needs it (σ ≥ 1/4 suffices).
-/

open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23
namespace RvM

/-! ## Analyticity away from the pole -/


/-! ## The half-plane bound  [Tit86, (2.1.4) with N = 1] -/


/-! ## Linear growth in σ ≥ δ  [Tit86, §5.1] -/






/-! ## Bounds on Re s ≥ 2 (the Jensen disc centre)  -/









end RvM
end Zeta23
end
open Complex Set MeasureTheory Real

theorem Sol_39_solution {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  -- the shifted Dirichlet series  f n := 1/(n+1)^s,  ζ s = ∑' f n
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring
  -- termwise comparison with 1/(n+2)^2
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    have hbase : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  rw [hsplit]
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

end

-- ----- statement stub Zeta23.RvM.norm_riemannZeta_sub_one_le -----
section

open Complex Set MeasureTheory Real

theorem Zeta23.RvM.norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by port_exact_reverting @Sol_39_solution

end

-- ===== Solution of Zeta23_hasDerivAt_Zeta0Integral =====
section

-- from Zeta23.FromPNTPlus.ZetaBounds
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics






local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta





-- Main theorem: if functions agree on a punctured set, their derivatives agree there too

/- New two theorems to be proven -/




-- Alternative cleaner proof using more direct approach


/- The set should be open so that f'(p) = O(1) for all p ∈ U -/









/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation "ζ₀" => riemannZeta0


-- move near `Real.differentiableAt_rpow_const_of_ne`












lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
















lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3


lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor






open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp







-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`





































































-- **Another AlphaProof collaboration (thanks to Thomas Hubert!)**


-- **End collaboration 6/20/25**



/-% ** Bad delimiters on purpose **
Annoying: we have reciprocals of $log |t|$ in the bounds, and we've assumed that $|t|>3$; but we
want to make things uniform in $t$. Let's change to things like $log (|t|+3)$ instead of $log |t|$.
\begin{lemma}[LogLeLog]\label{LogLeLog}\lean{LogLeLog}\leanok
There is a constant $C>0$ so that for all $t>3$,
$$
1/\log t \le C / \log (t + 3).
$$
\end{lemma}
%-/
/-%
\begin{proof}
Write
$$
\log (t + 3) = \log t + \log (1 + 3/t) = \log t + O(1/t).
$$
Then we can bound $1/\log t$ by $C / \log (t + 3)$ for some constant $C>0$.
\end{proof}
%-/


-- **Begin collaboration with the Alpha Proof team! 5/29/25**



-- **End collaboration**





open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt
--TODO generalize to any LSeries with nonnegative coefficients


set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics
open MeasureTheory

theorem Sol_40_solution {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

end

-- ----- statement stub Zeta23_hasDerivAt_Zeta0Integral -----
section

set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics
local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta
local notation "ζ₀" => riemannZeta0
open MeasureTheory

theorem Zeta23_hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by port_exact_reverting @Sol_40_solution

end

-- ===== Solution of Zeta23_isPathConnected_aux =====
section

-- from Zeta23.FromPNTPlus.ZetaBounds
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics






local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta





-- Main theorem: if functions agree on a punctured set, their derivatives agree there too

/- New two theorems to be proven -/




-- Alternative cleaner proof using more direct approach


/- The set should be open so that f'(p) = O(1) for all p ∈ U -/









/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation "ζ₀" => riemannZeta0


-- move near `Real.differentiableAt_rpow_const_of_ne`












































-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`





































































-- **Another AlphaProof collaboration (thanks to Thomas Hubert!)**


-- **End collaboration 6/20/25**



/-% ** Bad delimiters on purpose **
Annoying: we have reciprocals of $log |t|$ in the bounds, and we've assumed that $|t|>3$; but we
want to make things uniform in $t$. Let's change to things like $log (|t|+3)$ instead of $log |t|$.
\begin{lemma}[LogLeLog]\label{LogLeLog}\lean{LogLeLog}\leanok
There is a constant $C>0$ so that for all $t>3$,
$$
1/\log t \le C / \log (t + 3).
$$
\end{lemma}
%-/
/-%
\begin{proof}
Write
$$
\log (t + 3) = \log t + \log (1 + 3/t) = \log t + O(1/t).
$$
Then we can bound $1/\log t$ by $C / \log (t + 3)$ for some constant $C>0$.
\end{proof}
%-/


-- **Begin collaboration with the Alpha Proof team! 5/29/25**



-- **End collaboration**





open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt
--TODO generalize to any LSeries with nonnegative coefficients


set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics

theorem Sol_41_solution : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

end

-- ----- statement stub Zeta23_isPathConnected_aux -----
section

set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics
local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta
local notation "ζ₀" => riemannZeta0

theorem Zeta23_isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by port_exact_reverting @Sol_41_solution

end

-- ===== Solution of Zeta23_Zeta0EqZeta =====
section

-- from Zeta23.FromPNTPlus.Auxiliary
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

/-!
### Auxiliary lemmas
-/

namespace Complex
-- see https://leanprover.zulipchat.com/#narrow/stream/217875-Is-there-code-for-X.3F/topic/Differentiability.20of.20the.20natural.20map.20.E2.84.9D.20.E2.86.92.20.E2.84.82/near/418095234




end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt








end

-- from Zeta23.FromPNTPlus.EulerMaclaurin
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/

@[expose] public section

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}


@[fun_prop]
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end
end

-- from Zeta23.FromPNTPlus.ZetaBounds
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]





local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta





-- Main theorem: if functions agree on a punctured set, their derivatives agree there too

/- New two theorems to be proven -/




-- Alternative cleaner proof using more direct approach


/- The set should be open so that f'(p) = O(1) for all p ∈ U -/









/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation "ζ₀" => riemannZeta0

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : ζ₀ N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

set_option backward.isDefEq.respectTransparency false in
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
















lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega



lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop




lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]












lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop




lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)





lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (ζ₀ N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| Zeta23_hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (ζ₀ N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn ζ {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt





































































-- **Another AlphaProof collaboration (thanks to Thomas Hubert!)**


-- **End collaboration 6/20/25**



/-% ** Bad delimiters on purpose **
Annoying: we have reciprocals of $log |t|$ in the bounds, and we've assumed that $|t|>3$; but we
want to make things uniform in $t$. Let's change to things like $log (|t|+3)$ instead of $log |t|$.
\begin{lemma}[LogLeLog]\label{LogLeLog}\lean{LogLeLog}\leanok
There is a constant $C>0$ so that for all $t>3$,
$$
1/\log t \le C / \log (t + 3).
$$
\end{lemma}
%-/
/-%
\begin{proof}
Write
$$
\log (t + 3) = \log t + \log (1 + 3/t) = \log t + O(1/t).
$$
Then we can bound $1/\log t$ by $C / \log (t + 3)$ for some constant $C>0$.
\end{proof}
%-/


-- **Begin collaboration with the Alpha Proof team! 5/29/25**



-- **End collaboration**





open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt
--TODO generalize to any LSeries with nonnegative coefficients


set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics

theorem Sol_42_solution {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    ζ₀ N s = riemannZeta s := by
  let f := riemannZeta
  let g := ζ₀ N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr Zeta23_isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

end

-- ----- statement stub Zeta23_Zeta0EqZeta -----
section

set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics
local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta
local notation "ζ₀" => riemannZeta0

theorem Zeta23_Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    ζ₀ N s = riemannZeta s := by port_exact_reverting @Sol_42_solution

end

-- ===== Solution of Zeta23_ZetaBnd_aux1b =====
section

-- from Zeta23.FromPNTPlus.ZetaBounds
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics



lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]



local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta





-- Main theorem: if functions agree on a punctured set, their derivatives agree there too

/- New two theorems to be proven -/




-- Alternative cleaner proof using more direct approach


/- The set should be open so that f'(p) = O(1) for all p ∈ U -/









/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation "ζ₀" => riemannZeta0


-- move near `Real.differentiableAt_rpow_const_of_ne`









lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]




lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory in
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory in
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h















































































































































open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt
--TODO generalize to any LSeries with nonnegative coefficients


set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics
open MeasureTheory

theorem Sol_43_solution (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

end

-- ----- statement stub Zeta23_ZetaBnd_aux1b -----
section

set_option lang.lemmaCmd true
open Complex Topology Filter Interval Set Asymptotics
local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta
local notation "ζ₀" => riemannZeta0
open MeasureTheory

theorem Zeta23_ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by port_exact_reverting @Sol_43_solution

end

-- ===== Solution of Zeta23.RvM.norm_riemannZeta_le_of_re_pos =====
section

-- from Zeta23.RvM.ZetaGrowth
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/ZetaGrowth.lean — growth of ζ in vertical strips (consumed by the Landau/Jensen
local zero count and the Backlund S(T) bound).

CONTENT:
* `norm_riemannZeta_le_of_re_pos` — the explicit half-plane bound
      ‖ζ(s)‖ ≤ 1/2 + 1/‖1 − s‖ + ‖s‖ / Re s        (0 < Re s, s ≠ 1),
  from the N = 1 case of the summation-by-parts representation
      ζ(s) = Σ_{n≤N} n^{-s} − N^{1−s}/(1−s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx
  [Tit86, (2.1.4) / §2.1], which is `riemannZeta0` / `Zeta23_Zeta0EqZeta` in the PrimeNumberTheoremAnd
  port Zeta23/FromPNTPlus/ZetaBounds.lean (Apache-2.0, see README § Provenance).
* `riemannZeta_linear_growth` — for every δ > 0:  ‖ζ(σ+it)‖ ≤ (5/2 + δ⁻¹)·|t|  (σ ≥ δ, |t| ≥ 1)
  [Tit86, §5.1: ζ(s) = O(|t|) uniformly in σ ≥ δ], and the ∃-constant corollaries
  (`zeta_growth`, `zeta_growth_quarter`).
* `norm_riemannZeta_sub_one_le` — ‖ζ(s) − 1‖ ≤ π²/6 − 1 for Re s ≥ 2, hence the two-sided bounds
  0 < 2 − π²/6 ≤ ‖ζ(s)‖ ≤ π²/6 there (the Jensen/Landau disc centre 2 + it needs ζ ≠ 0 and a
  lower bound at the centre) [Tit86, §9.2 uses |ζ(2+iT)| ≥ … > 0].
* `analyticOnNhd_riemannZeta` — ζ is analytic on any set avoiding 1 (Mathlib's
  differentiableAt_riemannZeta, repackaged for the Jensen hypotheses).

NOT here: anything for Re s ≤ 0 (that needs the functional equation + Γ-ratio growth, i.e.
Stirling); no consumer in this repository needs it (σ ≥ 1/4 suffices).
-/

open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23
namespace RvM

/-! ## Analyticity away from the pole -/


/-! ## The half-plane bound  [Tit86, (2.1.4) with N = 1] -/


/-! ## Linear growth in σ ≥ δ  [Tit86, §5.1] -/






/-! ## Bounds on Re s ≥ 2 (the Jensen disc centre)  -/









end RvM
end Zeta23
end
open Complex Set MeasureTheory Real

theorem Sol_44_solution {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hint := Zeta23_ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta23_Zeta0EqZeta (N := 1) one_pos hσ hs]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  calc ‖(1 : ℂ) + -1 / (1 - s) + -1 / 2 + s * J‖
      = ‖(1 / 2 : ℂ) + -(1 / (1 - s)) + s * J‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖-(1 / (1 - s))‖ + ‖s * J‖ := norm_add₃_le
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * ‖J‖ := by
        simp [norm_neg]
    _ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by ring

end

-- ----- statement stub Zeta23.RvM.norm_riemannZeta_le_of_re_pos -----
section

open Complex Set MeasureTheory Real

theorem Zeta23.RvM.norm_riemannZeta_le_of_re_pos {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by port_exact_reverting @Sol_44_solution

end

-- ===== Solution of Zeta23.RvM.zeta_growth_right_at =====
section

-- from Zeta23.RvM.ZetaGrowth
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/ZetaGrowth.lean — growth of ζ in vertical strips (consumed by the Landau/Jensen
local zero count and the Backlund S(T) bound).

CONTENT:
* `norm_riemannZeta_le_of_re_pos` — the explicit half-plane bound
      ‖ζ(s)‖ ≤ 1/2 + 1/‖1 − s‖ + ‖s‖ / Re s        (0 < Re s, s ≠ 1),
  from the N = 1 case of the summation-by-parts representation
      ζ(s) = Σ_{n≤N} n^{-s} − N^{1−s}/(1−s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx
  [Tit86, (2.1.4) / §2.1], which is `riemannZeta0` / `Zeta23_Zeta0EqZeta` in the PrimeNumberTheoremAnd
  port Zeta23/FromPNTPlus/ZetaBounds.lean (Apache-2.0, see README § Provenance).
* `riemannZeta_linear_growth` — for every δ > 0:  ‖ζ(σ+it)‖ ≤ (5/2 + δ⁻¹)·|t|  (σ ≥ δ, |t| ≥ 1)
  [Tit86, §5.1: ζ(s) = O(|t|) uniformly in σ ≥ δ], and the ∃-constant corollaries
  (`zeta_growth`, `zeta_growth_quarter`).
* `norm_riemannZeta_sub_one_le` — ‖ζ(s) − 1‖ ≤ π²/6 − 1 for Re s ≥ 2, hence the two-sided bounds
  0 < 2 − π²/6 ≤ ‖ζ(s)‖ ≤ π²/6 there (the Jensen/Landau disc centre 2 + it needs ζ ≠ 0 and a
  lower bound at the centre) [Tit86, §9.2 uses |ζ(2+iT)| ≥ … > 0].
* `analyticOnNhd_riemannZeta` — ζ is analytic on any set avoiding 1 (Mathlib's
  differentiableAt_riemannZeta, repackaged for the Jensen hypotheses).

NOT here: anything for Re s ≤ 0 (that needs the functional equation + Γ-ratio growth, i.e.
Stirling); no consumer in this repository needs it (σ ≥ 1/4 suffices).
-/

open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23
namespace RvM

/-! ## Analyticity away from the pole -/


/-! ## The half-plane bound  [Tit86, (2.1.4) with N = 1] -/


/-! ## Linear growth in σ ≥ δ  [Tit86, §5.1] -/






/-! ## Bounds on Re s ≥ 2 (the Jensen disc centre)  -/









end RvM
end Zeta23
end
open Complex Set MeasureTheory Real
open Zeta23
open RvM

theorem Sol_45_solution (s : ℂ) (hσ : (0.15 : ℝ) ≤ s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 20 / 3 * (|s.im| + 3) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have h := norm_riemannZeta_le_of_re_pos hσpos hs1
  have h1' : 1 / ‖1 - s‖ ≤ 1 := by
    rw [norm_sub_rev] at h1
    rw [div_le_one (by linarith)]
    exact h1
  have hσ' : (3 : ℝ) / 20 ≤ s.re := by
    have := hσ; norm_num at this ⊢; linarith
  have h2 : ‖s‖ / s.re ≤ 1 + 20 / 3 * |s.im| := by
    have hn : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at hn
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := by gcongr
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + |s.im| / (3 / 20) := by gcongr
      _ = 1 + 20 / 3 * |s.im| := by ring
  have ht : 0 ≤ |s.im| := abs_nonneg _
  linarith [h, h1', h2, ht]

end

-- ----- statement stub Zeta23.RvM.zeta_growth_right_at -----
section

open Complex Set MeasureTheory Real

theorem Zeta23.RvM.zeta_growth_right_at (s : ℂ) (hσ : (0.15 : ℝ) ≤ s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 20 / 3 * (|s.im| + 3) ^ (1 : ℝ) := by port_exact_reverting @Sol_45_solution

end

-- ===== Solution of Zeta23.RvM.half_count_large =====
section

-- from Zeta23.Defs.Counting
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs/Counting.lean — elementary counting facts for an abstract ZeroConfig.
[eq:trivialchain] at the abstract level; Statement.lean transfers it to ζ.
-/

open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂








end Zeta23.ZeroConfig
end
end

-- from Zeta23.RvM.ZetaGrowth
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/ZetaGrowth.lean — growth of ζ in vertical strips (consumed by the Landau/Jensen
local zero count and the Backlund S(T) bound).

CONTENT:
* `norm_riemannZeta_le_of_re_pos` — the explicit half-plane bound
      ‖ζ(s)‖ ≤ 1/2 + 1/‖1 − s‖ + ‖s‖ / Re s        (0 < Re s, s ≠ 1),
  from the N = 1 case of the summation-by-parts representation
      ζ(s) = Σ_{n≤N} n^{-s} − N^{1−s}/(1−s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx
  [Tit86, (2.1.4) / §2.1], which is `riemannZeta0` / `Zeta23_Zeta0EqZeta` in the PrimeNumberTheoremAnd
  port Zeta23/FromPNTPlus/ZetaBounds.lean (Apache-2.0, see README § Provenance).
* `riemannZeta_linear_growth` — for every δ > 0:  ‖ζ(σ+it)‖ ≤ (5/2 + δ⁻¹)·|t|  (σ ≥ δ, |t| ≥ 1)
  [Tit86, §5.1: ζ(s) = O(|t|) uniformly in σ ≥ δ], and the ∃-constant corollaries
  (`zeta_growth`, `zeta_growth_quarter`).
* `norm_riemannZeta_sub_one_le` — ‖ζ(s) − 1‖ ≤ π²/6 − 1 for Re s ≥ 2, hence the two-sided bounds
  0 < 2 − π²/6 ≤ ‖ζ(s)‖ ≤ π²/6 there (the Jensen/Landau disc centre 2 + it needs ζ ≠ 0 and a
  lower bound at the centre) [Tit86, §9.2 uses |ζ(2+iT)| ≥ … > 0].
* `analyticOnNhd_riemannZeta` — ζ is analytic on any set avoiding 1 (Mathlib's
  differentiableAt_riemannZeta, repackaged for the Jensen hypotheses).

NOT here: anything for Re s ≤ 0 (that needs the functional equation + Γ-ratio growth, i.e.
Stirling); no consumer in this repository needs it (σ ≥ 1/4 suffices).
-/

open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23
namespace RvM

/-! ## Analyticity away from the pole -/


/-! ## The half-plane bound  [Tit86, (2.1.4) with N = 1] -/


/-! ## Linear growth in σ ≥ δ  [Tit86, §5.1] -/





theorem zeta_growth_right :
    ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A :=
  ⟨1, 20 / 3, by norm_num, zeta_growth_right_at⟩

/-! ## Bounds on Re s ≥ 2 (the Jensen disc centre)  -/



/-- Lower bound at the Jensen disc centre: 0 < 2 − π²/6 ≤ ‖ζ(s)‖ for Re s ≥ 2. -/
theorem norm_riemannZeta_ge_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have h' : ‖(1 : ℂ)‖ - ‖1 - riemannZeta s‖ ≤ ‖riemannZeta s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  linarith


/-- 1/3 < 2 − π²/6 (π < 3.15 ⇒ π²/6 < 1.654). -/
lemma one_third_lt_two_sub_pi_sq_div_six : (1 / 3 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

/-- **Consumer interface.** ‖ζ(2 + it)‖ ≥ 1/3 for all real t. -/
theorem zeta_lower_bound_two : ∀ t : ℝ, (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := by
  intro t
  have h := norm_riemannZeta_ge_of_two_le_re (s := 2 + t * I) (by simp)
  linarith [one_third_lt_two_sub_pi_sq_div_six]



end RvM
end Zeta23
end
end

-- from Zeta23.RvM.LocalCount
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/LocalCount.lean

H-RvM's local count for Mathlib's ζ:  N(t, t+1] ≤ A₀ log(|t| + 3) for all real t
(= Zeta23.RiemannVonMangoldt.local_count at Z := zetaZeroConfig; [Tit86, Thm 9.2]).

Route (never evaluating ζ left of σ = 0.19, so no Stirling is needed):
 * count only zeros with β ≥ 1/2 and double (Zeta23.ZeroConfig.N_le_two_mul_half, Zeta23/RvM/Halving.lean,
   via the ρ ↦ 1−ρ̄ symmetry);
 * Jensen-type zero count on a disc: the ported PNT+ `ZerosBound` (Zeta23/FromPNTPlus/StrongPNTPrefix.lean,
   Apache-2.0) applied to g(w) := ζ(c₀ + 1.9 w)/ζ(c₀), c₀ := 2 + (t+½)i, r = 0.84, R = 0.95:
   the β ≥ 1/2 part of the window lies in ‖w‖ ≤ 0.84 (1.5² + 0.5² ≤ (1.9·0.84)²), the big disc stays in
   σ ≥ 0.195 and at distance ≥ 1 from the pole for |t| ≥ 4;
 * ζ-growth ‖ζ(s)‖ ≤ C(|Im s|+3)^A on σ ≥ 0.15, ‖s−1‖ ≥ 1 and ‖ζ(2+it)‖ ≥ 1/3
   (Zeta23.RvM.zeta_growth_right / zeta_lower_bound_two, Zeta23/RvM/ZetaGrowth.lean);
 * |t| < 4 by the finite constant N(−4, 5].
-/


open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM

/-- zeros of ζ in any compact set are finite (none accumulate, none near the pole). -/
theorem riemannZeta_zeros_finite_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hK.elim_nhds_subcover t (fun z _ => ht z)
  refine (I.finite_toSet.biUnion fun z _ => hfin z).subset ?_
  rintro ρ ⟨hρK, hρ⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ⟩








lemma gfun_analyticAt {s₀ c u z : ℂ} (h : s₀ + c * z ≠ 1) : AnalyticAt ℂ (gfun s₀ c u) z := by
  have h1 := comp_affine_analyticAt h
  have h2 : AnalyticAt ℂ (fun _ : ℂ => u) z := analyticAt_const
  have := h1.mul h2
  exact this










end Zeta23.RvM
end
open Complex Set Filter Topology Metric
open Zeta23
open Zeta23.RvM

theorem Sol_46_solution :
    ∃ A₁ : ℝ, ∀ t : ℝ, 4 ≤ |t| → NhalfR t ≤ A₁ * Real.log (|t| + 3) := by
  obtain ⟨A, C, hC, hgrowth⟩ := zeta_growth_right
  have hL := zeta_lower_bound_two
  set A' : ℝ := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  -- constants
  set r : ℝ := 0.84 with hr
  set R : ℝ := 0.95 with hR
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  refine ⟨1 / Real.log (R / r) * (|Real.log (3 * C)| + 2 * A'), fun t ht => ?_⟩
  -- centre and rescaling
  set c₀ : ℂ := 2 + (t + 1/2 : ℝ) * I with hc₀
  set κ : ℂ := ((19/10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hζc₀ : (1/3 : ℝ) ≤ ‖riemannZeta c₀‖ := by simpa [hc₀] using hL (t + 1/2)
  have hζc₀ne : riemannZeta c₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζc₀; norm_num at hζc₀
  set u : ℂ := (riemannZeta c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hζc₀ne
  have hnu : ‖u‖ ≤ 3 := by
    rw [hu, norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  set g : ℂ → ℂ := gfun c₀ κ u with hg
  -- geometry: ‖c₀ + κ z - 1‖ ≥ |t + 1/2| - 1.9 ‖z‖
  have hc₀1 : |t + 1/2| ≤ ‖c₀ - 1‖ := by
    have : (c₀ - 1).im = t + 1/2 := by simp [hc₀]
    rw [← this]; exact Complex.abs_im_le_norm _
  have ht' : 3.5 ≤ |t + 1/2| := by
    rcases le_abs'.mp ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 1 → |t + 1/2| - 1.9 * ‖z‖ ≤ ‖c₀ + κ * z - 1‖ := by
    intro z hz
    have h1 : ‖c₀ - 1‖ - ‖κ * z‖ ≤ ‖c₀ + κ * z - 1‖ := by
      have := norm_sub_norm_le (c₀ - 1) (-(κ * z))
      rw [norm_neg] at this
      have e : c₀ - 1 - -(κ * z) = c₀ + κ * z - 1 := by ring
      rw [e] at this; linarith
    rw [norm_mul, hnormκ] at h1; linarith
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 1 → c₀ + κ * z ≠ 1 := by
    intro z hz h
    have := hdist z hz
    rw [h, sub_self, norm_zero] at this
    nlinarith
  -- hypotheses of ZerosBound
  have hfAnalytic : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_closedBall, _root_.dist_zero_right] at hz
    exact gfun_analyticAt (hne1 z hz)
  have hg0 : g 0 = 1 := by simp [hg, gfun, hu, hζc₀ne]
  have hfin : (SetOfZeros 1 g).Finite := by
    have hK := riemannZeta_zeros_finite_of_isCompact (isCompact_closedBall c₀ (1.9 : ℝ))
    refine (hK.image fun ρ => (ρ - c₀) / κ).subset ?_
    rintro z ⟨hz, hgz⟩
    refine ⟨c₀ + κ * z, ⟨?_, hne1 z hz, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]; nlinarith [norm_nonneg z]
    · simpa [hg, gfun, hu0] using hgz
    · show (c₀ + κ * z - c₀) / κ = z
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hκ0]
  set B : ℝ := 3 * C * (|t| + 6) ^ A' with hB
  have hBpos : 0 < B := by positivity
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num [hR])
    set s : ℂ := c₀ + κ * z with hs
    have hsre : (0.15:ℝ) ≤ s.re := by
      have : s.re = 2 + 1.9 * z.re := by norm_num [hs, hc₀, hκ]
      rw [this]
      obtain ⟨h1, -⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
      rw [hR] at h1; nlinarith
    have hs1 : 1 ≤ ‖s - 1‖ := by have := hdist z hz1; rw [hR] at hz; nlinarith
    have hsim : |s.im| + 3 ≤ |t| + 6 := by
      have : s.im = t + 1/2 + 1.9 * z.im := by norm_num [hs, hc₀, hκ]
      rw [this]
      have hzi := (abs_im_le_norm z).trans hz; rw [hR] at hzi
      have h1 := abs_add_le (t + 1/2) (1.9 * z.im)
      have h2 : |1.9 * z.im| ≤ 1.9 * 0.95 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.9)]; nlinarith
      have h3 : |t + 1/2| ≤ |t| + 1/2 := by simpa using abs_add_le t (1/2)
      linarith
    have h1 : ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A := hgrowth s hsre hs1
    have hbase : 1 ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
    have h2 : (|s.im| + 3) ^ A ≤ (|s.im| + 3) ^ A' := Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)
    have h3 : (|s.im| + 3) ^ A' ≤ (|t| + 6) ^ A' := Real.rpow_le_rpow (by linarith [abs_nonneg s.im]) hsim hA'0
    calc ‖g z‖ = ‖riemannZeta s‖ * ‖u‖ := by simp [hg, gfun, hs]
      _ ≤ (C * (|t| + 6) ^ A') * 3 := by
          apply mul_le_mul (h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hC.le))) hnu (norm_nonneg _)
          positivity
      _ = B := by rw [hB]; ring
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) (by norm_num [hr])
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz
  -- the window's β ≥ 1/2 part maps injectively into the zero finset of g
  set W : Set ℂ := zetaZeroConfig.window t (t + 1) ∩ {ρ | 1/2 ≤ ρ.re} with hW
  have hWfin : W.Finite := (zetaZeroConfig.window_finite t (t + 1)).subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀) / κ with hφ
  have hφinj : Function.Injective φ := by
    intro a b h; simp only [hφ] at h
    have := congrArg (fun w => c₀ + κ * w) h
    simpa [mul_div_cancel₀ _ hκ0] using this
  have hφinv : ∀ ρ, c₀ + κ * φ ρ = ρ := by intro ρ; simp only [hφ]; field_simp; ring
  have hmemS : ∀ ρ ∈ W, φ ρ ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset := by
    rintro ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩
    simp only [Set.Finite.mem_toFinset]
    have hρ : IsNontrivialZero ρ := hρZ
    refine ⟨?_, ?_⟩
    · -- ‖φ ρ‖ ≤ 0.84
      simp only [hφ, norm_div, hnormκ]
      rw [div_le_iff₀ (by norm_num), hr]
      have hre : (ρ - c₀).re = ρ.re - 2 := by simp [hc₀]
      have him : (ρ - c₀).im = ρ.im - (t + 1/2) := by simp [hc₀]
      have hsq : ‖ρ - c₀‖ ^ 2 ≤ (0.84 * 1.9) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have := hρ.2.2; have := hρre.out
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
    · show g (φ ρ) = 0
      simp only [hg, gfun, hφinv]; rw [hρ.1, zero_mul]
  have hmult : ∀ ρ ∈ W, (zeroMult ρ : ℝ) = (analyticOrderNatAt g (φ ρ) : ℝ) := by
    rintro ρ ⟨⟨hρZ, -, -⟩, -⟩
    have hρ : IsNontrivialZero ρ := hρZ
    rw [analyticOrderNatAt_gfun hκ0 hu0 (by rw [hφinv]; exact hρ.not_trivial.2), hφinv]
  -- compare the sums
  have hsum : NhalfR t ≤ ((∑ ρ' ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset,
      analyticOrderNatAt g ρ' : ℕ) : ℝ) := by
    unfold NhalfR
    rw [← hW, finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt g w : ℝ))
        (fun a _ b _ h => hφinj h)]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      exact hmemS ρ (hWfin.mem_toFinset.mp hρ)
    · intros; positivity
  -- log B ≤ (|log 3C| + 2A') log(|t|+3)
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  have hlog6 : Real.log (|t| + 6) ≤ 2 * Real.log (|t| + 3) := by
    rw [← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by positivity); nlinarith [abs_nonneg t]
  have hlogB : Real.log B ≤ (|Real.log (3 * C)| + 2 * A') * Real.log (|t| + 3) := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have h1 := le_abs_self (Real.log (3 * C))
    have h2 : |Real.log (3 * C)| ≤ |Real.log (3 * C)| * Real.log (|t| + 3) :=
      le_mul_of_one_le_right (abs_nonneg _) hlog3
    have h3 : A' * Real.log (|t| + 6) ≤ A' * (2 * Real.log (|t| + 3)) :=
      mul_le_mul_of_nonneg_left hlog6 hA'0
    linarith
  calc NhalfR t ≤ _ := hsum
    _ ≤ 1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
    _ ≤ 1 / Real.log (R / r) * ((|Real.log (3 * C)| + 2 * A') * Real.log (|t| + 3)) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
    _ = _ := by ring

end

-- ----- statement stub Zeta23.RvM.half_count_large -----
section

open Complex Set Filter Topology Metric
open Zeta23
open Zeta23.RvM

theorem Zeta23.RvM.half_count_large :
    ∃ A₁ : ℝ, ∀ t : ℝ, 4 ≤ |t| → NhalfR t ≤ A₁ * Real.log (|t| + 3) := by port_exact_reverting @Sol_46_solution

end

-- ===== Solution of Zeta23.ZeroConfig.N_le_two_mul_half =====
section

-- from Zeta23.Defs.Counting
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs/Counting.lean — elementary counting facts for an abstract ZeroConfig.
[eq:trivialchain] at the abstract level; Statement.lean transfers it to ζ.
-/

open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)





/-- Monotonicity of Σ m_ρ over finite subsets of a window. -/
lemma finsum_mult_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) :
    ∑ᶠ ρ ∈ s, Z.mult ρ ≤ ∑ᶠ ρ ∈ t, Z.mult ρ := by
  have htf : t.Finite := (Z.window_finite T₁ T₂).subset ht
  have hsf : s.Finite := htf.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum _ hsf, finsum_mem_eq_finite_toFinset_sum _ htf]
  apply Finset.sum_le_sum_of_subset
  exact Set.Finite.toFinset_subset_toFinset.mpr hst





end Zeta23.ZeroConfig
end
end

-- from Zeta23.RvM.Halving
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/Halving.lean — the reflection-halving lemma.

For an abstract zero configuration Z (invariant under ρ ↦ 1 − ρ̄ with equal multiplicities,
Zeta23/Defs.lean), the zeros in a window T₁ < γ ≤ T₂ with β < 1/2 are mapped injectively by the
reflection onto zeros in the same window with β > 1/2, preserving multiplicity. Hence
    N(T₁,T₂) ≤ 2 · Σ_{window, β ≥ 1/2} m_ρ.
Used in Zeta23/RvM/LocalCount.lean — it lets the Jensen/ZerosBound disc (centre
2 + (t+½)i, radius 1.9·0.84) cover only {1/2 ≤ σ ≤ 1}, so ζ is never evaluated left of σ = 0.19
and the σ > 0 growth bound of Zeta23/RvM/ZetaGrowth.lean suffices (no functional equation / Stirling).
The statement is ℝ-valued to save casts downstream.
-/

open Set

noncomputable section

namespace Zeta23

@[simp] lemma reflect_re (ρ : ℂ) : (reflect ρ).re = 1 - ρ.re := by simp [reflect]
@[simp] lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]

@[simp] lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by
  simp [reflect]

lemma reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_reflect

namespace ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma reflect_mem_window {ρ : ℂ} (h : ρ ∈ Z.window T₁ T₂) : reflect ρ ∈ Z.window T₁ T₂ :=
  ⟨Z.reflect_mem ρ h.1, by simpa [reflect_im] using h.2⟩


end ZeroConfig
end Zeta23
end
open Set
open Zeta23
open ZeroConfig
variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

theorem Sol_47_solution :
    (Z.N T₁ T₂ : ℝ) ≤ 2 * ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re}, (Z.mult ρ : ℝ) := by
  have hW : (Z.window T₁ T₂).Finite := Z.window_finite T₁ T₂
  set A := Z.window T₁ T₂ ∩ {ρ | ρ.re < 1 / 2} with hAdef
  set B := Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re} with hBdef
  have hA : A.Finite := hW.subset inter_subset_left
  have hB : B.Finite := hW.subset inter_subset_left
  have hWAB : Z.window T₁ T₂ = A ∪ B := by
    ext ρ
    simp only [hAdef, hBdef, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      rcases lt_or_ge ρ.re (1 / 2) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [mem_setOf_eq] at h1 h2
    linarith
  have hN : Z.N T₁ T₂ = ∑ᶠ ρ ∈ A, Z.mult ρ + ∑ᶠ ρ ∈ B, Z.mult ρ := by
    unfold ZeroConfig.N
    rw [hWAB, finsum_mem_union hdisj hA hB]
  have himage : reflect '' A ⊆ B := by
    rintro _ ⟨ρ, ⟨hρW, hlt⟩, rfl⟩
    refine ⟨Z.reflect_mem_window T₁ T₂ hρW, ?_⟩
    simp only [mem_setOf_eq, reflect_re] at hlt ⊢
    linarith
  have hAB : ∑ᶠ ρ ∈ A, Z.mult ρ ≤ ∑ᶠ ρ ∈ B, Z.mult ρ := by
    calc ∑ᶠ ρ ∈ A, Z.mult ρ = ∑ᶠ ρ ∈ A, Z.mult (reflect ρ) :=
          finsum_mem_congr rfl (fun ρ hρ => (Z.mult_reflect ρ hρ.1.1).symm)
      _ = ∑ᶠ σ ∈ reflect '' A, Z.mult σ := (finsum_mem_image reflect_injective.injOn).symm
      _ ≤ ∑ᶠ σ ∈ B, Z.mult σ := Z.finsum_mult_mono T₁ T₂ himage inter_subset_left
  have hcast : (∑ᶠ ρ ∈ B, (Z.mult ρ : ℝ)) = ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
      Nat.cast_sum]
  rw [hcast, hN]
  have hAB' : ((∑ᶠ ρ ∈ A, Z.mult ρ : ℕ) : ℝ) ≤ ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    exact_mod_cast hAB
  push_cast
  linarith

end

-- ----- statement stub Zeta23.ZeroConfig.N_le_two_mul_half -----
section

open Set
open Zeta23
open ZeroConfig
variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

theorem Zeta23.ZeroConfig.N_le_two_mul_half :
    (Z.N T₁ T₂ : ℝ) ≤ 2 * ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re}, (Z.mult ρ : ℝ) := by port_exact_reverting @Sol_47_solution

end

-- ===== Solution of Zeta23.RvM.zeta_local_zero_count =====
section

-- from Zeta23.Defs.Counting
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs/Counting.lean — elementary counting facts for an abstract ZeroConfig.
[eq:trivialchain] at the abstract level; Statement.lean transfers it to ζ.
-/

open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)


















end Zeta23.ZeroConfig
end
end

-- from Zeta23.Statement
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement.lean — the statement layer.

Canonical text: the paper, §1 [Results], [eq:trivialchain], [thm:A], [thm:B], [thm:C].

It (1) defines nontrivial zeros, multiplicity (via analyticOrderAt) and the six counting functions of
§1 directly against Mathlib; (2) packages the "seam" facts needed to view them as an abstract
Zeta23.ZeroConfig (structure ZetaSeam — classical facts about ζ, established from Mathlib elsewhere in
the repository, not paper inputs); (3) states Theorems A, B, C in ε-form (fixed λ ∈ (0,1) with
constant H(λ), F(λ), then the 2/3, 1/2, 3/4 liminf wrappers via λ → 1⁻);
(4) proves the sanity anchors connecting to Mathlib's RiemannHypothesis and [eq:trivialchain].
-/

open scoped BigOperators ComplexConjugate
open Complex Set

noncomputable section

namespace Zeta23

/-! ## 1. Nontrivial zeros and multiplicity, against Mathlib -/










/-! ## 2. The seam: ζ's zeros as an abstract ZeroConfig -/



section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)

@[simp] lemma zetaZeros_carrier : (zetaZeros hs).carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeros_mult : (zetaZeros hs).mult = zeroMult := rfl
@[simp] lemma zetaZeros_simple : (zetaZeros hs).simple = {ρ | zeroMult ρ = 1} := rfl

lemma zetaZeros_window : (zetaZeros hs).window T₁ T₂ = zerosIn T₁ T₂ := by
  ext ρ; simp [ZeroConfig.window, zerosIn]

@[simp] lemma zetaZeros_N : (zetaZeros hs).N T₁ T₂ = Ncount T₁ T₂ := by
  simp [ZeroConfig.N, Ncount, zetaZeros_window]
@[simp] lemma zetaZeros_Nd : (zetaZeros hs).Nd T₁ T₂ = Ndist T₁ T₂ := by
  simp [ZeroConfig.Nd, Ndist, zetaZeros_window]
@[simp] lemma zetaZeros_N0 : (zetaZeros hs).N0 T₁ T₂ = N0 T₁ T₂ := by
  simp [ZeroConfig.N0, N0, zetaZeros_window, ZeroConfig.onLine]
@[simp] lemma zetaZeros_N0star : (zetaZeros hs).N0star T₁ T₂ = N0star T₁ T₂ := by
  simp [ZeroConfig.N0star, N0star, zetaZeros_window, ZeroConfig.onLine]
@[simp] lemma zetaZeros_N0s : (zetaZeros hs).N0s T₁ T₂ = N0simple T₁ T₂ := by
  simp [ZeroConfig.N0s, N0simple, zetaZeros_window, ZeroConfig.onLine]
@[simp] lemma zetaZeros_Ns : (zetaZeros hs).Ns T₁ T₂ = Nsimple T₁ T₂ := by
  simp [ZeroConfig.Ns, Nsimple, zetaZeros_window]

end seam_rfl

/-! ## 3. Sanity anchors (connection to Mathlib's existing statement of RH) -/





/-! ## 4. Theorems A, B, C

The headline theorems Zeta23.thmA, thmA_cumulative, thmA_lam, thmB, thmB_cumulative, thmB_lam, thmC,
thmC_cumulative, thmC_lam are proved in Zeta23/Final.lean (their types display the full trust base:
literature explicit formula, Riemann–von Mangoldt, Montgomery–Vaughan, Γ-facts), on top of the
versions Zeta23.thmA_of_traces etc. in Zeta23/Main.lean (thm:traces as an explicit hypothesis). This file
stays light (definitions + anchors) so that it can be read and imported cheaply.

Paper [thm:A], verbatim: "Let 0 < λ ≤ 1 be fixed. There are constants c(λ) > 0 and T₀(λ) such that
for all T ≥ T₀(λ)   N₀*(T,2T) ≥ (H(λ) − c(λ) loglogT/logT) N(T,2T),
and for λ < 1 the factor loglog T may be omitted. In particular
  liminf_{T→∞} N₀*(T,2T)/N(T,2T) ≥ 2/3,   liminf_{T→∞} N₀*(T)/N(T) ≥ 2/3".
Formal target: the ε-forms, for each fixed λ ∈ (0,1) with constant
H(λ) (resp. 2F(λ)−1, F(λ)), which absorb c(λ)/log T; then the 2/3 (resp. 1/2, 3/4) forms via
sup_{λ<1} H(λ) = H(1) = 2/3 etc. The effective c(λ) forms are not stated. -/




end Zeta23
end
end

-- from Zeta23.Statement.SeamClosed
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement/SeamClosed.lean — the ζ-seam is closed.
All four fields of Zeta23.ZetaSeam are theorems of Mathlib:
  one_le_mult, finite_window  — Zeta23/Statement/Seam.lean ;
  reflect_zero, mult_reflect  — Zeta23/ZetaReflect.lean (Schwarz reflection
                                 riemannZeta_conj + functional equation at the analyticOrderAt level).
Hence the abstract ZeroConfig of ζ's nontrivial zeros and [eq:trivialchain] are hypothesis-free.
-/

noncomputable section

namespace Zeta23



@[simp] lemma zetaZeroConfig_carrier : zetaZeroConfig.carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeroConfig_mult : zetaZeroConfig.mult = zeroMult := rfl

@[simp] lemma zetaZeroConfig_N (T₁ T₂ : ℝ) : zetaZeroConfig.N T₁ T₂ = Ncount T₁ T₂ :=
  zetaZeros_N _ _ _
@[simp] lemma zetaZeroConfig_N0star (T₁ T₂ : ℝ) : zetaZeroConfig.N0star T₁ T₂ = N0star T₁ T₂ :=
  zetaZeros_N0star _ _ _
@[simp] lemma zetaZeroConfig_N0s (T₁ T₂ : ℝ) : zetaZeroConfig.N0s T₁ T₂ = N0simple T₁ T₂ :=
  zetaZeros_N0s _ _ _
@[simp] lemma zetaZeroConfig_Nd (T₁ T₂ : ℝ) : zetaZeroConfig.Nd T₁ T₂ = Ndist T₁ T₂ :=
  zetaZeros_Nd _ _ _



end Zeta23
end
end

-- from Zeta23.RvM.LocalCount
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/LocalCount.lean

H-RvM's local count for Mathlib's ζ:  N(t, t+1] ≤ A₀ log(|t| + 3) for all real t
(= Zeta23.RiemannVonMangoldt.local_count at Z := zetaZeroConfig; [Tit86, Thm 9.2]).

Route (never evaluating ζ left of σ = 0.19, so no Stirling is needed):
 * count only zeros with β ≥ 1/2 and double (Zeta23.ZeroConfig.N_le_two_mul_half, Zeta23/RvM/Halving.lean,
   via the ρ ↦ 1−ρ̄ symmetry);
 * Jensen-type zero count on a disc: the ported PNT+ `ZerosBound` (Zeta23/FromPNTPlus/StrongPNTPrefix.lean,
   Apache-2.0) applied to g(w) := ζ(c₀ + 1.9 w)/ζ(c₀), c₀ := 2 + (t+½)i, r = 0.84, R = 0.95:
   the β ≥ 1/2 part of the window lies in ‖w‖ ≤ 0.84 (1.5² + 0.5² ≤ (1.9·0.84)²), the big disc stays in
   σ ≥ 0.195 and at distance ≥ 1 from the pole for |t| ≥ 4;
 * ζ-growth ‖ζ(s)‖ ≤ C(|Im s|+3)^A on σ ≥ 0.15, ‖s−1‖ ≥ 1 and ‖ζ(2+it)‖ ≥ 1/3
   (Zeta23.RvM.zeta_growth_right / zeta_lower_bound_two, Zeta23/RvM/ZetaGrowth.lean);
 * |t| < 4 by the finite constant N(−4, 5].
-/


open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM











/-- small heights: N(t,t+1] ≤ N(−4,5] for |t| ≤ 4. -/
theorem count_small (t : ℝ) (ht : |t| ≤ 4) : (Ncount t (t + 1) : ℝ) ≤ Ncount (-4) 5 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hsub : zetaZeroConfig.window t (t + 1) ⊆ zetaZeroConfig.window (-4) 5 := by
    rintro ρ ⟨hρ, ha, hb⟩; exact ⟨hρ, by linarith, by linarith⟩
  have h' : zetaZeroConfig.N t (t + 1) ≤ zetaZeroConfig.N (-4) 5 :=
    zetaZeroConfig.finsum_mult_mono (-4) 5 hsub subset_rfl
  rw [zetaZeroConfig_N, zetaZeroConfig_N] at h'
  exact_mod_cast h'



end Zeta23.RvM
end
open Complex Set Filter Topology Metric
open Zeta23
open Zeta23.RvM

theorem Sol_48_solution : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₁, hA₁⟩ := half_count_large
  set K : ℝ := (Ncount (-4) 5 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (max (2 * A₁) K), le_max_left _ _, fun t => ?_⟩
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  have hhalf : (Ncount t (t + 1) : ℝ) ≤ 2 * NhalfR t := by
    have := zetaZeroConfig.N_le_two_mul_half t (t + 1)
    simpa [NhalfR, zetaZeroConfig_N] using this
  rcases le_or_gt 4 |t| with ht | ht
  · calc (Ncount t (t + 1) : ℝ) ≤ 2 * NhalfR t := hhalf
      _ ≤ 2 * (A₁ * Real.log (|t| + 3)) := by
          have := hA₁ t ht; nlinarith
      _ = (2 * A₁) * Real.log (|t| + 3) := by ring
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_left _ _) (le_max_right _ _)
  · calc (Ncount t (t + 1) : ℝ) ≤ K := count_small t ht.le
      _ ≤ K * Real.log (|t| + 3) := le_mul_of_one_le_right hK0 hlog3
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_right _ _) (le_max_right _ _)

end

-- ----- statement stub Zeta23.RvM.zeta_local_zero_count -----
section

open Complex Set Filter Topology Metric
open Zeta23
open Zeta23.RvM

theorem Zeta23.RvM.zeta_local_zero_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by port_exact_reverting @Sol_48_solution

end

-- ===== Solution of ConnesRZ.actual_zero_reciprocal_square_summable =====
section

set_option autoImplicit false
open scoped BigOperators

noncomputable section
namespace Zeta23.Tail
theorem LocalCount.ofWindowCount (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    LocalCount (fun ρ : Z.carrier => (ρ : ℂ).im) (fun ρ : Z.carrier => Z.mult ρ) A₀ where
  one_le := hA₀
  window t s hs := by
    classical
    refine le_trans ?_ (hloc t)
    have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨ρ.2, hs ρ hρ⟩
    have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
    rw [Finset.sum_map] at h
    exact_mod_cast h


end Zeta23.Tail
noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Set Filter MeasureTheory

/-! ### γ_ρ bookkeeping -/

lemma gammaOf_re (ρ : ℂ) : (gammaOf ρ).re = ρ.im := by
  simp [gammaOf, Complex.div_I]

lemma gammaOf_im (ρ : ℂ) : (gammaOf ρ).im = 1 / 2 - ρ.re := by
  simp [gammaOf, Complex.div_I]

lemma abs_im_le_norm_gammaOf (ρ : ℂ) : |ρ.im| ≤ ‖gammaOf ρ‖ := by
  rw [← gammaOf_re]; exact Complex.abs_re_le_norm _

/-- For a point of the open strip, |Im γ_ρ| < 1/2. -/
lemma abs_gammaOf_im_lt {ρ : ℂ} (h : 0 < ρ.re ∧ ρ.re < 1) : |(gammaOf ρ).im| < 1 / 2 := by
  rw [gammaOf_im, abs_lt]; constructor <;> linarith [h.1, h.2]

/-- For a point of the closed strip, |Im γ_ρ| ≤ 1/2. -/
lemma abs_gammaOf_im_le {ρ : ℂ} (h : 0 ≤ ρ.re ∧ ρ.re ≤ 1) : |(gammaOf ρ).im| ≤ 1 / 2 := by
  rw [gammaOf_im, abs_le]; constructor <;> linarith [h.1, h.2]

/-! ### The weight series Σ_{n∈ℤ} log(|n|+3)/(1+n²) -/

/-- log(|n| + 3)/(1 + n²) ≤ 4 |n|^{−3/2} for n ≠ 0. -/
lemma weight_le (n : ℤ) (hn : n ≠ 0) :
    Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) ≤ 4 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn0 : (0 : ℝ) < |(n : ℝ)| := by linarith
  -- log y ≤ 2 √y and |n| + 3 ≤ 4|n|, so log(|n|+3) ≤ 2√(4|n|) = 4√|n|
  have h1 := Real.log_le_rpow_div (show (0:ℝ) ≤ |(n:ℝ)| + 3 by positivity)
    (show (0:ℝ) < 1/2 by norm_num)
  have h2 : (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) ≤ (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h3 : (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) = 2 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn0.le, show (4:ℝ) ^ (1/2:ℝ) = 2 by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
  have hA : Real.log (|(n : ℝ)| + 3) ≤ 4 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    have : (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) := by ring
    rw [this] at h1; rw [h3] at h2; linarith
  have hB : 1 / (1 + (n : ℝ) ^ 2) ≤ |(n : ℝ)| ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hn0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  calc Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)
      = Real.log (|(n : ℝ)| + 3) * (1 / (1 + (n : ℝ) ^ 2)) := by ring
    _ ≤ (4 * |(n : ℝ)| ^ (1 / 2 : ℝ)) * |(n : ℝ)| ^ (-2 : ℝ) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = 4 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

lemma summable_weight :
    Summable (fun n : ℤ => Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (show (1:ℝ) < 3/2 by norm_num)).mul_left 4) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have h0 : 0 ≤ Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) :=
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact weight_le n hn

/-- The total weight W := Σ'_{n∈ℤ} log(|n|+3)/(1+n²). -/
def totalWeight : ℝ := ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)

/-! ### zero_sum_inv_sq -/

/-- unit-window key of an ordinate: n := ⌈y⌉ − 1, so that n < y ≤ n + 1. -/
def key (y : ℝ) : ℤ := ⌈y⌉ - 1

lemma key_lt (y : ℝ) : (key y : ℝ) < y := by
  have := Int.ceil_lt_add_one y; unfold key; push_cast; linarith

lemma le_key_add_one (y : ℝ) : y ≤ (key y : ℝ) + 1 := by
  have := Int.le_ceil y; unfold key; push_cast; linarith

/-- if n < y ≤ n+1 then 1 + y² ≥ (1 + n²)/4. -/
lemma one_add_sq_ge {y : ℝ} {n : ℤ} (h1 : (n : ℝ) < y) (h2 : y ≤ (n : ℝ) + 1) :
    (1 + (n : ℝ) ^ 2) / 4 ≤ 1 + y ^ 2 := by
  rcases le_or_gt 0 (n : ℝ) with hn | hn
  · nlinarith
  · have hn' : n < 0 := by exact_mod_cast hn
    have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hy : ((n : ℝ) + 1) ^ 2 ≤ y ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0:ℝ) ≤ -(y + ((n : ℝ) + 1)))]
    nlinarith [hy, sq_nonneg ((n : ℝ) + 4 / 3)]

/-! ### The generic theorems (any ZeroConfig with the local count) -/

/-- **Σ_ρ m_ρ/(1+|γ_ρ|²) converges** for ANY zero configuration with a two-sided local count
N(t,t+1] ≤ A₀ log(|t|+3) (dyadic/unit-window summation of the local count). -/
theorem zero_sum_inv_sq_gen (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc' : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    Summable (fun ρ : Z.carrier =>
      (Z.mult ρ : ℝ) / (1 + Complex.normSq (gammaOf ρ))) := by
  classical
  have hLC := Tail.LocalCount.ofWindowCount Z hA₀ hloc'
  have hW := summable_weight
  refine summable_of_sum_le (c := 4 * A₀ * totalWeight) (fun ρ => div_nonneg (Nat.cast_nonneg _)
    (by linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))])) fun s => ?_
  -- group by the window key of Im ρ
  set κ : Z.carrier → ℤ := fun ρ => key (ρ : ℂ).im with hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ) (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  have hfiber : ∀ n ∈ s.image κ,
      ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf ρ))
        ≤ 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by
    intro n _
    have hwin := hLC.window n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
      simp only [Finset.mem_filter] at hρ
      rw [← hρ.2]; exact ⟨key_lt _, le_key_add_one _⟩)
    have hpt : ∀ ρ ∈ s.filter (fun ρ => κ ρ = n),
        (Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf ρ))
          ≤ (4 / (1 + (n : ℝ) ^ 2)) * (Z.mult ρ : ℝ) := by
      intro ρ hρ
      simp only [Finset.mem_filter] at hρ
      have h1 : (n : ℝ) < (ρ : ℂ).im := by rw [← hρ.2]; exact key_lt _
      have h2 : (ρ : ℂ).im ≤ (n : ℝ) + 1 := by rw [← hρ.2]; exact le_key_add_one _
      have hge := one_add_sq_ge h1 h2
      have hnorm : 1 + ((ρ : ℂ).im) ^ 2 ≤ 1 + Complex.normSq (gammaOf ρ) := by
        rw [Complex.normSq_apply, gammaOf_re]; nlinarith [sq_nonneg ((gammaOf (ρ:ℂ)).im)]
      have hm : (0 : ℝ) ≤ Z.mult (ρ : ℂ) := Nat.cast_nonneg _
      have hN0 : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by
        linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
      have hinv : 1 / (1 + Complex.normSq (gammaOf (ρ : ℂ))) ≤ 4 / (1 + (n : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hN0 (by positivity)]; nlinarith [hge, hnorm]
      calc (Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf ρ))
          = (Z.mult (ρ : ℂ) : ℝ) * (1 / (1 + Complex.normSq (gammaOf (ρ : ℂ)))) := by ring
        _ ≤ (Z.mult (ρ : ℂ) : ℝ) * (4 / (1 + (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hinv hm
        _ = (4 / (1 + (n : ℝ) ^ 2)) * (Z.mult ρ : ℝ) := by ring
    calc ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf ρ))
        ≤ ∑ ρ ∈ s with κ ρ = n, (4 / (1 + (n : ℝ) ^ 2)) * (Z.mult ρ : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (4 / (1 + (n : ℝ) ^ 2)) * ∑ ρ ∈ s with κ ρ = n, (Z.mult ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (4 / (1 + (n : ℝ) ^ 2)) * (A₀ * Real.log (|(n:ℝ)| + 3)) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) := by ring
  calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n, (Z.mult (ρ : ℂ) : ℝ) / (1 + Complex.normSq (gammaOf ρ))
      ≤ ∑ n ∈ s.image κ, 4 * A₀ * (Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2)) :=
        Finset.sum_le_sum hfiber
    _ = 4 * A₀ * ∑ n ∈ s.image κ, Real.log (|(n : ℝ)| + 3) / (1 + (n : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * A₀ * totalWeight := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact hW.sum_le_tsum _ fun n _ =>
          div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)


end WeilEF
end Zeta23

theorem Sol_49_solution : Summable (fun ρ : {z : ℂ // ConnesRZ.IsCriticalZero z} =>
      (ConnesRZ.zeroMult ρ.1 : ℝ) / (1 + Complex.normSq ((ρ.1 - 1 / 2) / Complex.I))) := by
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zeta_local_zero_count
  exact Zeta23.WeilEF.zero_sum_inv_sq_gen (Zeta23.zetaZeros Zeta23.zetaSeam)
    hA₀ (fun t => hloc t)



end 
end 
end

-- ----- statement stub ConnesRZ.actual_zero_reciprocal_square_summable -----
section

theorem ConnesRZ.actual_zero_reciprocal_square_summable : Summable (fun ρ : {z : ℂ // ConnesRZ.IsCriticalZero z} =>
      (ConnesRZ.zeroMult ρ.1 : ℝ) / (1 + Complex.normSq ((ρ.1 - 1 / 2) / Complex.I))) := by port_exact_reverting @Sol_49_solution

end

-- ===== Solution of WeilDefect.ConnesNative.actual_Green_column_energy_summable =====
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex MeasureTheory Set ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical Topology Interval ComplexConjugate
noncomputable section
namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology









































































































































































































































































































































































end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect






















































































































































end WeilDefect.ConnesNative


namespace WeilDefect
attribute [local instance 1100] NormedSpace.complexToReal
open Filter Set Bornology
theorem norm_dirichletRightBasis_le_one
    (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-t) t) :
    ‖dirichletRightBasis t x‖ ≤ 1 := by
  have hspos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have ha0 : 0 ≤ (t + x) / 2 := by linarith [hx.1]
  have hat : (t + x) / 2 ≤ t := by linarith [hx.2]
  have hs0 : 0 ≤ Real.sinh ((t + x) / 2) :=
    Real.sinh_nonneg_iff.mpr ha0
  have hsle :
      Real.sinh ((t + x) / 2) ≤ Real.sinh t :=
    Real.sinh_le_sinh.mpr hat
  have hdiv :
      Real.sinh ((t + x) / 2) / Real.sinh t ≤ 1 := by
    rw [div_le_one hspos]
    exact hsle
  rw [dirichletRightBasis, Complex.ofRealCLM_apply,
    Complex.norm_real, Real.norm_eq_abs]
  rw [dirichletRightReal, abs_of_nonneg (div_nonneg hs0 hspos.le)]
  exact hdiv

theorem norm_dirichletLeftBasis_le_one
    (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-t) t) :
    ‖dirichletLeftBasis t x‖ ≤ 1 := by
  have hspos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have ha0 : 0 ≤ (t - x) / 2 := by linarith [hx.2]
  have hat : (t - x) / 2 ≤ t := by linarith [hx.1]
  have hs0 : 0 ≤ Real.sinh ((t - x) / 2) :=
    Real.sinh_nonneg_iff.mpr ha0
  have hsle :
      Real.sinh ((t - x) / 2) ≤ Real.sinh t :=
    Real.sinh_le_sinh.mpr hat
  have hdiv :
      Real.sinh ((t - x) / 2) / Real.sinh t ≤ 1 := by
    rw [div_le_one hspos]
    exact hsle
  rw [dirichletLeftBasis, Complex.ofRealCLM_apply,
    Complex.norm_real, Real.norm_eq_abs]
  rw [dirichletLeftReal, abs_of_nonneg (div_nonneg hs0 hspos.le)]
  exact hdiv

theorem problemOneGreenDenom_re_lower
    (gamma : ℂ)
    (hstrip : |gamma.im| ≤ 1 / 2) :
    gamma.re ^ 2 ≤ (problemOneGreenDenom gamma).re := by
  have himlo : -(1 / 2 : ℝ) ≤ gamma.im := (abs_le.mp hstrip).1
  have himhi : gamma.im ≤ (1 / 2 : ℝ) := (abs_le.mp hstrip).2
  simp [problemOneGreenDenom, pow_two, Complex.mul_re]
  nlinarith

theorem problemOneGreenDenom_norm_lower
    (gamma : ℂ)
    (hstrip : |gamma.im| ≤ 1 / 2) :
    gamma.re ^ 2 ≤ ‖problemOneGreenDenom gamma‖ := by
  calc
    gamma.re ^ 2
        ≤ (problemOneGreenDenom gamma).re :=
      problemOneGreenDenom_re_lower gamma hstrip
    _ ≤ |(problemOneGreenDenom gamma).re| := le_abs_self _
    _ ≤ ‖problemOneGreenDenom gamma‖ := Complex.abs_re_le_norm _

theorem norm_problemOne_source_le
    (t x : ℝ) (gamma : ℂ)
    (ht : 0 ≤ t)
    (hstrip : |gamma.im| ≤ 1 / 2)
    (hx : x ∈ Set.Icc (-t) t) :
    ‖realExpMode (problemOneFreq gamma) x‖
      ≤ Real.exp (t / 2) := by
  have hxabs : |x| ≤ t := by
    rw [abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have himabs : |gamma.im| ≤ (1 / 2 : ℝ) := hstrip
  have hmul : x * gamma.im ≤ t / 2 := by
    calc
      x * gamma.im ≤ |x * gamma.im| := le_abs_self _
      _ = |x| * |gamma.im| := abs_mul _ _
      _ ≤ t * (1 / 2 : ℝ) := by gcongr
      _ = t / 2 := by ring
  simp only [realExpMode, problemOneFreq, Complex.norm_exp]
  apply Real.exp_monotone
  simp [Complex.mul_re, Complex.mul_im]
  ring_nf at *
  exact hmul

theorem norm_dirichletProblemOneColumn_le
    (t x : ℝ) (gamma : ℂ)
    (ht : 0 < t)
    (hstrip : |gamma.im| ≤ 1 / 2)
    (hx : x ∈ Set.Icc (-t) t) :
    ‖dirichletProblemOneColumn t gamma x‖
      ≤
    3 * Real.exp (t / 2) * ‖problemOneGreenQ gamma‖ := by
  have hsx :=
    norm_problemOne_source_le t x gamma ht.le hstrip hx
  have hst :
      ‖realExpMode (problemOneFreq gamma) t‖ ≤ Real.exp (t / 2) := by
    apply norm_problemOne_source_le t t gamma ht.le hstrip
    exact ⟨by linarith, le_rfl⟩
  have hsnt :
      ‖realExpMode (problemOneFreq gamma) (-t)‖ ≤ Real.exp (t / 2) := by
    apply norm_problemOne_source_le t (-t) gamma ht.le hstrip
    exact ⟨le_rfl, by linarith⟩
  have hR := norm_dirichletRightBasis_le_one t x ht hx
  have hL := norm_dirichletLeftBasis_le_one t x ht hx
  unfold dirichletProblemOneColumn
  calc
    ‖problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) x
        + (-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) t) *
            dirichletRightBasis t x
        + (-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) (-t)) *
            dirichletLeftBasis t x‖
        ≤
      ‖problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) x‖
        + ‖(-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) t) *
            dirichletRightBasis t x‖
        + ‖(-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) (-t)) *
            dirichletLeftBasis t x‖ := by
          calc
            ‖(problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) x
                + (-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) t) *
                    dirichletRightBasis t x)
                + (-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) (-t)) *
                    dirichletLeftBasis t x‖
                ≤
              ‖problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) x
                + (-problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) t) *
                    dirichletRightBasis t x‖
                + ‖(-problemOneGreenQ gamma *
                    realExpMode (problemOneFreq gamma) (-t)) *
                    dirichletLeftBasis t x‖ := norm_add_le _ _
            _ ≤
              (‖problemOneGreenQ gamma * realExpMode (problemOneFreq gamma) x‖
                + ‖(-problemOneGreenQ gamma *
                    realExpMode (problemOneFreq gamma) t) *
                    dirichletRightBasis t x‖)
                + ‖(-problemOneGreenQ gamma *
                    realExpMode (problemOneFreq gamma) (-t)) *
                    dirichletLeftBasis t x‖ := by
                  gcongr
                  exact norm_add_le _ _
    _ ≤
      ‖problemOneGreenQ gamma‖ * Real.exp (t / 2)
        + (‖problemOneGreenQ gamma‖ * Real.exp (t / 2)) * 1
        + (‖problemOneGreenQ gamma‖ * Real.exp (t / 2)) * 1 := by
      simp only [norm_mul, norm_neg]
      gcongr
    _ = 3 * Real.exp (t / 2) * ‖problemOneGreenQ gamma‖ := by
      ring

noncomputable def problemOneGreenPairing
    (t : ℝ) (gamma : ℂ) : ℂ :=
  ∫ x in -t..t,
    star (realExpMode (problemOneFreq gamma) x) *
      dirichletProblemOneColumn t gamma x

noncomputable def problemOneColumnEnergySq
    (t : ℝ) (gamma : ℂ) : ℝ :=
  ‖problemOneGreenPairing t gamma‖

theorem problemOneColumnEnergySq_le
    (t : ℝ) (gamma : ℂ)
    (ht : 0 < t)
    (hstrip : |gamma.im| ≤ 1 / 2) :
    problemOneColumnEnergySq t gamma
      ≤
    (6 * t * (Real.exp (t / 2)) ^ 2) *
      ‖problemOneGreenQ gamma‖ := by
  let E : ℝ := Real.exp (t / 2)
  have hpoint :
      ∀ x ∈ Ι (-t) t,
        ‖star (realExpMode (problemOneFreq gamma) x) *
            dirichletProblemOneColumn t gamma x‖
          ≤ 3 * E ^ 2 * ‖problemOneGreenQ gamma‖ := by
    intro x hx
    have hle : -t ≤ t := by linarith
    have hxioc : x ∈ Set.Ioc (-t) t := by
      simpa [uIoc_of_le hle] using hx
    have hxIcc : x ∈ Set.Icc (-t) t :=
      ⟨hxioc.1.le, hxioc.2⟩
    have hs :=
      norm_problemOne_source_le t x gamma ht.le hstrip hxIcc
    have hF :=
      norm_dirichletProblemOneColumn_le t x gamma ht hstrip hxIcc
    simp only [norm_mul, norm_star]
    calc
      ‖realExpMode (problemOneFreq gamma) x‖ *
          ‖dirichletProblemOneColumn t gamma x‖
          ≤ E * (3 * E * ‖problemOneGreenQ gamma‖) := by
            gcongr
      _ = 3 * E ^ 2 * ‖problemOneGreenQ gamma‖ := by ring
  unfold problemOneColumnEnergySq problemOneGreenPairing
  calc
    ‖∫ x in -t..t,
      star (realExpMode (problemOneFreq gamma) x) *
        dirichletProblemOneColumn t gamma x‖
        ≤
      (3 * E ^ 2 * ‖problemOneGreenQ gamma‖) * |t - (-t)| := by
        exact intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    _ = (6 * t * E ^ 2) * ‖problemOneGreenQ gamma‖ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ t - (-t))]
      ring
    _ = (6 * t * (Real.exp (t / 2)) ^ 2) *
        ‖problemOneGreenQ gamma‖ := by rfl










theorem dirichlet_second_derivative_pairing
    (t : ℝ) (gamma : ℂ)
    (ht : 0 < t) :
    (∫ x in -t..t,
      star (iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x) *
        iteratedDeriv 1 (dirichletProblemOneColumn t gamma) x)
      =
    -(∫ x in -t..t,
      star (iteratedDeriv 2 (dirichletProblemOneColumn t gamma) x) *
        dirichletProblemOneColumn t gamma x) := by
  let F : ℝ → ℂ := dirichletProblemOneColumn t gamma
  let dF : ℝ → ℂ := iteratedDeriv 1 F
  let ddF : ℝ → ℂ := iteratedDeriv 2 F
  have hF : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_dirichletProblemOneColumn t gamma
  have hFcont : Continuous F := hF.continuous
  have hdFcont : Continuous dF := by
    dsimp [dF]
    exact hF.continuous_iteratedDeriv 1 (by norm_num)
  have hddFcont : Continuous ddF := by
    dsimp [ddF]
    exact hF.continuous_iteratedDeriv 2 (by norm_num)
  have hFdiff : Differentiable ℝ F := by
    have h0 :=
      hF.differentiable_iteratedDeriv 0 (by norm_num)
    simpa using h0
  have hdFdiff : Differentiable ℝ dF := by
    dsimp [dF]
    exact hF.differentiable_iteratedDeriv 1 (by norm_num)
  have hFder :
      ∀ x, HasDerivAt F (dF x) x := by
    intro x
    have hx := (hFdiff x).hasDerivAt
    simpa [dF, iteratedDeriv_one] using hx
  have hsucc : ddF = deriv dF := by
    dsimp [ddF, dF]
    simpa using
      (iteratedDeriv_succ
        (n := 1)
        (f := F))
  have hdFder :
      ∀ x, HasDerivAt dF (ddF x) x := by
    intro x
    have hx := (hdFdiff x).hasDerivAt
    rw [hsucc]
    exact hx
  have hucont :
      Continuous (fun x => star (dF x)) :=
    hdFcont.star
  have hudcont :
      Continuous (fun x => star (ddF x)) :=
    hddFcont.star
  have hip :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := -t) (b := t)
      (u := fun x => star (dF x))
      (v := F)
      (u' := fun x => star (ddF x))
      (v' := dF)
      hucont.continuousOn
      hFcont.continuousOn
      (fun x _ => (hdFder x).star)
      (fun x _ => hFder x)
      (hudcont.intervalIntegrable (-t) t)
      (hdFcont.intervalIntegrable (-t) t)
  have hFt : F t = 0 := by
    simpa [F] using
      dirichletProblemOneColumn_pos t gamma ht.ne'
  have hFnt : F (-t) = 0 := by
    simpa [F] using
      dirichletProblemOneColumn_neg t gamma ht.ne'
  have hip' :
      (∫ x in -t..t, star (dF x) * dF x)
        =
      -(∫ x in -t..t, star (ddF x) * F x) := by
    simpa [hFt, hFnt] using hip
  simpa [F, dF, ddF] using hip'




























theorem problemOneDirichletEnergy_nonneg
    (t : ℝ) (gamma : ℂ)
    (ht : 0 ≤ t) :
    0 ≤ problemOneDirichletEnergy t gamma := by
  unfold problemOneDirichletEnergy
  apply intervalIntegral.integral_nonneg
  · linarith
  · intro x hx
    positivity

theorem problemOneGreenPairing_eq_dirichletEnergyComplex
    (t : ℝ) (gamma : ℂ)
    (ht : 0 < t)
    (hden : problemOneGreenDenom gamma ≠ 0) :
    problemOneGreenPairing t gamma
      =
    problemOneDirichletEnergyComplex t gamma := by
  let F : ℝ → ℂ := dirichletProblemOneColumn t gamma
  let dF : ℝ → ℂ := iteratedDeriv 1 F
  let ddF : ℝ → ℂ := iteratedDeriv 2 F
  have hF : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_dirichletProblemOneColumn t gamma
  have hFcont : Continuous F := hF.continuous
  have hdFcont : Continuous dF := by
    dsimp [dF]
    exact hF.continuous_iteratedDeriv 1 (by norm_num)
  have hddFcont : Continuous ddF := by
    dsimp [ddF]
    exact hF.continuous_iteratedDeriv 2 (by norm_num)
  have hsrc :
      ∀ x,
        realExpMode (problemOneFreq gamma) x
          =
        -ddF x + (1 / 4 : ℂ) * F x := by
    intro x
    have h :=
      (problemOneL_dirichletProblemOneColumn
        t x gamma hden).symm
    simpa [F, ddF, problemOneL] using h
  have hintegrand :
      ∀ x,
        star (realExpMode (problemOneFreq gamma) x) * F x
          =
        -(star (ddF x) * F x)
          + (1 / 4 : ℂ) * star (F x) * F x := by
    intro x
    rw [hsrc x]
    simp
    ring
  have hddprod :
      Continuous (fun x => star (ddF x) * F x) :=
    hddFcont.star.mul hFcont
  have hgradprod :
      Continuous (fun x => star (dF x) * dF x) :=
    hdFcont.star.mul hdFcont
  have hmassprod :
      Continuous
        (fun x =>
          (1 / 4 : ℂ) * star (F x) * F x) :=
    (continuous_const.mul hFcont.star).mul hFcont
  have hibp :=
    dirichlet_second_derivative_pairing t gamma ht
  unfold problemOneGreenPairing
  unfold problemOneDirichletEnergyComplex
  calc
    (∫ x in -t..t,
      star (realExpMode (problemOneFreq gamma) x) * F x)
        =
      ∫ x in -t..t,
        (-(star (ddF x) * F x)
          + (1 / 4 : ℂ) * star (F x) * F x) := by
            apply intervalIntegral.integral_congr
            intro x hx
            exact hintegrand x
    _ =
      -(∫ x in -t..t, star (ddF x) * F x)
        +
      ∫ x in -t..t,
        (1 / 4 : ℂ) * star (F x) * F x := by
          have hnegInt :
              IntervalIntegrable
                (fun x => -(star (ddF x) * F x))
                volume (-t) t :=
            hddprod.neg.intervalIntegrable (-t) t
          have hmassInt :
              IntervalIntegrable
                (fun x => (1 / 4 : ℂ) * star (F x) * F x)
                volume (-t) t :=
            hmassprod.intervalIntegrable (-t) t
          rw [intervalIntegral.integral_add hnegInt hmassInt]
          rw [intervalIntegral.integral_neg]
    _ =
      (∫ x in -t..t, star (dF x) * dF x)
        +
      ∫ x in -t..t,
        (1 / 4 : ℂ) * star (F x) * F x := by
          have hibp' :
              (∫ x in -t..t, star (dF x) * dF x)
                =
              -(∫ x in -t..t, star (ddF x) * F x) := by
            simpa [F, dF, ddF] using hibp
          rw [← hibp']
    _ =
      ∫ x in -t..t,
        (star (dF x) * dF x
          + (1 / 4 : ℂ) * star (F x) * F x) := by
          have hgradInt :
              IntervalIntegrable
                (fun x => star (dF x) * dF x)
                volume (-t) t :=
            hgradprod.intervalIntegrable (-t) t
          have hmassInt :
              IntervalIntegrable
                (fun x => (1 / 4 : ℂ) * star (F x) * F x)
                volume (-t) t :=
            hmassprod.intervalIntegrable (-t) t
          rw [intervalIntegral.integral_add hgradInt hmassInt]

theorem problemOneGreenPairing_eq_dirichletEnergy
    (t : ℝ) (gamma : ℂ)
    (ht : 0 < t)
    (hden : problemOneGreenDenom gamma ≠ 0) :
    problemOneGreenPairing t gamma
      =
    (problemOneDirichletEnergy t gamma : ℂ) := by
  rw [
    problemOneGreenPairing_eq_dirichletEnergyComplex
      t gamma ht hden,
    problemOneDirichletEnergyComplex_eq_ofReal
  ]

theorem problemOneColumnEnergySq_eq_dirichletEnergy
    (t : ℝ) (gamma : ℂ)
    (ht : 0 < t)
    (hden : problemOneGreenDenom gamma ≠ 0) :
    problemOneColumnEnergySq t gamma
      =
    problemOneDirichletEnergy t gamma := by
  rw [problemOneColumnEnergySq,
    problemOneGreenPairing_eq_dirichletEnergy t gamma ht hden]
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (problemOneDirichletEnergy_nonneg t gamma ht.le)]

end WeilDefect

namespace WeilDefect.ConnesNative
open WeilDefect
theorem actualGreenOrdinate_re (ρ : CriticalZeros) :
    (actualGreenOrdinate ρ).re = ρ.1.im := by
  simp [actualGreenOrdinate, mirror]

theorem actualGreenOrdinate_im (ρ : CriticalZeros) :
    (actualGreenOrdinate ρ).im = ρ.1.re - 1 / 2 := by
  simp [actualGreenOrdinate, mirror]
  ring

theorem actualGreenOrdinate_strip (ρ : CriticalZeros) :
    |(actualGreenOrdinate ρ).im| ≤ 1 / 2 := by
  rw [actualGreenOrdinate_im, abs_le]
  constructor <;> linarith [ρ.2.2.1, ρ.2.2.2]

theorem actual_unreflected_gamma_normSq (ρ : CriticalZeros) :
    Complex.normSq ((ρ.1 - 1 / 2) / I) =
      ρ.1.im ^ 2 + (ρ.1.re - 1 / 2) ^ 2 := by
  have heq : (ρ.1 - 1 / 2) / I = -I * (ρ.1 - 1 / 2) := by
    simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  simp [Complex.normSq_apply]
  ring

theorem actual_low_weighted_height_finite :
    {ρ : CriticalZeros | |ρ.1.im| < 1 ∧ zeroMult ρ.1 ≠ 0}.Finite := by
  have hs : Summable (fun ρ : CriticalZeros => (zeroMult ρ.1 : ℝ) /
      (1 + Complex.normSq ((ρ.1 - 1 / 2) / I))) :=
    actual_zero_reciprocal_square_summable
  have he := hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  have hf : {ρ : CriticalZeros | (1 / 3 : ℝ) ≤ (zeroMult ρ.1 : ℝ) /
      (1 + Complex.normSq ((ρ.1 - 1 / 2) / I))}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using he
  apply hf.subset
  intro ρ hρ
  have hm : (1 : ℝ) ≤ zeroMult ρ.1 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hρ.2
  have hi : ρ.1.im ^ 2 ≤ (1 : ℝ) := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr hρ.1.le
    simpa using hh
  have hr : (ρ.1.re - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) := by
    have ha : |ρ.1.re - 1 / 2| ≤ (1 / 2 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [ρ.2.2.1, ρ.2.2.2]
    have hh := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ha
    norm_num at hh ⊢
    exact hh
  have hp : 0 < 1 + Complex.normSq ((ρ.1 - 1 / 2) / I) := by
    linarith [Complex.normSq_nonneg ((ρ.1 - 1 / 2) / I)]
  have hb : 1 + Complex.normSq ((ρ.1 - 1 / 2) / I) ≤ 3 := by
    rw [actual_unreflected_gamma_normSq]
    nlinarith
  exact (le_div_iff₀ hp).mpr (by nlinarith)


theorem actual_Green_reciprocal_high_bound (ρ : CriticalZeros)
    (hheight : 1 ≤ |ρ.1.im|) :
    ‖problemOneGreenQ (actualGreenOrdinate ρ)‖ ≤
      3 / (1 + Complex.normSq (((ρ.1 - 1 / 2) / I))) := by
  have hd := problemOneGreenDenom_norm_lower (actualGreenOrdinate ρ)
    (actualGreenOrdinate_strip ρ)
  rw [actualGreenOrdinate_re] at hd
  have hi : (1 : ℝ) ≤ ρ.1.im ^ 2 := by
    have hh := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg _)).mpr hheight
    simpa using hh
  have hr : (ρ.1.re - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) := by
    have ha : |ρ.1.re - 1 / 2| ≤ (1 / 2 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [ρ.2.2.1, ρ.2.2.2]
    have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ha
    norm_num at h ⊢
    exact h
  have hp : 0 < 1 + Complex.normSq (((ρ.1 - 1 / 2) / I)) := by
    linarith [Complex.normSq_nonneg (((ρ.1 - 1 / 2) / I))]
  have hb : 1 + Complex.normSq (((ρ.1 - 1 / 2) / I)) ≤ 3 * ρ.1.im ^ 2 := by
    rw [actual_unreflected_gamma_normSq]
    nlinarith
  have hdp : 0 < ‖problemOneGreenDenom (actualGreenOrdinate ρ)‖ := by linarith
  rw [problemOneGreenQ, norm_inv, inv_eq_one_div, div_le_div_iff₀ hdp hp]
  nlinarith

theorem actual_Green_reciprocal_summable :
    Summable (fun ρ : CriticalZeros => (zeroMult ρ.1 : ℝ) *
      ‖problemOneGreenQ (actualGreenOrdinate ρ)‖) := by
  classical
  let f := fun ρ : CriticalZeros => (zeroMult ρ.1 : ℝ) *
    ‖problemOneGreenQ (actualGreenOrdinate ρ)‖
  let low := fun ρ : CriticalZeros => if |ρ.1.im| < 1 then f ρ else 0
  let high := fun ρ : CriticalZeros => if |ρ.1.im| < 1 then 0 else f ρ
  have hl : Summable low := by
    apply summable_of_hasFiniteSupport
    apply actual_low_weighted_height_finite.subset
    intro ρ hρ
    by_cases hh : |ρ.1.im| < 1
    · refine ⟨hh, ?_⟩
      intro hz
      exact hρ (by simp [low, f, hz])
    · exact False.elim (hρ (by simp [low, hh]))
  have hh : Summable high := by
    apply Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      (actual_zero_reciprocal_square_summable.mul_left 3)
    · dsimp [high, f]
      split_ifs <;> positivity
    · dsimp [high, f]
      by_cases h : |ρ.1.im| < 1
      · simp only [if_pos h]
        exact mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _)
          (by linarith [Complex.normSq_nonneg (((ρ.1 - 1 / 2) / I))]))
      · simp only [if_neg h]
        have hb := mul_le_mul_of_nonneg_left
          (actual_Green_reciprocal_high_bound ρ (le_of_not_gt h))
          (Nat.cast_nonneg (zeroMult ρ.1) : (0 : ℝ) ≤ zeroMult ρ.1)
        convert hb using 1 <;> first | rfl | ring
  have heq : (fun ρ => low ρ + high ρ) = f := by
    funext ρ
    dsimp [low, high]
    split_ifs <;> simp
  change Summable f
  rw [← heq]
  exact hl.add hh

theorem actual_Green_column_energy_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun ρ : CriticalZeros => (zeroMult ρ.1 : ℝ) *
      problemOneDirichletEnergy t (actualGreenOrdinate ρ)) := by
  apply Summable.of_nonneg_of_le (fun ρ =>
    mul_nonneg (Nat.cast_nonneg _) (problemOneDirichletEnergy_nonneg t _ ht.le))
    (fun ρ => ?_) (actual_Green_reciprocal_summable.mul_left
      (6 * t * (Real.exp (t / 2)) ^ 2))
  have he := problemOneColumnEnergySq_eq_dirichletEnergy t (actualGreenOrdinate ρ) ht
    (reflected_ordinate_denominator_ne_zero ρ.1 ρ.2)
  have hb := mul_le_mul_of_nonneg_left
    (problemOneColumnEnergySq_le t (actualGreenOrdinate ρ) ht (actualGreenOrdinate_strip ρ))
    (Nat.cast_nonneg (zeroMult ρ.1) : (0 : ℝ) ≤ zeroMult ρ.1)
  rw [he] at hb
  convert hb using 1 <;> first | rfl | ring


end WeilDefect.ConnesNative

theorem Sol_50_solution (t : ℝ) (ht : 0 < t) :
    Summable (fun ρ : ConnesRZFrontier.CriticalZeros => (ConnesRZ.zeroMult ρ.1 : ℝ) *
      WeilDefect.problemOneDirichletEnergy t (WeilDefect.ConnesNative.actualGreenOrdinate ρ)) :=
  WeilDefect.ConnesNative.actual_Green_column_energy_summable t ht

end 
end

-- ----- statement stub WeilDefect.ConnesNative.actual_Green_column_energy_summable -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical



end

-- ===== Solution of ConnesRZNative.bounded_column_synthesis_with_adjoint_energy =====
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical
set_option autoImplicit false
noncomputable section
namespace WeilDefect.ConnesNative

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Auxiliary norm sequence for a supplied column family. This records a
summability proof; it does not change the columns or the physical carrier. -/
def columnNormCoefficients (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) : ℓ²(ι, ℂ) :=
  ⟨fun i => (‖v i‖ : ℂ), memℓp_gen (by
    simpa [Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast] using hv)⟩

lemma columnSeries_norm_summable (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (u : ℓ²(ι, ℂ)) : Summable (fun i => ‖u i • v i‖) := by
  have hp : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  have hh := (lp.tsum_mul_le_mul_norm hp u (columnNormCoefficients v hv)).1
  simpa [norm_smul, columnNormCoefficients, Complex.norm_real, Real.norm_eq_abs] using hh

lemma columnSeries_summable (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (u : ℓ²(ι, ℂ)) : Summable (fun i => u i • v i) :=
  (columnSeries_norm_summable v hv u).of_norm

lemma columnSeries_bound (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (u : ℓ²(ι, ℂ)) :
    ‖∑' i, u i • v i‖ ≤ ‖columnNormCoefficients v hv‖ * ‖u‖ := by
  have hp : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  have hh := lp.tsum_mul_le_mul_norm hp u (columnNormCoefficients v hv)
  calc
    _ ≤ ∑' i, ‖u i • v i‖ := norm_tsum_le_tsum_norm (columnSeries_norm_summable v hv u)
    _ = ∑' i, ‖u i‖ * ‖columnNormCoefficients v hv i‖ := by
      simp [norm_smul, columnNormCoefficients, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖u‖ * ‖columnNormCoefficients v hv‖ := hh.2
    _ = _ := mul_comm _ _

/-- Bounded synthesis of EXACTLY the supplied columns, with the ordinary l2
coefficient carrier. This is the extension of their finite linear combinations,
not a replacement for a native metric or a postulated bounded operator. -/
def columnSynthesis (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ℓ²(ι, ℂ) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => ∑' i, u i • v i
      map_add' := fun u w => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (columnSeries_summable v hv u).tsum_add (columnSeries_summable v hv w)
      map_smul' := fun c u => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_smul]
        simpa only [smul_smul, smul_eq_mul, RingHom.id_apply] using
          (columnSeries_summable v hv u).tsum_const_smul c }
    ‖columnNormCoefficients v hv‖ (columnSeries_bound v hv)

theorem columnSynthesis_apply (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (u : ℓ²(ι, ℂ)) : columnSynthesis v hv u = ∑' i, u i • v i := rfl

theorem columnNormCoefficients_norm_sq (v : ι → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ‖columnNormCoefficients v hv‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  have hh := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (columnNormCoefficients v hv)
  simpa [columnNormCoefficients, Real.rpow_two, Complex.norm_real] using hh

theorem columnSynthesis_norm_sq_le (v : ι → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ‖columnSynthesis v hv‖ ^ 2 ≤ ∑' i, ‖v i‖ ^ 2 := by
  have hb : ‖columnSynthesis v hv‖ ≤ ‖columnNormCoefficients v hv‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact columnSeries_bound v hv
  rw [← columnNormCoefficients_norm_sq v hv]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem columnSynthesis_single (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (i : ι) (c : ℂ) : columnSynthesis v hv (lp.single 2 i c) = c • v i := by
  classical
  rw [columnSynthesis_apply]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [lp.single_apply, Pi.single_apply, hj]

/-- The adjoint coordinates are the inner products with the ORIGINAL columns. -/
theorem columnSynthesis_adjoint_coordinate (v : ι → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (h : H) (i : ι) :
    (ContinuousLinearMap.adjoint (columnSynthesis v hv)) h i = ⟪v i, h⟫_ℂ := by
  have hh := ContinuousLinearMap.adjoint_inner_right (columnSynthesis v hv)
    (lp.single 2 i (1 : ℂ)) h
  rw [columnSynthesis_single, one_smul] at hh
  simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using hh

/-- Parseval for the constructed adjoint: the exact column norm identity is
proved, not supplied as an arithmetic attachment premise. -/
theorem columnSynthesis_adjoint_norm_sq (v : ι → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (h : H) :
    ‖(ContinuousLinearMap.adjoint (columnSynthesis v hv)) h‖ ^ 2 =
      ∑' i, ‖⟪v i, h⟫_ℂ‖ ^ 2 := by
  have hh := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((ContinuousLinearMap.adjoint (columnSynthesis v hv)) h)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    columnSynthesis_adjoint_coordinate] using hh

/-- Custody/uniqueness: a supplied native synthesis with the same columns is
the constructed extension. No freedom to change the physical operator remains. -/
theorem columnSynthesis_unique [DecidableEq ι] (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (S : ℓ²(ι, ℂ) →L[ℂ] H)
    (hcolumns : ∀ i, S (lp.single 2 i (1 : ℂ)) = v i) : S = columnSynthesis v hv := by
  ext u
  have hs := S.hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u)
  have heq : (fun i => S (lp.single 2 i (u i))) = fun i => u i • v i := by
    funext i
    have hh : lp.single (E := fun _ : ι => ℂ) 2 i (u i) =
        u i • lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ) := by
      simpa using (lp.single_smul (E := fun _ : ι => ℂ) 2 i (u i) (1 : ℂ))
    rw [hh, map_smul, hcolumns]
  rw [heq] at hs
  exact hs.tsum_eq.symm

end WeilDefect.ConnesNative

open WeilDefect.ConnesNative
theorem Sol_51_solution {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ S : ℓ²(ι, ℂ) →L[ℂ] H,
      (∀ u, S u = ∑' i, u i • v i) ∧
      (∀ i, S (lp.single 2 i (1 : ℂ)) = v i) ∧
      (∀ h i, (ContinuousLinearMap.adjoint S) h i = ⟪v i, h⟫_ℂ) ∧
      (∀ h, ‖(ContinuousLinearMap.adjoint S) h‖ ^ 2 = ∑' i, ‖⟪v i, h⟫_ℂ‖ ^ 2) ∧
      ‖S‖ ^ 2 ≤ ∑' i, ‖v i‖ ^ 2 ∧
      (∀ T : ℓ²(ι, ℂ) →L[ℂ] H,
        (∀ i, T (lp.single 2 i (1 : ℂ)) = v i) → T = S) := by
  refine ⟨columnSynthesis v hv, columnSynthesis_apply v hv, ?_,
    columnSynthesis_adjoint_coordinate v hv, columnSynthesis_adjoint_norm_sq v hv,
    columnSynthesis_norm_sq_le v hv, ?_⟩
  · intro i
    simpa only [one_smul] using columnSynthesis_single v hv i (1 : ℂ)
  · intro T hT
    exact columnSynthesis_unique v hv T hT



end 
end

-- ----- statement stub ConnesRZNative.bounded_column_synthesis_with_adjoint_energy -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesRZNative.bounded_column_synthesis_with_adjoint_energy {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ S : ℓ²(ι, ℂ) →L[ℂ] H,
      (∀ u, S u = ∑' i, u i • v i) ∧
      (∀ i, S (lp.single 2 i (1 : ℂ)) = v i) ∧
      (∀ h i, (ContinuousLinearMap.adjoint S) h i = ⟪v i, h⟫_ℂ) ∧
      (∀ h, ‖(ContinuousLinearMap.adjoint S) h‖ ^ 2 = ∑' i, ‖⟪v i, h⟫_ℂ‖ ^ 2) ∧
      ‖S‖ ^ 2 ≤ ∑' i, ‖v i‖ ^ 2 ∧
      (∀ T : ℓ²(ι, ℂ) →L[ℂ] H,
        (∀ i, T (lp.single 2 i (1 : ℂ)) = v i) → T = S) := by port_exact_reverting @Sol_51_solution

end

-- ===== Solution of ConnesGreen.canonical_Green_realization_and_synthesis =====
section
set_option autoImplicit false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical
noncomputable section
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative

private def normCoefficients {ι H : Type*} [NormedAddCommGroup H]
    (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2)) : ℓ²(ι, ℂ) :=
  ⟨fun i => (‖v i‖ : ℂ), memℓp_gen (by
    simpa [Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast] using hv)⟩

private theorem series_summable {ι H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    [NormedSpace ℂ H] (v : ι → H) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (u : ℓ²(ι, ℂ)) : Summable (fun i => u i • v i) := by
  have hp : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  have hh := (lp.tsum_mul_le_mul_norm hp u (normCoefficients v hv)).1
  have hs : Summable (fun i => ‖u i • v i‖) := by
    simpa [norm_smul, normCoefficients, Complex.norm_real, Real.norm_eq_abs] using hh
  exact hs.of_norm

private theorem column_norm (t : ℝ) (hc : ColumnRealization t) (ρ : CriticalZeros) :
    ‖rawColumn t ρ‖ ^ 2 = weightedEnergy t ρ := by
  have hm := (hc ρ).2.2.2.2
  change ‖((Real.sqrt (zeroMult ρ.1 : ℝ) : ℂ) •
    sourceEmbed t (actualGreenSource ρ) : Physical t)‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hm]
  rfl
end ConnesGreen

private theorem buildRaw (t : ℝ) (ht : 0 < t) : ConnesGreen.RawSynthesis t := by
  have hc := ConnesGreen.actual_column_realization t ht
  have hs : Summable (ConnesGreen.weightedEnergy t) :=
    WeilDefect.ConnesNative.actual_Green_column_energy_summable t ht
  have hv : Summable (fun ρ => ‖ConnesGreen.rawColumn t ρ‖ ^ 2) := by
    simpa only [ConnesGreen.column_norm t hc] using hs
  obtain ⟨S, hseries, hbasis, hcoord, hnorm, hbound, hunique⟩ :=
    ConnesRZNative.bounded_column_synthesis_with_adjoint_energy (ConnesGreen.rawColumn t) hv
  refine ⟨hs, S, ConnesGreen.series_summable _ hv, hseries, ?_, hcoord, hnorm, ?_, ?_⟩
  · intro ρ
    convert hbasis ρ using 1
    congr 1
    ext τ
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs <;> rfl
  · simpa only [ConnesGreen.column_norm t hc] using hbound
  · intro T hT
    apply hunique T
    intro ρ
    convert hT ρ using 1
    congr 1
    ext τ
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs <;> rfl

/-- Assembly preserves the exact published aggregate type. The realization
children remain open, and the raw operator is constructed above. -/
theorem Sol_52_solution (t : ℝ) (ht : 0 < t) :
    DenseRange (ConnesGreen.sourceLift t) ∧ ConnesGreen.ColumnRealization t ∧
      ConnesGreen.TestPairing t ∧ ConnesGreen.RawSynthesis t :=
  ⟨ConnesGreen.sourceLift_dense t ht, ConnesGreen.actual_column_realization t ht,
    ConnesGreen.supported_source_pairing t ht, buildRaw t ht⟩

end 
end

-- ----- statement stub ConnesGreen.canonical_Green_realization_and_synthesis -----
section
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.canonical_Green_realization_and_synthesis (t : ℝ) (ht : 0 < t) : DenseRange (ConnesGreen.sourceLift t) ∧ ConnesGreen.ColumnRealization t ∧ ConnesGreen.TestPairing t ∧ ConnesGreen.RawSynthesis t := by port_exact_reverting @Sol_52_solution

end

-- ===== Definitions.Def_ConnesGreen_RG0_original_actors =====
section Def_53
set_option autoImplicit false

open Complex ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical

noncomputable section
namespace WeilDefect.ConnesNative

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]















































































































end WeilDefect.ConnesNative

namespace WeilDefect.ConnesNative
open ConnesRZFrontier
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem Green_pair_column_energy (v : CriticalZeros → H) (ρ : CriticalZeros) :
    ‖positiveGreenColumn v ρ‖ ^ 2 + ‖negativeGreenColumn v ρ‖ ^ 2 =
      (‖weightedGreenColumn v ρ‖ ^ 2 + ‖weightedGreenColumn v (reflectedZero ρ)‖ ^ 2) / 2 := by
  have hp := parallelogram_law_with_norm ℂ (weightedGreenColumn v ρ)
    (weightedGreenColumn v (reflectedZero ρ))
  unfold positiveGreenColumn negativeGreenColumn
  simp only [norm_smul, mul_pow]
  norm_num
  nlinarith [hp]
end WeilDefect.ConnesNative

namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative
-- Same statement and pair normalization as native; the already accepted RG-0
-- aggregate supplies both the exact actual-zero metric and summability.
theorem canonical_actor_columns_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun ρ => ‖positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ‖ ^ 2) ∧
    Summable (fun ρ => ‖negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ‖ ^ 2) := by
  have rg := canonical_Green_realization_and_synthesis t ht
  let v := fun τ => sourceEmbed t (actualGreenSource τ)
  have hs : Summable (fun ρ => ‖weightedGreenColumn v ρ‖ ^ 2) := by
    have he : (fun ρ => ‖weightedGreenColumn v ρ‖ ^ 2) = weightedEnergy t := by
      funext ρ
      simp only [weightedGreenColumn, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      change (zeroMult ρ.1 : ℝ) * ‖sourceEmbed t (actualGreenSource ρ)‖ ^ 2 = _
      rw [(rg.2.1 ρ).2.2.2.2]
      rfl
    rw [he]
    exact rg.2.2.2.1
  have hr : Summable (fun ρ : CriticalZeros => ‖weightedGreenColumn v (reflectedZero ρ)‖ ^ 2) :=
    hs.comp_injective (fun a b h => by
      have hh := congrArg reflectedZero h
      simpa only [reflectedZero_involutive] using hh)
  have hb : Summable (fun ρ => ‖positiveGreenColumn v ρ‖ ^ 2 + ‖negativeGreenColumn v ρ‖ ^ 2) := by
    simp_rw [Green_pair_column_energy]
    exact (hs.add hr).div_const 2
  exact ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hb,
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hb⟩

def canonicalPositiveSynthesis (t : ℝ) (ht : 0 < t) :
    ℓ²(CriticalZeros, ℂ) →L[ℂ] Physical t :=
  columnSynthesis (positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)))
    (canonical_actor_columns_summable t ht).1

def canonicalSelectedSynthesis (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] Physical t :=
  columnSynthesis (fun ρ => negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)
    ((canonical_actor_columns_summable t ht).2.comp_injective Subtype.val_injective)

/-- Every original negative actor outside the selected packet, on the same carrier. -/
def canonicalBackgroundSynthesis (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    ℓ²({ρ : CriticalZeros // ρ ∉ S}, ℂ) →L[ℂ] Physical t :=
  columnSynthesis (fun ρ => negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)
    ((canonical_actor_columns_summable t ht).2.comp_injective Subtype.val_injective)

def canonicalNegativeSynthesis (t : ℝ) (ht : 0 < t) :
    ℓ²(CriticalZeros, ℂ) →L[ℂ] Physical t :=
  columnSynthesis (negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)))
    (canonical_actor_columns_summable t ht).2

theorem canonicalPositiveSynthesis_single (t : ℝ) (ht : 0 < t) (ρ : CriticalZeros) :
    canonicalPositiveSynthesis t ht (lp.single 2 ρ (1 : ℂ)) =
      positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ := by
  convert (columnSynthesis_single (positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)))
    (canonical_actor_columns_summable t ht).1 ρ (1 : ℂ)).trans (one_smul ℂ _) using 1
  congr 1
  ext τ
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs <;> rfl

theorem canonicalSelectedSynthesis_single (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros)
    (ρ : {ρ : CriticalZeros // ρ ∈ S}) :
    canonicalSelectedSynthesis t ht S (lp.single 2 ρ (1 : ℂ)) =
      negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1 := by
  convert (columnSynthesis_single
    (fun τ : {τ : CriticalZeros // τ ∈ S} =>
      negativeGreenColumn (fun σ => sourceEmbed t (actualGreenSource σ)) τ.1)
    ((canonical_actor_columns_summable t ht).2.comp_injective Subtype.val_injective)
    ρ (1 : ℂ)).trans (one_smul ℂ _) using 1
  congr 1
  ext τ
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs <;> rfl

theorem canonicalPositiveSynthesis_unique (t : ℝ) (ht : 0 < t)
    (T : ℓ²(CriticalZeros, ℂ) →L[ℂ] Physical t)
    (hc : ∀ ρ, T (lp.single 2 ρ (1 : ℂ)) =
      positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ) :
    T = canonicalPositiveSynthesis t ht := columnSynthesis_unique _ _ T hc

theorem canonicalSelectedSynthesis_unique (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros)
    (T : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] Physical t)
    (hc : ∀ ρ, T (lp.single 2 ρ (1 : ℂ)) =
      negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1) :
    T = canonicalSelectedSynthesis t ht S := columnSynthesis_unique _ _ T hc

theorem canonicalBackgroundSynthesis_single (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros)
    (ρ : {ρ : CriticalZeros // ρ ∉ S}) :
    canonicalBackgroundSynthesis t ht S (lp.single 2 ρ (1 : ℂ)) =
      negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1 := by
  convert (columnSynthesis_single
    (fun τ : {τ : CriticalZeros // τ ∉ S} =>
      negativeGreenColumn (fun σ => sourceEmbed t (actualGreenSource σ)) τ.1)
    ((canonical_actor_columns_summable t ht).2.comp_injective Subtype.val_injective)
    ρ (1 : ℂ)).trans (one_smul ℂ _) using 1
  congr 1
  ext τ
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs <;> rfl

theorem canonicalBackgroundSynthesis_unique (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros)
    (T : ℓ²({ρ : CriticalZeros // ρ ∉ S}, ℂ) →L[ℂ] Physical t)
    (hc : ∀ ρ, T (lp.single 2 ρ (1 : ℂ)) =
      negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1) :
    T = canonicalBackgroundSynthesis t ht S := columnSynthesis_unique _ _ T hc

def canonicalPositiveCovariance (t : ℝ) (ht : 0 < t) : Physical t →L[ℂ] Physical t :=
  canonicalPositiveSynthesis t ht ∘L (canonicalPositiveSynthesis t ht).adjoint

def canonicalTailCovariance (t : ℝ) (ht : 0 < t) (F : Finset CriticalZeros) :
    Physical t →L[ℂ] Physical t :=
  canonicalBackgroundSynthesis t ht F ∘L (canonicalBackgroundSynthesis t ht F).adjoint

end ConnesGreen

end 
end Def_53

-- ===== Definitions.Def_WeilMarker_regularized_cost =====
section Def_54
set_option autoImplicit false
noncomputable section
namespace WeilDefect.WDT13
/-- The original native canonical ring inverse. -/
def operatorInverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : E →L[ℂ] E := Ring.inverse T
end WeilDefect.WDT13
namespace WeilDefect.MarkerStability
open WeilDefect.WDT13
variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def selectedCost (A : H →L[ℂ] H) (N : K →L[ℂ] H) : K →L[ℂ] K :=
  N.adjoint ∘L operatorInverse A ∘L N
def marker (A : H →L[ℂ] H) (N : K →L[ℂ] H) : K →L[ℂ] K :=
  operatorInverse (1 + selectedCost A N)
end WeilDefect.MarkerStability

end 
end Def_54

-- ===== Solution of WeilDefect.MarkerStability.finite_selected_marker_norm_limit =====
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped InnerProductSpace ComplexOrder Topology
open ContinuousLinearMap Filter Set
noncomputable section
namespace WeilDefect.MarkerStability
open WeilDefect.WDT13
variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem inverse_nonnegative (A : H →L[ℂ] H) (hA : IsStrictlyPositive A) :
    0 ≤ operatorInverse A := by
  rw [operatorInverse, Ring.inverse_of_isUnit hA.isUnit]
  exact CFC.inv_nonneg_of_nonneg hA.isUnit.unit (by simpa using hA.nonneg)

theorem inverse_smul (A : H →L[ℂ] H) (hA : IsStrictlyPositive A)
    (c : ℝ) (hc : 0 < c) :
    operatorInverse (c • A) = c⁻¹ • operatorInverse A := by
  have hunit := (hA.smul hc).isUnit
  have hright : (c • A) * (c⁻¹ • operatorInverse A) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
    exact Ring.mul_inverse_cancel A hA.isUnit
  calc
    operatorInverse (c • A) = operatorInverse (c • A) * 1 := (mul_one _).symm
    _ = operatorInverse (c • A) * ((c • A) * (c⁻¹ • operatorInverse A)) := by rw [hright]
    _ = (operatorInverse (c • A) * (c • A)) * (c⁻¹ • operatorInverse A) := (mul_assoc _ _ _).symm
    _ = c⁻¹ • operatorInverse A := by
      rw [show operatorInverse (c • A) * (c • A) = 1 from Ring.inverse_mul_cancel _ hunit,
        one_mul]

theorem cost_nonnegative (A : H →L[ℂ] H) (hA : IsStrictlyPositive A)
    (N : K →L[ℂ] H) : 0 ≤ selectedCost A N := by
  have hp := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (inverse_nonnegative A hA)).conj_adjoint N.adjoint
  simpa [selectedCost] using (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hp

theorem cost_mono {A B : H →L[ℂ] H}
    (hAB : A ≤ B) (hA : IsStrictlyPositive A) (N : K →L[ℂ] H) :
    selectedCost B N ≤ selectedCost A N := by
  have hi := CStarAlgebra.ringInverse_le_ringInverse hAB hA
  have hp := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hi)).conj_adjoint N.adjoint
  apply sub_nonneg.mp
  simpa [selectedCost, operatorInverse, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp] using (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hp

theorem cost_smul (A : H →L[ℂ] H) (hA : IsStrictlyPositive A)
    (N : K →L[ℂ] H) (c : ℝ) (hc : 0 < c) :
    selectedCost (c • A) N = c⁻¹ • selectedCost A N := by
  rw [selectedCost, inverse_smul A hA c hc]
  ext x
  simp [selectedCost]

theorem marker_nonnegative (A : H →L[ℂ] H) (hA : IsStrictlyPositive A)
    (N : K →L[ℂ] H) : 0 ≤ marker A N :=
  inverse_nonnegative _ (isStrictlyPositive_one.add_nonneg (cost_nonnegative A hA N))

theorem marker_le_one (A : H →L[ℂ] H) (hA : IsStrictlyPositive A)
    (N : K →L[ℂ] H) : marker A N ≤ 1 := by
  have h := CStarAlgebra.ringInverse_le_ringInverse
    (le_add_of_nonneg_right (cost_nonnegative A hA N)) isStrictlyPositive_one
  simpa [marker, operatorInverse] using h


end WeilDefect.MarkerStability
namespace WeilDefect.MarkerStability
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem scalar_identity_mono {a b : ℝ} (hab : a ≤ b) : a • (1 : K →L[ℂ] K) ≤ b • 1 := smul_le_smul_of_nonneg_right hab zero_le_one
end WeilDefect.MarkerStability
namespace WeilDefect.MarkerStability
open WeilDefect.WDT13

/-- A monotone family in a compact subset of a closed partial order has a
right limit; it is the greatest lower bound of the positive-parameter values. -/
theorem exists_compact_monotone_right_limit {E : Type*} [TopologicalSpace E]
    [PartialOrder E] [OrderClosedTopology E] (f : ℝ → E) (C : Set E)
    (hC : IsCompact C) (hmem : ∀ ε : ℝ, 0 < ε → f ε ∈ C)
    (hmono : MonotoneOn f (Ioi (0 : ℝ))) :
    ∃ G₀ : E, G₀ ∈ C ∧ IsGLB (f '' Ioi (0 : ℝ)) G₀ ∧
      Tendsto f (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀) := by
  have hev : ∀ᶠ ε in nhdsWithin 0 (Ioi (0 : ℝ)), f ε ∈ C :=
    by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hmem ε hε
  obtain ⟨G₀, hG₀, hc⟩ := hC.exists_mapClusterPt (Filter.tendsto_principal.mpr hev)
  have hglb : ∀ y : E, MapClusterPt y (nhdsWithin 0 (Ioi (0 : ℝ))) f →
      IsGLB (f '' Ioi (0 : ℝ)) y := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ε, hε, rfl⟩
      apply isClosed_Iic.mem_of_mapClusterPt hy
      filter_upwards [Ioo_mem_nhdsGT hε] with η hη
      exact hmono hη.1 hε hη.2.le
    · intro z hz
      apply isClosed_Ici.mem_of_mapClusterPt hy
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hz (mem_image_of_mem f hε)
  refine ⟨G₀, hG₀, hglb G₀ hc, ?_⟩
  apply hC.tendsto_nhds_of_unique_mapClusterPt hev
  intro y _ hy
  exact (hglb y hy).unique (hglb G₀ hc)

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem marker_mono {A B : H →L[ℂ] H} (hAB : A ≤ B)
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (N : K →L[ℂ] H) :
    marker A N ≤ marker B N := by
  exact CStarAlgebra.ringInverse_le_ringInverse
    (by simpa only [add_comm] using add_le_add_left (cost_mono hAB hA N) 1)
    (isStrictlyPositive_one.add_nonneg (cost_nonnegative B hB N))

theorem regularized_marker_monotone (L : H →L[ℂ] H) (hL : 0 ≤ L)
    (N : K →L[ℂ] H) : MonotoneOn (fun ε : ℝ => marker (L + ε • 1) N) (Ioi 0) := by
  intro ε hε η hη heη
  exact marker_mono (A := L + ε • 1) (B := L + η • 1)
    (by simpa only [add_comm] using add_le_add_left (scalar_identity_mono (K := H) heη) L)
    (IsStrictlyPositive.nonneg_add hL (isStrictlyPositive_one.smul hε))
    (IsStrictlyPositive.nonneg_add hL (isStrictlyPositive_one.smul hη)) N

theorem regularized_marker_norm_le_one (L : H →L[ℂ] H) (hL : 0 ≤ L)
    (N : K →L[ℂ] H) (ε : ℝ) (hε : 0 < ε) :
    ‖marker (L + ε • 1) N‖ ≤ 1 := by
  have ha : IsStrictlyPositive (L + ε • (1 : H →L[ℂ] H)) :=
    IsStrictlyPositive.nonneg_add hL (isStrictlyPositive_one.smul hε)
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0 : ℝ) ≤ 1)
    (marker_nonnegative _ ha N)).mpr
  simpa using marker_le_one _ ha N

/-- Original finite selected marker: the inner regularization norm limit exists
without a range, tail-rate, inverse-cost or arithmetic positivity premise. -/
theorem finite_selected_marker_norm_limit_aux [FiniteDimensional ℂ K]
    (L : H →L[ℂ] H) (hL : 0 ≤ L) (N : K →L[ℂ] H) :
    ∃ G₀ : K →L[ℂ] K, 0 ≤ G₀ ∧ G₀ ≤ 1 ∧
      IsGLB ((fun ε : ℝ => marker (L + ε • 1) N) '' Ioi 0) G₀ ∧
      Tendsto (fun ε : ℝ => marker (L + ε • 1) N)
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀) := by
  obtain ⟨G₀, _, hglb, hlim⟩ := exists_compact_monotone_right_limit
    (fun ε : ℝ => marker (L + ε • 1) N) (Metric.closedBall 0 1)
    (isCompact_closedBall _ _) (fun ε hε => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        regularized_marker_norm_le_one L hL N ε hε)
    (regularized_marker_monotone L hL N)
  have hbounds : ∀ᶠ ε in nhdsWithin 0 (Ioi (0 : ℝ)),
      0 ≤ marker (L + ε • 1) N ∧ marker (L + ε • 1) N ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have ha : IsStrictlyPositive (L + ε • (1 : H →L[ℂ] H)) :=
      IsStrictlyPositive.nonneg_add hL (isStrictlyPositive_one.smul hε)
    exact ⟨marker_nonnegative _ ha N, marker_le_one _ ha N⟩
  exact ⟨G₀, isClosed_Ici.mem_of_tendsto hlim (hbounds.mono fun _ h => h.1),
    isClosed_Iic.mem_of_tendsto hlim (hbounds.mono fun _ h => h.2), hglb, hlim⟩

end WeilDefect.MarkerStability

open WeilDefect.MarkerStability
theorem Sol_55_solution {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K]
    (L : H →L[ℂ] H) (hL : 0 ≤ L) (N : K →L[ℂ] H) :
    ∃ G₀ : K →L[ℂ] K, 0 ≤ G₀ ∧ G₀ ≤ 1 ∧
      IsGLB ((fun ε : ℝ => marker (L + ε • 1) N) '' Ioi 0) G₀ ∧
      Tendsto (fun ε : ℝ => marker (L + ε • 1) N)
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀) := finite_selected_marker_norm_limit_aux L hL N

end 
end

-- ----- statement stub WeilDefect.MarkerStability.finite_selected_marker_norm_limit -----
section
open scoped InnerProductSpace ComplexOrder Topology
open Filter Set WeilDefect.MarkerStability

theorem WeilDefect.MarkerStability.finite_selected_marker_norm_limit {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K]
    (L : H →L[ℂ] H) (hL : 0 ≤ L) (N : K →L[ℂ] H) :
    ∃ G₀ : K →L[ℂ] K, 0 ≤ G₀ ∧ G₀ ≤ 1 ∧
      IsGLB ((fun ε : ℝ => marker (L + ε • 1) N) '' Ioi 0) G₀ ∧
      Tendsto (fun ε : ℝ => marker (L + ε • 1) N)
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀) := by port_exact_reverting @Sol_55_solution

end

-- ===== Definitions.Def_ConnesGreen_RG0_original_inner_marker =====
section Def_56
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Complex ConnesRZ ConnesRZFrontier
open scoped InnerProductSpace lp ENNReal Classical ComplexOrder Topology
open Filter Set
noncomputable section
namespace ConnesGreen
open WeilDefect WeilDefect.ConnesNative WeilDefect.MarkerStability

/-- Original selected marker, before taking either of the two endpoint limits. -/
def canonicalRegularizedMarker (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) (ε : ℝ) :
    ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) :=
  marker (canonicalPositiveCovariance t ht + ε • 1) (canonicalSelectedSynthesis t ht S)

/-- Finite dimensionality is proved by the coordinate injection of the ORIGINAL
selected coefficient space, without replacing that space by a surrogate. -/
theorem canonical_selected_coefficient_finiteDimensional (S : Finset CriticalZeros) :
    FiniteDimensional ℂ ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) := by
  letI := Fintype.ofFinite {ρ : CriticalZeros // ρ ∈ S}
  let e : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →ₗ[ℂ]
      ({ρ : CriticalZeros // ρ ∈ S} → ℂ) :=
    { toFun := fun a => fun j => a j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective e (by
    intro a b hab
    ext j
    exact congrFun hab j)

/-- Every finite original actual-zero packet has an original marker norm limit
as positive regularization tends to zero; no arithmetic premise is used. -/
theorem canonical_actual_zero_picard_limit (t : ℝ) (ht : 0 < t)
    (S : Finset CriticalZeros) :
    ∃ G₀ : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ]
      ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ),
      0 ≤ G₀ ∧ G₀ ≤ 1 ∧
      IsGLB ((fun ε : ℝ => canonicalRegularizedMarker t ht S ε) '' Ioi 0) G₀ ∧
      Tendsto (fun ε : ℝ => canonicalRegularizedMarker t ht S ε)
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀) := by
  letI := canonical_selected_coefficient_finiteDimensional S
  apply finite_selected_marker_norm_limit (canonicalPositiveCovariance t ht) _
    (canonicalSelectedSynthesis t ht S)
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (ContinuousLinearMap.isPositive_self_comp_adjoint _)

/-- The norm limit of the original markers on the original selected packet. -/
def canonicalPicardMarker (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) :=
  Classical.choose (canonical_actual_zero_picard_limit t ht S)

theorem canonicalPicardMarker_spec (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    0 ≤ canonicalPicardMarker t ht S ∧ canonicalPicardMarker t ht S ≤ 1 ∧
    IsGLB ((fun ε : ℝ => canonicalRegularizedMarker t ht S ε) '' Ioi 0)
      (canonicalPicardMarker t ht S) ∧
    Tendsto (fun ε : ℝ => canonicalRegularizedMarker t ht S ε)
      (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (canonicalPicardMarker t ht S)) :=
  Classical.choose_spec (canonical_actual_zero_picard_limit t ht S)

theorem canonicalPicardMarker_unique (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros)
    (G₀ : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ]
      ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ))
    (hlim : Tendsto (fun ε : ℝ => canonicalRegularizedMarker t ht S ε)
      (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀)) :
    G₀ = canonicalPicardMarker t ht S :=
  tendsto_nhds_unique hlim (canonicalPicardMarker_spec t ht S).2.2.2

theorem canonicalPicardMarker_selfAdjoint (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    IsSelfAdjoint (canonicalPicardMarker t ht S) :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (canonicalPicardMarker_spec t ht S).1).isSelfAdjoint

/-- Total notation outside positive windows; all limit statements below stay
strictly in positive original windows, so this zero branch is never used. -/
def positiveWindowPicardMarker (t : ℝ) (S : Finset CriticalZeros) :
    ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) :=
  if ht : 0 < t then canonicalPicardMarker t ht S else 0

@[simp] theorem positiveWindowPicardMarker_eq (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) :
    positiveWindowPicardMarker t S = canonicalPicardMarker t ht S := by
  simp [positiveWindowPicardMarker, ht]

end ConnesGreen

end 
end Def_56

-- ===== Definitions.Def_ConnesGreen_finite_certificate_gram =====
section Def_57
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace ConnesGreen
/-- Finite auxiliary certificate operator on the ORIGINAL physical carrier.
This does not replace either original full actor or the selected packet. -/
def canonicalFiniteCertificateOperator (t : ℝ) (S F : Finset CriticalZeros) (δ : ℝ) :
    Physical t →L[ℂ] Physical t :=
  δ • 1 + (∑ ρ ∈ F, InnerProductSpace.rankOne ℂ
    (positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ)
    (positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ)) -
  (∑ ρ ∈ S, InnerProductSpace.rankOne ℂ
    (negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ)
    (negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ))

/-- Tagged ORIGINAL positive and selected negative columns; repetitions and
linear dependencies are permitted, with no change of basis assumed. -/
def canonicalFiniteActorFamily (t : ℝ) (S F : Finset CriticalZeros) :
    ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) → Physical t :=
  Sum.elim (fun ρ => positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)
    (fun ρ => negativeGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)

/-- Exact finite Gram compression of the error-paid certificate operator. -/
def canonicalFiniteCertificateGram (t : ℝ) (S F : Finset CriticalZeros) (δ : ℝ) :
    Matrix ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S})
      ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) ℂ :=
  fun i j => ⟪canonicalFiniteActorFamily t S F i,
    canonicalFiniteCertificateOperator t S F δ (canonicalFiniteActorFamily t S F j)⟫_ℂ


end ConnesGreen

end 
end Def_57

-- ===== Definitions.Def_ConnesGreen_integral_certificate_kernel =====
section Def_58
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative MeasureTheory Matrix
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace ConnesGreen
/-- Exact original Green/source integral, without physical-carrier projections. -/
def canonicalSourceGramKernel (t : ℝ) (ρ σ : CriticalZeros) : ℂ :=
  ∫ x in -t..t, star (actualGreenSource ρ x) * greenColumn t σ x

/-- Original multiplicity and /2 pair normalization, for real pair signs. -/
def canonicalPairGramKernel (t ε η : ℝ) (ρ σ : CriticalZeros) : ℂ :=
  ((Real.sqrt (zeroMult ρ.1 : ℝ) : ℂ) *
    (Real.sqrt (zeroMult σ.1 : ℝ) : ℂ) / 4) *
    (canonicalSourceGramKernel t ρ σ +
      (η : ℂ) * canonicalSourceGramKernel t ρ (reflectedZero σ) +
      (ε : ℂ) * canonicalSourceGramKernel t (reflectedZero ρ) σ +
      (ε : ℂ) * (η : ℂ) * canonicalSourceGramKernel t (reflectedZero ρ) (reflectedZero σ))

/-- The actual column Gram matrix expressed entirely by the original integrals. -/
def canonicalFiniteColumnKernel (t : ℝ) (S F : Finset CriticalZeros) :
    Matrix ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S})
      ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) ℂ :=
  let sign := Sum.elim (fun _ : {ρ : CriticalZeros // ρ ∈ F} => (1 : ℝ))
    (fun _ : {ρ : CriticalZeros // ρ ∈ S} => (-1 : ℝ))
  let zero := Sum.elim (fun ρ : {ρ : CriticalZeros // ρ ∈ F} => ρ.1)
    (fun ρ : {ρ : CriticalZeros // ρ ∈ S} => ρ.1)
  fun i j => canonicalPairGramKernel t (sign i) (sign j) (zero i) (zero j)

/-- A finite polynomial in the explicit integral Gram kernel, with original
positive/negative tags and the SAME error allowance. No inverse is used. -/
def canonicalFiniteIntegralCertificate (t : ℝ) (S F : Finset CriticalZeros) (δ : ℝ) :
    Matrix ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S})
      ({ρ : CriticalZeros // ρ ∈ F} ⊕ {ρ : CriticalZeros // ρ ∈ S}) ℂ :=
  let H := canonicalFiniteColumnKernel t S F
  let sign := Sum.elim (fun _ : {ρ : CriticalZeros // ρ ∈ F} => (1 : ℂ))
    (fun _ : {ρ : CriticalZeros // ρ ∈ S} => (-1 : ℂ))
  (δ : ℂ) • H + H * Matrix.diagonal sign * H


end ConnesGreen

end 
end Def_58

-- ===== Definitions.Def_ConnesGreen_finite_selected_correction =====
section Def_59
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace ConnesGreen
/-- Auxiliary finite synthesis of the ORIGINAL positive F columns on the
ORIGINAL physical carrier. The full positive actor remains unchanged. -/
def canonicalFinitePositiveSynthesis (t : ℝ) (F : Finset CriticalZeros) :
    ℓ²({ρ : CriticalZeros // ρ ∈ F}, ℂ) →L[ℂ] Physical t :=
  columnSynthesis
    (fun ρ => positiveGreenColumn (fun τ => sourceEmbed t (actualGreenSource τ)) ρ.1)
    (by exact Summable.of_finite)

/-- Exact finite correction on the ORIGINAL selected negative coefficient space.
Only the positive coefficient covariance is inverted, with positive δI. -/
def canonicalFiniteSelectedCorrection (t : ℝ) (ht : 0 < t)
    (S F : Finset CriticalZeros) (δ : ℝ) :
    ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ] ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) :=
  let P := canonicalFinitePositiveSynthesis t F
  let N := canonicalSelectedSynthesis t ht S
  δ • 1 - N.adjoint ∘L N + (P.adjoint ∘L N).adjoint ∘L
    Ring.inverse (P.adjoint ∘L P + δ • 1) ∘L (P.adjoint ∘L N)


end ConnesGreen

end 
end Def_59

-- ===== Definitions.Def_ConnesGreen_arithmetic_overlap_shift =====
section Def_60
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability
namespace ConnesGreen
noncomputable def arithmeticEnergyShift (R : ℝ) : ℝ :=
  4 * max (-Zeta23.EF.gammaBracket 0) 0 +
    16 * R ^ 2 * Real.exp R + 8 * R * activePrimeWeight R
def primeOverlapEnergyCost (R : ℝ) : ℝ :=
  ∑ n ∈ activePrimePowerFinset R,
    4 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max (2*R-Real.log n) 0
def arithmeticOverlapShift (R : ℝ) : ℝ :=
  4 * max (-Zeta23.EF.gammaBracket 0) 0 +
    min (16*R^2*Real.exp R) (8*(Real.sinh R-R)) + primeOverlapEnergyCost R
end ConnesGreen

end 
end Def_60

-- ===== Solution of ConnesGreen.convolution_overlap_dirichlet_energy_bound =====
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace
noncomputable section
private def energy (g : ℝ → ℂ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv 1 g x‖ ^ 2) + (1 / 4 : ℝ) * (∫ x : ℝ, ‖g x‖ ^ 2)
private theorem energy_nonnegative (g : ℝ → ℂ) : 0 ≤ energy g := by
  exact add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))
private theorem energy_point_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (x : ℝ) : ‖g x‖ ^ 2 ≤ 2 * energy g := by
  by_cases hx : g x = 0
  · simpa [hx] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (energy_nonnegative g)
  have hs := hg.2 (subset_tsupport g hx)
  have hcont : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.1.1.continuous_iteratedDeriv 1 (by simp)
  have hgd : HasCompactSupport (deriv g) := hg.1.2.deriv
  have hd : Integrable (fun s : ℝ => ‖deriv g s‖ ^ 2) := by
    apply (hcont.norm.pow 2).integrable_of_hasCompactSupport
    simpa only [pow_two, Pi.mul_apply] using
      (hgd.norm.mul_right (f' := fun s => ‖deriv g s‖))
  have hv : Integrable (fun s : ℝ => ‖g s‖ ^ 2) := by
    apply (hg.1.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
    simpa only [pow_two, Pi.mul_apply] using
      (hg.1.2.norm.mul_right (f' := fun s => ‖g s‖))
  have hi := hd.add (hv.const_mul (1 / 4 : ℝ))
  have he : (∫ s : ℝ, ‖deriv g s‖ ^ 2 + (1 / 4 : ℝ) * ‖g s‖ ^ 2) = energy g := by
    rw [integral_add]
    · simp only [integral_const_mul, energy, iteratedDeriv_one]
    · exact hd
    · exact hv.const_mul _
  have hzero : g (-T) = 0 := (by
    by_contra hn
    have h := (hg.2 (subset_tsupport g hn)).1
    linarith)
  have hD : ∀ s : ℝ, HasDerivAt (fun s => ‖g s‖ ^ 2)
      (2 * inner ℝ (g s) (deriv g s)) s := by
    intro s
    exact (hg.1.1.differentiable (by norm_num) s).hasDerivAt.norm_sq
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hD s)
    (((hg.1.1.continuous.inner hcont).const_mul 2).intervalIntegrable (-T) x)
  have hb : ∀ s : ℝ, 2 * inner ℝ (g s) (deriv g s) ≤
      2 * (‖deriv g s‖ ^ 2 + (1 / 4 : ℝ) * ‖g s‖ ^ 2) := by
    intro s
    have hinner := real_inner_le_norm (g s) (deriv g s)
    nlinarith [sq_nonneg (‖deriv g s‖ - ‖g s‖ / 2)]
  have hm := intervalIntegral.integral_mono hs.1.le
    (((hg.1.1.continuous.inner hcont).const_mul 2).intervalIntegrable (-T) x)
    ((hi.const_mul 2).intervalIntegrable) hb
  have hn : 0 ≤ᵐ[volume] (fun s : ℝ => 2 * (‖deriv g s‖ ^ 2 + (1 / 4 : ℝ) * ‖g s‖ ^ 2)) :=
    ae_of_all _ (fun s => by positivity)
  have hglobal := setIntegral_le_integral (s := Ioc (-T) x) (hi.const_mul 2) hn
  simp only [intervalIntegral.integral_of_le hs.1.le] at hm hf
  rw [hf, hzero] at hm
  have hglobal' : (∫ s in Ioc (-T) x, 2 * (‖deriv g s‖ ^ 2 + (1 / 4 : ℝ) * ‖g s‖ ^ 2)) ≤
      2 * energy g := by
    calc
      _ ≤ ∫ s : ℝ, 2 * (‖deriv g s‖ ^ 2 + (1 / 4 : ℝ) * ‖g s‖ ^ 2) := hglobal
      _ = 2 * energy g := by rw [integral_const_mul, he]
  simpa using hm.trans hglobal'

/-- Uniform overlap estimate in the original Dirichlet energy; the bound
vanishes linearly as the support overlap closes. -/
private theorem energy_overlap_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (x : ℝ) :
    ‖conv g (starInv g) x‖ ≤ 2 * energy g * max (2 * T - |x|) 0 := by
  let a := max (-T) (x - T)
  let b := min T (x + T)
  have hsupport : ∀ s : ℝ, s ∉ Icc a b → g s * starRingEnd ℂ (g (-(x - s))) = 0 := by
    intro s hs
    by_cases hgs : g s = 0
    · simp [hgs]
    by_cases hgt : g (-(x - s)) = 0
    · simpa [neg_sub] using (show g s * starRingEnd ℂ (g (-(x - s))) = 0 by rw [hgt]; simp)
    have hs1 := hg.2 (subset_tsupport g hgs)
    have hs2 := hg.2 (subset_tsupport g hgt)
    apply False.elim
    apply hs
    exact ⟨max_le hs1.1.le (by linarith [hs2.1]), le_min hs1.2.le (by linarith [hs2.2])⟩
  have he : conv g (starInv g) x =
      ∫ s in Icc a b, g s * starRingEnd ℂ (g (-(x - s))) := by
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupport).symm
  have hb : ∀ s : ℝ, ‖g s * starRingEnd ℂ (g (-(x - s)))‖ ≤ 2 * energy g := by
    intro s
    have h1 := energy_point_bound T g hg s
    have h2 := energy_point_bound T g hg (-(x - s))
    have hn1 := norm_nonneg (g s)
    have hn2 := norm_nonneg (g (-(x - s)))
    have hp : ‖g s‖ * ‖g (-(x - s))‖ ≤ 2 * energy g := by
      nlinarith [sq_nonneg (‖g s‖ - ‖g (-(x - s))‖)]
    simpa only [norm_mul, RCLike.norm_conj] using hp
  have hm := norm_setIntegral_le_of_norm_le_const_ae
    (μ := volume) (f := fun s => g s * starRingEnd ℂ (g (-(x - s))))
    (s := Icc a b) (by simp [Real.volume_Icc]) (ae_of_all _ hb)
  have hlen : b - a = 2 * T - |x| := by
    dsimp [a, b]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [abs_of_neg (lt_of_not_ge hx), max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
  rw [he]
  simpa only [Real.volume_real_Icc, hlen] using hm

theorem Sol_61_solution (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (x : ℝ) :
    ‖conv g (starInv g) x‖ ≤
      2 * ((∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2) +
        (1 / 4 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2)) * max (2 * T - |x|) 0 :=
  energy_overlap_bound T g hg x


end 
end

-- ----- statement stub ConnesGreen.convolution_overlap_dirichlet_energy_bound -----
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace
noncomputable section

theorem ConnesGreen.convolution_overlap_dirichlet_energy_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (x : ℝ) :
    ‖conv g (starInv g) x‖ ≤
      2 * ((∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2) +
        (1 / 4 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2)) * max (2 * T - |x|) 0 := by port_exact_reverting @Sol_61_solution

end 
end

-- ===== Solution of ConnesGreen.prime_convolution_overlap_mass_bound =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen
namespace ConnesGreen
theorem convolution_starInv_zero_outside (t : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest t g) (x : ℝ) (hx : 2 * t ≤ |x|) :
    conv g (starInv g) x = 0 := by
  unfold conv starInv
  apply integral_eq_zero_of_ae
  filter_upwards [] with s
  by_cases hs : g s = 0
  · simp [hs]
  by_cases hxg : g (-(x - s)) = 0
  · simpa [neg_sub] using (show g s * starRingEnd ℂ (g (-(x - s))) = 0 by rw [hxg]; simp)
  have hs' := hg.2 (subset_tsupport g hs)
  have hxg' := hg.2 (subset_tsupport g hxg)
  have hlt : |x| < 2 * t := abs_lt.mpr ⟨by linarith [hs'.1, hxg'.2],
    by linarith [hs'.2, hxg'.1]⟩
  exact False.elim ((not_lt_of_ge hx) hlt)

/-- Original prime summands vanish outside the explicit active prime-power cutoff. -/
theorem prime_summand_zero_outside_active (t : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest t g) (n : ℕ) (hn : n ∉ activePrimePowerFinset t) :
    ConnesRZArithmetic.explicitPrimeSummand (conv g (starInv g)) n = 0 := by
  by_cases hpp : IsPrimePow n
  · have hlog : 2 * t ≤ Real.log (n : ℝ) := by
      have := mt (mem_activePrimePowerFinset t n).mpr hn
      exact le_of_not_gt (fun h => this ⟨hpp, h⟩)
    have hp := convolution_starInv_zero_outside t g hg (Real.log n)
      (hlog.trans (le_abs_self _))
    have hm := convolution_starInv_zero_outside t g hg (-Real.log n)
      (by simpa only [abs_neg] using hlog.trans (le_abs_self (Real.log (n : ℝ))))
    simp [ConnesRZArithmetic.explicitPrimeSummand, hp, hm]
  · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
    simp [ConnesRZArithmetic.explicitPrimeSummand, hz]

/-- A convergent finite family, not a totalized tsum value. -/
theorem prime_convolution_summable (t : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest t g) :
    Summable (ConnesRZArithmetic.explicitPrimeSummand (conv g (starInv g))) := by
  apply summable_of_hasFiniteSupport
  apply (activePrimePowerFinset t).finite_toSet.subset
  intro n hn
  by_contra h
  exact hn (prime_summand_zero_outside_active t g hg n h)

/-- Exact original prime contribution, with no unspecified truncation index. -/
theorem prime_convolution_eq_active_sum (t : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest t g) :
    primeSum (conv g (starInv g)) = ∑ n ∈ activePrimePowerFinset t,
      ConnesRZArithmetic.explicitPrimeSummand (conv g (starInv g)) n := by
  exact tsum_eq_sum (prime_summand_zero_outside_active t g hg)

theorem convolution_starInv_norm_le_mass (g : ℝ → ℂ) (hg : IsTest g) (x : ℝ) :
    ‖conv g (starInv g) x‖ ≤ ∫ s : ℝ, ‖g s‖ ^ 2 := by
  have hi : Integrable (fun s => ‖g s‖ ^ 2) :=
    (hg.1.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two, Pi.mul_apply] using
        hg.2.norm.mul_right (f' := fun s => ‖g s‖))
  have hj := hi.comp_sub_right x
  have hb (s : ℝ) : ‖g s * starRingEnd ℂ (g (s - x))‖ ≤
      (‖g s‖ ^ 2 + ‖g (s - x)‖ ^ 2) / 2 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖g s‖ - ‖g (s - x)‖)]
  have hm := integral_mono_of_nonneg
    (ae_of_all _ (fun s => norm_nonneg (g s * starRingEnd ℂ (g (s - x)))))
    ((hi.add hj).div_const 2) (ae_of_all _ hb)
  have he : (∫ s : ℝ, (‖g s‖ ^ 2 + ‖g (s - x)‖ ^ 2) / 2) =
      ∫ s : ℝ, ‖g s‖ ^ 2 := by
    rw [integral_div, integral_add hi hj,
      integral_sub_right_eq_self (fun s : ℝ => ‖g s‖ ^ 2) x]
    ring
  unfold conv starInv
  simp only [neg_sub]
  exact (norm_integral_le_integral_norm _).trans (hm.trans_eq he)

theorem convolution_mass_overlap_min_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (x : ℝ) :
    ‖conv g (starInv g) x‖ ≤ min (∫ s : ℝ, ‖g s‖ ^ 2)
      (2 * physicalTestEnergy g * max (2 * T - |x|) 0) := by
  exact le_min (convolution_starInv_norm_le_mass g hg.1 x)
    (by simpa only [physicalTestEnergy] using convolution_overlap_dirichlet_energy_bound T g hg x)
end ConnesGreen
theorem Sol_62_solution (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) :
    ‖primeSum (conv g (starInv g))‖ ≤ primeOverlapLoss T g := by
  rw [prime_convolution_eq_active_sum T g hg]
  unfold primeOverlapLoss
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  have hnpp := ((mem_activePrimePowerFinset T n).mp hn).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hnpp.two_le)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hp := convolution_mass_overlap_min_bound T g hg (Real.log n)
  have hm := convolution_mass_overlap_min_bound T g hg (-Real.log n)
  rw [abs_of_nonneg hlog] at hp
  rw [abs_neg, abs_of_nonneg hlog] at hm
  have hw : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n := by positivity
  unfold ConnesRZArithmetic.explicitPrimeSummand
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  have h := mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hp hm)) hw
  nlinarith

end 
end

-- ----- statement stub ConnesGreen.prime_convolution_overlap_mass_bound -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen

theorem ConnesGreen.prime_convolution_overlap_mass_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) :
    ‖primeSum (conv g (starInv g))‖ ≤ primeOverlapLoss T g := by port_exact_reverting @Sol_62_solution

end 
end

-- ===== Solution of ConnesRZ.mellinHat_conv_starInv =====
section

open Complex MeasureTheory ConnesRZ

namespace ConnesRZFullStar

lemma integrable_pair (g : ℝ → ℂ) (hg : IsTest g) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ =>
      g p.2 * (starRingEnd ℂ) (g (p.2 - p.1)) * Complex.exp ((z - 1 / 2) * p.1)) := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      g p.2 * (starRingEnd ℂ) (g (p.2 - p.1)) * Complex.exp ((z - 1 / 2) * p.1)) := by
    exact ((hg.1.continuous.comp continuous_snd).mul
      (Complex.continuous_conj.comp (hg.1.continuous.comp
        (continuous_snd.sub continuous_fst)))).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hsupp : HasCompactSupport (fun p : ℝ × ℝ =>
      g p.2 * (starRingEnd ℂ) (g (p.2 - p.1)) * Complex.exp ((z - 1 / 2) * p.1)) := by
    classical
    refine HasCompactSupport.intro
      (K := (fun q : ℝ × ℝ => (q.2 - q.1, q.2)) '' (tsupport g ×ˢ tsupport g))
      ((hg.2.prod hg.2).image (by fun_prop)) ?_
    rintro ⟨t, s⟩ hts
    by_contra hne
    have h1 : g s ≠ 0 := by
      intro h; apply hne; simp [h]
    have h2 : g (s - t) ≠ 0 := by
      intro h; apply hne; simp [h]
    exact hts ⟨(s - t, s), ⟨subset_tsupport _ h2, subset_tsupport _ h1⟩, by simp⟩
  exact hcont.integrable_of_hasCompactSupport hsupp

lemma integral_conj_exp (g : ℝ → ℂ) (z : ℂ) :
    (∫ u : ℝ, (starRingEnd ℂ) (g u) * Complex.exp (-((z - 1 / 2) * u))) =
      (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) z)) := by
  unfold mellinHat
  rw [← integral_conj]
  apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_sub, map_one, map_div₀, map_ofNat, Complex.conj_conj,
    Complex.conj_ofReal]
  ring

end ConnesRZFullStar

open ConnesRZFullStar in
/-- The Mellin star-square identity at every complex spectral parameter. -/
theorem Sol_63_solution (g : ℝ → ℂ) (hg : IsTest g) (z : ℂ) :
    mellinHat (conv g (starInv g)) z =
      mellinHat g z * (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) z)) := by
  unfold mellinHat
  have step1 : ∀ t : ℝ, conv g (starInv g) t * Complex.exp ((z - 1 / 2) * t) =
      ∫ s : ℝ, g s * (starRingEnd ℂ) (g (s - t)) * Complex.exp ((z - 1 / 2) * t) := by
    intro t
    show (∫ s : ℝ, g s * starInv g (t - s)) * Complex.exp ((z - 1 / 2) * t) = _
    rw [← integral_mul_const]
    apply integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp [starInv, neg_sub]
  rw [integral_congr_ae (Filter.Eventually.of_forall step1)]
  rw [integral_integral_swap (integrable_pair g hg z)]
  have step2 : ∀ s : ℝ,
      (∫ t : ℝ, g s * (starRingEnd ℂ) (g (s - t)) * Complex.exp ((z - 1 / 2) * t)) =
        (g s * Complex.exp ((z - 1 / 2) * s)) *
          ∫ u : ℝ, (starRingEnd ℂ) (g u) * Complex.exp (-((z - 1 / 2) * u)) := by
    intro s
    rw [← integral_const_mul]
    have hsub := integral_sub_left_eq_self
      (fun u : ℝ => g s * Complex.exp ((z - 1 / 2) * s) *
        ((starRingEnd ℂ) (g u) * Complex.exp (-((z - 1 / 2) * u)))) volume s
    rw [← hsub]
    apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hx : Complex.exp ((z - 1 / 2) * s) *
        Complex.exp (-((z - 1 / 2) * ((s - t : ℝ) : ℂ))) =
        Complex.exp ((z - 1 / 2) * t) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (-(g s * (starRingEnd ℂ) (g (s - t)))) * hx
  rw [integral_congr_ae (Filter.Eventually.of_forall step2)]
  rw [integral_mul_const, integral_conj_exp]
  rfl

end

-- ----- statement stub ConnesRZ.mellinHat_conv_starInv -----
section

open Complex MeasureTheory

namespace ConnesRZ

theorem mellinHat_conv_starInv (g : ℝ → ℂ) (hg : IsTest g) (z : ℂ) :
    mellinHat (conv g (starInv g)) z =
      mellinHat g z * (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) z)) := by port_exact_reverting @Sol_63_solution

end ConnesRZ
end

-- ===== Solution of ConnesGreen.pole_pair_re_ge_sinh_mass =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen
namespace ConnesRZFoundation
lemma integrable_mellinHat {g : ℝ → ℂ} (hg : IsTest g) (z : ℂ) :
    Integrable (fun t : ℝ => g t * Complex.exp ((z - 1 / 2) * t)) := by
  have hc : Continuous (fun t : ℝ => g t * Complex.exp ((z - 1 / 2) * t)) :=
    hg.1.continuous.mul (by fun_prop)
  exact hc.integrable_of_hasCompactSupport hg.2.mul_right

end ConnesRZFoundation
namespace ConnesGreen
theorem pole_pair_eq_twice_re (g : ℝ → ℂ) (hg : IsTest g) :
    mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1 =
      ((2 * (mellinHat g 0 * starRingEnd ℂ (mellinHat g 1)).re : ℝ) : ℂ) := by
  rw [ConnesRZ.mellinHat_conv_starInv g hg,
    ConnesRZ.mellinHat_conv_starInv g hg]
  simp only [map_zero, map_one, sub_zero, sub_self]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring


theorem norm_integral_mul_sq_le_L2_product {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f w : α → ℂ) (hf : MemLp f 2 μ) (hw : MemLp w 2 μ) :
    ‖∫ x, f x * w x ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖w x‖ ^ 2 ∂μ) := by
  let u := hf.norm.toLp (fun x => ‖f x‖)
  let v := hw.norm.toLp (fun x => ‖w x‖)
  have hu : u =ᵐ[μ] fun x => ‖f x‖ := hf.norm.coeFn_toLp
  have hv : v =ᵐ[μ] fun x => ‖w x‖ := hw.norm.coeFn_toLp
  have he : inner ℝ u v = ∫ x, ‖f x‖ * ‖w x‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, hv] with x hux hvx
    simp only [hux, hvx, Real.inner_apply]
  have heu : ‖u‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp only [hx, Real.inner_apply, pow_two]
  have hev : ‖v‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp only [hx, Real.inner_apply, pow_two]
  have hn : ‖∫ x, f x * w x ∂μ‖ ≤ inner ℝ u v := by
    rw [he]
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => f x * w x)
  have hcs := hn.trans (real_inner_le_norm u v)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa only [mul_pow, heu, hev] using hs

theorem integral_sinh_half_sq (T : ℝ) (hT : 0 ≤ T) :
    (∫ s in Icc (-T) T, Real.sinh (s / 2) ^ 2) = Real.sinh T - T := by
  have he (s : ℝ) : Real.sinh (s / 2) ^ 2 = (Real.cosh s - 1) / 2 := by
    have h := Real.cosh_two_mul (s / 2)
    rw [show 2 * (s / 2) = s by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (s / 2)]
  have hd (s : ℝ) : HasDerivAt (fun s => (Real.sinh s - s) / 2)
      (Real.sinh (s / 2) ^ 2) s := by
    rw [he]
    simpa using ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)).div_const 2
  have hc : Continuous (fun s : ℝ => Real.sinh (s / 2) ^ 2) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable (-T) T)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hi
  rw [integral_Icc_eq_integral_Ioc, hi, Real.sinh_neg]
  ring

theorem pole_pair_re_eq_sum_sub_difference_sq (g : ℝ → ℂ) (hg : IsTest g) :
    (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re =
      (‖mellinHat g 0 + mellinHat g 1‖ ^ 2 -
        ‖mellinHat g 0 - mellinHat g 1‖ ^ 2) / 2 := by
  rw [pole_pair_eq_twice_re g hg]
  simp only [Complex.ofReal_re]
  have h := Complex.normSq_add (mellinHat g 0) (mellinHat g 1)
  have k := Complex.normSq_sub (mellinHat g 0) (mellinHat g 1)
  simp only [Complex.normSq_eq_norm_sq] at h k
  nlinarith

theorem pole_pair_re_ge_negative_difference_sq (g : ℝ → ℂ) (hg : IsTest g) :
    -(‖mellinHat g 0 - mellinHat g 1‖ ^ 2) / 2 ≤
      (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re := by
  rw [pole_pair_re_eq_sum_sub_difference_sq g hg]
  nlinarith [sq_nonneg ‖mellinHat g 0 + mellinHat g 1‖]

theorem mellin_pole_difference_eq_sinh (g : ℝ → ℂ) (hg : IsTest g) :
    mellinHat g 0 - mellinHat g 1 =
      -2 * (∫ s : ℝ, g s * (Real.sinh (s / 2) : ℂ)) := by
  rw [mellinHat, mellinHat, ← integral_sub
    (ConnesRZFoundation.integrable_mellinHat hg 0)
    (ConnesRZFoundation.integrable_mellinHat hg 1), ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun s => by
    dsimp only
    have h0 : (((0 : ℂ) - 1/2) * s) = ((-s/2 : ℝ) : ℂ) := by push_cast; ring
    have h1 : (((1 : ℂ) - 1/2) * s) = ((s/2 : ℝ) : ℂ) := by push_cast; ring
    rw [h0, h1, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.sinh_eq]
    push_cast
    ring)

theorem supported_sinh_integral_mass_bound (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    ‖∫ s : ℝ, g s * (Real.sinh (s / 2) : ℂ)‖ ^ 2 ≤
      (Real.sinh T - T) * (∫ s : ℝ, ‖g s‖ ^ 2) := by
  let w : ℝ → ℂ := fun s => (Real.sinh (s / 2) : ℂ)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hg2 : Integrable (fun s : ℝ => ‖g s‖ ^ 2) :=
    (hg.1.1.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two, Pi.mul_apply] using hg.1.2.norm.mul_right (f' := fun s => ‖g s‖))
  have hgm : MemLp g 2 (volume.restrict (Icc (-T) T)) :=
    (memLp_two_iff_integrable_sq_norm hg.1.1.continuous.aestronglyMeasurable).mpr hg2.integrableOn
  have hwm : MemLp w 2 (volume.restrict (Icc (-T) T)) :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr
      (hw.norm.pow 2).integrableOn_Icc
  have hcs := norm_integral_mul_sq_le_L2_product
    (volume.restrict (Icc (-T) T)) g w hgm hwm
  have he : (∫ s in Icc (-T) T, g s * w s) = ∫ s : ℝ, g s * w s := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hn
    by_cases hgs : g s = 0
    · simp [hgs]
    have hm := hg.2 (subset_tsupport g hgs)
    exact False.elim (hn ⟨hm.1.le, hm.2.le⟩)
  have hwi : (∫ s in Icc (-T) T, ‖w s‖ ^ 2) = Real.sinh T - T := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact integral_sinh_half_sq T hT
  rw [he, hwi] at hcs
  have hM := setIntegral_le_integral (s := Icc (-T) T) hg2
    (ae_of_all _ (fun s => sq_nonneg ‖g s‖))
  have hW : 0 ≤ Real.sinh T - T := sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hT)
  exact hcs.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hM hW)

end ConnesGreen
theorem Sol_64_solution (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    -2 * (Real.sinh T - T) * (∫ s : ℝ, ‖g s‖ ^ 2) ≤
      (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re := by
  have hp := pole_pair_re_ge_negative_difference_sq g hg.1
  have hs := supported_sinh_integral_mass_bound T hT g hg
  rw [mellin_pole_difference_eq_sinh g hg.1, norm_mul] at hp
  norm_num only [norm_neg, norm_ofNat] at hp
  nlinarith

end 
end

-- ----- statement stub ConnesGreen.pole_pair_re_ge_sinh_mass -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen

theorem ConnesGreen.pole_pair_re_ge_sinh_mass (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    -2 * (Real.sinh T - T) * (∫ s : ℝ, ‖g s‖ ^ 2) ≤
      (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re := by port_exact_reverting @Sol_64_solution

end 
end

-- ===== Solution of ConnesGreen.supported_mellin_norm_sq_mass_bound =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ Set
noncomputable section

private theorem finite_measure_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℂ) (hf : Integrable f μ)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  let m := μ.real univ
  let J := ∫ x, ‖f x‖ ∂μ
  let L := ∫ x, ‖f x‖ ^ 2 ∂μ
  have hm : 0 ≤ m := measureReal_nonneg
  have hJ : 0 ≤ J := integral_nonneg (fun x => norm_nonneg _)
  have hnorm : ‖∫ x, f x ∂μ‖ ≤ J := norm_integral_le_integral_norm f
  have hv : 0 ≤ ∫ x, (m * ‖f x‖ - J) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have he : (∫ x, (m * ‖f x‖ - J) ^ 2 ∂μ) = m ^ 2 * L - m * J ^ 2 := by
    simp_rw [show ∀ x, (m * ‖f x‖ - J) ^ 2 =
      m ^ 2 * ‖f x‖ ^ 2 - (2 * m * J) * ‖f x‖ + J ^ 2 by intro x; ring]
    have hd : Integrable (fun x => m ^ 2 * ‖f x‖ ^ 2 - (2 * m * J) * ‖f x‖) μ :=
      (hf2.const_mul _).sub (hf.norm.const_mul _)
    rw [integral_add hd (integrable_const _),
      integral_sub (hf2.const_mul _) (hf.norm.const_mul _), integral_const_mul,
      integral_const_mul, integral_const]
    simp only [smul_eq_mul]
    dsimp [m, J, L]
    ring
  rw [he] at hv
  by_cases hm0 : m = 0
  · have hμ : μ = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact ((ENNReal.toReal_eq_zero_iff (μ univ)).mp hm0).resolve_right
        (measure_ne_top μ univ)
    simp [hμ]
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hsq : J ^ 2 ≤ m * L := by nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq

theorem Sol_65_solution (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : IsTest g ∧ tsupport g ⊆ Ioo (-T) T) (z : ℂ) :
    ‖mellinHat g z‖ ^ 2 ≤ 2 * T * Real.exp (2 * |z.re - 1 / 2| * T) *
      (∫ s : ℝ, ‖g s‖ ^ 2) := by
  let f : ℝ → ℂ := fun s => g s * Complex.exp ((z - 1 / 2) * s)
  have hc : Continuous f := hg.1.1.continuous.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hs : HasCompactSupport f := hg.1.2.mul_right
  have hf : Integrable f := hc.integrable_of_hasCompactSupport hs
  have hf2 : Integrable (fun s => ‖f s‖ ^ 2) :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two, Pi.mul_apply] using hs.norm.mul_right (f' := fun s => ‖f s‖))
  have hg2 : Integrable (fun s => ‖g s‖ ^ 2) :=
    (hg.1.1.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two, Pi.mul_apply] using hg.1.2.norm.mul_right (f' := fun s => ‖g s‖))
  have hb : ∀ s, ‖f s‖ ^ 2 ≤
      Real.exp (2 * |z.re - 1 / 2| * T) * ‖g s‖ ^ 2 := by
    intro s
    by_cases hgs : g s = 0
    · simp [f, hgs]
    have hm := hg.2 (subset_tsupport g hgs)
    have habs : |s| ≤ T := abs_le.mpr ⟨hm.1.le, hm.2.le⟩
    have he : ((z - 1 / 2) * (s : ℂ)).re ≤ |z.re - 1 / 2| * T := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc
        (z.re - 1 / 2) * s ≤ |(z.re - 1 / 2) * s| := le_abs_self _
        _ = |z.re - 1 / 2| * |s| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have he2 : Real.exp (((z - 1 / 2) * (s : ℂ)).re) ^ 2 ≤
        Real.exp (2 * |z.re - 1 / 2| * T) := by
      rw [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    dsimp [f]
    rw [norm_mul, mul_pow, Complex.norm_exp]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he2 (sq_nonneg ‖g s‖)
  have hi := (setIntegral_le_integral (s := Icc (-T) T) hf2
    (ae_of_all _ (fun s => sq_nonneg ‖f s‖))).trans
      (integral_mono hf2 (hg2.const_mul _) hb)
  rw [integral_const_mul] at hi
  have hcs := finite_measure_bound
    (volume.restrict (Icc (-T) T)) f hf.integrableOn hf2.integrableOn
  have he : mellinHat g z = ∫ s in Icc (-T) T, f s := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro s hn
    by_cases hgs : g s = 0
    · simp [hgs]
    have hm := hg.2 (subset_tsupport g hgs)
    exact False.elim (hn ⟨hm.1.le, hm.2.le⟩)
  rw [← he] at hcs
  have hv : (volume.restrict (Icc (-T) T)).real univ = 2 * T := by
    simp [Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal, hT]
  rw [hv] at hcs
  exact hcs.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * T))

end 
end

-- ----- statement stub ConnesGreen.supported_mellin_norm_sq_mass_bound -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ Set
noncomputable section




































theorem ConnesGreen.supported_mellin_norm_sq_mass_bound (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : IsTest g ∧ tsupport g ⊆ Ioo (-T) T) (z : ℂ) :
    ‖mellinHat g z‖ ^ 2 ≤ 2 * T * Real.exp (2 * |z.re - 1 / 2| * T) *
      (∫ s : ℝ, ‖g s‖ ^ 2) := by port_exact_reverting @Sol_65_solution

end 
end

-- ===== Solution of ConnesGreen.critical_mellin_mass_identity =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section

private theorem mellin_fourier_dictionary (g : ℝ → ℂ) (r : ℝ) :
    mellinHat g (1 / 2 + I * r) = 𝓕 g (-r / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold mellinHat
  simp only [add_sub_cancel_left]
  congr 1
  ext u
  rw [smul_eq_mul, mul_comm (g u)]
  congr 1
  have h : (-2 * Real.pi * u * (-r / (2 * Real.pi))) = r * u := by field_simp
  rw [h]
  push_cast
  ring

/-- Exact original 2 pi Fourier mass normalization, with no extra integrability premise. -/
theorem Sol_66_solution (g : ℝ → ℂ) (hg : IsTest g) :
    (∫ r : ℝ, ‖mellinHat g (1 / 2 + I * r)‖ ^ 2) =
      2 * Real.pi * (∫ s : ℝ, ‖g s‖ ^ 2) := by
  let f := hg.2.toSchwartzMap (hg.1.of_le (by simp))
  have hp := SchwartzMap.integral_norm_sq_fourier f
  have hp' : (∫ r : ℝ, ‖𝓕 g r‖ ^ 2) = ∫ s : ℝ, ‖g s‖ ^ 2 := by
    rw [SchwartzMap.fourier_coe] at hp
    exact hp
  have he : (fun r : ℝ => ‖mellinHat g (1 / 2 + I * r)‖ ^ 2) =
      fun r => (fun u : ℝ => ‖𝓕 g u‖ ^ 2) (-(1 / (2 * Real.pi)) * r) := by
    ext r
    rw [mellin_fourier_dictionary]
    congr 2
    ring
  rw [he]
  rw [Measure.integral_comp_mul_left (fun u : ℝ => ‖𝓕 g u‖ ^ 2) (-(1 / (2 * Real.pi)))]
  have habs : |(-(1 / (2 * Real.pi)) : ℝ)⁻¹| = 2 * Real.pi := by
    rw [inv_neg, abs_neg, one_div, inv_inv, abs_of_pos (by positivity)]
  rw [habs, smul_eq_mul, hp']

end 
end

-- ----- statement stub ConnesGreen.critical_mellin_mass_identity -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section


theorem ConnesGreen.critical_mellin_mass_identity (g : ℝ → ℂ) (hg : IsTest g) :
    (∫ r : ℝ, ‖mellinHat g (1 / 2 + I * r)‖ ^ 2) =
      2 * Real.pi * (∫ s : ℝ, ‖g s‖ ^ 2) := by port_exact_reverting @Sol_66_solution

end 
end

-- ===== Solution of ConnesGreen.RG0Integration.critical_mellin_low_mass_fraction =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesGreen WeilDefect.ConnesNative Set
open scoped FourierTransform
noncomputable section














private theorem density_integrable (g : ℝ → ℂ) (hg : IsTest g) :
    Integrable (fun r : ℝ => ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by
  let f := hg.2.toSchwartzMap (hg.1.of_le (by simp))
  have hd := (𝓕 f : SchwartzMap ℝ ℂ).memLp 2
  have hi := hd.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [SchwartzMap.fourier_coe] at hi
  have hc := hi.comp_mul_left' (R := (-(1/(2*Real.pi)) : ℝ)) (by exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  convert hc using 1
  ext r
  change ‖mellinHat g (1/2 + I*r)‖ ^ 2 = ‖𝓕 g (-(1/(2*Real.pi))*r)‖ ^ 2
  rw [mellin_fourier_dictionary]
  congr 2
  ring

theorem Sol_67_solution (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (∫ r in Icc (-B) B, ‖mellinHat g (1/2 + I*r)‖ ^ 2) ≤
      (2 * B * T / Real.pi) * (∫ r : ℝ, ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by
  have hd := (density_integrable g hg.1).integrableOn (s := Icc (-B) B)
  have hb : ∀ r : ℝ, ‖mellinHat g (1/2 + I*r)‖ ^ 2 ≤
      2*T*(∫ s : ℝ, ‖g s‖ ^ 2) := by
    intro r
    simpa using supported_mellin_norm_sq_mass_bound T hT g hg (1/2 + I*r)
  have hi := setIntegral_mono_on hd (integrableOn_const (by simp [Real.volume_Icc]))
    measurableSet_Icc (fun r _ => hb r)
  rw [setIntegral_const] at hi
  have hv : volume.real (Icc (-B) B) = 2*B := by
    simp [Real.volume_real_Icc, sub_neg_eq_add, ← two_mul,
      max_eq_left (by positivity : 0 ≤ 2*B)]
  rw [hv, smul_eq_mul] at hi
  rw [critical_mellin_mass_identity g hg.1]
  calc
    _ ≤ 4*B*T*(∫ s : ℝ, ‖g s‖ ^ 2) := by nlinarith [hi]
    _ = _ := by field_simp; ring

end 
end

-- ----- statement stub ConnesGreen.RG0Integration.critical_mellin_low_mass_fraction -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesGreen WeilDefect.ConnesNative Set
open scoped FourierTransform
noncomputable section





























theorem ConnesGreen.RG0Integration.critical_mellin_low_mass_fraction (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (∫ r in Icc (-B) B, ‖mellinHat g (1/2 + I*r)‖ ^ 2) ≤
      (2 * B * T / Real.pi) * (∫ r : ℝ, ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by port_exact_reverting @Sol_67_solution

end 
end

-- ===== Solution of ConnesGreen.arch_convolution_re_eq_gamma_density =====
section
open Complex MeasureTheory ConnesRZ
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
theorem Sol_68_solution (g : ℝ → ℂ) (hg : IsTest g) :
    (archTerm (conv g (starInv g))).re = (1 / (2 * Real.pi)) *
      ∫ r : ℝ, ‖mellinHat g (1 / 2 + I * r)‖ ^ 2 *
        ((Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi) := by 
  have hc : ∀ r : ℝ, mellinHat (conv g (starInv g)) (1 / 2 + I * r) =
      ((‖mellinHat g (1 / 2 + I * r)‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [ConnesRZ.mellinHat_conv_starInv g hg]
    have he : (1 : ℂ) - (starRingEnd ℂ) (1 / 2 + I * r) = 1 / 2 + I * r := by
      apply Complex.ext <;> simp <;> ring
    rw [he, Complex.mul_conj']
    push_cast
    rfl
  unfold archTerm
  simp_rw [hc, ← Complex.digamma_def, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  have e : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]

end 
end

-- ----- statement stub ConnesGreen.arch_convolution_re_eq_gamma_density -----
section
open Complex MeasureTheory ConnesRZ
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem ConnesGreen.arch_convolution_re_eq_gamma_density (g : ℝ → ℂ) (hg : IsTest g) :
    (archTerm (conv g (starInv g))).re = (1 / (2 * Real.pi)) *
      ∫ r : ℝ, ‖mellinHat g (1 / 2 + I * r)‖ ^ 2 *
        ((Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi) := by port_exact_reverting @Sol_68_solution

end 
end

-- ===== Solution of ConnesGreen.critical_mellin_density_integrable =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section














theorem Sol_69_solution (g : ℝ → ℂ) (hg : IsTest g) :
    Integrable (fun r : ℝ => ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by
  let f := hg.2.toSchwartzMap (hg.1.of_le (by simp))
  have hd := (𝓕 f : SchwartzMap ℝ ℂ).memLp 2
  have hi := hd.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [SchwartzMap.fourier_coe] at hi
  have hc := hi.comp_mul_left' (R := (-(1/(2*Real.pi)) : ℝ)) (by exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  convert hc using 1
  ext r
  change ‖mellinHat g (1/2 + I*r)‖ ^ 2 = ‖𝓕 g (-(1/(2*Real.pi))*r)‖ ^ 2
  rw [mellin_fourier_dictionary]
  congr 2
  ring


end 
end

-- ----- statement stub ConnesGreen.critical_mellin_density_integrable -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section

theorem ConnesGreen.critical_mellin_density_integrable (g : ℝ → ℂ) (hg : IsTest g) :
    Integrable (fun r : ℝ => ‖mellinHat g (1/2 + I*r)‖ ^ 2) := by port_exact_reverting @Sol_69_solution

end 
end

-- ===== Definitions.Def_Zeta23_GammaFacts_Series =====
section Def_70

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology

/-- Offset Weierstrass factor: `1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}`. -/
def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1







/-! ### The finite identity and the Weierstrass product -/








end DigammaSeries
end Zeta23

end 
end Def_70

-- ===== Solution of Zeta23.DigammaSeries.summable_digamma_series =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology



lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]





/-! ### The finite identity and the Weierstrass product -/








end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_71_solution {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

end

-- ----- statement stub Zeta23.DigammaSeries.summable_digamma_series -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by port_exact_reverting @Sol_71_solution

end

-- ===== Solution of Zeta23.DigammaSeries.inv_gammaSeq_eq =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology


lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring






/-! ### The finite identity and the Weierstrass product -/








end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_72_solution {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- the product of the Weierstrass factors
  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]
  -- numeric ingredients
  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  -- assemble
  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

end

-- ----- statement stub Zeta23.DigammaSeries.inv_gammaSeq_eq -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by port_exact_reverting @Sol_72_solution

end

-- ===== Solution of Zeta23.DigammaSeries.norm_wTerm_le =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology




















end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_73_solution {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

end

-- ----- statement stub Zeta23.DigammaSeries.norm_wTerm_le -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by port_exact_reverting @Sol_73_solution

end

-- ===== Solution of Zeta23.DigammaSeries.summable_wBound =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology








/-! ### The finite identity and the Weierstrass product -/








end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_74_solution (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

end

-- ----- statement stub Zeta23.DigammaSeries.summable_wBound -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by port_exact_reverting @Sol_74_solution

end

-- ===== Solution of Zeta23.DigammaSeries.inv_gamma_eq_prod =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology






lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

/-! ### The finite identity and the Weierstrass product -/

lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]







end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_75_solution {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

end

-- ----- statement stub Zeta23.DigammaSeries.inv_gamma_eq_prod -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by port_exact_reverting @Sol_75_solution

end

-- ===== Solution of Zeta23.DigammaSeries.logDeriv_one_add_wTerm =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology





















end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_76_solution {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

end

-- ----- statement stub Zeta23.DigammaSeries.logDeriv_one_add_wTerm -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by port_exact_reverting @Sol_76_solution

end

-- ===== Solution of Zeta23.DigammaSeries.hasSum_digamma_series =====
section

-- from Zeta23.GammaFacts.Series
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology





















end DigammaSeries
end Zeta23
end
open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Sol_77_solution {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, _root_.dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, _root_.dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

end

-- ----- statement stub Zeta23.DigammaSeries.hasSum_digamma_series -----
section

open Zeta23
open DigammaSeries
open Complex Filter Topology

theorem Zeta23.DigammaSeries.hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by port_exact_reverting @Sol_77_solution

end

-- ===== Solution of Zeta23.MuFields.re_term_eq =====
section

-- from Zeta23.GammaFacts.Mu
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Mu.lean — the remaining H-Γ fields from the digamma series.  Canonical text: the paper [eq:mufacts]:
"μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1, μ(τ) = (1/2π)log(|τ|/2π)
+ O(τ⁻²), μ′(τ) ≪ |τ|⁻¹ (|τ| ≥ 1)" plus the [eq:muints] integrals.
The ψ-toolkit is developed at a parametrized abscissa
a ∈ (0,1) (covers ζ's a = 1/4 and, composed with the recurrence, Theorem E's
a = 1/4 + κ/2).  Foundation: Zeta23.DigammaSeries.
-/

noncomputable section

namespace Zeta23
namespace MuFields

open Complex Filter Topology

variable {a : ℝ}






/-! ### Monotonicity on the vertical line, and the μ order facts -/






/-! ### The derivative bound μ′ ≪ 1/|τ|  (via the trigamma series) -/




end MuFields
end Zeta23
end
open Zeta23
open Complex Filter Topology
variable {a : ℝ}

theorem Sol_78_solution (t : ℝ) (n : ℕ) :
    ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((a : ℂ) + Complex.I * t) + n + 1)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2) := by
  rw [Complex.sub_re]
  congr 1
  · rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) by
        push_cast
        ring]
    exact Complex.ofReal_re _
  · rw [one_div, Complex.inv_re]
    have hre : (((a : ℂ) + Complex.I * t) + n + 1).re = (n : ℝ) + 1 + a := by
      simp
      ring
    have him : (((a : ℂ) + Complex.I * t) + n + 1).im = t := by simp
    rw [hre, Complex.normSq_apply, hre, him]
    ring

end

-- ----- statement stub Zeta23.MuFields.re_term_eq -----
section

open Complex Filter Topology
variable {a : ℝ}

theorem Zeta23.MuFields.re_term_eq (t : ℝ) (n : ℕ) :
    ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((a : ℂ) + Complex.I * t) + n + 1)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2) := by port_exact_reverting @Sol_78_solution

end

-- ===== Solution of Zeta23.MuFields.re_digamma_vertical =====
section

-- from Zeta23.GammaFacts.Series
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology








/-! ### The finite identity and the Weierstrass product -/







/-- **The digamma partial-fraction series** (paper [eq:mufacts]'s parenthetical, the
keystone for the remaining H-Γ fields):
ψ(z) = −γ − 1/z + Σ'ₙ (1/(n+1) − 1/(z+n+1)) for z off the integers. -/
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]
  ring

end DigammaSeries
end Zeta23
end
end

-- from Zeta23.GammaFacts.Mu
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Mu.lean — the remaining H-Γ fields from the digamma series.  Canonical text: the paper [eq:mufacts]:
"μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1, μ(τ) = (1/2π)log(|τ|/2π)
+ O(τ⁻²), μ′(τ) ≪ |τ|⁻¹ (|τ| ≥ 1)" plus the [eq:muints] integrals.
The ψ-toolkit is developed at a parametrized abscissa
a ∈ (0,1) (covers ζ's a = 1/4 and, composed with the recurrence, Theorem E's
a = 1/4 + κ/2).  Foundation: Zeta23.DigammaSeries.
-/

noncomputable section

namespace Zeta23
namespace MuFields

open Complex Filter Topology

variable {a : ℝ}

/-- Points a + it with a ∈ (0,1) avoid the integers. -/
lemma abscissa_mem (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ((a : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  simp at hre
  have h0 : (0 : ℤ) < k := by
    have h : (0 : ℝ) < (k : ℝ) := by rw [hre]; exact ha0
    exact_mod_cast h
  have h1 : k < 1 := by
    have h : (k : ℝ) < 1 := by rw [hre]; exact ha1
    exact_mod_cast h
  omega


/-- Re(1/z) on the line. -/
lemma re_inv_eq (t : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + Complex.I * t)).re = a / (a ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re]
  have hre : ((a : ℂ) + Complex.I * t).re = a := by simp
  have him : ((a : ℂ) + Complex.I * t).im = t := by simp
  rw [hre, Complex.normSq_apply, hre, him]
  ring



/-! ### Monotonicity on the vertical line, and the μ order facts -/






/-! ### The derivative bound μ′ ≪ 1/|τ|  (via the trigamma series) -/




end MuFields
end Zeta23
end
open Zeta23
open MuFields
open Complex Filter Topology
variable {a : ℝ}

theorem Sol_79_solution (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * t)).re
      = -Real.eulerMascheroniConstant - a / (a ^ 2 + t ^ 2)
        + ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hmem := abscissa_mem ha0 ha1 t
  have h := Zeta23.DigammaSeries.digamma_series hmem
  have hre := congrArg Complex.re h
  rw [hre]
  rw [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  congr 1
  · congr 1
    exact re_inv_eq t
  · -- re of the tsum = tsum of re
    have hs := Zeta23.DigammaSeries.summable_digamma_series hmem
    have hmap := Complex.reCLM.map_tsum hs
    rw [show (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))).re
      = Complex.reCLM (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))) from rfl, hmap]
    congr 1
    funext n
    exact re_term_eq t n

end

-- ----- statement stub Zeta23.MuFields.re_digamma_vertical -----
section

open Complex Filter Topology
variable {a : ℝ}

theorem Zeta23.MuFields.re_digamma_vertical (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * t)).re
      = -Real.eulerMascheroniConstant - a / (a ^ 2 + t ^ 2)
        + ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by port_exact_reverting @Sol_79_solution

end

-- ===== Solution of Zeta23.MuFields.re_digamma_mono =====
section

-- from Zeta23.GammaFacts.Mu
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Mu.lean — the remaining H-Γ fields from the digamma series.  Canonical text: the paper [eq:mufacts]:
"μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1, μ(τ) = (1/2π)log(|τ|/2π)
+ O(τ⁻²), μ′(τ) ≪ |τ|⁻¹ (|τ| ≥ 1)" plus the [eq:muints] integrals.
The ψ-toolkit is developed at a parametrized abscissa
a ∈ (0,1) (covers ζ's a = 1/4 and, composed with the recurrence, Theorem E's
a = 1/4 + κ/2).  Foundation: Zeta23.DigammaSeries.
-/

noncomputable section

namespace Zeta23
namespace MuFields

open Complex Filter Topology

variable {a : ℝ}

















/-- Summability of the real series. -/
lemma summable_re_terms (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    Summable (fun n : ℕ =>
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hs := Zeta23.DigammaSeries.summable_digamma_series (abscissa_mem ha0 ha1 t)
  have hmap := hs.map Complex.reCLM Complex.continuous_re
  refine hmap.congr fun n => ?_
  exact re_term_eq t n


/-! ### Monotonicity on the vertical line, and the μ order facts -/






/-! ### The derivative bound μ′ ≪ 1/|τ|  (via the trigamma series) -/




end MuFields
end Zeta23
end
open Zeta23
open MuFields
open Complex Filter Topology
variable {a : ℝ}

theorem Sol_80_solution (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ) + Complex.I * t)).re)
      (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only
  rw [re_digamma_vertical ha0 ha1, re_digamma_vertical ha0 ha1]
  have ht1 : (0 : ℝ) ≤ t₁ := h₁
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hmono1 : a / (a ^ 2 + t₂ ^ 2) ≤ a / (a ^ 2 + t₁ ^ 2) :=
    div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2))
        ≤ 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2) := by
    intro n
    have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have h2 : ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2)
        ≤ ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2) :=
      div_le_div_of_nonneg_left hna.le (by positivity) (by linarith)
    linarith
  have hsum := (summable_re_terms ha0 ha1 t₁).tsum_le_tsum hterm
    (summable_re_terms ha0 ha1 t₂)
  linarith

end

-- ----- statement stub Zeta23.MuFields.re_digamma_mono -----
section

open Complex Filter Topology
variable {a : ℝ}

theorem Zeta23.MuFields.re_digamma_mono (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ) + Complex.I * t)).re)
      (Set.Ici (0 : ℝ)) := by port_exact_reverting @Sol_80_solution

end

-- ===== Solution of ConnesGreen.gammaBracket_le_of_abs_le =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex
theorem digamma_conj (z : ℂ) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w
    simp only [Function.comp_apply]
    rw [Complex.Gamma_conj]
    exact Complex.conj_conj _
  have hd : deriv Complex.Gamma ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (deriv Complex.Gamma z) := by
    conv_lhs => rw [← hG, deriv_conj_conj]
    simp only [Function.comp_apply, Complex.conj_conj]
  simp only [Complex.digamma_def, logDeriv_apply]
  rw [hd, Complex.Gamma_conj, ← map_div₀]

theorem Sol_81_solution (B r : ℝ) (hB : 0 ≤ B) (hBr : B ≤ |r|) :
    (Complex.digamma (1 / 4 + I * B / 2)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by 
  have hm := Zeta23.MuFields.re_digamma_mono (a := 1 / 4) (by norm_num) (by norm_num)
    (show 0 ≤ B / 2 by positivity) (show 0 ≤ |r| / 2 by positivity)
    (div_le_div_of_nonneg_right hBr (by norm_num : (0 : ℝ) ≤ 2))
  have he : ∀ x : ℝ, ((1 / 4 : ℝ) : ℂ) + I * ((x / 2 : ℝ) : ℂ) =
      1 / 4 + I * x / 2 := by intro x; push_cast; ring
  simp only [he] at hm
  have ha : (Complex.digamma (1 / 4 + I * ((|r| : ℝ) : ℂ) / 2)).re =
      (Complex.digamma (1 / 4 + I * r / 2)).re := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr]
      have harg : (1 / 4 + I * ((-r : ℝ) : ℂ) / 2 : ℂ) =
          (starRingEnd ℂ) (1 / 4 + I * r / 2) := by
        apply Complex.ext <;> simp [map_ofNat]
      rw [harg, digamma_conj]
      simp
  rw [ha] at hm
  exact sub_le_sub_right hm _

end

-- ----- statement stub ConnesGreen.gammaBracket_le_of_abs_le -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.gammaBracket_le_of_abs_le (B r : ℝ) (hB : 0 ≤ B) (hBr : B ≤ |r|) :
    (Complex.digamma (1 / 4 + I * B / 2)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by port_exact_reverting @Sol_81_solution

end

-- ===== Solution of ConnesGreen.digamma_re_vertical_minimum =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex
theorem reciprocal_re_vertical_le (a : ℝ) (ha : 0 < a) (r : ℝ) :
    (1 / ((a : ℂ) + I * r)).re ≤ 1 / a := by
  have hd : 0 < a ^ 2 + r ^ 2 := by nlinarith [sq_nonneg r]
  simp only [one_div, Complex.inv_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, zero_sub,
    zero_add, add_zero, neg_zero, Complex.normSq_apply, ← pow_two, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← one_div]
  change a / (a ^ 2 + r ^ 2) ≤ 1 / a
  apply (div_le_div_iff₀ hd ha).mpr
  nlinarith [sq_nonneg r]

/-- Exact vertical-line minimum from the EXISTING convergent digamma series,
on the open unit real strip containing the original gamma argument. -/
theorem Sol_82_solution (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (r : ℝ) :
    (Complex.digamma (a : ℂ)).re ≤ (Complex.digamma ((a : ℂ) + I * r)).re := by
  have hmem : ∀ s : ℂ, s.re = a → s ∈ Complex.integerComplement := by
    intro s hs
    rintro ⟨k, hk⟩
    have h := congrArg Complex.re hk
    simp only [Complex.intCast_re] at h
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) from by linarith)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 from by linarith)
    omega
  have h0 := (Zeta23.DigammaSeries.hasSum_digamma_series (hmem (a : ℂ) (by simp))).map Complex.reCLM Complex.reCLM.continuous
  have hr := (Zeta23.DigammaSeries.hasSum_digamma_series
    (hmem ((a : ℂ) + I * r) (by simp))).map Complex.reCLM Complex.reCLM.continuous
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℂ) + 1) - 1 / ((a : ℂ) + n + 1)).re ≤
        (1 / ((n : ℂ) + 1) - 1 / (((a : ℂ) + I * r) + n + 1)).re := by
    intro n
    have h := reciprocal_re_vertical_le (a + n + 1) (by positivity) r
    have e0 : (a : ℂ) + n + 1 = ((a + n + 1 : ℝ) : ℂ) := by push_cast; ring
    have er : ((a : ℂ) + I * r) + n + 1 = ((a + n + 1 : ℝ) : ℂ) + I * r := by push_cast; ring
    rw [e0, er]
    simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.one_re] at ⊢
    linarith
  have hs := hasSum_le hterm h0 hr
  have hi := reciprocal_re_vertical_le a ha r
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re,
    Complex.div_ofReal_re, Complex.one_re] at hs
  linarith


end

-- ----- statement stub ConnesGreen.digamma_re_vertical_minimum -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.digamma_re_vertical_minimum (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (r : ℝ) :
    (Complex.digamma (a : ℂ)).re ≤ (Complex.digamma ((a : ℂ) + I * r)).re := by port_exact_reverting @Sol_82_solution

end

-- ===== Solution of ConnesGreen.gammaBracket_zero_le =====
section
set_option autoImplicit false
open Complex
theorem Sol_83_solution (r : ℝ) : (Complex.digamma (1 / 4 : ℂ)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by
  have h := ConnesGreen.digamma_re_vertical_minimum (1 / 4) (by norm_num) (by norm_num) (r / 2)
  have he : ((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ) = 1 / 4 + I * r / 2 := by push_cast; ring
  rw [he] at h
  norm_num at h
  exact sub_le_sub_right h _


end

-- ----- statement stub ConnesGreen.gammaBracket_zero_le -----
section
set_option autoImplicit false
open Complex

theorem ConnesGreen.gammaBracket_zero_le (r : ℝ) : (Complex.digamma (1 / 4 : ℂ)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by port_exact_reverting @Sol_83_solution

end

-- ===== Definitions.Def_Zeta23_ExplicitFormula =====
section Def_84

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ExplicitFormula.lean  —  the explicit formula, normalisations (paper App. A [app:EF]).

The *normalisation chain*: the passage from a literature-verbatim explicit formula to the paper's
density ν_X = μ + Π_X + P_X [eq:mudef]–[eq:nudef], with every 2π and every sign:

  * `EF.literatureRHS` / `EF_lit` : the right-hand side of [eq:EFstd] (App. A, first display), i.e. the
    Weil explicit formula in the form the paper quotes from [IK04, Thm 5.12] / [Wei52] / [Bom00],
    for a single test function k ∈ C_c²(ℝ) with h(z) := ∫ k(u) e^{izu} du;
  * `EF.prop_EF_of_lit` : [eq:EFstd] for k := f ⋆ g̃  ⟹  [eq:EF]  W(f,g) = ∫ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,
    X = e^L, for f, g ∈ C_c²(ℝ) supported in [−L/2, L/2]  — exactly App. A's three identifications
    (Gamma term, prime term, pole term) plus h_{f⋆g̃}(z) = h_f(z)·conj(h_g(conj z)).

The truth of [eq:EFstd] itself (contour integration of
h((s-1/2)/i)·ξ'/ξ(s)) is the hypothesis `EF_lit`, stated for the zero configuration
abstractly.

CONVENTIONS (paper [Notation]).  Paper Fourier transform:
    f̂(τ) = h_f(τ) := ∫_ℝ f(u) e^{iτu} du,   inversion  f(u) = (1/2π) ∫_ℝ h_f(r) e^{-iru} dr.
Mathlib: 𝓕 f w = ∫ v, exp(-2πi v w) • f v.  Dictionary (proved below, `paperFT_ofReal_eq_fourier`):
    h_f(τ) = 𝓕 f (-τ/(2π)).
-/

open MeasureTheory Complex Filter Set
open scoped Real FourierTransform Convolution ComplexConjugate ArithmeticFunction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Zeta23
namespace EF

/-! ### App. A objects owned by this file -/

/-- App. A: `g̃(u) := conj (g(−u))`. -/
def tilde (g : ℝ → ℂ) : ℝ → ℂ := fun u => conj (g (-u))

/-- App. A: the Weil test function `k := f ⋆ g̃`, i.e. `k(x) = ∫ f(t) g̃(x − t) dt`
(Mathlib convolution w.r.t. Lebesgue measure and the ℝ-bilinear map `ContinuousLinearMap.mul ℝ ℂ`). -/
def weilTest (f g : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℝ ℂ] tilde g

end EF


namespace EF

/-! ## The literature form [eq:EFstd] -/






/-- Right-hand side of [eq:EFstd] (App. A, first display), VERBATIM:
`h(i/2) + h(−i/2) − Σ_{n≥1} Λ(n) n^{-1/2} (k(log n) + k(−log n)) + (1/2π) ∫_ℝ h(r) [Re Γ'/Γ(1/4 + ir/2) − log π] dr`
with `h := paperFT k`.  The n-sum is written over all `n : ℕ` (Λ(0) = Λ(1) = 0); for compactly supported k it
has finite support. -/
def literatureRHS (k : ℝ → ℂ) : ℂ :=
  paperFT k (I / 2) + paperFT k (-I / 2)
  - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (k (Real.log n) + k (-Real.log n))
  + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * (gammaBracket r : ℂ)

/-- **H-EF, literature form** ([eq:EFstd]; [IK04, Thm 5.12] specialised to ζ / [Wei52] / [Bom00]):
for every `k ∈ C_c²(ℝ)` with `h(z) := ∫ k(u)e^{izu}du`,
`Σ_ρ m_ρ h(γ_ρ) = literatureRHS k`, the zero sum converging absolutely (paper: "here absolutely
convergent since h(r) ≪_k (1+|r|)^{-2} on |Im r| ≤ 1/2").  It is a hypothesis
(structure field in Hypotheses.lean), never a Lean axiom. -/
def EF_lit (Z : ZeroConfig) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) = literatureRHS k


/-! ## ℂ-specialised integral helpers

(In this toolchain `rw [← integral_const_mul]` fails to key-match on ℂ-valued integrals because the
RCLike-generic lemma elaborates `Mul ℂ`/`NormedAddCommGroup ℂ` through a different instance path than
a goal written with `*`; restating the lemmas at ℂ (proved by `exact`) makes `rw` usable.) -/




/-! ## Dictionary with Mathlib's Fourier transform -/




/-! ## The test function k = f ⋆ g̃ -/










/-! ## App. A: the three identifications -/








/-! ### Pole term: inversion + Fubini, and the two explicit integrals -/











/-- The truncated growing weight `E_L(u) := 1_{[−L,L]}(u) e^{|u|/2}`. -/
def EL (L : ℝ) : ℝ → ℂ := (Icc (-L) L).indicator fun u => (Real.exp (|u| / 2) : ℂ)





/-! ### Integrability of the three densities against h (from the computations above) -/





/-! ## Adding up -/


/-! ## [prop:EF] from the literature form -/


end EF
end Zeta23

end 
end Def_84

-- ===== Definitions.Def_Zeta23_GammaFacts_StirlingVert =====
section Def_85

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/



/-! ### Elementary bounds for points in the right half-plane -/





/-! ### The antiderivative `F(x) = log(x + w)` on `[0, ∞)` -/



/-! ### The per-interval expansion -/


/-- the per-interval remainder `ε_m(w) := ∫_m^{m+1} (x−m)²/((m+w)²(x+w)) dx`. -/
def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))



/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}







/-- the second-order telescoping remainder `ρ_n := 1/(z_n² z_{n+1})`. -/
def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))





/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/




/-! ### Summability of the remainders and tsum bounds -/









/-! ### Limits -/



/-! ### The exact identity and the Stirling bound -/





end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23

end 
end Def_85

-- ===== Definitions.Def_Zeta23_WeilEF_VerticalLine =====
section Def_86

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/VerticalLine.lean.  Vertical-line integrals for the EF contour.

KEY DEVICE (no contour shifting needed on the prime side): for s = c + it on a vertical line,
H(s) := h((s−1/2)/i) = paperFT k (t − i·b) with b := c − 1/2, and
  paperFT k (t − i·b) = paperFT k_b t,  where k_b(u) := k(u)·e^{b·u}  (the TILTED test function,
still C_c²).  Hence the line integral (1/2π)∫ H(c+it)·n^{−c−it} dt is, by Fourier inversion of
k_b (Zeta23.EF.paper_inversion, proved in Zeta23/ExplicitFormula.lean, with integrability from
Zeta23/ExplicitFormula/Bridge.lean's integrable_fourier_of_contDiff_two),
  n^{−c}·k_b(log n) = n^{−c}·k(log n)·n^{b} = n^{−1/2}·k(log n).
Summing against −ζ'/ζ(c+it) = Σ Λ(n)n^{−c−it} (Mathlib LSeries, 1 < c) with a dominated
tsum/integral swap (domination: ‖paperFT k_b t‖(1+t²) ≤ ‖k_b‖₁+‖k_b''‖₁ from
Zeta23.EF.norm_paperFT_mul_one_add_sq_le × Σ Λ(n)n^{−c} < ∞) gives the prime side.
-/

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex MeasureTheory
open scoped ArithmeticFunction

/-- The test function on vertical lines: H(s) := h((s − 1/2)/i). -/
def Hfn (k : ℝ → ℂ) (s : ℂ) : ℂ := paperFT k ((s - 1/2) / I)

/-- The tilted test function k_b(u) := k(u)·e^{b u}. -/
def tilt (k : ℝ → ℂ) (b : ℝ) : ℝ → ℂ := fun u => k u * (Real.exp (b * u) : ℂ)



















end WeilEF
end Zeta23

end 
end Def_86

-- ===== Solution of Zeta23.StirlingVert.norm_eps_le =====
section

-- from Zeta23.GammaFacts.StirlingVert
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/



/-! ### Elementary bounds for points in the right half-plane -/

/-- for `x ≥ 0` real and `0 < re w`: `‖x + w‖ ≥ |im w|`. -/
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith


theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

/-! ### The antiderivative `F(x) = log(x + w)` on `[0, ∞)` -/



/-! ### The per-interval expansion -/





/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}












/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/




/-! ### Summability of the remainders and tsum bounds -/









/-! ### Limits -/



/-! ### The exact identity and the Stirling bound -/





end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23
end
open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set

theorem Sol_87_solution {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

end

-- ----- statement stub Zeta23.StirlingVert.norm_eps_le -----
section

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set

theorem Zeta23.StirlingVert.norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by port_exact_reverting @Sol_87_solution

end

-- ===== Solution of Zeta23.StirlingVert.integral_inv_add_eq =====
section

-- from Zeta23.GammaFacts.StirlingVert
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/

theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f


/-! ### Elementary bounds for points in the right half-plane -/















/-- exact algebra: `1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))`. -/
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring




/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}












/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/




/-! ### Summability of the remainders and tsum bounds -/









/-! ### Limits -/



/-! ### The exact identity and the Stirling bound -/





end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23
end
open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set

theorem Sol_88_solution {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

end

-- ----- statement stub Zeta23.StirlingVert.integral_inv_add_eq -----
section

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set

theorem Zeta23.StirlingVert.integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by port_exact_reverting @Sol_88_solution

end

-- ===== Solution of Zeta23.StirlingVert.partial_sum_eq =====
section

-- from Zeta23.GammaFacts.StirlingVert
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/



/-! ### Elementary bounds for points in the right half-plane -/





theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))






theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

/-- FTC: `∫_m^{m+1} dx/(x+w) = log(m+1+w) − log(m+w)` for `m ≥ 0`. -/
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

/-! ### The per-interval expansion -/





/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}

theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this




/-- (I1) `1/z_n = [log z_{n+1} − log z_n] + (1/2)/z_n² − ε_{n+1}`. -/
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1


/-- (I2) `1/z_n² = (1/z_n − 1/z_{n+1}) + ρ_n`. -/
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring




/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/




/-! ### Summability of the remainders and tsum bounds -/









/-! ### Limits -/



/-! ### The exact identity and the Stirling bound -/





end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23
end
open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Sol_89_solution (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

end

-- ----- statement stub Zeta23.StirlingVert.partial_sum_eq -----
section

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Zeta23.StirlingVert.partial_sum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by port_exact_reverting @Sol_89_solution

end

-- ===== Solution of Zeta23.StirlingVert.tendsto_harmonic_sub_clog =====
section

-- from Zeta23.GammaFacts.Series
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology








/-! ### The finite identity and the Weierstrass product -/














end DigammaSeries
end Zeta23
end
end

-- from Zeta23.GammaFacts.StirlingVert
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/



/-! ### Elementary bounds for points in the right half-plane -/





/-! ### The antiderivative `F(x) = log(x + w)` on `[0, ∞)` -/



/-! ### The per-interval expansion -/





/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}









































end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23
end
open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Sol_90_solution (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  -- split:  [H_N − Real.log(N+1)] − log(1 + w/(N+1))
  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, Zeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

end

-- ----- statement stub Zeta23.StirlingVert.tendsto_harmonic_sub_clog -----
section

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Zeta23.StirlingVert.tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by port_exact_reverting @Sol_90_solution

end

-- ===== Solution of Zeta23.StirlingVert.digamma_eq =====
section

-- from Zeta23.GammaFacts.StirlingVert
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/



/-! ### Elementary bounds for points in the right half-plane -/





/-! ### The antiderivative `F(x) = log(x + w)` on `[0, ∞)` -/



/-! ### The per-interval expansion -/





/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}








theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith





theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this


/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/




/-! ### Summability of the remainders and tsum bounds -/

theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp






/-! ### Limits -/


theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

/-! ### The exact identity and the Stirling bound -/





end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23
end
open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Sol_91_solution (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat
  -- the same partial sums, rearranged
  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [partial_sum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

end

-- ----- statement stub Zeta23.StirlingVert.digamma_eq -----
section

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Zeta23.StirlingVert.digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by port_exact_reverting @Sol_91_solution

end

-- ===== Solution of Zeta23.StirlingVert.digamma_stirling =====
section

-- from Zeta23.GammaFacts.StirlingVert
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/



/-! ### Elementary bounds for points in the right half-plane -/













































section Seq
variable {w : ℂ}




































theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

/-! ### Summability of the remainders and tsum bounds -/












theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

/-! ### Limits -/



/-! ### The exact identity and the Stirling bound -/


/-- `log(1+w) − log w = 1/w − 1/(2w²) + ε_0`. -/
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp


end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart




end RePart

end StirlingVert
end Zeta23
end
open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Sol_92_solution (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw
  -- algebra: ψ − log w + 1/(2w) = −1/(2w²(1+w)) + ε₀ − ½Σρ + Σε
  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end

-- ----- statement stub Zeta23.StirlingVert.digamma_stirling -----
section

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}

theorem Zeta23.StirlingVert.digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by port_exact_reverting @Sol_92_solution

end

-- ===== Solution of Zeta23.WeilEF.digamma_growth_strip =====
section

-- from Zeta23.WeilEF.VerticalLine
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/VerticalLine.lean.  Vertical-line integrals for the EF contour.

KEY DEVICE (no contour shifting needed on the prime side): for s = c + it on a vertical line,
H(s) := h((s−1/2)/i) = paperFT k (t − i·b) with b := c − 1/2, and
  paperFT k (t − i·b) = paperFT k_b t,  where k_b(u) := k(u)·e^{b·u}  (the TILTED test function,
still C_c²).  Hence the line integral (1/2π)∫ H(c+it)·n^{−c−it} dt is, by Fourier inversion of
k_b (Zeta23.EF.paper_inversion, proved in Zeta23/ExplicitFormula.lean, with integrability from
Zeta23/ExplicitFormula/Bridge.lean's integrable_fourier_of_contDiff_two),
  n^{−c}·k_b(log n) = n^{−c}·k(log n)·n^{b} = n^{−1/2}·k(log n).
Summing against −ζ'/ζ(c+it) = Σ Λ(n)n^{−c−it} (Mathlib LSeries, 1 < c) with a dominated
tsum/integral swap (domination: ‖paperFT k_b t‖(1+t²) ≤ ‖k_b‖₁+‖k_b''‖₁ from
Zeta23.EF.norm_paperFT_mul_one_add_sq_le × Σ Λ(n)n^{−c} < ∞) gives the prime side.
-/

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex MeasureTheory
open scoped ArithmeticFunction





















end WeilEF
end Zeta23
end
open Zeta23
open WeilEF
open Complex MeasureTheory
open scoped ArithmeticFunction

theorem Sol_93_solution : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 1 →
    ‖Complex.digamma s‖ ≤ C * Real.log (2 + |s.im|) := by
  -- differentiability of ψ on the right half-plane
  have hdiff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ Complex.digamma s := by
    intro s hs
    have hzero : ∀ m : ℕ, s ≠ -(m : ℂ) := by
      intro m h
      rw [h] at hs
      simp only [Complex.neg_re, Complex.natCast_re] at hs
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hΓan : AnalyticAt ℂ Complex.Gamma s := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hopen.mem_nhds hs] with w hw
      refine Complex.differentiableAt_Gamma w fun m => ?_
      intro h
      rw [h] at hw
      simp only [Complex.neg_re, Complex.natCast_re] at hw
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hΓne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hzero
    have hψan : AnalyticAt ℂ Complex.digamma s := by
      have h1 : AnalyticAt ℂ (deriv Complex.Gamma) s := hΓan.deriv
      have h2 := h1.div hΓan hΓne
      exact h2.congr (by
        filter_upwards with w
        rw [Complex.digamma_def, logDeriv_apply]
        rfl)
    exact hψan.differentiableAt
  -- bound on the compact rectangle |Im| ≤ 1/2
  have hK : IsCompact (Complex.reProdIm (Set.Icc (1/4 : ℝ) 1) (Set.Icc (-(1/2) : ℝ) (1/2))) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn Complex.digamma
      (Complex.reProdIm (Set.Icc (1/4 : ℝ) 1) (Set.Icc (-(1/2) : ℝ) (1/2))) := by
    intro s hs
    have hsre : 1/4 ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
    exact ((hdiff s (by linarith)).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcontK
  have hM0 : (0 : ℝ) ≤ M := by
    have h := hM (1/2 : ℂ) (by
      rw [Complex.mem_reProdIm]
      constructor
      · simp only [Complex.div_ofNat_re, Complex.one_re]
        norm_num
      · simp only [Complex.div_ofNat_im, Complex.one_im]
        norm_num)
    exact le_trans (norm_nonneg _) h
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set K₀ : ℝ := 14 + Real.pi + Real.log 4 with hK₀
  have hK₀0 : (0 : ℝ) < K₀ := by positivity
  refine ⟨max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1, by positivity, fun s hre1 hre2 => ?_⟩
  have hlogmono : Real.log 2 ≤ Real.log (2 + |s.im|) := by
    apply Real.log_le_log (by norm_num)
    have := abs_nonneg s.im
    linarith
  have hlogpos : (0 : ℝ) < Real.log (2 + |s.im|) := lt_of_lt_of_le hlog2 hlogmono
  rcases le_or_gt (|s.im|) (1/2) with him | him
  · -- compact part
    have hsK : s ∈ Complex.reProdIm (Set.Icc (1/4 : ℝ) 1) (Set.Icc (-(1/2) : ℝ) (1/2)) := by
      rw [Complex.mem_reProdIm]
      refine ⟨⟨hre1, hre2⟩, ?_⟩
      rw [Set.mem_Icc]
      constructor <;> [linarith [neg_abs_le s.im]; linarith [le_abs_self s.im]]
    calc ‖Complex.digamma s‖ ≤ M := hM s hsK
      _ = (M / Real.log 2) * Real.log 2 := by
          field_simp
      _ ≤ (max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1) * Real.log (2 + |s.im|) := by
          apply mul_le_mul ?_ hlogmono hlog2.le (by positivity)
          calc M / Real.log 2 ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) := le_max_left _ _
            _ ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1 := by linarith
  · -- Stirling part: ‖ψ‖ ≤ ‖ψ − log s + (1/2)/s‖ + ‖log s‖ + ‖(1/2)/s‖
    have hsre0 : (0 : ℝ) < s.re := by linarith
    have hst := Zeta23.StirlingVert.digamma_stirling (w := s) hsre0 (by linarith)
    have hsnorm_lo : (1/4 : ℝ) ≤ ‖s‖ :=
      le_trans hre1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm s))
    have hsnorm0 : (0 : ℝ) < ‖s‖ := by linarith
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, norm_zero] at hsnorm0
      exact lt_irrefl 0 hsnorm0
    have hsnorm_hi : ‖s‖ ≤ 1 + |s.im| := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 1 + |s.im| := by
            have : |s.re| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
            linarith
    -- ‖log s‖ ≤ |log ‖s‖| + π ≤ (log 4 + log(2+|im|)) + π
    have hlog_s : ‖Complex.log s‖ ≤ |Real.log ‖s‖| + Real.pi := by
      calc ‖Complex.log s‖ ≤ |(Complex.log s).re| + |(Complex.log s).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ |Real.log ‖s‖| + Real.pi := by
            rw [Complex.log_re, Complex.log_im]
            have := Complex.abs_arg_le_pi s
            linarith [abs_nonneg (Complex.arg s)]
    have hlog_abs : |Real.log ‖s‖| ≤ Real.log 4 + Real.log (2 + |s.im|) := by
      rcases le_or_gt (Real.log ‖s‖) 0 with hneg | hpos
      · -- ‖s‖ ≤ 1-ish: |log| = −log ≤ log 4 since ‖s‖ ≥ 1/4
        have h1 : Real.log (1/4 : ℝ) ≤ Real.log ‖s‖ := Real.log_le_log (by norm_num) hsnorm_lo
        have h2 : Real.log (1/4 : ℝ) = -Real.log 4 := by
          rw [show (1/4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
        rw [abs_of_nonpos hneg]
        have h3 : (0 : ℝ) ≤ Real.log (2 + |s.im|) := by
          apply Real.log_nonneg
          have := abs_nonneg s.im
          linarith
        linarith
      · rw [abs_of_pos hpos]
        have h1 : Real.log ‖s‖ ≤ Real.log (2 + |s.im|) := by
          apply Real.log_le_log hsnorm0
          have := abs_nonneg s.im
          linarith
        have h2 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith
    have hinv_s : ‖(1/2 : ℂ) / s‖ ≤ 2 := by
      rw [norm_div]
      have h1 : ‖(1/2 : ℂ)‖ = 1/2 := by
        rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [h1, div_le_iff₀ hsnorm0]
      linarith
    have him2 : 3 / s.im ^ 2 ≤ 12 := by
      have h1 : (1/4 : ℝ) ≤ s.im ^ 2 := by
        have h2 : (1/2 : ℝ) ≤ |s.im| := him.le
        nlinarith [abs_nonneg s.im, sq_abs s.im]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have htot : ‖Complex.digamma s‖
        ≤ Real.log (2 + |s.im|) + K₀ := by
      have h1 : ‖Complex.digamma s‖
          ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖
            + ‖(1/2 : ℂ) / s‖ := by
        have h2 : Complex.digamma s = (Complex.digamma s - Complex.log s + (1/2 : ℂ) / s)
            + Complex.log s - (1/2 : ℂ) / s := by ring
        calc ‖Complex.digamma s‖
            = ‖(Complex.digamma s - Complex.log s + (1/2 : ℂ) / s)
                + Complex.log s - (1/2 : ℂ) / s‖ := by rw [← h2]
          _ ≤ ‖(Complex.digamma s - Complex.log s + (1/2 : ℂ) / s) + Complex.log s‖
              + ‖(1/2 : ℂ) / s‖ := norm_sub_le _ _
          _ ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖
              + ‖(1/2 : ℂ) / s‖ := by
              have := norm_add_le (Complex.digamma s - Complex.log s + (1/2 : ℂ) / s)
                (Complex.log s)
              linarith
      rw [hK₀]
      have hπ4 : Real.pi < 4 := Real.pi_lt_four
      calc ‖Complex.digamma s‖
          ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖
            + ‖(1/2 : ℂ) / s‖ := h1
        _ ≤ 3 / s.im ^ 2 + (|Real.log ‖s‖| + Real.pi) + 2 := by
            have := hst
            linarith [hlog_s, hinv_s]
        _ ≤ 12 + ((Real.log 4 + Real.log (2 + |s.im|)) + Real.pi) + 2 := by
            linarith [him2, hlog_abs]
        _ ≤ Real.log (2 + |s.im|) + (14 + Real.pi + Real.log 4) := by linarith
    calc ‖Complex.digamma s‖ ≤ Real.log (2 + |s.im|) + K₀ := htot
      _ ≤ Real.log (2 + |s.im|) + (K₀ / Real.log 2) * Real.log (2 + |s.im|) := by
          have h3 : K₀ / Real.log 2 * Real.log 2 ≤ K₀ / Real.log 2 * Real.log (2 + |s.im|) :=
            mul_le_mul_of_nonneg_left hlogmono (by positivity)
          have h4 : K₀ / Real.log 2 * Real.log 2 = K₀ := by field_simp
          linarith
      _ = (1 + K₀ / Real.log 2) * Real.log (2 + |s.im|) := by ring
      _ ≤ (max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1) * Real.log (2 + |s.im|) := by
          apply mul_le_mul_of_nonneg_right ?_ hlogpos.le
          calc (1 + K₀ / Real.log 2) ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) :=
                le_max_right _ _
            _ ≤ max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1 := by linarith

end

-- ----- statement stub Zeta23.WeilEF.digamma_growth_strip -----
section

open Zeta23
open WeilEF
open Complex MeasureTheory
open scoped ArithmeticFunction

theorem Zeta23.WeilEF.digamma_growth_strip : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 1 →
    ‖Complex.digamma s‖ ≤ C * Real.log (2 + |s.im|) := by port_exact_reverting @Sol_93_solution

end

-- ===== Solution of ConnesGreen.mellin_mul_gammaBracket_integrable =====
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section














private theorem digamma_right_differentiable : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ Complex.digamma s := by
  intro s hs
  have hzero : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hs
    simp only [Complex.neg_re, Complex.natCast_re] at hs
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΓan : AnalyticAt ℂ Complex.Gamma s := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hopen.mem_nhds hs] with w hw
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    rw [h] at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hw
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hzero
  have hψan : AnalyticAt ℂ Complex.digamma s := by
    have h1 : AnalyticAt ℂ (deriv Complex.Gamma) s := hΓan.deriv
    have h2 := h1.div hΓan hΓne
    exact h2.congr (by
      filter_upwards with w
      rw [Complex.digamma_def, logDeriv_apply]
      rfl)
  exact hψan.differentiableAt
theorem Sol_94_solution (k : ℝ → ℂ) (hk : IsTest k) :
    Integrable (fun r : ℝ => mellinHat k (1 / 2 + I * r) *
      (((Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi : ℝ) : ℂ)) := by 
  let f := hk.2.toSchwartzMap (hk.1.of_le (by simp))
  let F := (𝓕 f : SchwartzMap ℝ ℂ)
  let a : ℝ := -(1 / (2 * Real.pi))
  have ha : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have he : ∀ r : ℝ, mellinHat k (1 / 2 + I * r) = F (a*r) := by
    intro r
    rw [mellin_fourier_dictionary]
    change 𝓕 k (-r / (2 * Real.pi)) = 𝓕 k (a*r)
    congr 1
    dsimp [a]
    ring
  have h0 : Integrable (fun r : ℝ => ‖mellinHat k (1 / 2 + I*r)‖) := by
    simpa only [he] using F.integrable.norm.comp_mul_left' ha
  have h1 : Integrable (fun r : ℝ => ‖r‖ * ‖mellinHat k (1 / 2 + I*r)‖) := by
    have h := (F.integrable_pow_mul volume 1).comp_mul_left' ha
    have h := h.const_mul (1 / ‖a‖)
    apply h.congr
    filter_upwards [] with r
    simp only [pow_one, norm_mul, he]
    field_simp [norm_ne_zero_iff.mpr ha]
  obtain ⟨C, hC, hbound⟩ := Zeta23.WeilEF.digamma_growth_strip
  let D := 2*C + |Real.log Real.pi|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hγ : ∀ r : ℝ, |(Complex.digamma (1/4 + I*r/2)).re - Real.log Real.pi| ≤ D*(1+‖r‖) := by
    intro r
    have hb := hbound (1/4 + I*r/2) (by simp) (by norm_num)
    have hi : |(1/4 + I*(r:ℂ)/2 : ℂ).im| = |r|/2 := by simp [abs_div]
    rw [hi] at hb
    have hl := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2+|r|/2)
    have hsub := abs_sub (Complex.digamma (1/4+I*r/2)).re (Real.log Real.pi)
    have hr := Complex.abs_re_le_norm (Complex.digamma (1/4+I*r/2))
    rw [Real.norm_eq_abs]
    dsimp [D]
    nlinarith [abs_nonneg r, abs_nonneg (Real.log Real.pi)]
  have hcont : Continuous (fun r : ℝ => (Complex.digamma (1/4 + I*r/2)).re - Real.log Real.pi) := by
    apply Continuous.sub _ continuous_const
    apply Complex.continuous_re.comp
    rw [continuous_iff_continuousAt]
    intro r
    apply (digamma_right_differentiable _ (by simp)).continuousAt.comp
    fun_prop
  have hkcont : Continuous (fun r : ℝ => mellinHat k (1/2 + I*r)) := by
    have hc : Continuous (fun r : ℝ => F (a*r)) :=
      F.continuous.comp (continuous_const.mul continuous_id)
    simpa only [he] using hc
  have hmaj := (h0.add h1).const_mul D
  apply hmaj.mono' ((hkcont.mul (Complex.continuous_ofReal.comp hcont)).aestronglyMeasurable)
  filter_upwards [] with r
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (hγ r) (norm_nonneg (mellinHat k (1/2+I*r)))
  rw [Real.norm_eq_abs] at h
  dsimp at ⊢
  nlinarith

end 
end

-- ----- statement stub ConnesGreen.mellin_mul_gammaBracket_integrable -----
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Complex MeasureTheory ConnesRZ
open scoped FourierTransform
noncomputable section

theorem ConnesGreen.mellin_mul_gammaBracket_integrable (k : ℝ → ℂ) (hk : IsTest k) :
    Integrable (fun r : ℝ => mellinHat k (1 / 2 + I * r) *
      (((Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi : ℝ) : ℂ)) := by port_exact_reverting @Sol_94_solution

end 
end

-- ===== Solution of ConnesGreen.arch_convolution_re_ge_frequency_mass =====
section
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
private noncomputable def gammaSymbol (r : ℝ) : ℝ :=
  (Complex.digamma (1/4 + I*r/2)).re - Real.log Real.pi
private theorem gamma_zero_le (r : ℝ) : gammaSymbol 0 ≤ gammaSymbol r := by
  simpa [gammaSymbol] using ConnesGreen.gammaBracket_zero_le r
lemma conv_eq_convolution (g₁ g₂ : ℝ → ℂ) :
    conv g₁ g₂ = convolution g₁ g₂ (ContinuousLinearMap.mul ℝ ℂ) volume := rfl

/-- The involution `g ↦ g*` preserves test functions. -/
lemma isTest_starInv {g : ℝ → ℂ} (hg : IsTest g) : IsTest (starInv g) := by
  constructor
  · exact Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.contDiff.comp
      (hg.1.comp contDiff_neg)
  · apply HasCompactSupport.intro (K := (fun t : ℝ => -t) '' tsupport g)
      (hg.2.image continuous_neg)
    intro t ht
    have hgt : g (-t) = 0 := by
      by_contra h
      exact ht ⟨-t, subset_tsupport _ h, by simp⟩
    simp [starInv, hgt]

/-- The convolution of two test functions is a test function. -/
lemma isTest_conv {g₁ g₂ : ℝ → ℂ} (h₁ : IsTest g₁) (h₂ : IsTest g₂) :
    IsTest (conv g₁ g₂) := by
  rw [conv_eq_convolution]
  refine ⟨?_, HasCompactSupport.convolution _ h₁.2 h₂.2⟩
  exact HasCompactSupport.contDiff_convolution_right (n := (⊤ : ℕ∞)) _ h₂.2
    (h₁.1.continuous.locallyIntegrable) h₂.1

private theorem critical_square (g : ℝ → ℂ) (hg : IsTest g) (r : ℝ) : mellinHat (conv g (starInv g)) (1 / 2 + I * r) =
    ((‖mellinHat g (1 / 2 + I * r)‖ ^ 2 : ℝ) : ℂ) := by
  rw [ConnesRZ.mellinHat_conv_starInv g hg]
  have he : (1 : ℂ) - (starRingEnd ℂ) (1 / 2 + I * r) = 1 / 2 + I * r := by
    apply Complex.ext <;> simp <;> ring
  rw [he, Complex.mul_conj']
  push_cast
  rfl
theorem Sol_95_solution (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (((Complex.digamma (1/4 + I*B/2)).re - Real.log Real.pi) -
      (((Complex.digamma (1/4 + I*B/2)).re - Real.log Real.pi) - ((Complex.digamma (1/4 : ℂ)).re - Real.log Real.pi)) * (2 * B * T / Real.pi)) *
        (∫ s : ℝ, ‖g s‖ ^ 2) ≤ (archTerm (conv g (starInv g))).re := by
  have hzero : gammaSymbol 0 = (Complex.digamma (1/4 : ℂ)).re - Real.log Real.pi := by simp [gammaSymbol]
  rw [← hzero]
  change (gammaSymbol B - (gammaSymbol B - gammaSymbol 0)*(2*B*T/Real.pi)) *
    (∫ s : ℝ, ‖g s‖^2) ≤ (archTerm (conv g (starInv g))).re

  let d : ℝ → ℝ := fun r => ‖mellinHat g (1 / 2 + I * r)‖ ^ 2
  let l : ℝ → ℝ := (Icc (-B) B).indicator d
  let C := gammaSymbol B - gammaSymbol 0
  have hC : 0 ≤ C := sub_nonneg.mpr (gamma_zero_le B)
  have hd : Integrable d := ConnesGreen.critical_mellin_density_integrable g hg.1
  have hl : Integrable l := hd.indicator measurableSet_Icc
  have hwc := ConnesGreen.mellin_mul_gammaBracket_integrable (conv g (starInv g))
    (isTest_conv hg.1 (isTest_starInv hg.1))
  have hw : Integrable (fun r => d r * gammaSymbol r) := by
    convert hwc.re using 1
    ext r
    rw [critical_square g hg.1,
      ← Complex.ofReal_mul]
    rfl
  have hb : ∀ r, gammaSymbol B * d r - C * l r ≤
      d r * gammaSymbol r := by
    intro r
    by_cases hr : r ∈ Icc (-B) B
    · simp only [l, indicator_of_mem hr]
      have hi := mul_le_mul_of_nonneg_right (gamma_zero_le r) (sq_nonneg ‖mellinHat g (1 / 2 + I * r)‖)
      dsimp [C, d] at *
      nlinarith
    · simp only [l, indicator_of_notMem hr, mul_zero, sub_zero]
      have habs : B ≤ |r| := by
        by_contra hn
        have ha := abs_lt.mp (lt_of_not_ge hn)
        exact hr ⟨ha.1.le, ha.2.le⟩
      have hi := mul_le_mul_of_nonneg_right
        (ConnesGreen.gammaBracket_le_of_abs_le B r hB habs) (sq_nonneg ‖mellinHat g (1 / 2 + I * r)‖)
      simpa [d, gammaSymbol, mul_comm] using hi
  have hi := integral_mono ((hd.const_mul _).sub (hl.const_mul _)) hw hb
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hd.const_mul _) (hl.const_mul _), integral_const_mul,
    integral_const_mul] at hi
  have hmass : (∫ r, d r) = 2 * Real.pi * (∫ s : ℝ, ‖g s‖ ^ 2) :=
    ConnesGreen.critical_mellin_mass_identity g hg.1
  have hlow : (∫ r, l r) ≤ 4 * B * T * (∫ s : ℝ, ‖g s‖ ^ 2) := by
    rw [show (∫ r, l r) = ∫ r in Icc (-B) B, d r from integral_indicator measurableSet_Icc]
    calc
      _ ≤ (2*B*T/Real.pi) * (∫ r : ℝ, ‖mellinHat g (1/2 + I*r)‖^2) :=
        ConnesGreen.RG0Integration.critical_mellin_low_mass_fraction B T hB hT g hg
      _ = _ := by rw [ConnesGreen.critical_mellin_mass_identity g hg.1]; field_simp; ring
  rw [hmass] at hi
  have hhi := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / (2 * Real.pi))
  have hlo := mul_le_mul_of_nonneg_left hlow hC
  rw [ConnesGreen.arch_convolution_re_eq_gamma_density g hg.1]
  change (gammaSymbol B - (gammaSymbol B - gammaSymbol 0)*(2*B*T/Real.pi)) *
    (∫ s : ℝ, ‖g s‖^2) ≤ (1/(2*Real.pi)) *
      ∫ r : ℝ, ‖mellinHat g (1/2 + I*r)‖^2 * gammaSymbol r
  dsimp [d, C] at hhi
  dsimp [C] at hlo
  field_simp at hhi ⊢
  nlinarith [Real.pi_pos]

end 
end

-- ----- statement stub ConnesGreen.arch_convolution_re_ge_frequency_mass -----
section
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem ConnesGreen.arch_convolution_re_ge_frequency_mass (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (((Complex.digamma (1/4 + I*B/2)).re - Real.log Real.pi) -
      (((Complex.digamma (1/4 + I*B/2)).re - Real.log Real.pi) - ((Complex.digamma (1/4 : ℂ)).re - Real.log Real.pi)) * (2 * B * T / Real.pi)) *
        (∫ s : ℝ, ‖g s‖ ^ 2) ≤ (archTerm (conv g (starInv g))).re := by port_exact_reverting @Sol_95_solution

end 
end

-- ===== Solution of ConnesGreen.supported_mellin_norm_sq_dirichlet_bound =====
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace
noncomputable section


























































private theorem mellin_energy_bound (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) (z : ℂ) :
    ‖mellinHat g z‖ ^ 2 ≤
      8 * T ^ 2 * Real.exp (2 * |z.re - 1 / 2| * T) * energy g := by
  let E := energy g
  have hE : 0 ≤ E := energy_nonnegative g
  have hsupport : ∀ s : ℝ, s ∉ Icc (-T) T →
      g s * Complex.exp ((z - 1 / 2) * s) = 0 := by
    intro s hs
    by_cases hgs : g s = 0
    · simp [hgs]
    have hm := hg.2 (subset_tsupport g hgs)
    exact False.elim (hs ⟨hm.1.le, hm.2.le⟩)
  have he : mellinHat g z = ∫ s in Icc (-T) T, g s * Complex.exp ((z - 1 / 2) * s) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupport).symm
  have hb : ∀ s : ℝ, ‖g s * Complex.exp ((z - 1 / 2) * s)‖ ≤
      Real.sqrt (2 * E) * Real.exp (|z.re - 1 / 2| * T) := by
    intro s
    by_cases hgs : g s = 0
    · simp only [hgs, zero_mul, norm_zero]
      positivity
    have hm := hg.2 (subset_tsupport g hgs)
    have hgn : ‖g s‖ ≤ Real.sqrt (2 * E) :=
      Real.le_sqrt_of_sq_le (energy_point_bound T g hg s)
    have hs : |s| ≤ T := abs_le.mpr ⟨hm.1.le, hm.2.le⟩
    have hx : ((z - 1 / 2) * (s : ℂ)).re ≤ |z.re - 1 / 2| * T := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc
        (z.re - 1 / 2) * s ≤ |(z.re - 1 / 2) * s| := le_abs_self _
        _ = |z.re - 1 / 2| * |s| := abs_mul _ _
        _ ≤ |z.re - 1 / 2| * T := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_mul hgn (Real.exp_le_exp.mpr hx) (by positivity) (by positivity)
  have hn := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    (f := fun s : ℝ => g s * Complex.exp ((z - 1 / 2) * s))
    (s := Icc (-T) T) (by simp [Real.volume_Icc]) (ae_of_all _ hb)
  have hn' : ‖mellinHat g z‖ ≤
      (Real.sqrt (2 * E) * Real.exp (|z.re - 1 / 2| * T)) * (2 * T) := by
    rw [he]
    simpa only [Real.volume_real_Icc, sub_neg_eq_add, ← two_mul, max_eq_left (by positivity : (0 : ℝ) ≤ 2 * T)] using hn
  have hsquare : ‖mellinHat g z‖ ^ 2 ≤
      ((Real.sqrt (2 * E) * Real.exp (|z.re - 1 / 2| * T)) * (2 * T)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn' 2
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE)
  have hexp : Real.exp (|z.re - 1 / 2| * T) ^ 2 = Real.exp (2 * |z.re - 1 / 2| * T) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ _ := hsquare
    _ = _ := by simp only [mul_pow, hsqrt, hexp]; dsimp [E]; ring

theorem Sol_96_solution (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) (z : ℂ) :
    ‖mellinHat g z‖ ^ 2 ≤
      8 * T ^ 2 * Real.exp (2 * |z.re - 1 / 2| * T) *
        ((∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2) +
          (1 / 4 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2)) :=
  mellin_energy_bound T hT g hg z

end 
end

-- ----- statement stub ConnesGreen.supported_mellin_norm_sq_dirichlet_bound -----
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace
noncomputable section

theorem ConnesGreen.supported_mellin_norm_sq_dirichlet_bound (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) (z : ℂ) :
    ‖mellinHat g z‖ ^ 2 ≤
      8 * T ^ 2 * Real.exp (2 * |z.re - 1 / 2| * T) *
        ((∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2) +
          (1 / 4 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2)) := by port_exact_reverting @Sol_96_solution

end 
end

-- ===== Solution of ConnesGreen.weil_re_ge_overlap_shift_energy =====
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability
namespace ConnesGreen
theorem arch_convolution_re_ge_neg_energy (R : ℝ) (hR : 0 ≤ R) (g : ℝ → ℂ) (hg : SupportedTest R g) :
    -(4 * max (-Zeta23.EF.gammaBracket 0) 0) * physicalTestEnergy g ≤
      (archTerm (conv g (starInv g))).re := by
  have hm : Zeta23.EF.gammaBracket 0 * (∫ s : ℝ, ‖g s‖ ^ 2) ≤ (archTerm (conv g (starInv g))).re := by
    have h := arch_convolution_re_ge_frequency_mass 0 R (by norm_num) hR g hg
    simpa [Zeta23.EF.gammaBracket] using h
  have hL : 0 ≤ ∫ s : ℝ, ‖g s‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hd : 0 ≤ ∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have he : (∫ s : ℝ, ‖g s‖ ^ 2) ≤ 4 * physicalTestEnergy g := by
    unfold physicalTestEnergy
    nlinarith
  have hD : 0 ≤ max (-Zeta23.EF.gammaBracket 0) 0 := le_max_right _ _
  have hγ : -max (-Zeta23.EF.gammaBracket 0) 0 ≤ Zeta23.EF.gammaBracket 0 := by
    linarith [le_max_left (-Zeta23.EF.gammaBracket 0) 0]
  have h1 := mul_le_mul_of_nonneg_right hγ hL
  have h2 := mul_le_mul_of_nonneg_left he hD
  nlinarith
theorem pole_pair_energy_bound (T : ℝ) (hT : 0 ≤ T) (g : ℝ → ℂ)
    (hg : SupportedTest T g) :
    ‖mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1‖ ≤
      16 * T ^ 2 * Real.exp T * physicalTestEnergy g := by
  have h0 := supported_mellin_norm_sq_dirichlet_bound T hT g hg 0
  have h1 := supported_mellin_norm_sq_dirichlet_bound T hT g hg 1
  change ‖mellinHat g 0‖ ^ 2 ≤ _ at h0
  change ‖mellinHat g 1‖ ^ 2 ≤ _ at h1
  norm_num at h0 h1
  simp only [← iteratedDeriv_one] at h0 h1
  change ‖mellinHat g 0‖ ^ 2 ≤ 8*T^2*Real.exp T*physicalTestEnergy g at h0
  change ‖mellinHat g 1‖ ^ 2 ≤ 8*T^2*Real.exp T*physicalTestEnergy g at h1
  have hn : ‖mellinHat g 0‖ * ‖mellinHat g 1‖ ≤
      8 * T ^ 2 * Real.exp T * physicalTestEnergy g := by
    nlinarith [sq_nonneg (‖mellinHat g 0‖ - ‖mellinHat g 1‖)]
  have hp := (norm_add_le (mellinHat (conv g (starInv g)) 0)
    (mellinHat (conv g (starInv g)) 1))
  rw [ConnesRZ.mellinHat_conv_starInv g hg.1,
    ConnesRZ.mellinHat_conv_starInv g hg.1] at hp
  simp only [map_zero, map_one, sub_zero, sub_self, norm_mul, RCLike.norm_conj] at hp
  rw [ConnesRZ.mellinHat_conv_starInv g hg.1,
    ConnesRZ.mellinHat_conv_starInv g hg.1]
  simp only [map_zero, map_one, sub_zero, sub_self]
  nlinarith
theorem primeOverlapLoss_le_energy_cost (R : ℝ) (g : ℝ → ℂ) :
    primeOverlapLoss R g ≤ primeOverlapEnergyCost R * physicalTestEnergy g := by
  unfold primeOverlapLoss primeOverlapEnergyCost
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have h := mul_le_mul_of_nonneg_left (min_le_right (∫ s : ℝ, ‖g s‖ ^ 2)
    (2*physicalTestEnergy g*max (2*R-Real.log n) 0))
      (by positivity : 0 ≤ 2*(ArithmeticFunction.vonMangoldt n / Real.sqrt n))
  nlinarith
theorem pole_pair_re_ge_energy_cost (R : ℝ) (hR : 0 ≤ R)
    (g : ℝ → ℂ) (hg : SupportedTest R g) :
    -min (16*R^2*Real.exp R) (8*(Real.sinh R-R))*physicalTestEnergy g ≤
      (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re := by
  have ha := pole_pair_energy_bound R hR g hg
  have hr := Complex.abs_re_le_norm
    (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1)
  have hl := neg_abs_le
    (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re
  have hb := pole_pair_re_ge_sinh_mass R hR g hg
  have hs : 0 ≤ Real.sinh R-R := sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hR)
  have hM : (∫ s : ℝ, ‖g s‖ ^ 2) ≤ 4*physicalTestEnergy g := by
    unfold physicalTestEnergy
    have hd : 0 ≤ ∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2 := integral_nonneg (fun s => sq_nonneg _)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2*(Real.sinh R-R))
  rcases le_total (16*R^2*Real.exp R) (8*(Real.sinh R-R)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; nlinarith
end ConnesGreen
theorem Sol_97_solution (R : ℝ) (hR : 0 ≤ R)
    (g : ℝ → ℂ) (hg : SupportedTest R g) :
    -arithmeticOverlapShift R * physicalTestEnergy g ≤
      (weilDistribution (conv g (starInv g))).re := by
  have ha := arch_convolution_re_ge_neg_energy R hR g hg
  have hp := pole_pair_re_ge_energy_cost R hR g hg
  have hn := (prime_convolution_overlap_mass_bound R g hg).trans
    (primeOverlapLoss_le_energy_cost R g)
  have hr := Complex.abs_re_le_norm (primeSum (conv g (starInv g)))
  have hl := le_abs_self (primeSum (conv g (starInv g))).re
  simp only [Complex.add_re] at hp
  unfold arithmeticOverlapShift weilDistribution
  simp only [Complex.add_re, Complex.sub_re]
  nlinarith

end 
end

-- ----- statement stub ConnesGreen.weil_re_ge_overlap_shift_energy -----
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability

theorem ConnesGreen.weil_re_ge_overlap_shift_energy (R : ℝ) (hR : 0 ≤ R)
    (g : ℝ → ℂ) (hg : SupportedTest R g) :
    -arithmeticOverlapShift R * physicalTestEnergy g ≤
      (weilDistribution (conv g (starInv g))).re := by port_exact_reverting @Sol_97_solution

end 
end
