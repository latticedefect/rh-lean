> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The golden closure in Lean: ζ · L(χ₅) (2026-10-29)

Tom: "can we focus on solving RH with this" and "you know what you want to try in lean so do it". Mathematics: hints
register H91 (when the sextic field cancels, ζ appears; the cyclotomic ladder √2, √3, φ in ℚ(ζ₁₂₀)) and H92 (the closure
at √5: E₈, pure photon); `compute/receipts/2026-10-29_phi_spiral/` (the golden pair's Hecke action is ℤ[φ], T₂ = −Fibonacci).

## 1. What this unit is

The Dedekind zeta function of ℚ(√5) is ζ(s)·L(χ₅, s). Mathlib's `NumberField.dedekindZeta` is the bare `LSeries`
(the Dirichlet series, `0` where it does not converge), so it cannot carry a statement on Re s > 1/2; the closure is
written instead with Mathlib's analytically continued `riemannZeta` and `DirichletCharacter.LFunction`. One Def bundle,
six statements:

| node | statement | tier | proof |
|---|---|---|---|
| `Def_RH_Golden_Chi5` | `fact_prime_five`, `chi5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)`, `GoldenRH` | — | definitions |
| `RH_Golden_chi5_two` | `chi5 2 = −1` | Theorem | `quadraticChar_neg_one_iff_not_isSquare` + `decide` |
| `RH_Golden_chi5_ne_one` | `chi5 ≠ 1` | Theorem | from `chi5_two` |
| `RH_Golden_golden_ne_zero_of_one_le_re` | `ζ(s)L(χ₅,s) ≠ 0` for Re s ≥ 1 | Theorem | Mathlib's `riemannZeta_ne_zero_of_one_le_re`, `LFunction_ne_zero_of_one_le_re` |
| `RH_Golden_zeta_ne_zero_of_goldenRH` | `GoldenRH → ζ(s) ≠ 0` on Re s > 1/2 (the root leaf's statement) | Theorem | `left_ne_zero_of_mul` |
| `RH_Golden_goldenRH_iff` | `GoldenRH ↔` (RH half-plane for ζ) ∧ (same for L(χ₅)) | Theorem | `mul_ne_zero` both ways |
| `RH_Golden_goldenRH` | `GoldenRH` | Conjecture | **open** |

What it connects to: `zeta_ne_zero_of_goldenRH` has exactly the conclusion of the root's open leaf
`RH.zeta_ne_zero_of_half_lt_re`. Not wired: the leaf keeps its own `by sorry`. Wiring it (the leaf's closing line through
a solution that imports `RH_Golden_goldenRH`) would make `GoldenRH` the DAG's open leaf, which is strictly stronger
(it adds GRH for χ₅). That is Tom's decision, not part of this Gate A. `RH_Golden_goldenRH` is an open Conjecture-tier
statement like the leaf: unlike the unit-8 tower targets dropped at read-back, it is a classical statement with its exact
relation to the leaf proved (`goldenRH_iff`).

## 2. The proofs (scratch, compiled at the pin; the source for Gate B)

Compiled 2026-10-29 with `lean_run_code` against this repository's Mathlib (0df444a); `#print axioms` of each theorem:
`[propext, Classical.choice, Quot.sound]`. There is no external source declaration: Gate B needs a decision on
sourceless solutions (the same open question as the shell swap, LOG 2026-10-26): this block is the proposed source.

```lean
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace RH.Golden
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
noncomputable def chi5 : DirichletCharacter ℂ 5 :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
def GoldenRH : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0
theorem zeta_ne_zero_of_goldenRH (h : GoldenRH) (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  left_ne_zero_of_mul (h s hs)
theorem goldenRH_iff : GoldenRH ↔ (∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction chi5 s ≠ 0) :=
  ⟨fun h => ⟨zeta_ne_zero_of_goldenRH h, fun s hs => right_ne_zero_of_mul (h s hs)⟩,
   fun ⟨h1, h2⟩ s hs => mul_ne_zero (h1 s hs) (h2 s hs)⟩
theorem chi5_two : chi5 (2 : ZMod 5) = -1 := by
  have : quadraticChar (ZMod 5) 2 = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]; decide
  simp [chi5, this]
theorem chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h2 := chi5_two
  rw [h, MulChar.one_apply (by decide)] at h2
  norm_num at h2
theorem golden_ne_zero_of_one_le_re (s : ℂ) (hs : 1 ≤ s.re) :
    riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi5 (Or.inl chi5_ne_one) hs)
end RH.Golden
```

## 3. What is next on this route (not in this unit)

The open content is `GoldenRH` on 1/2 < Re s < 1. The route registered in conversation 2026-10-29: Weil positivity
for ζ_{ℚ(√5)} written over the prime ideals of ℤ[φ]; Hecke's integral of the golden Lorentzian theta over one turn of
the φ-boost (rapidity interval [0, log φ]) as the mechanism; ℤ[φ] sums of squares (Siegel, Maass) as the certificate.
The receipt `compute/receipts/2026-10-29_golden_cone/` (running at the time of writing) measures the ℤ[φ] cone and the
integrality gain on the golden pair.
