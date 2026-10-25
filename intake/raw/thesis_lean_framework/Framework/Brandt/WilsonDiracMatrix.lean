import Framework.Brandt.BrandtMatrix167

/-!
# `WilsonDiracMatrix` — the g-2 magnetic correlator `M_k = −(B^k)₀₀`, on the real matrix

## The claim (Ch 10 §10.4.1 "the kinematic is in the Lagrangian"), now matrix-level

The framework's magnetic-moment vertex is the `F₁₂ = γ¹γ²` bivector of the even-graded
Clifford algebra of `T₁₁|_chiral` (Chapter 10 §10.4; the `γ` matrices are proved in
`Framework/Relativity/DiracCliffordRep.lean`). Its two-point function with the electron
anchored at vertex 0 of `B₂(167)` is the closed-walk count

  `M_k = −⟨0| F₁₂ · Bᵏ · F₁₂ |0⟩ = −(Bᵏ)₀₀`,

and the sequence `M_k` (the framework's "kinematic content" — the QED loop kinematics read
off `B₂(167)` itself, no external Symanzik polynomial) is a string of named framework
integers (`fresh_start/67`):

  `M_k = [−1, −1, −n_c, −S, −H, −m₈, −b·N₊, −n_c³·b]`  (`k = 0…7`)
       `= [−1, −1, −3, −5, −15, −29, −91, −189]`.

`WilsonDiracCorrelator.lean` carried only the *integer factorizations* (`15 = 3·5`, …) by
`decide`, with a note that "the matrix-level `(Bᵏ)₀₀` is the open matrix-port follow-up."
**This file closes that follow-up**: it proves `(B₂(167)ᵏ)₀₀` equals each value by
`native_decide` on the actual `Matrix (Fin 15) (Fin 15) ℤ` `B167` (`BrandtMatrix167.lean`) —
the correlator is now read off the real operator, not asserted.

## Tier discipline

- `wd_correlator_M2 … wd_correlator_M7` (`(B167ᵏ)₀₀ = value`): **theorem-grade**, proved by
  `native_decide` on the concrete matrix.
- "`M_k = −(Bᵏ)₀₀` is the `F₁₂`-weighted g-2 magnetic correlator": **identification-grade**
  (the `F₁₂` reading, Chapter 10 §10.4; the framework integers are the matrix entries here).
- "this IS the QED loop kinematics": **identification** — the clean per-order `M_k → C_n`
  extraction needs the Eisenstein projection (`fresh_start/67`, open).

## Source pointers

- `fresh_start/67_kinematic_is_in_lagrangian_2026-05-27.md` — the `M_k = −(Bᵏ)₀₀` sequence
  and its framework-integer readings; receipts scripts 255–257.
- thesis_final Ch 10 §10.4.1.

## Cross-references

- `Framework/Brandt/WilsonDiracCorrelator.lean` — the integer factorizations
  (`15 = 3·5`, `91 = 7·13`, `189 = 27·7`) this file promotes to matrix level.
- `Framework/Brandt/BrandtMatrix167.lean` — the explicit `B167` and its trace/walk theorems.
- `Framework/Relativity/DiracCliffordRep.lean` — the proved `γ` matrices whose `F₁₂ = γ¹γ²`
  bivector is the magnetic vertex weighting this correlator.
-/

namespace Framework.Brandt

/-- `(B²)₀₀ = 3 = n_c` — `M₂ = −n_c` (the color count). -/
theorem wd_correlator_M2 : (B167 ^ 2) 0 0 = 3 := by native_decide

/-- `(B³)₀₀ = 5 = S` — `M₃ = −S` (the coplanar count). -/
theorem wd_correlator_M3 : (B167 ^ 3) 0 0 = 5 := by native_decide

/-- `(B⁴)₀₀ = 15 = H(167)` — `M₄ = −H` (the supersingular class number). -/
theorem wd_correlator_M4 : (B167 ^ 4) 0 0 = 15 := by native_decide

/-- `(B⁵)₀₀ = 29 = m₈` — `M₅ = −m₈` (the 8th `E₈` Coxeter exponent). -/
theorem wd_correlator_M5 : (B167 ^ 5) 0 0 = 29 := by native_decide

/-- `(B⁶)₀₀ = 91 = b·N₊ = 7·13` — `M₆ = −b·N₊` (Fano frustration × Atkin-Lehner). -/
theorem wd_correlator_M6 : (B167 ^ 6) 0 0 = 91 := by native_decide

/-- `(B⁷)₀₀ = 189 = n_c³·b = 27·7` — `M₇ = −n_c³·b` (color cubed × Fano). -/
theorem wd_correlator_M7 : (B167 ^ 7) 0 0 = 189 := by native_decide

end Framework.Brandt
