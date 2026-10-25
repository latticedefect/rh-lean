import Framework.Bedrock.Constants
import LeanSage

/-!
# `LeechKissing` — 196560 = 240 · 7 · 9 · 13 (Leech lattice kissing number)

## i. Overview

The Leech lattice Λ₂₄ kissing number 196560 factors as four framework integers:
|Φ(E₈)| · b · h∨(F₄) · N₊ = 240 · 7 · 9 · 13 (Ch 4 §4.4, Ch 13 §13.4).
Gauge × frustration × matter × localization.

## ii. Key results

- `leech_kissing_factorization`: 196560 = roots_E8 · b · 9 · 13 (Sage-verified)

## iii. References

- Chapter 4 §4.4, Chapter 13 §13.4
- Cohn-Kumar-Miller-Radchenko-Viazovska 2017 (Leech optimality in d=24)
- `Framework/Bedrock/Constants.lean` — roots_E8, b
-/

namespace Framework.Cascade.Leech

open Framework.Constants

/-- h∨(F₄) = 9, the dual Coxeter number of F₄ (matter side of E₈ = F₄ × G₂). -/
abbrev f4DualCoxeter : ℕ := 9

/-- N₊ = 13, positive cuspidal eigenvalue count = Q_b(2) = localization cluster. -/
abbrev N_plus : ℕ := 13

/-- **196560 = 240 · 7 · 9 · 13** — four framework integers (Sage-verified). -/
theorem leech_kissing_factorization :
    (196560 : ℕ) = 240 * 7 * 9 * 13 := by sage

/-- Same factorization linked to Constants names. -/
theorem leech_kissing_from_constants :
    (196560 : ℕ) = roots_E8 * b * f4DualCoxeter * N_plus := by sage

end Framework.Cascade.Leech
