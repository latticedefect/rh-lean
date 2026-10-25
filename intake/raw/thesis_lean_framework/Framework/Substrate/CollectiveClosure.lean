import Framework.Bedrock.Constants
import LeanSage

/-!
# `CollectiveClosure` — light is what closes, mass is what doesn't (fresh_start/54 §2)

## The claim

A collective jitterbug excitation propagates only if its phase **closes** across the
lattice, and closure requires both the color cycle (period `n_c = 3`) and the phase cycle
(period `Z_A² − 1 = 143`) to return together.

- **Photon**: spans `N_γ = lcm(3, 143) = 429 = n_c·(Z_A² − 1)` cells. Since
  `gcd(3, 143) = 1` (143 = 11·13 has no factor 3), both cycles close exactly at 429 —
  the phase returns, the mode propagates freely: **massless**.
- **Electron**: spans `N_e = σ₁·n_e = 4·107 = 428 = N_γ − 1` cells — *one short* of
  closure. The phase fails to return by `2π/143`, and that un-returned phase is the rest
  energy. **Mass IS the failed closure.**

This file `decide`-checks the integer kernel: the lcm/gcd closure of the photon count, the
electron count's factorization, and the one-cell deficit `429 − 428 = 1`.

## Tier discipline

- The arithmetic (`decide`): **theorem-grade** (429 = lcm = 3·143; gcd(3,143)=1;
  428 = 4·107; 429 − 428 = 1).
- "the photon IS the closed collective jitterbug, mass IS the un-closed one":
  **identification-grade** (Chapter 4 §4.3.4; the physical reading of the integer closure).

## Source pointers

- `fresh_start/54_phi_shells_renormalization_2026-05-27.md` §2 — the 429/428 closure
  mechanism (mass = the 2π/143 phase deficit); §5 — the cumulative FCC shell counts
  tracing the exceptional Lie chain up to 428.
- Thesis Chapter 4 §4.3.4 (the prose), Chapter 7 §7.3.2 (`n_e = 107`), Chapter 11 §11.1
  (the flip Hamiltonian / trapped-energy picture).

## Cross-references

- `Framework/Brandt/LeptonPhiDepth.lean` — `n_e = Z_A·n_c² − 1 = 107` (the 428 = σ₁·n_e
  factor).
- `Framework/Brandt/WalkCountVector.lean` / `Framework/Cascade/ElserSloaneShells.lean` —
  `Z_A² = 144 = NB₆` (so `Z_A² − 1 = 143` is the cavity-minus-Eisenstein phase period).
- `Framework/Brandt/FrameworkPrimes.lean` — `143 = 11·13 = β₀·N_+` (the phase period).
-/

namespace Framework.Substrate

/-- The phase period `Z_A² − 1 = 143 = 11·13 = β₀·N_+` (the cavity count minus the one
    Eisenstein/photon mode). Shares no factor with the color period `n_c = 3`. -/
theorem phase_period_143 : (143 : Nat) = 144 - 1 ∧ (143 : Nat) = 11 * 13 := by
  decide

/-- **Photon closure**: `N_γ = lcm(3, 143) = 429 = n_c·(Z_A² − 1)`, and `gcd(3,143) = 1`
    so both the color cycle (mod 3) and the phase cycle (mod 143) close exactly at 429 —
    the mode propagates, massless. -/
theorem photon_closure :
    Nat.lcm 3 143 = 429 ∧ Nat.gcd 3 143 = 1 ∧ (429 : Nat) = 3 * 143 := by
  decide

/-- **Electron count**: `N_e = σ₁·n_e = 4·107 = 428`, exactly **one cell short** of the
    photon closure 429. The deficit `429 − 428 = 1` is the un-returned phase `2π/143` =
    the electron rest energy. Light closes; mass is the miss. -/
theorem electron_one_short :
    (428 : Nat) = 4 * 107 ∧ 429 - 428 = 1 := by
  decide

end Framework.Substrate
