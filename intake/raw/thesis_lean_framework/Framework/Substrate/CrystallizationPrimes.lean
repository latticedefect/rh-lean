import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

/-!
# `CrystallizationPrimes` — the `{2,3,5}` inert/inert/ramified signature of dimensional emergence

## The claim

The framework's staged crystallization (Chapter 4 §4.3.7, the dimensional-emergence sequence
read from inside the top-down descent of §4.6.1) tags each emerging spatial dimension with a
prime: `1D ↔ {2}`, `2D ↔ {3}`, `3D ↔ {5}`. These three primes are **not arbitrary** — they
are the arithmetic skeleton of the golden field `ℚ(φ) = ℚ(√5)` (old thesis §1.2 "Why {2,3,5}
specifically"):

* a prime `p ≠ 5` is **inert** in `ℚ(√5)` iff `p ≡ ±2 (mod 5)` (i.e. `p % 5 ∈ {2, 3}`),
  and **split** iff `p ≡ ±1 (mod 5)` (quadratic reciprocity / the Legendre symbol `(5/p)`);
* `p = 5` is the **unique ramified** prime — it is the field discriminant, equivalently the
  discriminant of the orbit-a polynomial `T² + T − 1` (`Δ = 1 − 4·(−1) = 5 = S`).

So `{2, 3, 5} = {first inert, second inert, ramified}` in `ℚ(√5)`. **Mechanism note (current
fresh_start):** these primes are the *ramification signature* of the top-down compression of
§4.6.1, **not** a bottom-up cause of the dimensions. The earlier "the primes build the
dimensions as the gas cools" reading (old thesis §1.2) is superseded — the dimensions are
removed top-down (`24 → … → 3+1`) and the `{2,3,5}` are read off the 3D floor (`fresh_start/31`,
`fresh_start/14` §8). What survives is the arithmetic: the two **inert** primes are the ones
the golden ratio cannot decompose; the **ramified** prime `5` is the one it damages — the 3D
frustration that makes the FCC packing quasicrystalline, and the discriminant of the vacuum
polynomial `Δ(T²+T−1) = 5 = S`. The Pythagorean closure `n_c² + σ₁² = S²`
(`FCCFromPythagoras.lean`) makes the triad self-consistent: the two leg-primes square-sum to
the ramified discriminant.

The pattern extends to the matter constants: the **first four inert primes** are
`{2, 3, 7, 13} = {σ₁⁽ᵇ⁾, n_c, b, N₊}`, all `≡ ±2 (mod 5)`.

## Tier discipline

* The discriminant `Δ(T²+T−1) = 5`, the residues `{2,3,5} → {2,3,0} (mod 5)`, and the
  first-four-inert list: **theorem-grade** (decidable; the inert ⟺ `±2 mod 5` rule is classical
  quadratic reciprocity, cited, with the specific primes certified here).
* "prime `{p}` tags dimension `kD`", "inert = golden-undecomposable = builds a dimension",
  "ramified = golden-damaged = the 3D frustration": **identification-grade** (Chapter 4 §4.3.7).

## Source pointers

* `thesis/chapters/ch1_vacuum_part1.md` §1.2 ("Stage 0–3", "Why {2,3,5} specifically": inert
  iff `p ≡ ±2 mod 5`, `5` ramified `= Δ(T²+T−1) = S`, first four inert `{2,3,7,13}`).
* `fresh_start/14` §8, `fresh_start/02` §1 (the {2,3,5} as the ramification signature of
  progressive compression; framework integers predate the Brandt apparatus).

## Cross-references

* `Framework/Substrate/FCCFromPythagoras.lean` — the `(3,4,5)` triad, `n_c² + σ₁² = S²`.
* `Framework/OrbitPolynomials/OrbitAPolynomial.lean` — `Q_a = T² + T − 1` (discriminant 5).
* `Framework/Substrate/E8CoxeterExponents.lean` — the Coxeter exponents whose inert/split
  split continues the `mod 5` pattern.
-/

namespace Framework.Substrate

/-- **`Δ(T² + T − 1) = 5 = S`.** The orbit-a polynomial's discriminant is the ramified prime
    of `ℚ(√5)` and the coplanar count `S`. -/
theorem disc_orbit_a : (1 : Int) ^ 2 - 4 * 1 * (-1) = 5 := by sage

/-- **The `{2,3,5}` residues mod 5 are `{2,3,0}`**: `2 ≡ 2` (inert), `3 ≡ −2` (inert),
    `5 ≡ 0` (ramified). The inert primes have residue in `{2,3} = {±2}`; the ramified prime
    has residue `0`. -/
theorem residues_235 : [2, 3, 5].map (· % 5) = [2, 3, 0] := by decide

/-- **`2` is inert** in `ℚ(√5)`: `2 % 5 = 2 ∈ {2,3} = {±2 mod 5}`. -/
theorem two_inert : (2 : Nat) % 5 = 2 ∧ (2 % 5 = 2 ∨ 2 % 5 = 3) := by
  refine ⟨by decide, by decide⟩

/-- **`3` is inert** in `ℚ(√5)`: `3 % 5 = 3 ≡ −2 (mod 5)`. -/
theorem three_inert : (3 : Nat) % 5 = 3 ∧ (3 % 5 = 2 ∨ 3 % 5 = 3) := by
  refine ⟨by decide, by decide⟩

/-- **`5` is ramified** in `ℚ(√5)`: `5 % 5 = 0` (it is the discriminant). -/
theorem five_ramified : (5 : Nat) % 5 = 0 := by decide

/-- **The first four inert primes `{2,3,7,13} = {σ₁⁽ᵇ⁾, n_c, b, N₊}`** are all `≡ ±2 (mod 5)`
    (residues `{2,3,2,3} ⊆ {2,3}`) — the framework's matter constants. -/
theorem first_four_inert : [2, 3, 7, 13].map (· % 5) = [2, 3, 2, 3] := by decide

/-! ### The Stage-3 frustration arithmetic -/

/-- **Pentagon–hexagon angular mismatch `72° − 60° = 12° = Z_A`.** The local five-fold
    (pentagonal, `72°`) order vs the hexagonal tiling (`60°`) at each ABC stacking site. -/
theorem pentagon_hexagon_mismatch : (72 : Nat) - 60 = 12 := by sage

/-- **`360° / 12° = 30 = h(E₈)`.** A full helical turn of the accumulated `12°` frustration
    takes 30 hexagonal layers — the `E₈` Coxeter number as the vacuum helical period. -/
theorem layers_per_helical_period : (360 : Nat) / 12 = 30 := by sage

end Framework.Substrate
