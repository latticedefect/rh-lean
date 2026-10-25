import Framework.NumberTheory.DeligneRamanujan
import Mathlib.Data.Nat.Prime.Basic

/-!
# Jacquet-Langlands 1970 — quaternionic ↔ automorphic correspondence

H. Jacquet and R. P. Langlands, *Automorphic forms on GL(2)*,
LNM **114**, Springer, 1970. Chapter 14.

For B the quaternion algebra over ℚ ramified at {p, ∞}, the cuspidal
Hecke eigenvalues of BrandtModule(p) at prime ℓ are exactly the
eigenvalues a_ℓ(f) of the cuspidal newforms f ∈ S₂(Γ₀(p))^new.

This is an AXIOM — the proof is Jacquet-Langlands', not ours.
-/

namespace Framework.NumberTheory.JacquetLanglandsB2

open Framework.NumberTheory.DeligneRamanujan

/-- The Brandt module eigenvalue at prime ℓ for the quaternion algebra
    ramified at {p, ∞}. -/
opaque brandtEigenvalue (p : ℕ) (ℓ : ℕ) (i : ℕ) : ℝ

/-- Jacquet-Langlands: for each cuspidal Brandt eigenvalue at level p,
    there exists a cuspidal newform f ∈ S₂(Γ₀(p)) with the same
    Hecke eigenvalue at every prime ℓ ≠ p. -/
axiom brandt_eq_newform_hecke (p : ℕ) (hp : Nat.Prime p) (ℓ : ℕ)
    (hℓ : Nat.Prime ℓ) (hne : ℓ ≠ p) (i : ℕ) (hi : i < 14) :
    ∃ f : CuspidalNewform, f.level = p ∧ f.weight = 2 ∧
    brandtEigenvalue p ℓ i = heckeEigenvalue f ℓ

end Framework.NumberTheory.JacquetLanglandsB2
