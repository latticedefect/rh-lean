import Mathlib

/-!
Point counts of a scheme over a finite field and its (Hasse–Weil) zeta function
`Z(X, T) = exp(∑_{m ≥ 1} N_m T^m / m)` as a formal power series in `T = q^{-s}`.
-/

namespace WeilConjectures

open AlgebraicGeometry CategoryTheory

/-- The zeta function attached to a sequence of point counts `N : ℕ → ℕ`:
the formal power series `exp(∑_{m ≥ 1} (N m / m) T^m) ∈ ℚ⟦T⟧` (the value `N 0` is ignored). -/
noncomputable def zetaOfCounts (N : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.subst
    (PowerSeries.mk fun m => if m = 0 then (0 : ℚ) else (N m : ℚ) / (m : ℚ))
    (PowerSeries.exp ℚ)

/-- The set of `L`-valued points of a `k`-scheme `f : X ⟶ Spec k`, for a `k`-algebra `L`:
morphisms `Spec L ⟶ X` over `Spec k`; `pointsOver f L` is its cardinality (as `Nat.card`). -/
noncomputable def pointsOver {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    (L : Type) [CommRing L] [Algebra k L] : ℕ :=
  Nat.card {x : Spec (.of L) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))}

/-- `pointCount p f m = N_m`, the number of points of `X` defined over the degree-`m`
extension `𝔽_{q^m}` of the finite field `k = 𝔽_q` (of characteristic `p`), for `m ≥ 1`;
by convention `N_0 = 0`. -/
noncomputable def pointCount (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (m : ℕ) : ℕ :=
  if h : m = 0 then 0 else
    haveI : NeZero m := ⟨h⟩
    pointsOver f (FiniteField.Extension k p m)

/-- The zeta function `Z(X, T) = exp(∑_{m ≥ 1} N_m T^m / m) ∈ ℚ⟦T⟧` of a scheme `X` over
the finite field `k = 𝔽_q`; with `T = q^{-s}` this is `ζ(X, s)`. -/
noncomputable def zetaFunction (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] {X : Scheme} (f : X ⟶ Spec (.of k)) : PowerSeries ℚ :=
  zetaOfCounts (pointCount p f)

end WeilConjectures
