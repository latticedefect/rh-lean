import Plans.Dec12.GluedGenus

/-!
# Rank-16 global holonomy: the target traces and the two nodes

The record's rank-16 genus (`RH.GluedGenus.rank16`: `E8 ⊕ E8` and `D16⁺`) has two Hecke eigen-systems: the constants and
`(405, −286)`. In Chenevier–Lannes' parameters, with `ε` the cyclotomic character, their Galois representations are
* constants: `⊕_{j=0}^{14} εʲ ⊕ ε⁷`, trace `N16 p = 1 + p + ⋯ + p¹⁴ + p⁷`;
* `(405, −286)`: `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⊕_{j=4}^{10} εʲ ⊕ ε⁷`, trace `mu16 p = τ(p)(1+p+p²+p³) + p⁴ + ⋯ + p¹⁰ + p⁷`.
At `p = 2` these are the record's measured `32895` and `1800` (`N16_two`, `mu16_two`). The two nodes:
* `CLSpectrum nbrOdd`: at odd `p` the gluing operator acts by `N16 p` and `mu16 p` on the two eigenvectors (Chenevier–Lannes,
  for the true Kneser neighbour counts; the structure takes them as the input `nbrOdd`);
* `DeligneDelta ℓ`: Deligne's `ℓ`-adic representation of `Δ`, continuous, with Frobenius traces `τ(p)`.
`CyclotomicAt ℓ` (the cyclotomic character, continuous, `p` at Frobenius) is proved separately (`Cyclotomic16`).
-/

set_option autoImplicit false

namespace RH.Rank16Holonomy

open RH.GluedGenus

/-- Product of two coefficient lists, truncated at degree `N`. -/
def mulTrunc (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n => ((List.range (n + 1)).map fun i => a.getD i 0 * b.getD (n - i) 0).sum

/-- `1 − X^k` (`k ≥ 1`) as a coefficient list up to degree `N`. -/
def oneSubXPow (N k : ℕ) : List ℤ :=
  (List.range (N + 1)).map fun i => if i = 0 then 1 else if i = k then -1 else 0

/-- The coefficients up to degree `N` of `∏_{k=1}^{N} (1 − X^k)^{24}`. -/
def etaPow24 (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun acc k => (List.replicate 24 (oneSubXPow N (k + 1))).foldl (mulTrunc N) acc)
    ((List.range (N + 1)).map fun i => if i = 0 then 1 else 0)

/-- Ramanujan's `τ(n)`: the coefficient of `q^n` in `Δ = q ∏_{k ≥ 1} (1 − q^k)^{24}`. -/
def tau (n : ℕ) : ℤ := (etaPow24 n).getD (n - 1) 0

theorem tau_one : tau 1 = 1 := by decide +kernel
theorem tau_two : tau 2 = -24 := by decide +kernel
theorem tau_three : tau 3 = 252 := by decide +kernel

/-- The Frobenius trace of the constants: `1 + p + ⋯ + p¹⁴ + p⁷`. -/
def N16 (p : ℕ) : ℚ := ∑ j ∈ Finset.range 15, (p : ℚ) ^ j + (p : ℚ) ^ 7

/-- The Frobenius trace of `(405, −286)`: `τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. -/
def mu16 (p : ℕ) : ℚ :=
  (tau p : ℚ) * (1 + p + p ^ 2 + p ^ 3) + ∑ j ∈ Finset.range 7, (p : ℚ) ^ (j + 4) + (p : ℚ) ^ 7

theorem N16_two : N16 2 = 32895 := by norm_num [N16, Finset.sum_range_succ]

theorem mu16_two : mu16 2 = 1800 := by norm_num [mu16, tau_two, Finset.sum_range_succ]

/-- The two traces differ by `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, Chenevier–Lannes' difference (Ramanujan's `691`). -/
theorem N16_sub_mu16 (p : ℕ) :
    N16 p - mu16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) := by
  simp only [N16, mu16, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **Node (Chenevier–Lannes).** At every odd prime the gluing operator acts by `N16 p` on the constants and by `mu16 p`
on `(405, −286)`. -/
def CLSpectrum (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop :=
  ∀ p, p.Prime → p ≠ 2 →
    (heckeAt (rank16 nbrOdd) p).mulVec ![1, 1] = N16 p • ![1, 1] ∧
    (heckeAt (rank16 nbrOdd) p).mulVec ![405, -286] = mu16 p • ![405, -286]

/-- **Node (Deligne 1969).** A continuous `ℓ`-adic representation of `Gal(ℚ̄/ℚ)` of dimension `2` with Frobenius traces
`τ(p)` outside a finite set: the Galois representation of `Δ`. -/
def DeligneDelta (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (tau p)

/-- The `ℓ`-adic cyclotomic character: continuous, with value `p` at every Frobenius over `p ≠ ℓ`. -/
def CyclotomicAt (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ,
    Continuous (fun σ => (χ σ : PadicAlgCl ℓ)) ∧
    ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = p

end RH.Rank16Holonomy
