import Framework.Vendored.RHCurves.RiemannHypothesisHEC
import Framework.NumberTheory.DeligneRamanujan

/-!
# The Hasse–Weil bound from the curves capstone, and its relation to weight 2

This file connects two things:

1. The **axiom-free** Stepanov/RHCurves capstone `riemann_hypothesis_hec`
   (in `Framework.Vendored.RHCurves`), which proves, for a finite field `F`
   with `q = #F`, a squarefree polynomial `f` of degree `m ≥ 3`, and `q > 6m`,
   the point-count bound
   ```
   |q − #{(x,y) : y² = f(x)}| < 5 · m · √q.
   ```
   Specialised to `m = 3` this is the **Hasse–Weil bound for a genus-1 curve**
   `y² = (cubic)` with the *Stepanov constant* `5·3 = 15`:
   ```
   |q − #{(x,y) : y² = f(x)}| < 15 · √q.
   ```
   The affine count relates to the projective elliptic curve by the single
   point at infinity, `#E(𝔽_q) = #{(x,y) : y² = f(x)} + 1`, so equivalently
   `|(q + 1) − #E(𝔽_q)| < 15√q`.

2. The weight-2 Ramanujan bound `DeligneRamanujan.weight_two_bound`
   (`|a_p(f)| ≤ 2√p`), which is the **sharp** form of the same Hasse–Weil
   statement. By Eichler–Shimura, `a_p(f) = (p + 1) − #E_f(𝔽_p)`, so
   `|a_p(f)| ≤ 2√p` is exactly `|(p+1) − #E_f| ≤ 2√p`.

The gap between the two is precisely the constant: the *elementary* Stepanov
method gives `5·deg`, while the *sharp* Hasse bound gives `2` (= `2·genus`).
The sharp constant requires the Frobenius eigenvalues to lie *exactly* on the
circle of radius `√p` (the Weil conjecture), which is the structural content
isolated in the axiom `DeligneRamanujan.eichler_shimura`. The capstone below is
the honest, axiom-free part of the story; `eichler_shimura` supplies the
sharpening that `weight_two_bound` needs and that is absent from mathlib.
-/

namespace Framework.NumberTheory.HasseFromCurves

open Framework.NumberTheory.DeligneRamanujan

/-- **Hasse–Weil point-count bound (Stepanov constant), general degree.**
    The Framework-namespaced restatement of the RHCurves capstone: for a
    squarefree `f` of degree `≥ 3` over a finite field `F` with `q = #F > 6·deg f`,
    the affine curve `y² = f(x)` has `q + O(√q)` points, with explicit constant
    `5·deg f`. Axiom-free (Stepanov's method). -/
theorem hasse_weil_affine_bound
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (q : ℕ)
    (hq : q = Fintype.card F)
    (hm3 : 3 ≤ f.natDegree)
    (hnsq : ¬ ∃ g : Polynomial (AlgebraicClosure F),
        g * g = Polynomial.map (algebraMap F (AlgebraicClosure F)) f)
    (hq6m : q > 6 * f.natDegree) :
    |((q : ℝ) - (Fintype.card {p : F × F // p.2 ^ 2 = Polynomial.eval p.1 f} : ℝ))|
      < 5 * (f.natDegree : ℝ) * Real.sqrt q :=
  riemann_hypothesis_hec F f q hq hm3 hnsq hq6m

/-- **Hasse–Weil bound for a genus-1 curve `y² = (cubic)`** (degree-3
    specialisation, Stepanov constant `5·3 = 15`). This is the affine form of
    `|(q + 1) − #E(𝔽_q)| < 15√q`. Axiom-free.

    The *sharp* Hasse bound replaces `15` by `2`; that sharpening is the content
    of `DeligneRamanujan.eichler_shimura` (Frobenius eigenvalues of modulus
    exactly `√q`), not available from the elementary Stepanov bound. -/
theorem hasse_weil_affine_cubic_bound
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) (q : ℕ)
    (hq : q = Fintype.card F)
    (hdeg : f.natDegree = 3)
    (hnsq : ¬ ∃ g : Polynomial (AlgebraicClosure F),
        g * g = Polynomial.map (algebraMap F (AlgebraicClosure F)) f)
    (hq18 : q > 18) :
    |((q : ℝ) - (Fintype.card {p : F × F // p.2 ^ 2 = Polynomial.eval p.1 f} : ℝ))|
      < 15 * Real.sqrt q := by
  have h := riemann_hypothesis_hec F f q hq (by omega) hnsq (by omega)
  have hcast : (f.natDegree : ℝ) = 3 := by rw [hdeg]; norm_num
  rw [hcast] at h
  linarith [h]

/-- The sharp weight-2 Ramanujan/Hasse bound, re-exported here to make the
    connection explicit: `|a_p(f)| ≤ 2√p`. Its only non-standard axiom is
    `eichler_shimura` (the Eichler–Shimura trace identity + Weil modulus `√p`);
    the bound itself is *derived*, not assumed. -/
theorem weight_two_hasse_bound (f : CuspidalNewform) (hk : f.weight = 2) (p : ℕ)
    (hp : Nat.Prime p) (hcoprime : ¬ p ∣ f.level) :
    |heckeEigenvalue f p| ≤ 2 * Real.sqrt (p : ℝ) :=
  weight_two_bound f hk p hp hcoprime

end Framework.NumberTheory.HasseFromCurves

-- Axiom audit: the curve-count bounds are axiom-free (beyond Lean's standard
-- three); the weight-2 sharp bound depends on the single `eichler_shimura`.
#print axioms Framework.NumberTheory.HasseFromCurves.hasse_weil_affine_cubic_bound
#print axioms Framework.NumberTheory.HasseFromCurves.weight_two_hasse_bound
