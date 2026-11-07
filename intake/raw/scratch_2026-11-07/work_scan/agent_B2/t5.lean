import Mathlib
open Polynomial Complex
example (Q : ℂ[X]) (z : ℂ) : Q.eval z = Q.leadingCoeff * (Q.roots.map (fun r => z - r)).prod := by exact?
example (Q : ℂ[X]) (c : ℂ) : (Q.comp (X + C c)).natDegree = Q.natDegree := by exact?
example (Q : ℂ[X]) (c : ℂ) : (Q.comp (X + C c)).leadingCoeff = Q.leadingCoeff := by exact?
example (z r : ℂ) (a : ℝ) (sgn : ℝ) : ‖z + (sgn * a : ℝ) * I - r‖ ^ 2 = (z.re - r.re) ^ 2 + (z.im + sgn * a - r.im) ^ 2 := by exact?
example {ι : Type*} (S : Multiset ι) (hS : S ≠ 0) (u v : ι → ℝ) (hu : ∀ i ∈ S, 0 ≤ u i) (huv : ∀ i ∈ S, u i < v i) : (S.map u).prod < (S.map v).prod := by exact?
example {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp x ^ n := by exact?
example {F G : ℂ → ℂ} {f g: ℂ → ℂ} {a b : ℂ} (hconv : TendstoLocallyUniformly (fun (n:ℕ) => F) G Filter.atTop) : TendstoLocallyUniformly (fun (n:ℕ) z => F (a + z * b)) (fun z => G (a + z * b)) Filter.atTop := by exact?
example {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) : HasDerivAt (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) ((starRingEnd ℂ) f') ((starRingEnd ℂ) z) := by exact?
