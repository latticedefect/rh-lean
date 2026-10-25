import OAI.Bridge.HilbertPolya
import OAI.Bridge.Throat
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Jacobi tower of the throat: a concrete `HilbertPolya.Tower` (2026-10-20)

The throat measure `ν` (the spectral measure of the dilation generator at `ξ`, so that
`∫ e^{ius} dν(s) = 1/√cosh u = ⟨ξ|U_u|ξ⟩`, `Throat.throat`) is the Meixner–Pollaczek weight
`|Γ(¼ + is/2)|²`. Its Jacobi matrix is exact: diagonal `0`, off-diagonal `b_n = √(n(n − ½))`.
That is checked in exact rationals from the moments of `1/√cosh` for `n ≤ 59` (`a_exact_jacobi.py`).

* `jacobi N = ∑_{n<N} b_{n+1}(T_n + T_n*)` on `ℓ²`, with `T_n = |e_n⟩⟨e_{n+1}|`. It is self-adjoint
  by construction (`jacobi_selfAdjoint`), so it is a `HilbertPolya.Tower` (`jacobiTower`). It is built
  from the Γ-measure alone, not from any zeros.
* `jacobi_throat` (**open**): the tower's ground coefficient `⟨e₀, e^{iuJ_N} e₀⟩` (Gauss quadrature
  of `ν`) converges to the throat coefficient `⟨ξ|U_u|ξ⟩`. This is the archimedean instance of
  Lemma A's shape: a non-circular self-adjoint tower whose unitary coefficients converge to a signal.
-/

namespace OAI.Bridge.JacobiTower

open scoped InnerProductSpace
open Filter Topology Bridge.HilbertPolya

/-- `ℓ²(ℕ)`. -/
noncomputable abbrev E := lp (fun _ : ℕ => ℂ) 2

/-- The standard basis vector `e_n`. -/
noncomputable def e (n : ℕ) : E := lp.single 2 n 1

/-- `T_n = |e_n⟩⟨e_{n+1}|`. -/
noncomputable def shiftUp (n : ℕ) : E →L[ℂ] E := (innerSL ℂ (e (n + 1))).smulRight (e n)

/-- The Meixner–Pollaczek (`λ = ¼`) off-diagonal `b_n = √(n(n − ½))`. -/
noncomputable def b (n : ℕ) : ℝ := √(n * (n - 1 / 2))

/-- **The level-`N` Jacobi matrix of the throat measure.** -/
noncomputable def jacobi (N : ℕ) : E →L[ℂ] E :=
  ∑ n ∈ Finset.range N, ((b (n + 1) : ℝ) : ℂ) • (shiftUp n + star (shiftUp n))

/-- A real combination of `T + T*` is self-adjoint, in any complex Hilbert space. -/
theorem combo_selfAdjoint {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (T : ℕ → F →L[ℂ] F) (c : ℕ → ℝ) (N : ℕ) :
    IsSelfAdjoint (∑ n ∈ Finset.range N, ((c n : ℝ) : ℂ) • (T n + star (T n))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine ih.add ?_
    have h1 : IsSelfAdjoint ((c N : ℝ) : ℂ) := by
      rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    exact h1.smul (IsSelfAdjoint.add_star_self _)

theorem jacobi_selfAdjoint (N : ℕ) : IsSelfAdjoint (jacobi N) :=
  combo_selfAdjoint shiftUp (fun n => b (n + 1)) N

/-- **The Jacobi tower**, a `HilbertPolya.Tower` built from the throat measure alone. -/
noncomputable def jacobiTower : Tower E := ⟨jacobi, jacobi_selfAdjoint⟩

/-- **Open: the archimedean Lemma A.** The ground coefficient of the Jacobi tower converges to the
throat coefficient `⟨ξ|U_u|ξ⟩ = ∫ ξ · U_u ξ` (`Throat.throat`). It is Gauss quadrature of the
determinate measure `ν`. Numerically (`bcd_gate.py`, step C), the error is `≤ 10⁻¹¹` at `N = 3200`
for every `u ≤ log 499`. Resolving `u` needs `N` of roughly `6e^u`, so a prime power `p^m` enters the
tower only at levels `N ≳ 6p^m`. -/
theorem jacobi_throat (u : ℝ) :
    Tendsto (fun N => ⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 ((∫ v, Throat.xi v * Throat.dilate u Throat.xi v : ℝ) : ℂ)) := by
  sorry

/-- The same limit in closed form, `1/√cosh u`. -/
theorem jacobi_throat_closed (u : ℝ) :
    Tendsto (fun N => ⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 ((1 / √(Real.cosh u) : ℝ) : ℂ)) := by
  simpa only [Throat.throat] using jacobi_throat u

end OAI.Bridge.JacobiTower
