import OAI.Bridge.PhotonRenorm

/-!
# The photon pole at `s = 1` and `RenormalizedTower` (2026-10-21)

Before the fix, `PhotonRenorm.RenormalizedTower.converges` asked `(s − 1)·R_k(s)` to converge locally uniformly on
`Re s > ½` to `regularizedL η₀ s · E s`. The point `s = 1` lies in that half-plane. There `(1 − 1)·R_k(1) = 0` at every
level, whatever `R_k(1)` is, while the limit is the residue `L(1, χ₋₃)·E(1) ≠ 0`. So that structure had no inhabitants
(this file, commit 8a562ecd6).

**The fix (2026-10-22).** `RenormalizedTower` now carries the regularized level `R̃_k` as a field of its own, equal to
`(s − 1)R_k` off `s = 1` (`reg_eq`). `analytic`, `converges` and `LocallyZeroFree` are about `R̃_k`.

* `regularizedL_eta0_one`: `regularizedL η₀ 1 = L(1, χ₋₃)`. It uses continuity of OpenAI's `regularizedL` at `1`,
  `(s − 1)ζ(s) → 1` (Mathlib's `riemannZeta_residue_one`), and `L(η₀) = ζ·L(χ₋₃)`.
* `regularizedL_eta0_one_ne_zero`: that value is not `0` (Mathlib's `LFunction_apply_one_ne_zero`).
* `rreg_one_ne_product` (**proved**): for every tower, eventually `R̃_k(1) ≠ (1 − 1)·R_k(1)`. The field is forced: it
  cannot be the product at the pole. This is the old emptiness, now as a property of the field.
* `constTower`, `renormalizedTower_nonempty` (**proved**): the structure is inhabited, by `R_k = L_*`,
  `R̃_k = regularizedL η₀ · E`. So the theorems about `RenormalizedTower` are no longer vacuous, and
  `renormalizedTower_exists` is again an open target (true iff RH, via the constant tower).
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.PoleCheck
open SevenEighths SevenEighths.HeckeFamily Bridge.Hurwitz Bridge.PhotonSector Bridge.PhotonRenorm

/-- `χ₋₃`, the base change of the trivial character. -/
abbrev ψ : DirichletCharacter ℂ 3 := ShortDraftHeckeBridge.baseChangeChar (1 : DirichletCharacter ℂ 1)

theorem ψ_ne_one : ψ ≠ 1 := ShortDraftHeckeBridge.baseChangeChar_ne_one_of_one _ rfl

/-- **OpenAI's `regularizedL η₀` at `s = 1` is the residue `L(1, χ₋₃)`.** -/
theorem regularizedL_eta0_one : HeckeReciprocal.regularizedL η₀ 1 = ψ.LFunction 1 := by
  have hc : ContinuousAt (HeckeReciprocal.regularizedL η₀) 1 := by
    unfold HeckeReciprocal.regularizedL
    exact ((HeckeTheta.regularizedLatticeL_differentiableAt _ one_ne_zero).div_const 6).continuousAt
  have hL : Tendsto ψ.LFunction (𝓝[≠] 1) (𝓝 (ψ.LFunction 1)) :=
    ((DirichletCharacter.differentiable_LFunction ψ_ne_one).continuous.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (HeckeReciprocal.regularizedL η₀) (𝓝[≠] 1) (𝓝 (1 * ψ.LFunction 1)) := by
    refine (riemannZeta_residue_one.mul hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with s hs1 hs0
    have hs1' : s ≠ 1 := hs1
    have hs0' : s ≠ 0 := hs0
    rw [HeckeReciprocal.regularizedL_eq η₀ hs0' hs1',
      HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0' hs1',
      DirichletCharacter.LFunction_modOne_eq]
    ring
  rw [tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim, one_mul]

theorem regularizedL_eta0_one_ne_zero : HeckeReciprocal.regularizedL η₀ 1 ≠ 0 := by
  rw [regularizedL_eta0_one]
  exact DirichletCharacter.LFunction_apply_one_ne_zero ψ_ne_one

/-- **The pole forces the field.** For every renormalized tower, eventually the regularized level at `s = 1` is not
`(1 − 1)·R_k(1) = 0`: it converges to the residue `L(1, χ₋₃)·E(1) ≠ 0`. -/
theorem rreg_one_ne_product (T : RenormalizedTower) : ∀ᶠ k in atTop, T.Rreg k 1 ≠ (1 - 1) * T.R k 1 := by
  have h1 : (1 : ℂ) ∈ U := by show (1 / 2 : ℝ) < (1 : ℂ).re; norm_num
  have h := T.converges.tendsto_at h1
  have hne : HeckeReciprocal.regularizedL η₀ 1 * E 1 ≠ 0 :=
    mul_ne_zero regularizedL_eta0_one_ne_zero (E_ne_zero (by norm_num))
  filter_upwards [h.eventually_ne hne] with k hk
  simpa using hk

/-- **The constant renormalized tower** `R_k = L_*`, `R̃_k = regularizedL η₀ · E`. -/
def constTower : RenormalizedTower where
  R _ := Lstar
  Rreg _ s := HeckeReciprocal.regularizedL η₀ s * E s
  reg_eq _ s hs h1 := by
    have h0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    rw [HeckeReciprocal.regularizedL_eq η₀ h0 h1, Lstar]
    ring
  analytic _ := fun s hs => by
    have h0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    exact ((HeckeReciprocal.regularizedL_differentiableAt η₀ h0).mul
      (E_differentiable s)).differentiableWithinAt
  converges := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun _ _ _ => by simpa using hε

/-- **`RenormalizedTower` is inhabited.** -/
theorem renormalizedTower_nonempty : Nonempty RenormalizedTower := ⟨constTower⟩

end Bridge.PoleCheck

end

end OAI

#print axioms OAI.Bridge.PoleCheck.regularizedL_eta0_one
#print axioms OAI.Bridge.PoleCheck.rreg_one_ne_product
#print axioms OAI.Bridge.PoleCheck.renormalizedTower_nonempty
