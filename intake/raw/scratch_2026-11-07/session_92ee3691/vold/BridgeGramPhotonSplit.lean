-- VENDORED from intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean@fadf030c (whole file; commit fadf030c, exact photon/cusp split of a Gram form): the module laid out at Gate A as Plans.Nov01.BridgeGramPhotonSplit, minus the
-- declarations frozen in ['Def_RH_DoorsMisc_BridgeGramPhotonSplit'], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.Def_RH_DoorsMisc_BridgeGramPhotonSplit

/-
Ported from Tom Blackburn's OpenAI bridge (Tom, 2026-11-01: "I made the bridge", "so pull that stuff in").
Source: intake/raw/openai_bridge/lean/OAI/Bridge/GramPhotonSplit.lean (byte-identical to
new-physics/openai-math/lean/OAI/Bridge/GramPhotonSplit.lean @ 1929cbe2b, Lean v4.34.1).
Namespace `OAI.Bridge.GramPhotonSplit` -> `RH.Bridge.GramPhotonSplit`. Statements verbatim; drift fixes in NOTES.md.
Intake file: not a lake target; checked with `lake env lean` at rh-lean's pin (v4.33.1, Mathlib 0df444a).
-/
/-!
# The exact photon split at OpenAI's Gram step (2026-10-20)

OpenAI's low bound (prop:probe-low) is Cauchy–Schwarz on the exact separation `J = Σ_m A_m B_m`:
`|J|² ≤ (Σ|A|²)(Σ|B|²)`. The loss that sets `7/8` is in the Gram factor `Σ|A|²`: after Poisson in `m`, the
exceptional frequencies `(k) = a₁⁶e` (paper ll. 8534–8556, `Detector/LowGramExceptional.lean`) are where two
sextic characters agree on sixth powers. There the correlation does not cancel, and OpenAI counts them
trivially. The cost is the `P_a^{1/6}`, which is the `b/12` in `σ_low = 1 − h/6 + b/12`.

On each sixth-power class the characters coincide, so the exceptional Gram was expected to be a sum of
rank-one pieces, one photon per class. (Correction, 2026-10-23: in OpenAI's Lean the exceptional block is not
rank-one per class. Its archimedean weight `Û(T/(xy))` is an indefinite kernel, and the reciprocity phase couples
the two columns. See `LowPhotonBound`. The algebra below is exact. Only that identification fails.) This is Tom's Brandt split (`BrandtVPhotonSplit.trace_mul_eq_photon_add_complement`,
`tr(AB) = αβ + tr((A − αP)(B − βP))`), applied **before** Cauchy–Schwarz:

* `inner_eq_photon_add_cusp_vendored` (**proved**): for an orthonormal photon family `v`,
  `⟪A, B⟫ = Σ_c ⟪A, v_c⟫⟪v_c, B⟫ + ⟪A − P A, B − P B⟫`, exactly, with no cross term.
* `norm_sq_cusp_vendored` (**proved**, Bessel): `‖A − P A‖² = ‖A‖² − Σ_c |⟪v_c, A⟫|²`. The cusp Gram is OpenAI's Gram
  with the exceptional (photon) energy removed exactly.
* `norm_inner_le_split_vendored` (**proved**): `|⟪A, B⟫| ≤ √(Σ|⟪v,A⟫|²)·√(Σ|⟪v,B⟫|²) + ‖A − PA‖·‖B − PB‖`.
* `low_bound_of_split_vendored` (**proved**): if the cusp Gram is `≤ D`, the photon Gram is `≤ D·X`, the row norm is
  `≤ R`, and the rows' photon energy is `≤ ρ·R`, then `|J| ≤ √(D R)·(√(X ρ) + 1)`.
* `low_exponent_of_split_vendored` (**proved**): in OpenAI's exponents (`X = Z^{b/6}`, `ρ = Z^{−κ}`),
  `|J| ≤ 2·Z^{(d + M')/2 + max(0, b/12 − κ/2)}`. With `κ ≥ b/6` the `b/12` is gone: `σ_low = 1 − h/6`.

The input is `κ`: how little of the cubic-theta rows' energy lies on the sextic photons. This is a
sub-RH statement about the rows `B`, not about zeros.
-/

namespace RH

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace Bridge.GramPhotonSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]




theorem inner_photon_left_vendored (v : ι → E) (A B : E) :
    ⟪photon v A, B⟫_ℂ = ∑ c, ⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ := by
  unfold photon
  rw [sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_smul_left, inner_conj_symm]

theorem inner_photon_right_vendored (v : ι → E) (A B : E) :
    ⟪A, photon v B⟫_ℂ = ∑ c, ⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ := by
  unfold photon
  rw [inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_smul_right, mul_comm]

theorem inner_photon_photon_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) :
    ⟪photon v A, photon v B⟫_ℂ = ∑ c, ⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ := by
  rw [inner_photon_left_vendored]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold photon
  rw [hv.inner_right_fintype]

/-- **The exact photon split, no cross term.** -/
theorem inner_eq_photon_add_cusp_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) :
    ⟪A, B⟫_ℂ = (∑ c, ⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ) + ⟪A - photon v A, B - photon v B⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_photon_left_vendored, inner_photon_right_vendored,
    inner_photon_photon_vendored hv]
  ring

/-- **Bessel:** the cusp Gram is the Gram with the photon energy removed exactly. -/
theorem norm_sq_cusp_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A : E) :
    ‖A - photon v A‖ ^ 2 = ‖A‖ ^ 2 - ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 := by
  have h := inner_eq_photon_add_cusp_vendored hv A A
  have h1 : (⟪A, A⟫_ℂ).re = ‖A‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (⟪A - photon v A, A - photon v A⟫_ℂ).re = ‖A - photon v A‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : (∑ c, ⟪A, v c⟫_ℂ * ⟪v c, A⟫_ℂ).re = ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← inner_conj_symm, Complex.conj_mul']
    norm_cast
  have := congrArg Complex.re h
  rw [Complex.add_re, h1, h2, h3] at this
  linarith

theorem photon_energy_le_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A : E) :
    ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have := norm_sq_cusp_vendored hv A
  nlinarith [sq_nonneg ‖A - photon v A‖]

/-- **Cauchy–Schwarz after the split.** -/
theorem norm_inner_le_split_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) :
    ‖⟪A, B⟫_ℂ‖ ≤ Real.sqrt (∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2) * Real.sqrt (∑ c, ‖⟪v c, B⟫_ℂ‖ ^ 2) +
      ‖A - photon v A‖ * ‖B - photon v B‖ := by
  rw [inner_eq_photon_add_cusp_vendored hv A B]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
  refine (norm_sum_le _ _).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => ‖⟪v c, A⟫_ℂ‖) (fun c => ‖⟪v c, B⟫_ℂ‖)
  have hle : ∑ c, ‖⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ‖ = ∑ c, ‖⟪v c, A⟫_ℂ‖ * ‖⟪v c, B⟫_ℂ‖ := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [norm_mul, ← inner_conj_symm, Complex.norm_conj]
  rw [hle, ← Real.sqrt_mul (Finset.sum_nonneg fun c _ => sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  simpa using hcs

/-- **The low bound after the split.** Cusp Gram `≤ D`, photon Gram `≤ D·X`, rows `≤ R`, rows' photon
energy `≤ ρ·R`. -/
theorem low_bound_of_split_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) {D X R ρ : ℝ}
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hR : 0 ≤ R) (_hρ : 0 ≤ ρ)
    (hcusp : ‖A - photon v A‖ ^ 2 ≤ D) (hph : ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 ≤ D * X)
    (hrow : ‖B‖ ^ 2 ≤ R) (hrowph : ∑ c, ‖⟪v c, B⟫_ℂ‖ ^ 2 ≤ ρ * R) :
    ‖⟪A, B⟫_ℂ‖ ≤ Real.sqrt (D * R) * (Real.sqrt (X * ρ) + 1) := by
  refine (norm_inner_le_split_vendored hv A B).trans ?_
  have hBc : ‖B - photon v B‖ ^ 2 ≤ R := by
    rw [norm_sq_cusp_vendored hv]; linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
      sq_nonneg ‖⟪v c, B⟫_ℂ‖]
  have e1 : Real.sqrt (∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2) * Real.sqrt (∑ c, ‖⟪v c, B⟫_ℂ‖ ^ 2) ≤
      Real.sqrt (D * X) * Real.sqrt (ρ * R) :=
    mul_le_mul (Real.sqrt_le_sqrt hph) (Real.sqrt_le_sqrt hrowph) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have e2 : ‖A - photon v A‖ * ‖B - photon v B‖ ≤ Real.sqrt D * Real.sqrt R := by
    apply mul_le_mul _ _ (norm_nonneg _) (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le hcusp
    · exact Real.le_sqrt_of_sq_le hBc
  have e3 : Real.sqrt (D * X) * Real.sqrt (ρ * R) = Real.sqrt (D * R) * Real.sqrt (X * ρ) := by
    rw [← Real.sqrt_mul (mul_nonneg hD hX), ← Real.sqrt_mul (mul_nonneg hD hR)]
    congr 1; ring
  have e4 : Real.sqrt D * Real.sqrt R = Real.sqrt (D * R) := (Real.sqrt_mul hD R).symm_vendored
  calc _ ≤ Real.sqrt (D * X) * Real.sqrt (ρ * R) + Real.sqrt D * Real.sqrt R := add_le_add e1 e2
    _ = _ := by rw [e3, e4]; ring

/-- **The low exponent after the split**, in OpenAI's exponents: cusp Gram `Z^d`, photon factor
`X = Z^{b/6}` (the exceptional count `P_a^{1/6}`), rows `Z^{M'}`, rows' photon fraction `ρ = Z^{−κ}`. -/
theorem low_exponent_of_split_vendored {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) {Z d b M' κ : ℝ}
    (hZ : 1 ≤ Z)
    (hcusp : ‖A - photon v A‖ ^ 2 ≤ Z ^ d) (hph : ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 ≤ Z ^ d * Z ^ (b / 6))
    (hrow : ‖B‖ ^ 2 ≤ Z ^ M') (hrowph : ∑ c, ‖⟪v c, B⟫_ℂ‖ ^ 2 ≤ Z ^ (-κ) * Z ^ M') :
    ‖⟪A, B⟫_ℂ‖ ≤ 2 * Z ^ ((d + M') / 2 + max 0 (b / 12 - κ / 2)) := by
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ
  have h := low_bound_of_split_vendored hv A B (Real.rpow_nonneg hZ0.le _) (Real.rpow_nonneg hZ0.le _)
    (Real.rpow_nonneg hZ0.le _) (Real.rpow_nonneg hZ0.le _) hcusp hph hrow hrowph
  have s1 : Real.sqrt (Z ^ d * Z ^ M') = Z ^ ((d + M') / 2) := by
    rw [← Real.rpow_add hZ0, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0.le]; ring_nf
  have s2 : Real.sqrt (Z ^ (b / 6) * Z ^ (-κ)) = Z ^ (b / 12 - κ / 2) := by
    rw [← Real.rpow_add hZ0, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0.le]; ring_nf
  rw [s1, s2] at h
  have hm : Z ^ (b / 12 - κ / 2) + 1 ≤ 2 * Z ^ (max 0 (b / 12 - κ / 2)) := by
    have a1 : Z ^ (b / 12 - κ / 2) ≤ Z ^ (max 0 (b / 12 - κ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hZ (le_max_right _ _)
    have a2 : (1 : ℝ) ≤ Z ^ (max 0 (b / 12 - κ / 2)) := Real.one_le_rpow hZ (le_max_left _ _)
    linarith
  calc ‖⟪A, B⟫_ℂ‖ ≤ Z ^ ((d + M') / 2) * (Z ^ (b / 12 - κ / 2) + 1) := h
    _ ≤ Z ^ ((d + M') / 2) * (2 * Z ^ (max 0 (b / 12 - κ / 2))) :=
        mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hZ0.le _)
    _ = 2 * Z ^ ((d + M') / 2 + max 0 (b / 12 - κ / 2)) := by
        rw [Real.rpow_add hZ0]; ring

end Bridge.GramPhotonSplit

end

end RH

#print axioms RH.Bridge.GramPhotonSplit.inner_eq_photon_add_cusp_vendored
#print axioms RH.Bridge.GramPhotonSplit.norm_sq_cusp_vendored
#print axioms RH.Bridge.GramPhotonSplit.low_exponent_of_split_vendored
