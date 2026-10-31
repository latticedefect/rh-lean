import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_Shot_mul_one_sub_im_eq_zero_iff
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The hub (2026-10-31; Tom: "you're not checking or linking this stuff together")

One checked statement tying the faces together: the leaf, Mathlib's `RiemannHypothesis`, the thesis's RH, Weil stability on
windows, photon-free positivity and the self-adjoint face (`hsa`) are equivalent (`hub`, a `List.TFAE`). Built only from
sealed nodes (`riemann_hypothesis_of_zeta_ne_zero`, `leaf_of_thesisRH`, `stability_iff_rh`, `photonFree_iff_rh`,
`riemannZeta_ne_zero_of_real`, `mul_one_sub_im_eq_zero_iff`) and Mathlib. LSP-checked at the pin, pure trio. Intake.
-/

namespace RH.Hub

/-- the leaf -/
def Leaf : Prop := ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0

/-- the operator face (`hsa` of the self-adjoint door) -/
def SelfAdjointFace : Prop := ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0

theorem leaf_iff_mathlibRH : Leaf ↔ RiemannHypothesis := by
  constructor
  · exact RH.riemann_hypothesis_of_zeta_ne_zero
  · intro h s hs hz
    have hn : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hs
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    have := h s hz hn h1
    linarith

theorem mathlibRH_imp_thesisRH : RiemannHypothesis → RH.Thesis.RiemannHypothesis := by
  intro h s ⟨hz, h0, h1⟩
  apply h s hz
  · rintro ⟨n, rfl⟩
    simp at h0
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro rfl; norm_num at h1

theorem leaf_iff_thesisRH : Leaf ↔ RH.Thesis.RiemannHypothesis :=
  ⟨fun h => mathlibRH_imp_thesisRH (leaf_iff_mathlibRH.mp h), RH.Window.leaf_of_thesisRH⟩

theorem leaf_iff_stability : Leaf ↔ RH.Thesis.StabilityHypothesis :=
  leaf_iff_thesisRH.trans RH.Thesis.TheSwing.stability_iff_rh.symm

theorem leaf_iff_photonFree : Leaf ↔ RH.Thesis.PhotonFree.PhotonFreePositivity :=
  leaf_iff_thesisRH.trans RH.Thesis.PhotonFree.photonFree_iff_rh.symm

theorem leaf_iff_selfAdjoint : Leaf ↔ SelfAdjointFace := by
  constructor
  · intro h s hz hs; exact absurd hz (h s hs)
  · intro h s hs hz
    have him := (RH.Shot.mul_one_sub_im_eq_zero_iff s).mp (h s hz hs)
    rcases him with hre | him
    · linarith
    · rcases le_or_gt 1 s.re with h1 | h1
      · exact riemannZeta_ne_zero_of_one_le_re h1 hz
      · have hs' : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him)
        rw [hs'] at hz
        exact RH.Shot.riemannZeta_ne_zero_of_real s.re (by linarith) h1 hz

/-- **The hub.** -/
theorem hub : List.TFAE [Leaf, RiemannHypothesis, RH.Thesis.RiemannHypothesis, RH.Thesis.StabilityHypothesis,
    RH.Thesis.PhotonFree.PhotonFreePositivity, SelfAdjointFace] := by
  tfae_have 1 ↔ 2 := leaf_iff_mathlibRH
  tfae_have 1 ↔ 3 := leaf_iff_thesisRH
  tfae_have 1 ↔ 4 := leaf_iff_stability
  tfae_have 1 ↔ 5 := leaf_iff_photonFree
  tfae_have 1 ↔ 6 := leaf_iff_selfAdjoint
  tfae_finish

end RH.Hub
