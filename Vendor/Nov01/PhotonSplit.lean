-- VENDORED from intake/raw/plans_2026-11-01/evenground/PhotonSplit.lean@5ee6789 (whole file; namespace RH.Thesis.PhotonSplit): the module laid out at Gate A as Plans.Nov01.PhotonSplit, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit20. Do not edit; regenerate.
import Mathlib

/-!
# The photon split: Weil positivity = photon-free positivity + one resolvent sign (2026-11-01)
Tom: "push the math further there are more hidden connections here". The parity-gap receipt
(`compute/receipts/2026-11-01_parity_gap/`, 372 runs) found: the Weil form's archimedean-plus-prime part `A₀` has exactly one
negative even eigenvalue (x ≥ 1.5), eigenvector ≈ `cosh(w/2)` (the pole at `s = 1`), none in the odd sector; the pole term
`+2|cosh⟩⟨cosh|` is its counterterm; even positivity ⟺ `⟨cosh, A₀⁻¹ cosh⟩ ≤ −½` (Weinstein–Aronszajn 372/372, determinant
lemma 180/180), odd ⟺ `⟨sinh, A₀⁻¹ sinh⟩ ≤ +½`; both resolvents tend to `∓½`. The exact finite identity behind it is below:
for `x₀ = A₀⁻¹ c`, `R = ⟨c, x₀⟩`, `Q_t(α x₀ + w) = α² R(1 + tR) + ⟨w, A₀ w⟩` (`w ⟂ c`), hence `Q_t ≥ 0` iff photon-free
positivity (the hub's `PhotonFreePositivity`, ⟺ RH) and `R(1 + tR) ≥ 0`. Mathlib only, pure trio. Intake (not built).
-/

open Matrix BigOperators

namespace RH.Thesis.PhotonSplit

variable {n : Type*} [Fintype n]

theorem photon_split_vendored (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) (t α : ℝ)
    (w : n → ℝ) (hw : c ⬝ᵥ w = 0) :
    (α • x₀ + w) ⬝ᵥ (A₀ *ᵥ (α • x₀ + w)) + t * (c ⬝ᵥ (α • x₀ + w)) ^ 2
      = α ^ 2 * (c ⬝ᵥ x₀) * (1 + t * (c ⬝ᵥ x₀)) + w ⬝ᵥ (A₀ *ᵥ w) := by
  have hs : ∀ u v : n → ℝ, u ⬝ᵥ (A₀ *ᵥ v) = v ⬝ᵥ (A₀ *ᵥ u) := by
    intro u v; rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have h1 : w ⬝ᵥ (A₀ *ᵥ x₀) = 0 := by rw [hx, dotProduct_comm]; exact hw
  have h2 : x₀ ⬝ᵥ (A₀ *ᵥ w) = 0 := by rw [hs]; exact h1
  have h3 : x₀ ⬝ᵥ (A₀ *ᵥ x₀) = c ⬝ᵥ x₀ := by rw [hx, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hw, h1, h2, h3]
  ring

theorem nonneg_iff_photonFree_and_resolvent_vendored (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) (t : ℝ) :
    (∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (A₀ *ᵥ v) + t * (c ⬝ᵥ v) ^ 2) ↔
      ((∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) ∧ 0 ≤ (c ⬝ᵥ x₀) * (1 + t * (c ⬝ᵥ x₀))) := by
  set R := c ⬝ᵥ x₀ with hRdef
  constructor
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · have := h w; rw [hw] at this; simpa using this
    · have := h x₀
      have e := photon_split_vendored A₀ hsym c x₀ hx t 1 0 (by simp)
      simp only [one_smul, add_zero, one_pow, one_mul, dotProduct_zero, mulVec_zero] at e
      rw [e] at this; simpa using this
  · rintro ⟨hpf, hres⟩ v
    set α := (c ⬝ᵥ v) / R
    set w := v - α • x₀ with hwdef
    have hw : c ⬝ᵥ w = 0 := by
      simp only [hwdef, dotProduct_sub, dotProduct_smul, smul_eq_mul, α]; field_simp; ring
    have hv : v = α • x₀ + w := by simp [hwdef]
    rw [hv, photon_split_vendored A₀ hsym c x₀ hx t α w hw]
    have := hpf w hw
    have : 0 ≤ α ^ 2 * R * (1 + t * R) := by
      have : α ^ 2 * R * (1 + t * R) = α ^ 2 * (R * (1 + t * R)) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg α) hres
    linarith

end RH.Thesis.PhotonSplit
