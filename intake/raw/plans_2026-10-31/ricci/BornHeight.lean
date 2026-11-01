import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# The Born–height construction of Weil positivity (2026-10-31)
Tom: "it's not just a restatement, a construction of deep RH", "make the lean connection".
The involution sorts two positivities (receipts `ricci_sign`, `ricci_flip`, `flip_pendants`; `BrandtFixedOdd.lean`):
* even flip sector — the Born part: at the CM fixed points the Hecke–Gram `‖Σ c_n B(n) P‖² ≥ 0`, with `S(n)` equal on the
  window to `ζ_K`'s coefficients (Deuring lifting; `CMWindow.Level`); multiplicative, hence local positivity, with no
  archimedean term;
* height part — CORRECTED 2026-10-31 (worked through after the first draft): at the supersingular CM points `p` is inert
  in `K = ℚ(√D)`, so `ε(f ⊗ χ_D) = ε_f·χ_D(−1)·χ_D(p) = ε_f` for `D = −3, −4`; an odd form has `L(f,1) = L(f⊗χ_D,1) = 0`
  (order-2 vanishing, `L'(f,1)·L'(f⊗χ_D,1)`), not a Gross–Zagier height. Gross–Zagier heights (positive by the arithmetic
  Hodge index theorem, with the archimedean local height) belong to `p` SPLIT in `K` (Heegner points on `X₀(p)`). The
  two positivities separate by the splitting of `p` in `K` — coherent (values, definite, Siegel–Weil) against incoherent
  (derivatives, arithmetic heights, Kudla; Kudla–Rapoport–Yang; the thesis's Gross–Keating / YZZ 2023 file) — not by the
  flip sector at one level. Also: the Born-weighted explicit formula `c·W_K = Σ w_f W_f + c·(arch_K − arch_f) + …` is
  exact, and its archimedean deficit `≈ −log(p/|D|)` is cancelled by the forms' own conductor-`p` zero density, so it
  is a consistency identity, not a positivity source.
A `Construction` glues them across the involution: on every window the photon-free Weil form is a squared norm plus a
positive semidefinite height. It gives Mathlib's `RiemannHypothesis` through the sealed hub; conversely RH gives a
degenerate one (height 0), so a construction is exactly as strong as RH and the content is in building one from the CM
Born Gram and the Gross–Zagier heights. LSP- and `lake env lean`-checked at the pin, pure trio. Intake (not built).
-/

open RH.Thesis

namespace RH.Thesis.BornHeight

/-- **The Born–height construction.** -/
structure Construction where
  /-- the Born space and vector (even sector) -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  bornVec : ℝ → (ℝ → ℝ) → E
  /-- the height space, a positive semidefinite height pairing, and the height vector (odd sector) -/
  F : Type
  [nacgF : NormedAddCommGroup F]
  [ipsF : InnerProductSpace ℝ F]
  heightForm : F →ₗ[ℝ] F →ₗ[ℝ] ℝ
  height_psd : ∀ y, 0 ≤ heightForm y y
  heightVec : ℝ → (ℝ → ℝ) → F
  /-- the gluing across the involution, on every window -/
  split : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ‖bornVec x g‖ ^ 2 + heightForm (heightVec x g) (heightVec x g)

attribute [instance] Construction.nacg Construction.ips Construction.nacgF Construction.ipsF

theorem photonFree_of_construction (C : Construction) : RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  rw [C.split x hx g hg hM]
  exact add_nonneg (sq_nonneg _) (C.height_psd _)

/-- **Mathlib's `RiemannHypothesis` from a Born–height construction**, through the sealed hub. -/
theorem riemannHypothesis_of_construction (C : Construction) : _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr (photonFree_of_construction C))

/-- Conversely RH yields a degenerate construction (Born part `√weilForm`, height 0). -/
theorem construction_of_riemannHypothesis (h : _root_.RiemannHypothesis) : Nonempty Construction := by
  have hpf : RH.Thesis.PhotonFree.PhotonFreePositivity :=
    RH.Hub.leaf_iff_photonFree.mp (RH.Hub.leaf_iff_mathlibRH.mpr h)
  classical
  refine ⟨{ E := ℝ, bornVec := fun x g =>
              if 1 < x ∧ IsWindow x g ∧ poleMoment g = 0 then Real.sqrt (weilForm x g) else 0,
            F := ℝ, heightForm := 0, height_psd := fun _ => le_rfl, heightVec := fun _ _ => 0,
            split := ?_ }⟩
  intro x hx g hg hM
  have h0 := hpf x hx g hg hM
  simp [hx, hg, hM, Real.sq_sqrt h0]

/-- **The construction is the hub's photon-free positivity, exactly.** -/
theorem nonempty_construction_iff : Nonempty Construction ↔ _root_.RiemannHypothesis :=
  ⟨fun ⟨C⟩ => riemannHypothesis_of_construction C, construction_of_riemannHypothesis⟩

end RH.Thesis.BornHeight

/-
#print axioms RH.Thesis.BornHeight.riemannHypothesis_of_construction
#print axioms RH.Thesis.BornHeight.construction_of_riemannHypothesis
#print axioms RH.Thesis.BornHeight.nonempty_construction_iff
-/
