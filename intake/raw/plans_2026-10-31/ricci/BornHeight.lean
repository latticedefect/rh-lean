import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# The Born–height (coherent / incoherent) construction of Weil positivity (2026-10-31, corrected)
Tom: "it's not just a restatement, a construction of deep RH", "make the lean connection", "fix it and do it right".

The two positivities, placed correctly (worked through 2026-10-31; LIVE_PROOF §8 FIX):
* **Born part, coherent / definite.** `p` inert in `K = ℚ(√D)`: the CM points are supersingular (the flip-fixed classes
  the Ricci-flow surgery sheds, receipts `ricci_flip`, `flip_pendants`; orders and flip elements in `CMOrders.lean`).
  Gross / Waldspurger: `L(f,1)·L(f⊗χ_D,1) ∝ |⟨c_D, f⟩|²/‖f‖²`, a squared amplitude (`CMWindow.Level`, `amplitude_split`).
  Siegel–Weil: values of a coherent Eisenstein series. Positivity: squares.
* **Height part, incoherent / indefinite.** `p` split in `K`: Heegner points on `X₀(p)`. Gross–Zagier:
  `L'(f,1)·L(f⊗χ_D,1) ∝ ĥ(y_D)`; Kudla (Kudla–Rapoport–Yang): derivatives of incoherent Eisenstein series are generating
  series of arithmetic heights (the thesis's Gross–Keating / YZZ 2023 file). Positivity: the arithmetic Hodge index theorem
  (Faltings–Hriljac); the archimedean local height carries the archimedean place.
  (At the supersingular points themselves `ε(f⊗χ_D) = ε_f` for `D = −3, −4`, so the odd sector vanishes to order 2 there;
  heights are not in the flip-odd sector at one level, they are across the splitting of `p`.)
A `Construction` glues a coherent squared norm and an incoherent positive semidefinite height into the photon-free Weil
form on every window. It gives Mathlib's `RiemannHypothesis` through the sealed hub, and RH gives a degenerate one, so it
is exactly RH-strength (`nonempty_construction_iff`); the content is in building it from the two Siegel–Weil sides.
LSP- and `lake env lean`-checked at the pin, pure trio. Intake (not built).
-/

open RH.Thesis

namespace RH.Thesis.BornHeight

/-- **The Born–height construction.** -/
structure Construction where
  /-- the coherent (Born, definite, `p` inert) space and vector -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  bornVec : ℝ → (ℝ → ℝ) → E
  /-- the incoherent (height, indefinite, `p` split) space, its positive semidefinite height pairing, and vector -/
  F : Type
  [nacgF : NormedAddCommGroup F]
  [ipsF : InnerProductSpace ℝ F]
  heightForm : F →ₗ[ℝ] F →ₗ[ℝ] ℝ
  height_psd : ∀ y, 0 ≤ heightForm y y
  heightVec : ℝ → (ℝ → ℝ) → F
  /-- the gluing of the two Siegel–Weil sides, on every window -/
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
