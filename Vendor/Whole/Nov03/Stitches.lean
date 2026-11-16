-- VENDORED from intake/raw/plans_2026-11-03/stitches/Stitches.lean@41fad4c5 (whole file, sealed as it is; source sha256 5f103cc1cca9e0fd91278bdf9a45b8b6e1a8189a1b8e96c9b8880bd0ff0a4a7c): only the import lines are mapped to the
-- build's modules; the comment text of 1 line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Hub
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_HodgeRealisation
import Definitions.Def_RH_CascadeBridge
import Definitions.Def_RH_E8Absorption
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_stability
import Theorems.Thm_RH_Hub_leaf_iff_thesisRH
import Theorems.Thm_RH_CascadeBridge_rh_of_cascadeBridge
import Theorems.Thm_RH_HodgeRealisation_rh_iff_nonempty_hodgeRealisation
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
import Theorems.Thm_RH_NaturalHodge_rh_of_natural_even
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_NaturalHodge_isWindow_heckeW
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all
import Theorems.Thm_RH_Window_zeta_ne_zero_of_definite_double
import Theorems.Thm_RH_Window_zeta_ne_zero_of_photon_double
import Theorems.Thm_RH_Window_zeta_ne_zero_of_golden_fold
import Theorems.Thm_RH_Window_zeta_ne_zero_of_krein_double
import Theorems.Thm_RH_Window_zeta_ne_zero_of_square_plus_nonneg
import Theorems.Thm_RH_DLadder_e8_lines_of_rh
import Theorems.Thm_RH_DLadder_rh_strip_of_e8_lines
import Theorems.Thm_RH_P2M_ConnesRZFrontier_weilPositive_iff_mathlib_RH
import Vendor.Nov01.ConnectWeil

/-!
# Stitches (2026-11-03): glue lemmas between the proof paths

Intake (not built). Companion to `STITCHES.md` in this folder. Pure trio: every theorem here prints only

* §A  Hodge side: `NaturalHodgeRealisation` is structurally an (abstract) `HodgeRealisation`; a cascade bridge gives a
      `HodgeRealisation`; each Hodge-style door gives the hub's leaf.
* §B  The window doors form a lattice: definite double ⇒ photon double ⇒ Krein double ⇐ golden fold, definite ⇒ square + nonneg;
      and the converse (tightness): the leaf gives a definite double, so all five doors are equivalent to the leaf.
* §C  Companion Frobenius × ConnectWeil: the polar form of `W` on windows (`weilForm_combo_all`) discharges the Companion
      file's `WeilTriangle` from photon-free positivity, so `PFP ∧ RamanujanBound ⇒ CompanionUnitary` unconditionally.
* §D  Companion charpoly × Ihara closure: the companion's quadratic `X² − aX + p` has all roots of modulus `√p`
      iff `a² ≤ 4p` (the Ramanujan window), which is `ihara_closed_norm` (thermo_47) and `ihara_root_on_circle` (es_tower)
      in one statement about the companion.
* §E  Lattice ladder: the E8 spectrum on its lines is the leaf.
-/

open MeasureTheory

namespace RH.Plans.Stitches

open RH.Thesis

/-! ## §A. Hodge realisation / natural / cascade -/

/-- A natural Hodge realisation (`NaturalHodge.lean`) is, forgetting the naturality data `nat`, the abstract
`HodgeRealisation` of `HodgeRealisation.lean` (the two structures carry the same fields; the second file predates the
first). -/
noncomputable def natural_to_abstract (R : RH.NaturalHodge.NaturalHodgeRealisation) :
    RH.HodgeRealisation.HodgeRealisation where
  N := R.N
  acg := R.acg
  mod := R.mod
  B := R.B
  H := R.H
  U := R.U
  symm := R.symm
  pos := R.pos
  hodge := R.hodge
  orth := R.orth
  weil_eq := R.weil_eq

/-- A cascade bridge yields a Hodge realisation (through RH: `rh_of_cascadeBridge` then
`rh_iff_nonempty_hodgeRealisation`; no direct construction of the linear `U x` on all functions is attempted). -/
theorem cascade_imp_hodge (C : RH.CascadeBridge.CascadeBridge) :
    Nonempty RH.HodgeRealisation.HodgeRealisation :=
  RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation.mp (RH.CascadeBridge.rh_of_cascadeBridge C)

/-- A cascade bridge gives the hub's leaf. -/
theorem cascade_imp_leaf (C : RH.CascadeBridge.CascadeBridge) : RH.Hub.Leaf :=
  RH.Hub.leaf_iff_mathlibRH.mpr (RH.CascadeBridge.rh_of_cascadeBridge C)

/-- A natural Hodge realisation gives the hub's leaf. -/
theorem natural_imp_leaf (R : RH.NaturalHodge.NaturalHodgeRealisation) : RH.Hub.Leaf :=
  RH.Hub.leaf_iff_mathlibRH.mpr (RH.NaturalHodge.rh_of_natural R)

/-- An even-sector natural realisation gives the hub's leaf. -/
theorem even_imp_leaf (E : RH.NaturalHodge.EvenNaturalRealisation) : RH.Hub.Leaf :=
  RH.Hub.leaf_iff_mathlibRH.mpr (RH.NaturalHodge.rh_of_natural_even E)

/-- Conversely the leaf gives a Hodge realisation (sealed `rh_iff_nonempty_hodgeRealisation`): the Hodge doors are
exactly as strong as the leaf. -/
theorem leaf_iff_hodge : RH.Hub.Leaf ↔ Nonempty RH.HodgeRealisation.HodgeRealisation :=
  RH.Hub.leaf_iff_mathlibRH.trans RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation

/-- Copy of `paths/SpecZCohomology.lean`'s `SpecZCohomology` (intake files are not modules): at each support an inner
product space `H x` and a LINEAR `U x` with `W = ‖U x g‖²` on pole-free windows. -/
structure SpecZCohomology where
  H : ℝ → Type
  [ng : ∀ x, NormedAddCommGroup (H x)]
  [ips : ∀ x, InnerProductSpace ℝ (H x)]
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] H x
  weil_eq_norm : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ‖U x g‖ ^ 2

attribute [instance] SpecZCohomology.ng SpecZCohomology.ips

/-- The Lorentzian form `r r' − ⟪v, v'⟫` on `V × ℝ`. -/
noncomputable def lorentz (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    LinearMap.BilinForm ℝ (V × ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => a.2 * b.2 - inner ℝ a.1 b.1)
    (fun a a' b => by simp [inner_add_left]; ring)
    (fun c a b => by simp [real_inner_smul_left]; ring)
    (fun a b b' => by simp [inner_add_right]; ring)
    (fun c a b => by simp [real_inner_smul_right]; ring)

/-- **SpecZ cohomology ⇒ Hodge realisation, directly.** Put `N x = H x × ℝ`, the Lorentzian form (one positive direction, the
photon `H x = (0, 1)`), `U x g = (U x g, 0)`. The Hodge hypothesis is `−‖v‖² ≤ 0`. (The converse needs a completion of the
semi-inner product `−B` on `H^⊥`; it goes through RH only.) -/
noncomputable def specZ_to_hodge (C : SpecZCohomology) : RH.HodgeRealisation.HodgeRealisation where
  N := fun x => C.H x × ℝ
  acg := fun x => inferInstance
  mod := fun x => inferInstance
  B := fun x => lorentz (C.H x)
  H := fun x => (0, 1)
  U := fun x => (LinearMap.inl ℝ (C.H x) ℝ) ∘ₗ C.U x
  symm := fun x _ a b => by simp [lorentz, real_inner_comm, mul_comm]
  pos := fun x _ => by simp [lorentz]
  hodge := fun x _ D hD => by
    simp [lorentz] at hD ⊢
    rw [hD]
    simp [real_inner_self_eq_norm_sq]
  orth := fun x _ g _ _ => by simp [lorentz]
  weil_eq := fun x hx g hg hM => by
    simp [lorentz, C.weil_eq_norm x hx g hg hM, real_inner_self_eq_norm_sq]

/-! ## §B. The window doors -/

section Doors

/-- definite double ⇒ photon double (take `u = 0`). -/
theorem definite_to_photon {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖V x g‖ ^ 2) :
    ∃ u : ℝ → H, (∀ x : ℝ, 1 < x → ‖u x‖ ≤ 1) ∧
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
        weilForm x g = ‖V x g‖ ^ 2 - (inner ℝ (u x) (V x g)) ^ 2 := by
  refine ⟨fun _ => 0, fun x _ => by simp, fun x hx g hg => ?_⟩
  simp [hV x hx g hg]

/-- photon double ⇒ Krein double with `Hm = ℝ`, `K x v = ⟪u x, v⟫` (Cauchy–Schwarz gives `‖K‖ ≤ 1`). -/
theorem photon_to_krein {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x : ℝ, 1 < x → ‖u x‖ ≤ 1)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - (inner ℝ (u x) (A x g)) ^ 2) :
    ∃ K : ℝ → H → ℝ, (∀ x : ℝ, 1 < x → ∀ v : H, ‖K x v‖ ≤ ‖v‖) ∧
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
        weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2 := by
  refine ⟨fun x v => inner ℝ (u x) v, fun x hx v => ?_, fun x hx g hg => ?_⟩
  · rw [Real.norm_eq_abs]
    calc |inner ℝ (u x) v| ≤ ‖u x‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖v‖ := by gcongr; exact hu x hx
      _ = ‖v‖ := one_mul _
  · rw [hW x hx g hg, Real.norm_eq_abs, sq_abs]

/-- golden fold ⇒ Krein double (`φ⁻¹ ≤ 1`). -/
theorem golden_to_krein {Hp Hm : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖) :
    ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ ‖v‖ := by
  intro x hx v
  have h1 : Real.goldenRatio⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
  calc ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖ := hK x hx v
    _ ≤ 1 * ‖v‖ := by gcongr
    _ = ‖v‖ := one_mul _

/-- definite double ⇒ square plus non-negative remainder (`R = 0`). -/
theorem definite_to_square_plus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖V x g‖ ^ 2) :
    ∃ R : ℝ → (ℝ → ℝ) → ℝ, (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ R x g) ∧
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖V x g‖ ^ 2 + R x g :=
  ⟨fun _ _ => 0, fun _ _ _ _ => le_refl _, fun x hx g hg => by simp [hV x hx g hg]⟩

/-- **Tightness of every door.** The leaf gives the definite double (the vacuous diagonal `V x g = √(W_x g)` into `ℝ`,
legitimate because the leaf gives `W_x ≥ 0` on ALL windows, photon included: `leaf_iff_stability`), and the definite double
gives the leaf (sealed door). With §B's lattice, all five window doors are equivalent to the leaf. -/
theorem leaf_iff_definite_double :
    RH.Hub.Leaf ↔ ∃ V : ℝ → (ℝ → ℝ) → ℝ,
      ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖V x g‖ ^ 2 := by
  constructor
  · intro h
    have hS : StabilityHypothesis := RH.Hub.leaf_iff_stability.mp h
    refine ⟨fun x g => Real.sqrt (weilForm x g), fun x hx g hg => ?_⟩
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hS x hx g hg)]
  · rintro ⟨V, hV⟩
    exact RH.Window.zeta_ne_zero_of_definite_double ℝ V hV

end Doors

/-! ## §C. Companion Frobenius × ConnectWeil: the polar form discharges `WeilTriangle` -/

section Companion

/-- The `F_p`-invariant quadratic form on doubled windows (copy of `Companion.CompanionQ`). -/
noncomputable def CompanionQ (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : ℝ :=
  (weilForm y u + weilForm y (u - RH.NaturalHodge.heckeW p v) - weilForm y (RH.NaturalHodge.heckeW p v)) / 2
    + (p : ℝ) * weilForm y v

/-- Condition (3) of FRAMING C (copy of `Companion.CompanionUnitary`). -/
def CompanionUnitary : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ u v : ℝ → ℝ, IsWindow y u → IsWindow y v →
    IsWindow y (RH.NaturalHodge.heckeW p v) → poleMoment u = 0 → poleMoment v = 0 → 0 ≤ CompanionQ y p u v

/-- The Ramanujan bound for the Weil metric (copy of `Companion.RamanujanBound`). -/
def RamanujanBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW p v) →
    poleMoment v = 0 → weilForm y (RH.NaturalHodge.heckeW p v) ≤ 4 * p * weilForm y v

/-- Minkowski for `√W` on photon-free windows (copy of `Companion.WeilTriangle`). -/
def WeilTriangle : Prop :=
  ∀ y : ℝ, 1 < y → ∀ a b : ℝ → ℝ, IsWindow y a → IsWindow y b → poleMoment a = 0 → poleMoment b = 0 →
    Real.sqrt (weilForm y (a - b)) ≤ Real.sqrt (weilForm y a) + Real.sqrt (weilForm y b)

/-- Cauchy–Schwarz from a non-negative real quadratic `X + t s + t² Y`. -/
theorem cs_of_quad {X Y s : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : ∀ t : ℝ, 0 ≤ X + t * s + t ^ 2 * Y) :
    -s ≤ 2 * Real.sqrt X * Real.sqrt Y := by
  by_contra hneg
  have hneg := not_le.mp hneg
  have hs : s < 0 := by
    have : 0 ≤ 2 * Real.sqrt X * Real.sqrt Y := by positivity
    linarith
  have hs0 : s ≠ 0 := hs.ne
  rcases hY.eq_or_lt with hY0 | hYpos
  · have h1 := h ((X + 1) / (-s))
    rw [← hY0] at h1
    have e : (X + 1) / (-s) * s = -(X + 1) := by field_simp
    nlinarith [h1, e]
  · rcases hX.eq_or_lt with hX0 | hXpos
    · have h1 := h (-s / (2 * Y))
      rw [← hX0] at h1
      have e : 0 < s ^ 2 / (4 * Y) := by positivity
      have e2 : (-s / (2 * Y)) * s + (-s / (2 * Y)) ^ 2 * Y = -(s ^ 2 / (4 * Y)) := by
        field_simp; ring
      nlinarith [h1, e, e2]
    · have ha2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
      have hb2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
      have hapos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
      have hbpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
      have h1 := h (Real.sqrt X / Real.sqrt Y)
      have e1 : (Real.sqrt X / Real.sqrt Y) ^ 2 * Y = X := by
        rw [div_pow, ha2, hb2]; field_simp
      rw [e1] at h1
      have h2 : 0 ≤ (X + Real.sqrt X / Real.sqrt Y * s + X) * Real.sqrt Y := mul_nonneg h1 hbpos.le
      have h3 : (X + Real.sqrt X / Real.sqrt Y * s + X) * Real.sqrt Y = 2 * X * Real.sqrt Y + Real.sqrt X * s := by
        field_simp
        ring
      rw [h3] at h2
      have key : Real.sqrt X * (2 * Real.sqrt X * Real.sqrt Y + s) < 0 :=
        mul_neg_of_pos_of_neg hapos (by linarith)
      nlinarith [ha2, key, h2]

/-- **`WeilTriangle` from photon-free positivity.** The polar form of `W` on windows (sealed `weilForm_combo_all`:
`W(Σ vᵢφᵢ) = vᵀA₀v + 2(c·v)²`, unconditional) turns photon-free positivity into a positive semidefinite quadratic form on
the photon-free windows of a level, and Cauchy–Schwarz gives Minkowski. This removes the `ArchIntegrable` blocker recorded
in `companion/NOTES.md` §3 item 1. -/
theorem weilTriangle_of_pf (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity) : WeilTriangle := by
  intro y hy a b ha hb haM hbM
  set φ : Fin 2 → ℝ → ℝ := ![a, b] with hφdef
  have hφ : ∀ i, IsWindow y (φ i) := by
    intro i; fin_cases i
    · exact ha
    · exact hb
  set G := RH.ConnectWeil.gram y φ with hG
  -- W of a combination, in terms of G
  have hquad : ∀ v0 v1 : ℝ, weilForm y (fun w => v0 * a w + v1 * b w) =
      v0 ^ 2 * G 0 0 + v0 * v1 * (G 0 1 + G 1 0) + v1 ^ 2 * G 1 1 := by
    intro v0 v1
    have h := RH.ConnectWeil.weilForm_combo_all hφ y ![v0, v1]
    have e : RH.ConnectWeil.combo φ ![v0, v1] = fun w => v0 * a w + v1 * b w := by
      funext w; simp [RH.ConnectWeil.combo, Fin.sum_univ_two, hφdef]
    have hp : RH.ConnectWeil.poleVec φ = 0 := by
      funext i; fin_cases i
      · simpa [RH.ConnectWeil.poleVec, hφdef] using haM
      · simpa [RH.ConnectWeil.poleVec, hφdef] using hbM
    rw [e] at h
    rw [h, hp]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hpos : ∀ v0 v1 : ℝ, 0 ≤ weilForm y (fun w => v0 * a w + v1 * b w) := by
    intro v0 v1
    have hw : IsWindow y (RH.ConnectWeil.combo φ ![v0, v1]) := RH.ConnectWeil.isWindow_combo hφ _
    have hm : poleMoment (RH.ConnectWeil.combo φ ![v0, v1]) = 0 := by
      rw [RH.ConnectWeil.poleMoment_combo' hφ]
      have hp : RH.ConnectWeil.poleVec φ = 0 := by
        funext i; fin_cases i
        · simpa [RH.ConnectWeil.poleVec, hφdef] using haM
        · simpa [RH.ConnectWeil.poleVec, hφdef] using hbM
      rw [hp]; simp
    have e : RH.ConnectWeil.combo φ ![v0, v1] = fun w => v0 * a w + v1 * b w := by
      funext w; simp [RH.ConnectWeil.combo, Fin.sum_univ_two, hφdef]
    rw [e] at hw hm
    exact hPF y hy _ hw hm
  have hWa : weilForm y a = G 0 0 := by
    have := hquad 1 0
    have e : (fun w => 1 * a w + 0 * b w) = a := by funext w; simp
    rw [e] at this; simpa using this
  have hWb : weilForm y b = G 1 1 := by
    have := hquad 0 1
    have e : (fun w => 0 * a w + 1 * b w) = b := by funext w; simp
    rw [e] at this; simpa using this
  have hWab : weilForm y (a - b) = G 0 0 - (G 0 1 + G 1 0) + G 1 1 := by
    have := hquad 1 (-1)
    have e : (fun w => 1 * a w + (-1) * b w) = a - b := by funext w; simp [sub_eq_add_neg]
    rw [e] at this; rw [this]; ring
  have hX : 0 ≤ G 0 0 := hWa ▸ hPF y hy a ha haM
  have hY : 0 ≤ G 1 1 := hWb ▸ hPF y hy b hb hbM
  have hq : ∀ t : ℝ, 0 ≤ G 0 0 + t * (G 0 1 + G 1 0) + t ^ 2 * G 1 1 := by
    intro t
    have := hpos 1 t
    rw [hquad 1 t] at this
    nlinarith [this]
  have hcs := cs_of_quad hX hY hq
  rw [hWab, hWa, hWb]
  have hsx := Real.sq_sqrt hX
  have hsy := Real.sq_sqrt hY
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [hsx, hsy, hcs]

/-- **`PFP ∧ RamanujanBound ⇒ CompanionUnitary`**, with the `WeilTriangle` hypothesis of `Companion.companionUnitary_of`
discharged by `weilTriangle_of_pf`. Together with `Companion.companionUnitary_imp_photonFree` and
`Companion.companionUnitary_imp_ramanujan` this is `CompanionUnitary ↔ PFP ∧ RamanujanBound`, unconditionally. -/
theorem companionUnitary_of_pf_ramanujan (hPF : RH.Thesis.PhotonFree.PhotonFreePositivity)
    (hR : RamanujanBound) : CompanionUnitary := by
  intro p hp y hy u v hu hv hTv huM hvM
  have hT := weilTriangle_of_pf hPF
  have hTM : poleMoment (RH.NaturalHodge.heckeW p v) = 0 := by
    rw [RH.NaturalHodge.poleMoment_heckeW p hp.pos hv, hvM, mul_zero]
  set φ : Fin 2 → ℝ → ℝ := ![u, RH.NaturalHodge.heckeW p v] with hφdef
  have hφ : ∀ i, IsWindow y (φ i) := by
    intro i; fin_cases i
    · exact hu
    · exact hTv
  have e : RH.ConnectWeil.combo φ ![1, -1] = u - RH.NaturalHodge.heckeW p v := by
    funext w; simp [RH.ConnectWeil.combo, Fin.sum_univ_two, hφdef, sub_eq_add_neg]
  have hb : IsWindow y (u - RH.NaturalHodge.heckeW p v) := e ▸ RH.ConnectWeil.isWindow_combo hφ _
  have hbM : poleMoment (u - RH.NaturalHodge.heckeW p v) = 0 := by
    rw [← e, RH.ConnectWeil.poleMoment_combo' hφ]
    simp [dotProduct, Fin.sum_univ_two, RH.ConnectWeil.poleVec, hφdef, huM, hTM]
  have ha0 := hPF y hy u hu huM
  have hb0 := hPF y hy _ hb hbM
  have hc0 := hPF y hy _ hTv hTM
  have hRv := hR p hp y hy v hv hTv hvM
  have htri := hT y hy u _ hu hb huM hbM
  rw [sub_sub_cancel] at htri
  unfold CompanionQ
  set a := weilForm y u
  set b := weilForm y (u - RH.NaturalHodge.heckeW p v)
  set c := weilForm y (RH.NaturalHodge.heckeW p v)
  have sa := Real.sq_sqrt ha0
  have sb := Real.sq_sqrt hb0
  have sc := Real.sq_sqrt hc0
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have h1 : Real.sqrt c ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := pow_le_pow_left₀ hsc htri 2
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

end Companion

/-! ## §D. The companion charpoly meets the Ihara closure -/

section Ihara

/-- On a mode with Hecke eigenvalue `a`, the companion `F_p` has characteristic polynomial `X² − aX + p`
(`Companion.Fp_eigen`; `photon_frobenius_charpoly` at `a = p + 1`). If `a² ≤ 4p` every root has modulus `√p`: the
companion divided by `√p` is unitary on that mode. (`ihara_closed_norm` of `thermo_47/Core.lean` and
`ihara_root_on_circle` of `es_tower/EsTower.lean` are this statement with `X = 1/u`.) -/
theorem companion_root_norm_of_le {p a : ℝ} (hp : 0 < p) (ha : a ^ 2 ≤ 4 * p) {X : ℂ}
    (hX : X ^ 2 - (a : ℂ) * X + (p : ℂ) = 0) : ‖X‖ = Real.sqrt p := by
  have hre := congrArg Complex.re hX
  have him := congrArg Complex.im hX
  simp [pow_two] at hre him
  have hn : ‖X‖ ^ 2 = p := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    by_cases hy : X.im = 0
    · rw [hy] at hre ⊢
      have h1 : (2 * X.re - a) ^ 2 = a ^ 2 - 4 * p := by nlinarith [hre]
      have h2 : (2 * X.re - a) ^ 2 = 0 := le_antisymm (by linarith [h1]) (sq_nonneg _)
      have h3 : 2 * X.re - a = 0 := by simpa using h2
      have h4 : X.re = a / 2 := by linarith
      have h5 : a ^ 2 = 4 * p := by nlinarith [h1, h2]
      rw [h4]; nlinarith [h5]
    · have h1 : 2 * X.re - a = 0 := by
        have : X.im * (2 * X.re - a) = 0 := by nlinarith [him]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hy
        · exact h
      have h4 : X.re = a / 2 := by linarith
      rw [h4] at hre ⊢
      nlinarith [hre]
  rw [← hn]
  exact (Real.sqrt_sq (norm_nonneg X)).symm

/-- Conversely a root of modulus `√p` forces `a² ≤ 4p` (Ramanujan window). -/
theorem le_of_companion_root_norm {p a : ℝ} (hp : 0 < p) {X : ℂ}
    (hX : X ^ 2 - (a : ℂ) * X + (p : ℂ) = 0) (hn : ‖X‖ = Real.sqrt p) : a ^ 2 ≤ 4 * p := by
  have hre := congrArg Complex.re hX
  have him := congrArg Complex.im hX
  simp [pow_two] at hre him
  have hn2 : X.re * X.re + X.im * X.im = p := by
    have := congrArg (· ^ 2) hn
    rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt hp.le] at this
    exact this
  by_cases hy : X.im = 0
  · rw [hy] at hre hn2
    have hx2 : X.re * X.re = p := by linarith
    have : a * X.re = 2 * p := by nlinarith [hre, hx2]
    have h3 : a ^ 2 * p = 4 * p ^ 2 := by
      have : (a * X.re) ^ 2 = (2 * p) ^ 2 := by rw [this]
      nlinarith [this, hx2]
    have : a ^ 2 = 4 * p := by
      have := mul_right_cancel₀ hp.ne' (show a ^ 2 * p = (4 * p) * p by nlinarith [h3])
      exact this
    linarith
  · have h1 : 2 * X.re - a = 0 := by
      have : X.im * (2 * X.re - a) = 0 := by nlinarith [him]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · exact h
    have h4 : a = 2 * X.re := by linarith
    rw [h4]
    nlinarith [sq_nonneg X.im]

end Ihara

/-! ## §E. The lattice ladder at D = 8 is the leaf -/

section Ladder

open RH.E8Absorption in
/-- The E8 absorption spectrum lies on the lines `Re(s/8) ∈ {1/8, 7/8}` (unit 29). -/
def E8Lines : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 8 → s ≠ 2 →
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 7

/-- `E8Lines ↔ the leaf` (the two sealed halves `e8_lines_of_rh`, `rh_strip_of_e8_lines` glued to the hub). -/
theorem e8Lines_iff_leaf : E8Lines ↔ RH.Hub.Leaf := by
  constructor
  · intro h
    refine RH.Hub.leaf_iff_thesisRH.mpr ?_
    intro ρ hρ
    exact RH.DLadder.rh_strip_of_e8_lines h hρ.1 hρ.2.1 hρ.2.2
  · intro h s h0 h1 h2 hz
    exact RH.DLadder.e8_lines_of_rh (RH.Hub.leaf_iff_mathlibRH.mp h) h0 h1 h2 hz


/-- ConnesRZ's complex positivity (`ConnesRZFrontier.weilPositive_iff_mathlib_RH`, left side). -/
def ConnesPositive : Prop :=
  ∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
    0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re

/-- Three paths in one line: the E8 lines (unit 29) are Connes's Weil positivity (path 10), both being Mathlib's RH. -/
theorem e8Lines_iff_connes : E8Lines ↔ ConnesPositive :=
  (e8Lines_iff_leaf.trans RH.Hub.leaf_iff_mathlibRH).trans
    RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH.symm

/-- A cascade bridge puts the E8 spectrum on its lines. -/
theorem cascade_imp_e8Lines (C : RH.CascadeBridge.CascadeBridge) : E8Lines :=
  e8Lines_iff_leaf.mpr (cascade_imp_leaf C)

end Ladder


/-! ## §F. Riemann–Roch × Companion: the Euler characteristic is the Lefschetz trace -/

section Euler

/-- The non-prime part of the Weil form (copy of `Companion.archPart`). -/
noncomputable def archPart (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

/-- With `h⁰ = h² = M₀²` and `h¹ = W` (`riemannroch/RiemannRoch.lean`: `chiW = h0W − h1W + h2W = 2M₀² − W`), and
`Companion.weilForm_eq_arch_sub_lefschetz : W = archPart − ⟨g, 𝓟 g⟩` (hypothesis `hL`, proved in `Companion.lean`), the Euler
characteristic of a window is the Lefschetz trace of the companion Frobenii minus the Gamma-factor integral:
`χ(g) = ⟨g, 𝓟_x g⟩ − (1/π)∫₀^∞ ĝ² k`. -/
theorem euler_eq_lefschetz_sub_arch {x : ℝ} {g : ℝ → ℝ} {L : ℝ} (hL : weilForm x g = archPart g - L) :
    2 * poleMoment g ^ 2 - weilForm x g
      = L - (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  rw [hL]; unfold archPart; ring

end Euler

end RH.Plans.Stitches
