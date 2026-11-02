-- VENDORED from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model): the module laid out at Gate A as Plans.Nov02.NaturalHodge, minus the
-- declarations frozen in ['Def_RH_NaturalHodge'], namespaces {'RH.Plans.WeilCS': 'RH.WeilCS', 'RH.Plans.E8Hodge': 'RH.E8Hodge', 'RH.Plans.HodgeRealisation': 'RH.HodgeRealisation', 'RH.Plans.NaturalHodge': 'RH.NaturalHodge', 'RH.Plans.E8Absorption': 'RH.E8Absorption', 'RH.Plans.DLadder': 'RH.DLadder', 'RH.Plans.CascadeBridge': 'RH.CascadeBridge', 'RH.Plans.Hum167': 'RH.Hum167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit29. Do not edit; regenerate.
import Vendor.Nov02.CastelnuovoSeveri
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Definitions.Def_RH_WeilParity_Sectors
import Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_RicciBrandt167_M167R_quad_lower
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_WeilCS

/-!
# The natural Hodge realisation (2026-11-02)
Tom: "what about ... the natural hodge" (after `HodgeRealisation.lean`: the abstract realisation exists exactly when RH
holds, so the content has to come from NATURALITY). Intake file, not built with `lake`; checked with the lean-lsp tools only.
Mathlib plus the sealed hub, `WeilParity` sector definitions, and the level-167 Brandt nodes; nothing admitted, no native
evaluation (`decide +kernel` certificates only).

## What is proved

**1. Windows (centred log chart).** `frickeW g = g(-w)`; `frickeW_eq_of_isWindow_vendored` (windows are Fricke-fixed: every window is
even, so every window lies in the `+1` Neumann sector), `isWindow_frickeW`; `frickeW_dilW` (`R U_x = U_{-x} R`) and
`frickeW_dilW_add` (the symmetrised dilation commutes with `R`), the log-chart images of `BKBoundary.fricke_dilate` and
`fricke_cosh_dilate`, proved from scratch. `heckeW p g = sqrt p (g(w+log p) + g(w-log p))` (= `sqrt p (U_{log p} + U_{-log p})`):
`frickeW_heckeW` (commutes with Fricke), `isWindow_heckeW_vendored` (window of level `y` once `log x/2 + log p <= log y/2`),
`poleMoment_heckeW_vendored` (**the photon eigenvalue is `p + 1 = sigma_1(p)`**, so the Ward convention of the sealed
`BrandtTower.photon_eigen` is forced by the normalisation `sqrt p`), `isWindow_mono`; the Gaussian family is Fricke-even and
`U_x`, `U_{-x}` are swapped by Fricke (`frickeW_dilW_gaussW`, `frickeW_heckeW_gaussW`).

**2. The structures.** `HodgeCore` / `HodgeRealisation` (the fields of `HodgeRealisation.lean`), `NatData C` (Fricke `F`
involutive `B`-isometry fixing `H` with `U (R g) = F (U g)`; Hecke `T x p` `B`-self-adjoint, commuting with `F`, with
`T H = (p+1) H`, intertwining `U` with `heckeW`; scaling maps `iota x y` functorial and compatible with `B, H, U, F, T`),
`NaturalHodgeRealisation extends HodgeRealisation` (with `nat : NatData`), and `EvenNaturalRealisation` (same data, the Hodge
hypothesis only on the `F`-fixed sector). `rh_of_hodgeRealisation_vendored`, `rh_of_natural_vendored`, **`rh_of_natural_even_vendored`**,
`naturalOfEvenOdd`, `natural_iff_even_odd_vendored`.

**3. What naturality forces** (all in `NatData`): `F_U_fix` (`U g` is `F`-fixed for photon-free windows), `F_orth_iff`,
`B_even_odd` / `B_odd_even` (the two eigenspaces are `B`-orthogonal), `B_split` (`B v v = B v+ v+ + B v- v-`, the cross
terms vanish by the Fricke isometry), `hodgeHyp_iff_split_vendored` (**`HodgeHyp` on `N x` iff `HodgeHyp` on the even eigenspace and
`B <= 0` on the odd one**), `T_orth`, `T_even`, `T_odd`, `B_U_heckeW_vendored` (the prime translation is Weil-self-adjoint on windows),
`weilForm_level_vendored` (the Weil form of a window is the same at every level `y >= x`), `hodge_descends_vendored` (the Hodge hypothesis at
level `y` implies it at every lower level).

**4. The odd (Dirichlet) half.** `oddTests` (a `Submodule`), `OddLinearRealisation`, `OddPolarisation`, `oddLinear_iff_vendored`
(**a linear odd realisation exists iff `OddSectorPositive` and the odd Weil form is polarisable**), `oddDiag_iff_vendored` (the
diagonal, non-linear odd realisation is vacuous: it exists iff `OddSectorPositive`; the real-valued shadow of the sealed
`PencilGaps.oddSectorPositive_iff_exists_eichlerGram`).

**5. The finite place at level 167** (`L167`, `FiniteNaturalModel`, `finite167`): `V = R^15`, `B = J - (3D - BD)` with `D` the
Eichler weights, photon `H = mass` (Eichler masses, sum 83), Fricke `F` = `frob167` (the sealed Atkin-Lehner / Frobenius
involution), Hecke `T = B_2^T`. Proved: `B` symmetric (`BH_symm`), `B H H = 83^2 > 0` (`BH_pos`), **the Hodge hypothesis**
(`BH_hodge`, from the sealed `M167R_quad_lower` via `M_psd`: `M = 3D - BD` is positive semidefinite), `F` involutive
`B`-isometry fixing `H`, `T` `B`-self-adjoint, commuting with `F`, with photon eigenvalue `3 = p + 1` (`T167_selfAdj`,
`T167_F`, `T167_H`, `finite167_photon_eigenvalue_vendored`), and the split: `finite167_odd_neg_vendored`, `finite167_even_hodge_vendored`. The integer
identities (`M` symmetric, `B K = K B^T`, `K mass = 83`, `K` and `B^T` invariant under `frob167`) are `decide +kernel`
certificates on the explicit 15 x 15 matrices, transported by `RingHom.mapMatrix`.

## Straight notes (what this does NOT do)
* **The Fricke field is free on windows.** `IsWindow` demands evenness, so `R g = g`; `F = id` satisfies the Fricke fields
  (`fricke_free`). Windows live entirely in the even (Neumann) sector, and the sealed hub needs only photon-free positivity
  on windows. So the wall is NOT "even and odd": it is the even sector alone (`rh_of_natural_even_vendored`). The odd half is a
  separate Weil-positivity statement on odd test functions; RH (via the hub) does not use it.
* **The odd half is not supplied unconditionally by a sealed theorem.** `OddSectorPositive` follows from Weil positivity
  (`sectors_of_weilPositive`), hence is RH-strength. `PencilGaps.oddSectorPositive_iff_exists_eichlerGram` is an iff with a
  vacuous diagonal Gram hypothesis; `LocalWeil.oddSectorPositive_windows_of_frickeParityGram` is conditional on the untested
  `FrickeParityGram` recipe and concerns the window form of `L(eta)` for a strip target, not of zeta. The exact bridge
  is `oddLinear_iff_vendored`: positivity (RH-strength) plus bilinearity of `g,h -> W(g * h~)` on odd tests (needs the classical
  `ArchIntegrable` of `g * h~` for two test functions; only the diagonal version `conv g g` is a hypothesis in the sealed
  nodes).
* **`rh_of_natural_even_vendored` takes a realisation as hypothesis.** The even-sector natural realisation is the open wall. Whether
  the abstract realisation of `HodgeRealisation.lean` (`N x = PF x + R`) can be made natural is NOT shown: it would need
  `heckeW` to be Weil-self-adjoint at the truncated form and the scaling maps to match; `B_U_heckeW_vendored` and `weilForm_level_vendored` show
  those are consequences of naturality, not that they hold. So `NaturalHodgeRealisation` is a strengthening whose
  inhabitation is not claimed equivalent to RH. The extra fields are constraints a candidate must pass.
* **The finite model is not an instance of `NaturalHodgeRealisation`.** It has no windows and no `U`; it is the single-level
  `FiniteNaturalModel` carrying the same Hodge/Fricke/Hecke fields. The link `U` from archimedean windows into the level-167
  model is exactly what no sealed node supplies (the thesis's Identification I). At the finite place the Hecke operator is
  only `T_2`, and the Fricke operator is the permutation `frob167`; the sealed
  `CMPoints.fricke_pairing_eq_zero` / `fricke_mass_eq_half` are about the cubic character on `ZMod 3` (not the 15-dimensional
  Brandt module), and `Ricci_CMOrders` / `FLTAtkinLehner` are statements on quaternion orders and Hecke incidence: none was
  needed for this instance, and none is used.
* The even half of the Hodge hypothesis at the finite place holds, so at one finite level BOTH halves are proved; at the
  archimedean place the even half is the open wall. `LevyEnergy.weilForm_eq_ground_state` (`W = 2 M0^2 + E + C_x +
  (k(0) - 2 S_x)||g||^2`) was not used: it is not needed for any statement here.
-/

namespace RH.NaturalHodge
open RH.WeilCS

open RH.Thesis MeasureTheory

/-! ## 1. Fricke, dilation and the Hecke operator on windows (centred log chart) -/

section Windows




/-- The Fricke reflection is an involution. -/
theorem frickeW_frickeW (g : ℝ → ℝ) : frickeW (frickeW g) = g := by
  funext w; simp [frickeW]

/-- **Windows are Fricke-fixed.** A window is an even function of `w`, so `R g = g`: every window lies in the `+1`
(Neumann, even) sector. This is the whole content of "the Fricke field is free on windows". -/
theorem frickeW_eq_of_isWindow_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : frickeW g = g := by
  funext w; exact hg.even w

/-- The Fricke reflection preserves `IsWindow x` (it fixes every window). -/
theorem isWindow_frickeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow x (frickeW g) := by
  rw [frickeW_eq_of_isWindow_vendored hg]; exact hg

/-- The pole moment is Fricke-invariant on windows. -/
theorem poleMoment_frickeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : poleMoment (frickeW g) = poleMoment g := by
  rw [frickeW_eq_of_isWindow_vendored hg]

/-- Windows of level `x` are windows of every level `y ≥ x`. -/
theorem isWindow_mono {x y : ℝ} {g : ℝ → ℝ} (hx : 0 < x) (hxy : x ≤ y) (hg : IsWindow x g) : IsWindow y g where
  smooth := hg.smooth
  even := hg.even
  support := fun w hw => hg.support w (lt_of_le_of_lt (by have := Real.log_le_log hx hxy; linarith) hw)

/-- The dilation `U_x` in the log chart: `phi_{U_x f}(v) = phi_f(v + x)`. -/
def dilW (x : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (w + x)

/-- **`R U_x = U_{-x} R`** in the log chart (the image of `BKBoundary.fricke_dilate`, proved here from scratch). -/
theorem frickeW_dilW (x : ℝ) (g : ℝ → ℝ) : frickeW (dilW x g) = dilW (-x) (frickeW g) := by
  funext w; simp only [frickeW, dilW]; congr 1; ring

/-- **The symmetrised dilation commutes with Fricke** (image of `BKBoundary.fricke_cosh_dilate`): the sector-preserving
operators are the even functions of the dilation generator. -/
theorem frickeW_dilW_add (x : ℝ) (g : ℝ → ℝ) :
    frickeW (fun w => dilW x g w + dilW (-x) g w) = fun w => dilW x (frickeW g) w + dilW (-x) (frickeW g) w := by
  funext w; simp only [frickeW, dilW]
  rw [show -w + x = -(w + -x) by ring, show -w + -x = -(w + x) by ring, add_comm]




/-- `heckeW` is `sqrt p` times the symmetrised dilation by `log p`. -/
theorem heckeW_eq_dilW (p : ℕ) (g : ℝ → ℝ) :
    heckeW p g = fun w => Real.sqrt p * (dilW (Real.log p) g w + dilW (-Real.log p) g w) := by
  funext w; simp [heckeW, dilW, sub_eq_add_neg]

/-- **The Hecke operator commutes with Fricke** (for every function). -/
theorem frickeW_heckeW (p : ℕ) (g : ℝ → ℝ) : frickeW (heckeW p g) = heckeW p (frickeW g) := by
  funext w
  simp only [frickeW, heckeW]
  rw [show -w + Real.log p = -(w - Real.log p) by ring, show -w - Real.log p = -(w + Real.log p) by ring, add_comm]

/-- The Hecke operator maps windows of level `x` to windows of any level `y` with `log x/2 + log p <= log y/2`
(the support grows by `log p`). -/
theorem isWindow_heckeW_vendored {x y : ℝ} {g : ℝ → ℝ} (p : ℕ) (hg : IsWindow x g)
    (hy : Real.log x / 2 + Real.log p ≤ Real.log y / 2) : IsWindow y (heckeW p g) where
  smooth := by
    unfold heckeW
    exact contDiff_const.mul
      ((hg.smooth.comp (contDiff_id.add contDiff_const)).add (hg.smooth.comp (contDiff_id.sub contDiff_const)))
  even := by
    intro w
    unfold heckeW
    have h1 : g (-w + Real.log p) = g (w - Real.log p) := by
      rw [← hg.even (-w + Real.log p)]; congr 1; ring
    have h2 : g (-w - Real.log p) = g (w + Real.log p) := by
      rw [← hg.even (-w - Real.log p)]; congr 1; ring
    rw [h1, h2, add_comm]
  support := by
    intro w hw
    unfold heckeW
    have hc : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    rcases lt_abs.mp hw with h | h
    · rw [hg.support (w + Real.log p) (lt_abs.mpr (Or.inl (by linarith))),
        hg.support (w - Real.log p) (lt_abs.mpr (Or.inl (by linarith)))]
      simp
    · rw [hg.support (w + Real.log p) (lt_abs.mpr (Or.inr (by linarith))),
        hg.support (w - Real.log p) (lt_abs.mpr (Or.inr (by linarith)))]
      simp

/-- The pole integrand `g w * exp (-w/2)` of a window is integrable (continuous, compact support). -/
theorem integrable_poleIntegrand {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun w => g w * Real.exp (-w / 2)) := by
  have hc : Continuous (fun w => g w * Real.exp (-w / 2)) :=
    (hg.smooth.continuous).mul (Real.continuous_exp.comp (by fun_prop))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  have : Real.log x / 2 < |w| := by
    by_contra h
    exact hw (abs_le.mp (not_lt.mp h))
  simp [hg.support w this]

/-- **The photon eigenvalue of the Hecke operator is `p + 1 = sigma_1(p)`** (the Ward convention: the sealed
`BrandtTower.photon_eigen` gives `T n *ᵥ photon = sigma_1(n) • photon`). On a window, the pole moment `M_0` is multiplied by
`p + 1`. In particular `heckeW` preserves photon-free windows. -/
theorem poleMoment_heckeW_vendored {x : ℝ} {g : ℝ → ℝ} (p : ℕ) (hp : 0 < p) (hg : IsWindow x g) :
    poleMoment (heckeW p g) = ((p : ℝ) + 1) * poleMoment g := by
  have hI := integrable_poleIntegrand hg
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set c := Real.log p with hc
  have hs : Real.exp (c / 2) = Real.sqrt p := by
    rw [Real.exp_half, hc, Real.exp_log hp']
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp'.le
  set f0 : ℝ → ℝ := fun u => g u * Real.exp (-u / 2) with hf0
  have e1 : ∀ w, Real.sqrt p * g (w + c) * Real.exp (-w / 2) = (Real.sqrt p * Real.sqrt p) * f0 (w + c) := by
    intro w
    have h1 : Real.exp (-w / 2) = Real.exp (-(w + c) / 2) * Real.exp (c / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hf0]
    rw [h1, hs]; ring
  have e2 : ∀ w, Real.sqrt p * g (w - c) * Real.exp (-w / 2) = f0 (w - c) := by
    intro w
    have h1 : Real.exp (-w / 2) = Real.exp (-(w - c) / 2) * Real.exp (-(c / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(c / 2)) = (Real.sqrt p)⁻¹ := by rw [Real.exp_neg, hs]
    simp only [hf0]
    rw [h1, h2]; field_simp
  have hsplit : (fun w => heckeW p g w * Real.exp (-w / 2)) =
      fun w => (Real.sqrt p * Real.sqrt p) * f0 (w + c) + f0 (w - c) := by
    funext w
    simp only [heckeW]
    rw [← hc, ← e1 w, ← e2 w]; ring
  unfold poleMoment
  rw [hsplit, integral_add ((hI.comp_add_right c).const_mul _) (hI.comp_sub_right c),
    integral_const_mul, integral_add_right_eq_self f0 c, integral_sub_right_eq_self f0 c, hss]
  ring

/-- `heckeW` preserves the photon-free windows' pole condition. -/
theorem poleMoment_heckeW_eq_zero {x : ℝ} {g : ℝ → ℝ} (p : ℕ) (hp : 0 < p) (hg : IsWindow x g)
    (hM : poleMoment g = 0) : poleMoment (heckeW p g) = 0 := by
  rw [poleMoment_heckeW_vendored p hp hg, hM, mul_zero]

/-! ### The Gaussian family in the throat -/

/-- The Gaussian family (the throat's test functions in the log chart). -/
noncomputable def gaussW (a : ℝ) : ℝ → ℝ := fun w => Real.exp (-(a * w ^ 2))

/-- Gaussians are Fricke-fixed (even sector). -/
theorem frickeW_gaussW (a : ℝ) : frickeW (gaussW a) = gaussW a := by
  funext w; simp [frickeW, gaussW]

/-- **Dilation and Fricke act consistently on the Gaussian family**: the dilated Gaussian `U_x phi` is sent by Fricke to
`U_{-x} phi`, and the symmetrised (Hecke) combination `U_x + U_{-x}` fixes every Gaussian: it is Fricke-even, as it must
be for an operator commuting with the reflection. -/
theorem frickeW_dilW_gaussW (x a : ℝ) : frickeW (dilW x (gaussW a)) = dilW (-x) (gaussW a) := by
  rw [frickeW_dilW, frickeW_gaussW]

/-- The Hecke image of a Gaussian is Fricke-even. -/
theorem frickeW_heckeW_gaussW (p : ℕ) (a : ℝ) : frickeW (heckeW p (gaussW a)) = heckeW p (gaussW a) := by
  rw [frickeW_heckeW, frickeW_gaussW]

end Windows

/-! ## 2. The structures -/

section Structures

variable {V : Type*} [AddCommGroup V] [Module ℝ V]


end Structures




attribute [instance] HodgeCore.acg HodgeCore.mod




/-- **A Hodge realisation gives Mathlib's `RiemannHypothesis`** (as in `HodgeRealisation.lean`, through the sealed hub). -/
theorem rh_of_hodgeRealisation_vendored (R : HodgeRealisation) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  rw [R.weil_eq x hx g hg hM]
  have := R.hodge x hx (R.U x g) (R.orth x hx g hg hM)
  linarith










/-! ## 3. What naturality forces -/

namespace NatData

variable {C : HodgeCore} (n : NatData C)

include n

/-- **Windows are in the Fricke-even sector.** `F (U g) = U g` for a photon-free window (as `R g = g`). -/
theorem F_U_fix {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    n.F x (C.U x g) = C.U x g := by
  have := n.F_U x hx g hg hM
  rw [frickeW_eq_of_isWindow_vendored hg] at this
  exact this.symm

/-- `F` preserves `H^perp`. -/
theorem F_orth_iff {x : ℝ} (hx : 1 < x) (a : C.N x) : C.B x (n.F x a) (C.H x) = 0 ↔ C.B x a (C.H x) = 0 := by
  have h := n.F_isom x hx a (C.H x)
  rw [n.F_H x hx] at h
  constructor
  · intro h0; rw [← h]; exact h0
  · intro h0; rw [h]; exact h0

/-- **Even and odd are `B`-orthogonal**: `F a = a`, `F b = -b` gives `B a b = 0`. -/
theorem B_even_odd {x : ℝ} (hx : 1 < x) {a b : C.N x} (ha : n.F x a = a) (hb : n.F x b = -b) : C.B x a b = 0 := by
  have h := n.F_isom x hx a b
  rw [ha, hb, map_neg] at h
  linarith

/-- And the other way round: `F a = -a`, `F b = b` gives `B a b = 0`. -/
theorem B_odd_even {x : ℝ} (hx : 1 < x) {a b : C.N x} (ha : n.F x a = -a) (hb : n.F x b = b) : C.B x a b = 0 := by
  have h := n.F_isom x hx a b
  rw [ha, hb, map_neg, LinearMap.neg_apply] at h
  linarith

/-- The even part `(v + F v)/2`. -/
noncomputable def evenPart (x : ℝ) (v : C.N x) : C.N x := (1 / 2 : ℝ) • (v + n.F x v)

/-- The odd part `(v - F v)/2`. -/
noncomputable def oddPart (x : ℝ) (v : C.N x) : C.N x := (1 / 2 : ℝ) • (v - n.F x v)

theorem evenPart_fix (x : ℝ) (v : C.N x) : n.F x (n.evenPart x v) = n.evenPart x v := by
  simp only [evenPart, map_smul, map_add, n.F_invol, add_comm]

theorem oddPart_neg (x : ℝ) (v : C.N x) : n.F x (n.oddPart x v) = -n.oddPart x v := by
  simp only [oddPart, map_smul, map_sub, n.F_invol, ← smul_neg, neg_sub]

theorem even_add_odd (x : ℝ) (v : C.N x) : n.evenPart x v + n.oddPart x v = v := by
  simp only [evenPart, oddPart, ← smul_add]
  rw [show v + n.F x v + (v - n.F x v) = (2 : ℝ) • v by rw [two_smul]; abel, smul_smul]
  norm_num

/-- **The Weil/Hodge form splits as even plus odd**: `B v v = B v₊ v₊ + B v₋ v₋` (the cross terms vanish by the Fricke
isometry). -/
theorem B_split {x : ℝ} (hx : 1 < x) (v : C.N x) :
    C.B x v v = C.B x (n.evenPart x v) (n.evenPart x v) + C.B x (n.oddPart x v) (n.oddPart x v) := by
  have e := n.evenPart_fix x v
  have o := n.oddPart_neg x v
  have h1 := n.B_even_odd hx e o
  have h2 := n.B_odd_even hx o e
  conv_lhs => rw [← n.even_add_odd x v]
  simp only [map_add, LinearMap.add_apply, h1, h2]
  ring

/-- **Hodge hypothesis splits along Fricke.** `HodgeHyp (B x) (H x)` holds iff it holds on the even eigenspace and `B` is
negative semidefinite on the odd eigenspace. A natural realisation is an EVEN (Neumann, containing the photon) half and an
ODD (Dirichlet) half. -/
theorem hodgeHyp_iff_split_vendored {x : ℝ} (hx : 1 < x) :
    HodgeHyp (C.B x) (C.H x) ↔
      (∀ D, n.F x D = D → C.B x D (C.H x) = 0 → C.B x D D ≤ 0) ∧ (∀ D, n.F x D = -D → C.B x D D ≤ 0) := by
  constructor
  · intro h
    refine ⟨fun D _ hD => h D hD, fun D hD => h D ?_⟩
    have := n.B_odd_even hx hD (n.F_H x hx)
    exact this
  · rintro ⟨hE, hO⟩ D hD
    have e := n.evenPart_fix x D
    have o := n.oddPart_neg x D
    have h0 : C.B x (n.oddPart x D) (C.H x) = 0 := n.B_odd_even hx o (n.F_H x hx)
    have hD' : C.B x (n.evenPart x D) (C.H x) = 0 := by
      have h3 : C.B x (n.evenPart x D + n.oddPart x D) (C.H x) = 0 := by rw [n.even_add_odd x D]; exact hD
      rw [map_add, LinearMap.add_apply, h0, add_zero] at h3
      exact h3
    have := hE _ e hD'
    have := hO _ o
    rw [n.B_split hx D]
    linarith

/-- **Windows only see the even half**: for photon-free windows `U g` is `F`-fixed, so the Hodge hypothesis on the
even eigenspace is all `weil_eq` needs. -/
theorem weil_eq_even {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    n.F x (C.U x g) = C.U x g ∧ C.B x (C.U x g) (C.H x) = 0 ∧ weilForm x g = -(C.B x (C.U x g) (C.U x g)) :=
  ⟨n.F_U_fix hx hg hM, C.orth x hx g hg hM, C.weil_eq x hx g hg hM⟩

/-- **Hecke preserves `H^perp`** (self-adjointness plus the photon eigenvalue). -/
theorem T_orth {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p.Prime) {a : C.N x} (ha : C.B x a (C.H x) = 0) :
    C.B x (n.T x p a) (C.H x) = 0 := by
  rw [n.T_selfAdj x hx p hp, n.T_H x hx p hp, map_smul, ha, smul_zero]

/-- **Hecke preserves the even sector.** -/
theorem T_even {x : ℝ} {p : ℕ} (hp : p.Prime) {a : C.N x} (ha : n.F x a = a) : n.F x (n.T x p a) = n.T x p a := by
  rw [← n.T_F x p hp, ha]

/-- **Hecke preserves the odd sector.** -/
theorem T_odd {x : ℝ} {p : ℕ} (hp : p.Prime) {a : C.N x} (ha : n.F x a = -a) : n.F x (n.T x p a) = -n.T x p a := by
  rw [← n.T_F x p hp, ha, map_neg]

/-- **The Hecke operator is Weil-self-adjoint on windows**: for photon-free windows `g, h` of level `x` whose Hecke images
are again windows of level `x`, `B (U (T_p g)) (U h) = B (U g) (U (T_p h))`. (So the prime translation
`g(w + log p) + g(w - log p)` is self-adjoint for the polarised Weil form: naturality forces this.) -/
theorem B_U_heckeW_vendored {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p.Prime) {g h : ℝ → ℝ} (hg : IsWindow x g)
    (hgM : poleMoment g = 0) (hh : IsWindow x h) (hhM : poleMoment h = 0)
    (hg' : IsWindow x (heckeW p g)) (hh' : IsWindow x (heckeW p h)) :
    C.B x (C.U x (heckeW p g)) (C.U x h) = C.B x (C.U x g) (C.U x (heckeW p h)) := by
  rw [n.T_U x hx p hp g hg hgM hg', n.T_U x hx p hp h hh hhM hh', n.T_selfAdj x hx p hp]

/-- **Weil form is level-independent on windows** (forced by the scaling maps, which are `B`-isometries compatible with
`U`): `weilForm y g = weilForm x g` for a photon-free window `g` of level `x <= y`. -/
theorem weilForm_level_vendored {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) : weilForm y g = weilForm x g := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hgy := isWindow_mono (by linarith) hxy hg
  rw [C.weil_eq y hy g hgy hM, C.weil_eq x hx g hg hM, ← n.ι_U x y hx hxy g hg hM, n.ι_B x y hx hxy]

/-- **Scaling lifts the Hodge hypothesis downwards**: if `HodgeHyp` holds at level `y` then it holds at every `x <= y`
(a `B`-isometry fixing `H` carries `H^perp` into `H^perp`). -/
theorem hodge_descends_vendored {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (h : HodgeHyp (C.B y) (C.H y)) :
    HodgeHyp (C.B x) (C.H x) := by
  intro D hD
  have h1 : C.B y (n.ι x y D) (C.H y) = 0 := by
    rw [← n.ι_H x y hx hxy, n.ι_B x y hx hxy]; exact hD
  have := h _ h1
  rwa [n.ι_B x y hx hxy] at this

end NatData

/-! ## 4. The even-sector theorem -/

/-- **The even-sector natural realisation proves RH.** The Hodge hypothesis needed by the sealed hub is only on `U g` for
photon-free windows `g`; such `U g` is `F`-fixed (`NatData.F_U_fix`) and `B`-orthogonal to `H`, so the even-sector half
suffices. The odd (Dirichlet) half of the Hodge hypothesis is NOT used. -/
theorem rh_of_natural_even_vendored (E : EvenNaturalRealisation) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  rw [E.weil_eq x hx g hg hM]
  have := E.hodgeEven x hx (E.U x g) (E.nat.F_U_fix hx hg hM) (E.orth x hx g hg hM)
  linarith

/-- A natural Hodge realisation restricts to an even-sector one. -/
def NaturalHodgeRealisation.toEven (R : NaturalHodgeRealisation) : EvenNaturalRealisation where
  toHodgeCore := R.toHodgeRealisation.toHodgeCore
  nat := R.nat
  hodgeEven := fun x hx D _ hD => R.hodge x hx D hD

/-- A natural Hodge realisation gives RH (both through the abstract route and through its even half). -/
theorem rh_of_natural_vendored (R : NaturalHodgeRealisation) : _root_.RiemannHypothesis :=
  rh_of_natural_even_vendored R.toEven

/-- **An even-sector realisation plus the odd (Dirichlet) negativity is a full natural Hodge realisation.** -/
def naturalOfEvenOdd (E : EvenNaturalRealisation)
    (hodd : ∀ x : ℝ, 1 < x → ∀ D : E.N x, E.nat.F x D = -D → E.B x D D ≤ 0) : NaturalHodgeRealisation where
  toHodgeRealisation :=
    { toHodgeCore := E.toHodgeCore
      hodge := fun x hx => (E.nat.hodgeHyp_iff_split_vendored hx).mpr ⟨fun D hD hDH => E.hodgeEven x hx D hD hDH, hodd x hx⟩ }
  nat := E.nat

/-- **A natural Hodge realisation is exactly an even one with the odd half.** -/
theorem natural_iff_even_odd_vendored (R : NaturalHodgeRealisation) (x : ℝ) (hx : 1 < x) :
    HodgeHyp (R.B x) (R.H x) ↔
      (∀ D, R.nat.F x D = D → R.B x D (R.H x) = 0 → R.B x D D ≤ 0) ∧ (∀ D, R.nat.F x D = -D → R.B x D D ≤ 0) :=
  R.nat.hodgeHyp_iff_split_vendored hx

/-- **The Fricke naturality alone is free**: any Hodge realisation, with `F = id` and with trivial Hecke/scaling
data supplied by the user, is natural for Fricke. Precisely: `F = id` satisfies the Fricke fields. -/
theorem fricke_free (R : HodgeCore) (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    R.U x (frickeW g) = R.U x g := by
  rw [frickeW_eq_of_isWindow_vendored hg]

/-! ## 5. The odd (Dirichlet) half: what the sealed results give, and the exact bridge -/

section Odd

open RH.WeilParity







attribute [instance] OddLinearRealisation.acg OddLinearRealisation.mod




/-- **Odd-sector positivity from an odd realisation.** -/
theorem oddSectorPositive_of_oddLinear (O : OddLinearRealisation) : OddSectorPositive := by
  intro g hg hodd
  have := O.weil_eq ⟨g, hg, hodd⟩
  have h2 := O.neg (O.U ⟨g, hg, hodd⟩)
  simp only at this
  linarith

/-- An odd realisation polarises the odd Weil form. -/
theorem oddPolarisation_of_oddLinear (O : OddLinearRealisation) : OddPolarisation :=
  ⟨-(O.B.compl₁₂ O.U O.U), fun g => by simp [O.weil_eq g]⟩

/-- **The bridge, exactly.** A linear odd-sector realisation exists iff the odd sector is Weil-positive AND the odd Weil
form is polarisable. `OddSectorPositive` is RH-strength (it follows from Weil positivity,
`WeilParity.sectors_of_weilPositive`) and is NOT sealed unconditionally; the sealed
`PencilGaps.oddSectorPositive_iff_exists_eichlerGram` shows the diagonal Eichler-Gram form of it is vacuous, and
`LocalWeil.oddSectorPositive_windows_of_frickeParityGram` is conditional on the untested `FrickeParityGram` recipe (and is
about the window form of `L(eta)`, not of zeta). So the odd half is supplied by RH-strength input, not by a sealed theorem. -/
theorem oddLinear_iff_vendored : Nonempty OddLinearRealisation ↔ OddSectorPositive ∧ OddPolarisation := by
  constructor
  · rintro ⟨O⟩
    exact ⟨oddSectorPositive_of_oddLinear O, oddPolarisation_of_oddLinear O⟩
  · rintro ⟨hpos, P, hP⟩
    refine ⟨{ N := oddTests, B := -P, neg := ?_, U := LinearMap.id, weil_eq := ?_ }⟩
    · intro v
      have := hpos v v.2.1 v.2.2
      have h2 := hP v
      simp only [LinearMap.neg_apply]
      linarith
    · intro g
      simp [hP g]

/-- **The diagonal (non-linear) odd realisation is vacuous**: it exists iff `OddSectorPositive`. (This is the real-valued
shadow of the sealed `oddSectorPositive_iff_exists_eichlerGram`.) So only the linear version carries content, and its extra
input is `OddPolarisation`. -/
theorem oddDiag_iff_vendored : OddSectorPositive ↔ ∃ (B : LinearMap.BilinForm ℝ ℝ) (U : (ℝ → ℝ) → ℝ), (∀ v, B v v ≤ 0) ∧
    ∀ g, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = -(B (U g) (U g)) := by
  constructor
  · intro h
    refine ⟨-LinearMap.mul ℝ ℝ, fun g => Real.sqrt (weil (conv g g)), fun v => by simp [mul_self_nonneg], ?_⟩
    intro g hg hodd
    simp [Real.mul_self_sqrt (h g hg hodd)]
  · rintro ⟨B, U, hneg, hw⟩ g hg hodd
    rw [hw g hg hodd]
    linarith [hneg (U g)]

end Odd

/-! ## 6. The finite-place model at level 167 -/

namespace L167

open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData













-- Kernel-checked integer certificates (`decide`, no native evaluation).




theorem B_row_sum : RH.Thesis.BrandtData.B167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 3 := by decide +kernel






theorem D_frob : ∀ i, eichlerWeights (frob167 i) = eichlerWeights i := by decide







/-! ### Certificates for the Fricke/Hecke fields (integer, kernel-checked) -/










/-! ### The real model -/











































































































end L167










namespace FiniteNaturalModel

variable {V : Type} [AddCommGroup V] [Module ℝ V] {lam : ℝ} (M : FiniteNaturalModel V lam)

/-- Odd classes are `B`-orthogonal to the (even) photon. -/
theorem odd_orth {D : V} (hD : M.F D = -D) : M.B D M.H = 0 := by
  have h := M.F_isom D M.H
  rw [hD, M.F_H, map_neg, LinearMap.neg_apply] at h
  linarith

/-- **The odd (Dirichlet) half of the Hodge hypothesis holds at the finite place**: `B ≤ 0` on the `F = -1` eigenspace. -/
theorem odd_neg {D : V} (hD : M.F D = -D) : M.B D D ≤ 0 :=
  M.hodge D (M.odd_orth hD)

/-- Hecke preserves `H^perp`. -/
theorem T_orth {a : V} (ha : M.B a M.H = 0) : M.B (M.T a) M.H = 0 := by
  rw [M.T_selfAdj, M.T_H, map_smul, ha, smul_zero]

end FiniteNaturalModel

/-- **Level 167, odd sector, explicitly**: every class with `frob167 D = -D` has non-positive Hodge square. -/
theorem finite167_odd_neg_vendored {D : Fin 15 → ℝ} (hD : finite167.F D = -D) : finite167.B D D ≤ 0 :=
  finite167.odd_neg hD

/-- **Level 167, even sector, explicitly**: the photon is `F`-fixed with positive square, and every `F`-fixed class
orthogonal to it has non-positive square. -/
theorem finite167_even_hodge_vendored :
    finite167.F finite167.H = finite167.H ∧ 0 < finite167.B finite167.H finite167.H ∧
      ∀ D, finite167.F D = D → finite167.B D finite167.H = 0 → finite167.B D D ≤ 0 :=
  ⟨finite167.F_H, finite167.pos, fun D _ hD => finite167.hodge D hD⟩

/-- The photon eigenvalue at level 167 is `p + 1 = 3` for `p = 2` (Ward / `sigma_1(2)`). -/
theorem finite167_photon_eigenvalue_vendored : finite167.T finite167.H = ((2 : ℝ) + 1) • finite167.H := by
  rw [finite167.T_H]; norm_num

end RH.NaturalHodge
