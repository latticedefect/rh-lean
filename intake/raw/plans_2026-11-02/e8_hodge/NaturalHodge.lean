import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Definitions.Def_RH_WeilParity_Sectors
import Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_RicciBrandt167_M167R_quad_lower

/-!
# The natural Hodge realisation (2026-11-02)
Tom: "what about ... the natural hodge" (after `HodgeRealisation.lean`: the abstract realisation exists exactly when RH
holds, so the content has to come from NATURALITY). Intake file, not built with `lake`; checked with the lean-lsp tools only.
Mathlib plus the sealed hub, `WeilParity` sector definitions, and the level-167 Brandt nodes; nothing admitted, no native
evaluation (`decide +kernel` certificates only).

## What is proved

**1. Windows (centred log chart).** `frickeW g = g(-w)`; `frickeW_eq_of_isWindow` (windows are Fricke-fixed: every window is
even, so every window lies in the `+1` Neumann sector), `isWindow_frickeW`; `frickeW_dilW` (`R U_x = U_{-x} R`) and
`frickeW_dilW_add` (the symmetrised dilation commutes with `R`), the log-chart images of `BKBoundary.fricke_dilate` and
`fricke_cosh_dilate`, proved from scratch. `heckeW p g = sqrt p (g(w+log p) + g(w-log p))` (= `sqrt p (U_{log p} + U_{-log p})`):
`frickeW_heckeW` (commutes with Fricke), `isWindow_heckeW` (window of level `y` once `log x/2 + log p <= log y/2`),
`poleMoment_heckeW` (**the photon eigenvalue is `p + 1 = sigma_1(p)`**, so the Ward convention of the sealed
`BrandtTower.photon_eigen` is forced by the normalisation `sqrt p`), `isWindow_mono`; the Gaussian family is Fricke-even and
`U_x`, `U_{-x}` are swapped by Fricke (`frickeW_dilW_gaussW`, `frickeW_heckeW_gaussW`).

**2. The structures.** `HodgeCore` / `HodgeRealisation` (the fields of `HodgeRealisation.lean`), `NatData C` (Fricke `F`
involutive `B`-isometry fixing `H` with `U (R g) = F (U g)`; Hecke `T x p` `B`-self-adjoint, commuting with `F`, with
`T H = (p+1) H`, intertwining `U` with `heckeW`; scaling maps `iota x y` functorial and compatible with `B, H, U, F, T`),
`NaturalHodgeRealisation extends HodgeRealisation` (with `nat : NatData`), and `EvenNaturalRealisation` (same data, the Hodge
hypothesis only on the `F`-fixed sector). `rh_of_hodgeRealisation`, `rh_of_natural`, **`rh_of_natural_even`**,
`naturalOfEvenOdd`, `natural_iff_even_odd`.

**3. What naturality forces** (all in `NatData`): `F_U_fix` (`U g` is `F`-fixed for photon-free windows), `F_orth_iff`,
`B_even_odd` / `B_odd_even` (the two eigenspaces are `B`-orthogonal), `B_split` (`B v v = B v+ v+ + B v- v-`, the cross
terms vanish by the Fricke isometry), `hodgeHyp_iff_split` (**`HodgeHyp` on `N x` iff `HodgeHyp` on the even eigenspace and
`B <= 0` on the odd one**), `T_orth`, `T_even`, `T_odd`, `B_U_heckeW` (the prime translation is Weil-self-adjoint on windows),
`weilForm_level` (the Weil form of a window is the same at every level `y >= x`), `hodge_descends` (the Hodge hypothesis at
level `y` implies it at every lower level).

**4. The odd (Dirichlet) half.** `oddTests` (a `Submodule`), `OddLinearRealisation`, `OddPolarisation`, `oddLinear_iff`
(**a linear odd realisation exists iff `OddSectorPositive` and the odd Weil form is polarisable**), `oddDiag_iff` (the
diagonal, non-linear odd realisation is vacuous: it exists iff `OddSectorPositive`; the real-valued shadow of the sealed
`PencilGaps.oddSectorPositive_iff_exists_eichlerGram`).

**5. The finite place at level 167** (`L167`, `FiniteNaturalModel`, `finite167`): `V = R^15`, `B = J - (3D - BD)` with `D` the
Eichler weights, photon `H = mass` (Eichler masses, sum 83), Fricke `F` = `frob167` (the sealed Atkin-Lehner / Frobenius
involution), Hecke `T = B_2^T`. Proved: `B` symmetric (`BH_symm`), `B H H = 83^2 > 0` (`BH_pos`), **the Hodge hypothesis**
(`BH_hodge`, from the sealed `M167R_quad_lower` via `M_psd`: `M = 3D - BD` is positive semidefinite), `F` involutive
`B`-isometry fixing `H`, `T` `B`-self-adjoint, commuting with `F`, with photon eigenvalue `3 = p + 1` (`T167_selfAdj`,
`T167_F`, `T167_H`, `finite167_photon_eigenvalue`), and the split: `finite167_odd_neg`, `finite167_even_hodge`. The integer
identities (`M` symmetric, `B K = K B^T`, `K mass = 83`, `K` and `B^T` invariant under `frob167`) are `decide +kernel`
certificates on the explicit 15 x 15 matrices, transported by `RingHom.mapMatrix`.

## Straight notes (what this does NOT do)
* **The Fricke field is free on windows.** `IsWindow` demands evenness, so `R g = g`; `F = id` satisfies the Fricke fields
  (`fricke_free`). Windows live entirely in the even (Neumann) sector, and the sealed hub needs only photon-free positivity
  on windows. So the wall is NOT "even and odd": it is the even sector alone (`rh_of_natural_even`). The odd half is a
  separate Weil-positivity statement on odd test functions; RH (via the hub) does not use it.
* **The odd half is not supplied unconditionally by a sealed theorem.** `OddSectorPositive` follows from Weil positivity
  (`sectors_of_weilPositive`), hence is RH-strength. `PencilGaps.oddSectorPositive_iff_exists_eichlerGram` is an iff with a
  vacuous diagonal Gram hypothesis; `LocalWeil.oddSectorPositive_windows_of_frickeParityGram` is conditional on the untested
  `FrickeParityGram` recipe and concerns the window form of `L(eta)` for a strip target, not of zeta. The exact bridge
  is `oddLinear_iff`: positivity (RH-strength) plus bilinearity of `g,h -> W(g * h~)` on odd tests (needs the classical
  `ArchIntegrable` of `g * h~` for two test functions; only the diagonal version `conv g g` is a hypothesis in the sealed
  nodes).
* **`rh_of_natural_even` takes a realisation as hypothesis.** The even-sector natural realisation is the open wall. Whether
  the abstract realisation of `HodgeRealisation.lean` (`N x = PF x + R`) can be made natural is NOT shown: it would need
  `heckeW` to be Weil-self-adjoint at the truncated form and the scaling maps to match; `B_U_heckeW` and `weilForm_level` show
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

namespace RH.Plans.NaturalHodge

open RH.Thesis MeasureTheory

/-! ## 1. Fricke, dilation and the Hecke operator on windows (centred log chart) -/

section Windows

/-- The Fricke reflection in the centred log chart: `(R g)(w) = g(-w)` (the image of `u -> 1/u`; the Jacobian weight of
`BKBoundary.fricke` is absorbed by the chart `phi_f(v) = e^{v/2} f(e^v)`). -/
def frickeW (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (-w)

/-- The Fricke reflection is an involution. -/
theorem frickeW_frickeW (g : ℝ → ℝ) : frickeW (frickeW g) = g := by
  funext w; simp [frickeW]

/-- **Windows are Fricke-fixed.** A window is an even function of `w`, so `R g = g`: every window lies in the `+1`
(Neumann, even) sector. This is the whole content of "the Fricke field is free on windows". -/
theorem frickeW_eq_of_isWindow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : frickeW g = g := by
  funext w; exact hg.even w

/-- The Fricke reflection preserves `IsWindow x` (it fixes every window). -/
theorem isWindow_frickeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow x (frickeW g) := by
  rw [frickeW_eq_of_isWindow hg]; exact hg

/-- The pole moment is Fricke-invariant on windows. -/
theorem poleMoment_frickeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : poleMoment (frickeW g) = poleMoment g := by
  rw [frickeW_eq_of_isWindow hg]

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

/-- **The Hecke operator on windows**: `T_p = sqrt p (U_{log p} + U_{-log p})`, i.e. `sqrt p` times the symmetrised prime
translation `g(w + log p) + g(w - log p)` (the sector-preserving operator `2 cosh(log p · A)` of `BKBoundary`). The
normalisation `sqrt p` makes the photon eigenvalue `p + 1 = sigma_1(p)` (`poleMoment_heckeW`). -/
noncomputable def heckeW (p : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun w => Real.sqrt p * (g (w + Real.log p) + g (w - Real.log p))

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
theorem isWindow_heckeW {x y : ℝ} {g : ℝ → ℝ} (p : ℕ) (hg : IsWindow x g)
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
theorem poleMoment_heckeW {x : ℝ} {g : ℝ → ℝ} (p : ℕ) (hp : 0 < p) (hg : IsWindow x g) :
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
  rw [poleMoment_heckeW p hp hg, hM, mul_zero]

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

/-- The Hodge hypothesis for `(B, H)` (copied from `HodgeRealisation.lean`): no class orthogonal to `H` has positive square. -/
def HodgeHyp (B : LinearMap.BilinForm ℝ V) (H : V) : Prop :=
  ∀ D : V, B D H = 0 → B D D ≤ 0

end Structures

/-- The data of a Hodge realisation WITHOUT the Hodge hypothesis (same fields as `HodgeRealisation.lean` minus `hodge`):
a vector space `N x`, a symmetric form `B x`, a class `H x` of positive square (the photon) and a linear `U x` from test
functions with `B (U g) H = 0` and `weilForm x g = -B (U g) (U g)` on photon-free windows. -/
structure HodgeCore where
  N : ℝ → Type
  [acg : ∀ x, AddCommGroup (N x)]
  [mod : ∀ x, Module ℝ (N x)]
  B : ∀ x, LinearMap.BilinForm ℝ (N x)
  H : ∀ x, N x
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] N x
  symm : ∀ x : ℝ, 1 < x → ∀ a b : N x, B x a b = B x b a
  pos : ∀ x : ℝ, 1 < x → 0 < B x (H x) (H x)
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → B x (U x g) (H x) = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(B x (U x g) (U x g))

attribute [instance] HodgeCore.acg HodgeCore.mod

/-- **The (abstract) Hodge realisation** of `HodgeRealisation.lean`: a `HodgeCore` plus the Hodge hypothesis. -/
structure HodgeRealisation extends HodgeCore where
  hodge : ∀ x : ℝ, 1 < x → HodgeHyp (B x) (H x)

/-- **A Hodge realisation gives Mathlib's `RiemannHypothesis`** (as in `HodgeRealisation.lean`, through the sealed hub). -/
theorem rh_of_hodgeRealisation (R : HodgeRealisation) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  rw [R.weil_eq x hx g hg hM]
  have := R.hodge x hx (R.U x g) (R.orth x hx g hg hM)
  linarith

/-- **The naturality data on a Hodge core.**
* *Fricke*: a linear involution `F x` of `N x`, a `B x`-isometry fixing the photon `H x`, with `U x (R g) = F x (U x g)` on
  photon-free windows, `R = frickeW` the log-chart reflection. (Since `R g = g` on windows, this says
  `U x g` is `F`-fixed: `F_U_fix`. The Fricke field is free on windows; `F = id` satisfies it.)
* *Hecke*: for each prime `p` a linear `T x p` on `N x`, `B`-self-adjoint, commuting with `F`, with photon eigenvalue
  `p + 1 = sigma_1(p)` (the sealed `BrandtTower.photon_eigen`), intertwining `U` with `heckeW p` (the symmetrised prime
  translation `sqrt p (U_{log p} + U_{-log p})`) whenever the result is again a window of level `x`.
* *Scaling*: maps `iota x y : N x -> N y` (`1 < x <= y`), functorial, compatible with `B`, `H`, `U` (windows at `x` are
  windows at `y`), `F`, `T`. -/
structure NatData (C : HodgeCore) where
  F : ∀ x, C.N x →ₗ[ℝ] C.N x
  F_invol : ∀ x v, F x (F x v) = v
  F_isom : ∀ x : ℝ, 1 < x → ∀ a b, C.B x (F x a) (F x b) = C.B x a b
  F_H : ∀ x : ℝ, 1 < x → F x (C.H x) = C.H x
  F_U : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → C.U x (frickeW g) = F x (C.U x g)
  T : ∀ x, ℕ → C.N x →ₗ[ℝ] C.N x
  T_selfAdj : ∀ x : ℝ, 1 < x → ∀ p : ℕ, p.Prime → ∀ a b, C.B x (T x p a) b = C.B x a (T x p b)
  T_F : ∀ x : ℝ, ∀ p : ℕ, p.Prime → ∀ a, T x p (F x a) = F x (T x p a)
  T_H : ∀ x : ℝ, 1 < x → ∀ p : ℕ, p.Prime → T x p (C.H x) = ((p : ℝ) + 1) • C.H x
  T_U : ∀ x : ℝ, 1 < x → ∀ p : ℕ, p.Prime → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    IsWindow x (heckeW p g) → C.U x (heckeW p g) = T x p (C.U x g)
  ι : ∀ x y, C.N x →ₗ[ℝ] C.N y
  ι_id : ∀ x v, ι x x v = v
  ι_comp : ∀ x y z : ℝ, 1 < x → x ≤ y → y ≤ z → ∀ v, ι y z (ι x y v) = ι x z v
  ι_B : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ a b, C.B y (ι x y a) (ι x y b) = C.B x a b
  ι_H : ∀ x y : ℝ, 1 < x → x ≤ y → ι x y (C.H x) = C.H y
  ι_U : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ι x y (C.U x g) = C.U y g
  ι_F : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ v, ι x y (F x v) = F y (ι x y v)
  ι_T : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ p : ℕ, p.Prime → ∀ v, ι x y (T x p v) = T y p (ι x y v)

/-- **A natural Hodge realisation**: a Hodge realisation (so RH-strength by `rh_of_hodgeRealisation`) together with
Fricke, Hecke and scaling naturality. -/
structure NaturalHodgeRealisation extends HodgeRealisation where
  nat : NatData toHodgeRealisation.toHodgeCore

/-- **An even-sector natural realisation**: the same data, but the Hodge hypothesis is demanded ONLY on the Fricke-even
(`F D = D`, Neumann, photon-containing) sector. The odd (`F D = -D`, Dirichlet) half is not asked for. -/
structure EvenNaturalRealisation extends HodgeCore where
  nat : NatData toHodgeCore
  hodgeEven : ∀ x : ℝ, 1 < x → ∀ D : N x, nat.F x D = D → B x D (H x) = 0 → B x D D ≤ 0

/-! ## 3. What naturality forces -/

namespace NatData

variable {C : HodgeCore} (n : NatData C)

include n

/-- **Windows are in the Fricke-even sector.** `F (U g) = U g` for a photon-free window (as `R g = g`). -/
theorem F_U_fix {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    n.F x (C.U x g) = C.U x g := by
  have := n.F_U x hx g hg hM
  rw [frickeW_eq_of_isWindow hg] at this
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
theorem hodgeHyp_iff_split {x : ℝ} (hx : 1 < x) :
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
theorem B_U_heckeW {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p.Prime) {g h : ℝ → ℝ} (hg : IsWindow x g)
    (hgM : poleMoment g = 0) (hh : IsWindow x h) (hhM : poleMoment h = 0)
    (hg' : IsWindow x (heckeW p g)) (hh' : IsWindow x (heckeW p h)) :
    C.B x (C.U x (heckeW p g)) (C.U x h) = C.B x (C.U x g) (C.U x (heckeW p h)) := by
  rw [n.T_U x hx p hp g hg hgM hg', n.T_U x hx p hp h hh hhM hh', n.T_selfAdj x hx p hp]

/-- **Weil form is level-independent on windows** (forced by the scaling maps, which are `B`-isometries compatible with
`U`): `weilForm y g = weilForm x g` for a photon-free window `g` of level `x <= y`. -/
theorem weilForm_level {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) : weilForm y g = weilForm x g := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hgy := isWindow_mono (by linarith) hxy hg
  rw [C.weil_eq y hy g hgy hM, C.weil_eq x hx g hg hM, ← n.ι_U x y hx hxy g hg hM, n.ι_B x y hx hxy]

/-- **Scaling lifts the Hodge hypothesis downwards**: if `HodgeHyp` holds at level `y` then it holds at every `x <= y`
(a `B`-isometry fixing `H` carries `H^perp` into `H^perp`). -/
theorem hodge_descends {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (h : HodgeHyp (C.B y) (C.H y)) :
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
theorem rh_of_natural_even (E : EvenNaturalRealisation) : _root_.RiemannHypothesis := by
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
theorem rh_of_natural (R : NaturalHodgeRealisation) : _root_.RiemannHypothesis :=
  rh_of_natural_even R.toEven

/-- **An even-sector realisation plus the odd (Dirichlet) negativity is a full natural Hodge realisation.** -/
def naturalOfEvenOdd (E : EvenNaturalRealisation)
    (hodd : ∀ x : ℝ, 1 < x → ∀ D : E.N x, E.nat.F x D = -D → E.B x D D ≤ 0) : NaturalHodgeRealisation where
  toHodgeRealisation :=
    { toHodgeCore := E.toHodgeCore
      hodge := fun x hx => (E.nat.hodgeHyp_iff_split hx).mpr ⟨fun D hD hDH => E.hodgeEven x hx D hD hDH, hodd x hx⟩ }
  nat := E.nat

/-- **A natural Hodge realisation is exactly an even one with the odd half.** -/
theorem natural_iff_even_odd (R : NaturalHodgeRealisation) (x : ℝ) (hx : 1 < x) :
    HodgeHyp (R.B x) (R.H x) ↔
      (∀ D, R.nat.F x D = D → R.B x D (R.H x) = 0 → R.B x D D ≤ 0) ∧ (∀ D, R.nat.F x D = -D → R.B x D D ≤ 0) :=
  R.nat.hodgeHyp_iff_split hx

/-- **The Fricke naturality alone is free**: any Hodge realisation, with `F = id` and with trivial Hecke/scaling
data supplied by the user, is natural for Fricke. Precisely: `F = id` satisfies the Fricke fields. -/
theorem fricke_free (R : HodgeCore) (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    R.U x (frickeW g) = R.U x g := by
  rw [frickeW_eq_of_isWindow hg]

/-! ## 5. The odd (Dirichlet) half: what the sealed results give, and the exact bridge -/

section Odd

open RH.WeilParity

/-- The odd test functions `C_c^∞(ℝ)`, `g(-u) = -g(u)`: a real vector space (the Fricke-odd, Dirichlet sector). -/
def oddTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsTest g ∧ ∀ u, g (-u) = -g u}
  add_mem' := fun {f g} hf hg =>
    ⟨⟨hf.1.1.add hg.1.1, hf.1.2.add hg.1.2⟩, fun u => by
      show f (-u) + g (-u) = -(f u + g u)
      rw [hf.2 u, hg.2 u]; ring⟩
  zero_mem' := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun u => by simp⟩
  smul_mem' := fun a g hg =>
    ⟨⟨hg.1.1.const_smul a, hg.1.2.smul_left (f := fun _ => a)⟩, fun u => by simp [hg.2 u]⟩

/-- **A linear odd-sector realisation**: the odd half of a natural Hodge realisation, as a vector space `N` with a form
`B` that is negative semidefinite (the odd half of the Hodge hypothesis, `B ≤ 0` on the `F = -1` eigenspace) and a LINEAR
`U` from odd test functions with `weil (g ⋆ g̃) = -B (U g) (U g)`. -/
structure OddLinearRealisation where
  N : Type
  [acg : AddCommGroup N]
  [mod : Module ℝ N]
  B : LinearMap.BilinForm ℝ N
  neg : ∀ v : N, B v v ≤ 0
  U : oddTests →ₗ[ℝ] N
  weil_eq : ∀ g : oddTests, weil (conv g g) = -(B (U g) (U g))

attribute [instance] OddLinearRealisation.acg OddLinearRealisation.mod

/-- **The polarisation datum.** The one analytic input the odd realisation needs beyond positivity: the quadratic form
`g ↦ W(g ⋆ g̃)` on odd test functions is the diagonal of a bilinear form. (It needs the classical archimedean
integrability of `g ⋆ h̃` for two test functions, the pair version of the sealed `harch` hypothesis; nothing sealed gives
bilinearity.) -/
def OddPolarisation : Prop :=
  ∃ P : LinearMap.BilinForm ℝ oddTests, ∀ g : oddTests, weil (conv g g) = P g g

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
theorem oddLinear_iff : Nonempty OddLinearRealisation ↔ OddSectorPositive ∧ OddPolarisation := by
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
theorem oddDiag_iff : OddSectorPositive ↔ ∃ (B : LinearMap.BilinForm ℝ ℝ) (U : (ℝ → ℝ) → ℝ), (∀ v, B v v ≤ 0) ∧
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

/-- Integer form of the Eichler-symmetrised Brandt object `M = 3 D - B D` (`M167R` is its image in `ℝ`). -/
def Mz : Matrix (Fin 15) (Fin 15) ℤ :=
  (3 : ℤ) • RH.Thesis.BrandtData.D167 - RH.Thesis.BrandtData.B167 * RH.Thesis.BrandtData.D167

/-- The all-ones matrix. -/
def Jz : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun _ _ => 1

/-- The Hodge kernel at level 167, integer form: `K = J - M`. -/
def Kz : Matrix (Fin 15) (Fin 15) ℤ := Jz - Mz

/-- Eichler `mass` vector (the photon of the dual picture), `Σ = 83`. -/
def massZ : Fin 15 → ℤ := mass167

-- Kernel-checked integer certificates (`decide`, no native evaluation).
theorem Mz_symm : Mzᵀ = Mz := by decide +kernel
theorem Kz_symm : Kzᵀ = Kz := by decide +kernel
theorem B_row_sum : RH.Thesis.BrandtData.B167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 3 := by decide +kernel
theorem B_K_comm : RH.Thesis.BrandtData.B167 * Kz = Kz * RH.Thesis.BrandtData.B167ᵀ := by decide +kernel
theorem Mz_mass : Mz *ᵥ massZ = 0 := by decide +kernel
theorem Bt_mass : RH.Thesis.BrandtData.B167ᵀ *ᵥ massZ = (3 : ℤ) • massZ := by decide +kernel
theorem D_frob : ∀ i, eichlerWeights (frob167 i) = eichlerWeights i := by decide
theorem frob_invol : ∀ i, frob167 (frob167 i) = i := by decide
theorem mass_frob : ∀ i, mass167 (frob167 i) = mass167 i := by decide
theorem mass_sum : ∑ i, mass167 i = 83 := by decide

/-! ### Certificates for the Fricke/Hecke fields (integer, kernel-checked) -/

theorem Kz_frob : Kz.submatrix frob167 frob167 = Kz := by decide +kernel
theorem Bt_frob : (RH.Thesis.BrandtData.B167ᵀ).submatrix frob167 frob167 = RH.Thesis.BrandtData.B167ᵀ := by
  decide +kernel
theorem Kz_mass : Kz *ᵥ massZ = fun _ => 83 := by decide +kernel
theorem Kz_eq : Kz = Jz - Mz := rfl

/-! ### The real model -/

/-- The cast `ℤ`-matrices `→ ℝ`-matrices, as a ring homomorphism. -/
abbrev φ : Matrix (Fin 15) (Fin 15) ℤ →+* Matrix (Fin 15) (Fin 15) ℝ := (Int.castRingHom ℝ).mapMatrix

/-- The real Hodge kernel at level 167. -/
def Kr : Matrix (Fin 15) (Fin 15) ℝ := φ Kz
/-- The Brandt matrix `B₂(167)` over `ℝ`. -/
def Br : Matrix (Fin 15) (Fin 15) ℝ := φ RH.Thesis.BrandtData.B167
/-- The Eichler mass vector over `ℝ`: the photon `H`. -/
def massR : Fin 15 → ℝ := fun i => (mass167 i : ℝ)

/-- Transfer of an integer `mulVec` identity to `ℝ`. -/
theorem cast_mulVec (A : Matrix (Fin 15) (Fin 15) ℤ) (v w : Fin 15 → ℤ) (v' w' : Fin 15 → ℝ)
    (hv : ∀ i, (v i : ℝ) = v' i) (hw : ∀ i, (w i : ℝ) = w' i) (h : A *ᵥ v = w) : φ A *ᵥ v' = w' := by
  have hv' : v' = fun i => (v i : ℝ) := funext fun i => (hv i).symm
  subst hv'
  funext i
  have := RingHom.map_mulVec (Int.castRingHom ℝ) A v i
  rw [h] at this
  rw [← hw i]
  exact this.symm

theorem M167R_eq : M167R = φ Mz := by
  have h1 : φ RH.Thesis.BrandtData.D167 = D167R := rfl
  have h2 : φ RH.Thesis.BrandtData.B167 = B167R := rfl
  unfold Mz M167R
  rw [map_sub, map_zsmul, map_mul, h1, h2]
  congr 1
  simpa using (Int.cast_smul_eq_zsmul ℝ 3 D167R)

theorem Kr_eq : Kr = Matrix.of (fun _ _ => (1 : ℝ)) - M167R := by
  rw [M167R_eq, Kr, Kz_eq, map_sub]
  congr 1
  ext i j; simp [Jz]

theorem Kr_symm : Krᵀ = Kr := by
  have := congrArg φ Kz_symm
  have h2 : (φ Kz)ᵀ = φ Kzᵀ := Matrix.transpose_map
  unfold Kr; rw [h2]; exact this

theorem M167R_symm : M167Rᵀ = M167R := by
  rw [M167R_eq]
  have := congrArg φ Mz_symm
  have h2 : (φ Mz)ᵀ = φ Mzᵀ := Matrix.transpose_map
  rw [h2]; exact this

theorem M167R_mass : M167R *ᵥ massR = 0 := by
  rw [M167R_eq]
  exact cast_mulVec Mz massZ 0 massR 0 (fun i => rfl) (fun i => by simp) Mz_mass

theorem Kr_mass : Kr *ᵥ massR = fun _ => 83 :=
  cast_mulVec Kz massZ (fun _ => 83) massR _ (fun i => rfl) (fun i => by simp) Kz_mass

theorem Brt_eq : Brᵀ = φ (RH.Thesis.BrandtData.B167ᵀ) := by
  unfold Br; exact Matrix.transpose_map

theorem Br_Kr_comm : Br * Kr = Kr * Brᵀ := by
  have := congrArg φ B_K_comm
  rw [map_mul, map_mul] at this
  rw [Brt_eq]; exact this

theorem Brt_mass : Brᵀ *ᵥ massR = (3 : ℝ) • massR := by
  rw [Brt_eq]
  exact cast_mulVec _ massZ ((3 : ℤ) • massZ) massR _ (fun i => rfl)
    (fun i => by simp [massZ, massR]) Bt_mass

theorem Kr_frob : Kr.submatrix frob167 frob167 = Kr := by
  have := congrArg φ Kz_frob
  have h2 : (φ Kz).submatrix frob167 frob167 = φ (Kz.submatrix frob167 frob167) := Matrix.submatrix_map _ _ _ _
  unfold Kr; rw [h2]; exact this

theorem Brt_frob : (Brᵀ).submatrix frob167 frob167 = Brᵀ := by
  rw [Brt_eq]
  have := congrArg φ Bt_frob
  have h2 : (φ (RH.Thesis.BrandtData.B167ᵀ)).submatrix frob167 frob167
      = φ ((RH.Thesis.BrandtData.B167ᵀ).submatrix frob167 frob167) := Matrix.submatrix_map _ _ _ _
  rw [h2]; exact this

/-- `A *ᵥ (y ∘ σ) = (A *ᵥ y) ∘ σ` for a `σ`-invariant matrix. -/
theorem mulVec_frob (A : Matrix (Fin 15) (Fin 15) ℝ) (h : A.submatrix frob167 frob167 = A) (y : Fin 15 → ℝ) :
    A *ᵥ (fun j => y (frob167 j)) = fun i => (A *ᵥ y) (frob167 i) := by
  funext i
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp frob167 (fun j => A (frob167 i) j * y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun h i) j
  simp only [submatrix_apply] at this
  rw [this]

/-- **The level-167 Hodge form** `B(x, y) = x ⬝ K y` with `K = J - M` (`M = 3D - BD`, `J` = all ones):
`B(x, y) = (Σ x)(Σ y) - x ⬝ M y`. One positive direction (the photon `mass`), `-M` negative semidefinite. -/
noncomputable def BH : LinearMap.BilinForm ℝ (Fin 15 → ℝ) := Matrix.toBilin' Kr

theorem BH_apply (x y : Fin 15 → ℝ) : BH x y = x ⬝ᵥ (Kr *ᵥ y) := by
  simp [BH, Matrix.toBilin'_apply']

theorem BH_apply' (x y : Fin 15 → ℝ) : BH x y = (∑ i, x i) * (∑ i, y i) - x ⬝ᵥ (M167R *ᵥ y) := by
  have hJ : (Matrix.of (fun (_ : Fin 15) (_ : Fin 15) => (1 : ℝ))) *ᵥ y = fun _ => ∑ j, y j := by
    funext i; simp [mulVec, dotProduct]
  rw [BH_apply, Kr_eq, Matrix.sub_mulVec, dotProduct_sub, hJ]
  simp [dotProduct, Finset.sum_mul]

/-- The Fricke / Atkin-Lehner involution at level 167: `x ↦ x ∘ frob167`. -/
noncomputable def F167 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) := LinearMap.funLeft ℝ ℝ frob167

/-- The Hecke operator `T_2` at level 167: `x ↦ B₂ᵀ x`. -/
noncomputable def T167 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) := Matrix.toLin' Brᵀ

theorem F167_apply (x : Fin 15 → ℝ) : F167 x = fun i => x (frob167 i) := rfl

theorem T167_apply (x : Fin 15 → ℝ) : T167 x = Brᵀ *ᵥ x := by simp [T167]

theorem BH_symm (x y : Fin 15 → ℝ) : BH x y = BH y x := by
  rw [BH_apply, BH_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Kr_symm, dotProduct_comm]

theorem sum_massR : ∑ i, massR i = 83 := by
  have := mass_sum
  unfold massR
  exact_mod_cast this

theorem BH_pos : 0 < BH massR massR := by
  rw [BH_apply, Kr_mass]
  simp only [dotProduct]
  rw [← Finset.sum_mul, sum_massR]
  norm_num

theorem BH_mass_right (D : Fin 15 → ℝ) : BH D massR = 83 * ∑ i, D i := by
  rw [BH_apply, Kr_mass]
  simp [dotProduct, ← Finset.sum_mul, mul_comm]

/-- `M = 3D - BD` is positive semidefinite, from the sealed quadratic lower bound on `mass^perp` plus `M · mass = 0`. -/
theorem M_psd (x : Fin 15 → ℝ) : 0 ≤ x ⬝ᵥ (M167R *ᵥ x) := by
  have hm0 : massR ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [massR, mass167] at this
  have hs : 0 < massR ⬝ᵥ massR := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro h
    exact hm0 (dotProduct_self_eq_zero.mp h.symm)
  set a := (massR ⬝ᵥ x) / (massR ⬝ᵥ massR) with ha
  set y := x - a • massR with hy
  have hmy : massR ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, smul_eq_mul, ha]
    field_simp
    ring
  have hx : x = y + a • massR := by rw [hy]; abel
  have h2 : massR ⬝ᵥ (M167R *ᵥ y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, M167R_symm, M167R_mass]; simp
  have hq := RH.Thesis.RicciBrandt167.M167R_quad_lower y hmy
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc : 0 ≤ 3 - 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hyM : 0 ≤ y ⬝ᵥ (M167R *ᵥ y) := le_trans (mul_nonneg hc hyy) hq
  have hmassM : massR ⬝ᵥ (M167R *ᵥ massR) = 0 := by rw [M167R_mass]; simp
  have hyMm : y ⬝ᵥ (M167R *ᵥ massR) = 0 := by rw [M167R_mass]; simp
  rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hyMm, h2, hmassM]
  simpa using hyM

/-- **The finite-place Hodge hypothesis at level 167.** `HodgeHyp (BH, mass)`: any class `B`-orthogonal to the photon has
non-positive square. (From the sealed `M167R_quad_lower`.) -/
theorem BH_hodge (D : Fin 15 → ℝ) (hD : BH D massR = 0) : BH D D ≤ 0 := by
  rw [BH_mass_right] at hD
  have hsum : ∑ i, D i = 0 := by linarith
  rw [BH_apply', hsum]
  have := M_psd D
  linarith

theorem F167_invol (x : Fin 15 → ℝ) : F167 (F167 x) = x := by
  funext i; simp [F167_apply, frob_invol]

theorem F167_isom (x y : Fin 15 → ℝ) : BH (F167 x) (F167 y) = BH x y := by
  rw [BH_apply, BH_apply, F167_apply, F167_apply, mulVec_frob Kr Kr_frob]
  simp only [dotProduct]
  exact Equiv.sum_comp frob167 (fun i => x i * (Kr *ᵥ y) i)

theorem F167_H : F167 massR = massR := by
  funext i; simp [F167_apply, massR, mass_frob]

theorem T167_selfAdj (x y : Fin 15 → ℝ) : BH (T167 x) y = BH x (T167 y) := by
  rw [BH_apply, BH_apply, T167_apply, T167_apply, Matrix.mulVec_transpose (A := Br) (x := x),
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Br_Kr_comm]

theorem T167_F (x : Fin 15 → ℝ) : T167 (F167 x) = F167 (T167 x) := by
  rw [T167_apply, T167_apply, F167_apply, F167_apply, mulVec_frob Brᵀ Brt_frob]

theorem T167_H : T167 massR = (3 : ℝ) • massR := by
  rw [T167_apply, Brt_mass]

end L167




/-- **A single-level (finite-place) natural Hodge model**: the Hodge, Fricke and Hecke fields of `NatData`, without windows
or `U` (there is no archimedean test-function space at one finite level). `lam` is the photon eigenvalue of the Hecke
operator (`p + 1`). -/
structure FiniteNaturalModel (V : Type) [AddCommGroup V] [Module ℝ V] (lam : ℝ) where
  B : LinearMap.BilinForm ℝ V
  H : V
  F : V →ₗ[ℝ] V
  T : V →ₗ[ℝ] V
  symm : ∀ a b, B a b = B b a
  pos : 0 < B H H
  hodge : HodgeHyp B H
  F_invol : ∀ v, F (F v) = v
  F_isom : ∀ a b, B (F a) (F b) = B a b
  F_H : F H = H
  T_selfAdj : ∀ a b, B (T a) b = B a (T b)
  T_F : ∀ a, T (F a) = F (T a)
  T_H : T H = lam • H

/-- **The finite-place natural Hodge model at level 167** (`p = 2`, photon eigenvalue `p + 1 = 3`): `V = ℝ^15` (the 15
supersingular classes), `B = J - (3D - BD)` (one positive direction, the Eichler mass photon), `F` = the sealed
Atkin-Lehner / Frobenius involution `frob167`, `T` = the Brandt operator `T_2`. The Hodge hypothesis is the sealed
`M167R_quad_lower`; the Fricke and Hecke fields are kernel-checked integer certificates transported to `ℝ`. -/
noncomputable def finite167 : FiniteNaturalModel (Fin 15 → ℝ) 3 where
  B := L167.BH
  H := L167.massR
  F := L167.F167
  T := L167.T167
  symm := L167.BH_symm
  pos := L167.BH_pos
  hodge := fun D hD => L167.BH_hodge D hD
  F_invol := L167.F167_invol
  F_isom := L167.F167_isom
  F_H := L167.F167_H
  T_selfAdj := L167.T167_selfAdj
  T_F := L167.T167_F
  T_H := L167.T167_H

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
theorem finite167_odd_neg {D : Fin 15 → ℝ} (hD : finite167.F D = -D) : finite167.B D D ≤ 0 :=
  finite167.odd_neg hD

/-- **Level 167, even sector, explicitly**: the photon is `F`-fixed with positive square, and every `F`-fixed class
orthogonal to it has non-positive square. -/
theorem finite167_even_hodge :
    finite167.F finite167.H = finite167.H ∧ 0 < finite167.B finite167.H finite167.H ∧
      ∀ D, finite167.F D = D → finite167.B D finite167.H = 0 → finite167.B D D ≤ 0 :=
  ⟨finite167.F_H, finite167.pos, fun D _ hD => finite167.hodge D hD⟩

/-- The photon eigenvalue at level 167 is `p + 1 = 3` for `p = 2` (Ward / `sigma_1(2)`). -/
theorem finite167_photon_eigenvalue : finite167.T finite167.H = ((2 : ℝ) + 1) • finite167.H := by
  rw [finite167.T_H]; norm_num

end RH.Plans.NaturalHodge
