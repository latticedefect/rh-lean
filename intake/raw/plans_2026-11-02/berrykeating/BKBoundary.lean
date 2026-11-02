import Mathlib
import Vendor.Nov01.Throat

/-!
# Berry–Keating: the boundary-condition layer (2026-11-02)
Tom: "I mean all the boundary conditions the turok digamma".

The thesis (`16_riemann_hypothesis/proof_digest.md`, "THE TUROK STRUCTURE LANDS EXACTLY") reads the pole term's exact
`±(√2 M₀)²` split as the method of images at `u = 1`, the Fricke fixed point of `u ↦ 1/u` (even sector = Neumann, odd
sector = Dirichlet), and names the wall: the even-sector remainder as a norm is unwritten, the operator `T` not
constructed. `BerryKeating.lean` has the generator `A f = u f′ + f/2` (`H = −iA = ½(xp + px)`) on the throat dilation flow
`(U_x f)(u) = e^{x/2} f(eˣ u)` and `bk_skew`; `BKOperator.lean` has Hilbert–Pólya for an unbounded self-adjoint
`LinearPMap`. This file formalises the boundary layer in between: what the Fricke reflection does, what Neumann/Dirichlet
means in the log chart, and what the half-line deficiency actually is. Mathlib + the sealed throat only, pure trio.

## Proved

**A. The Fricke reflection `(R f)(u) = u⁻¹ f(u⁻¹)` on `(0, ∞)`.**
* `fricke_fricke` (involution), `fricke_pairing` / `fricke_norm_sq` (isometry of `∫₀^∞ f g du`, no integrability
  needed), `fricke_selfAdjoint` (`⟨R f, g⟩ = ⟨f, R g⟩`);
* `fricke_dilate`: `R U_x = U_{−x} R` exactly (so `R` inverts the flow), `dilate_pairing_Ioi` (`U_x` is unitary on
  `(0, ∞)`), `fricke_cosh_dilate` (`R` commutes with `U_x + U_{−x}`);
* sectors `IsEven` (`R f = f`) / `IsOdd` (`R f = −f`): `even_odd_orthogonal`, `even_odd_decomp`;
* `bk_fricke`: `A (R f) = −R (A f)`; hence `A` (and `H = −iA`) **swaps the sectors**: `isOdd_bk_of_isEven`,
  `isEven_bk_of_isOdd`, `bk_swaps_sectors`. It does not preserve them; the sector-preserving operators are even
  functions of `H` (`fricke_cosh_dilate`).

**B. Log coordinates `v = log u`, `φ_f(v) = e^{v/2} f(eᵛ) = (U_v f)(1)`.**
* `logChart_fricke`: `R` becomes `v ↦ −v`; `hasDerivAt_logChart`: `A` becomes `d/dv`;
* `isEven_iff_logChart` / `isOdd_iff_logChart`: sector ⟺ parity of `φ_f`;
* the boundary data at the Fricke point: `dirichlet_of_isOdd` (odd ⇒ `f(1) = 0`, `φ_f(0) = 0`),
  `neumann_of_isEven` (even ⇒ `(A f)(1) = f′(1) + f(1)/2 = 0`, `φ_f′(0) = 0`), `logChart_bk_parity` (derivative of
  even is odd and vice versa);
* gluing (the converse): `evenExt_differentiableAt_iff` (the even extension of a half-line function is differentiable
  at `0` iff its right derivative is `0`: Neumann), `oddExt_continuousAt_imp` and `oddExt_hasDerivAt` (the odd extension
  is continuous at `0` only if `g 0 = 0`: Dirichlet; and then is differentiable).

**C. The deficiency crux, in Mathlib's `LinearPMap` (unbounded adjoint `†`).** `T = −i d/dv` with domain `C_c^∞(U)` inside
`L²(U, dv)`, `U` open (`Top`), `Thalf` for `U = (0, ∞)`, `Tfull` for `U = ℝ`:
* `Top_dense` (the domain is dense, via the fundamental lemma `fund_lemma`), `Top_symmetric` (`T` is symmetric),
  `adj_pair` / `mem_adj` (the defining identity of `T†` on test functions, both directions);
* `dbr` (du Bois–Reymond: zero weak derivative on an interval ⇒ a.e. constant), `adj_eigen_form` (every eigenvector
  of `T†` with eigenvalue `iκ` is a constant multiple of `e^{−κv}`);
* **half-line `(0, ∞)`**: `halfLine_adjoint_eigen_plus` (`ψ = e^{−v}` is in the domain of `T†` and `T† ψ = i ψ`),
  `halfLine_ker_plus` (`ker(T† − i)` is exactly the line spanned by `e^{−v}`), `halfLine_ker_minus` (`ker(T† + i) = 0`,
  because `e^{+v} ∉ L²(0, ∞)`): **deficiency indices `(1, 0)`**; `halfLine_adjoint_not_isSelfAdjoint` and
  `halfLine_adjoint_not_symmetric` (`T†` has the non-real eigenvalue `i`, so it is not symmetric, so `T` is not
  essentially self-adjoint);
* **full line `ℝ` (no boundary)**: `fullLine_ker_plus`, `fullLine_ker_minus` (neither `e^{−v}` nor `e^{+v}` is in
  `L²(ℝ)`): deficiency `(0, 0)`.

## Straight note: what this means for the operator route
* The half-line `−i d/dv` (that is, Berry–Keating `xp` on `u > 1`, or on any half of the throat with one cut-off) has
  deficiency `(1, 0)`. By von Neumann's theorem (cited, NOT formalised here: it needs the closure and the decomposition
  of `dom T†`) a symmetric operator with unequal deficiency indices has **no** self-adjoint extension at all, for any
  choice of boundary condition. What is proved here is the data that theorem consumes: `T` symmetric, `T†` with an
  `L²` eigenvector for `i`, none for `−i`. The only further step to "no self-adjoint extension" is that cited theorem.
* The full line has deficiency `(0, 0)`: no boundary, essentially self-adjoint (same cited theorem), spectrum all of `ℝ`
  (Mellin, `BerryKeating.lean`: `mellin_dilate`, `eigen_unitary_iff`), no eigenvectors, so no zeros.
* The Fricke / Turok gluing is exactly the passage from the half-line to the full line (the doubled space, the method of
  images at `u = 1`): even sector ⟷ Neumann, odd sector ⟷ Dirichlet, and `H` is OFF-DIAGONAL between them (swap, part A).
  That is the self-adjoint, boundary-free system, and its spectrum is continuous. So the Fricke datum alone restores
  self-adjointness but cannot make the spectrum discrete or equal to the zeros.
* Therefore the half-line operator needs an extra boundary datum to be self-adjoint at all (impossible when `(1, 0)`
  stands), or the space has to be changed (doubled, as the Fricke gluing does, or enlarged by the arithmetic data).
  WHICH datum or space the zeros would require is the open part: it is exactly the thesis's unwritten norm / the
  `H_x − γ` deficiency question for the arithmetic operator (`digamma_harmonics/MAP.md`, item 5). Nothing here decides
  it; this file decides only the clean model (candidate `e^{−v}` kept, `e^{+v}` killed) and records that the model
  itself already rules out a one-sided self-adjoint realisation.
-/

namespace RH.Plans.BerryKeating.Boundary

open Real MeasureTheory Set Filter RH.Thesis.Throat
open scoped Topology

/-! ## Part A. The Fricke reflection on the throat -/

/-- The Berry–Keating generator `A f = u f′ + f/2` (copied from `BerryKeating.lean`). -/
noncomputable def bk (f : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv f u + f u / 2

/-- The Fricke reflection `(R f)(u) = u⁻¹ f(u⁻¹)`: the inversion `u ↦ 1/u` of the throat, with the Jacobian
weight `u⁻¹` that makes it an isometry for the plain pairing `∫₀^∞ f g du`. Its fixed point is `u = 1`. -/
noncomputable def fricke (f : ℝ → ℝ) (u : ℝ) : ℝ := u⁻¹ * f u⁻¹

/-- `R` is an involution (off `u = 0`): `R (R f) = f`. -/
theorem fricke_fricke {f : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0) : fricke (fricke f) u = f u := by
  simp [fricke, hu]

/-- **`R` is an isometry of the throat pairing on `(0, ∞)`**: `∫₀^∞ (R f)(R g) du = ∫₀^∞ f g du`
(no integrability needed; this is the change of variables `w = 1/u`, `dw = u⁻² du`). -/
theorem fricke_pairing (f g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), fricke f u * fricke g u = ∫ u in Ioi (0 : ℝ), f u * g u := by
  rw [← integral_comp_rpow_Ioi (fun y => f y * g y) (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu' : 0 < u := hu
  simp only [fricke, smul_eq_mul, rpow_neg_one, abs_neg, abs_one, one_mul]
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast]
  field_simp

/-- The `L²(0, ∞)` form of the isometry: `‖R f‖² = ‖f‖²`. -/
theorem fricke_norm_sq (f : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), (fricke f u) ^ 2 = ∫ u in Ioi (0 : ℝ), (f u) ^ 2 := by
  simpa [sq] using fricke_pairing f f

/-- **`R` is self-adjoint** for the pairing (an isometric involution): `⟨R f, g⟩ = ⟨f, R g⟩`. -/
theorem fricke_selfAdjoint (f g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), fricke f u * g u = ∫ u in Ioi (0 : ℝ), f u * fricke g u := by
  rw [← fricke_pairing (fricke f) g]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have : u ≠ 0 := (show (0 : ℝ) < u from hu).ne'
  simp only [fricke_fricke this]

/-- **`R U_x = U_{−x} R`**: the Fricke reflection inverts the dilation flow, exactly (every `u`). -/
theorem fricke_dilate (x : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fricke (dilate x f) u = dilate (-x) (fricke f) u := by
  have h1 : (exp (-x) * u)⁻¹ = exp x * u⁻¹ := by rw [mul_inv, ← exp_neg, neg_neg]
  have h2 : exp (-x / 2) * exp x = exp (x / 2) := by rw [← exp_add]; congr 1; ring
  simp only [fricke, dilate, h1]
  calc u⁻¹ * (exp (x / 2) * f (exp x * u⁻¹))
      = (exp (-x / 2) * exp x) * (u⁻¹ * f (exp x * u⁻¹)) := by rw [h2]; ring
    _ = _ := by ring

/-- The dilation pairing on the half-line: `∫₀^∞ (U_x f)(U_x g) = ∫₀^∞ f g` (the throat's unitarity, restricted
to `(0, ∞)`). -/
theorem dilate_pairing_Ioi (x : ℝ) (f g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), dilate x f u * dilate x g u = ∫ u in Ioi (0 : ℝ), f u * g u := by
  have h := integral_comp_mul_left_Ioi (fun y => f y * g y) (a := 0) (exp_pos x)
  simp only [mul_zero] at h
  have e : ∀ u, dilate x f u * dilate x g u = exp x * (f (exp x * u) * g (exp x * u)) := by
    intro u; simp only [dilate]
    rw [show exp (x / 2) * f (exp x * u) * (exp (x / 2) * g (exp x * u)) =
        (exp (x / 2) * exp (x / 2)) * (f (exp x * u) * g (exp x * u)) by ring, ← exp_add]
    congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, h]
  simp [smul_eq_mul, (exp_pos x).ne']

/-- Symmetrised dilations commute with `R`: `R (U_x f + U_{−x} f) = U_x (R f) + U_{−x} (R f)`. -/
theorem fricke_cosh_dilate (x : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fricke (fun w => dilate x f w + dilate (-x) f w) u = dilate x (fricke f) u + dilate (-x) (fricke f) u := by
  have h1 := fricke_dilate x f u
  have h2 := fricke_dilate (-x) f u
  rw [neg_neg] at h2
  have e : fricke (fun w => dilate x f w + dilate (-x) f w) u =
      fricke (dilate x f) u + fricke (dilate (-x) f) u := by
    simp only [fricke]; ring
  rw [e, h1, h2]; ring

/-- The even sector: `R f = f` on `(0, ∞)` (the image charge has the same sign). -/
def IsEven (f : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → fricke f u = f u

/-- The odd sector: `R f = −f` on `(0, ∞)`. -/
def IsOdd (f : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → fricke f u = -f u

/-- The two sectors are orthogonal for the throat pairing. -/
theorem even_odd_orthogonal {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsOdd g) :
    ∫ u in Ioi (0 : ℝ), f u * g u = 0 := by
  have h : ∫ u in Ioi (0 : ℝ), f u * g u = -∫ u in Ioi (0 : ℝ), f u * g u := by
    calc ∫ u in Ioi (0 : ℝ), f u * g u = ∫ u in Ioi (0 : ℝ), fricke f u * fricke g u :=
          (fricke_pairing f g).symm
      _ = ∫ u in Ioi (0 : ℝ), -(f u * g u) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
          simp only [hf u hu, hg u hu]; ring
      _ = _ := integral_neg _
  linarith

/-- Every function splits into its even and odd parts: `f = f₊ + f₋` on `(0, ∞)`, `f± = (f ± R f)/2`. -/
theorem even_odd_decomp (f : ℝ → ℝ) :
    IsEven (fun u => (f u + fricke f u) / 2) ∧ IsOdd (fun u => (f u - fricke f u) / 2) ∧
      ∀ u, 0 < u → f u = (f u + fricke f u) / 2 + (f u - fricke f u) / 2 := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u _ => by ring⟩
  · have : u ≠ 0 := hu.ne'
    simp only [fricke, inv_inv]
    field_simp
    ring
  · have : u ≠ 0 := hu.ne'
    simp only [fricke, inv_inv]
    field_simp
    ring

/-- The derivative of the Fricke reflection (`u ≠ 0`, `f` differentiable at `u⁻¹`). -/
theorem hasDerivAt_fricke {f : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0) (hf : DifferentiableAt ℝ f u⁻¹) :
    HasDerivAt (fricke f) (-(u ^ 2)⁻¹ * f u⁻¹ + u⁻¹ * (deriv f u⁻¹ * -(u ^ 2)⁻¹)) u := by
  have h := (hasDerivAt_inv hu).mul (hf.hasDerivAt.comp u (hasDerivAt_inv hu))
  exact h

/-- **`A` anticommutes with `R`**: `A (R f) = −R (A f)` (`u ≠ 0`, `f` differentiable at `u⁻¹`). -/
theorem bk_fricke {f : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0) (hf : DifferentiableAt ℝ f u⁻¹) :
    bk (fricke f) u = -fricke (bk f) u := by
  have h := (hasDerivAt_fricke hu hf).deriv
  simp only [bk, fricke, h]
  field_simp
  ring

/-- `bk` only sees `f` near `u`. -/
theorem bk_congr_nhds {f g : ℝ → ℝ} {u : ℝ} (h : f =ᶠ[𝓝 u] g) : bk f u = bk g u := by
  simp only [bk, h.deriv_eq, h.eq_of_nhds]

/-- **`A` swaps the sectors, it does not preserve them.** If `f` is in the even sector then `A f` is in the
odd sector (differentiability of `f` on `(0, ∞)` assumed). -/
theorem isOdd_bk_of_isEven {f : ℝ → ℝ} (hf : IsEven f) (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    IsOdd (bk f) := by
  intro u hu
  have hu0 : u ≠ 0 := hu.ne'
  have hnear : fricke f =ᶠ[𝓝 u] f :=
    (eventually_gt_nhds hu).mono fun w hw => hf w hw
  have h1 := bk_fricke hu0 (hd _ (inv_pos.mpr hu))
  rw [bk_congr_nhds hnear] at h1
  linarith

/-- If `f` is in the odd sector then `A f` is in the even sector. -/
theorem isEven_bk_of_isOdd {f : ℝ → ℝ} (hf : IsOdd f) (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    IsEven (bk f) := by
  intro u hu
  have hu0 : u ≠ 0 := hu.ne'
  have hnear : fricke f =ᶠ[𝓝 u] fun w => -f w :=
    (eventually_gt_nhds hu).mono fun w hw => hf w hw
  have h1 := bk_fricke hu0 (hd _ (inv_pos.mpr hu))
  have h2 : bk (fun w => -f w) u = -bk f u := by
    simp only [bk, deriv.fun_neg]; ring
  rw [bk_congr_nhds hnear, h2] at h1
  linarith

/-- `H = −iA` is `A` up to the unit `−i`, so it also swaps the sectors; the sector-PRESERVING operators are the
even functions of `H`, e.g. the symmetrised flow `U_x + U_{−x}` (`fricke_cosh_dilate`). -/
theorem bk_swaps_sectors {f : ℝ → ℝ} (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    (IsEven f → IsOdd (bk f)) ∧ (IsOdd f → IsEven (bk f)) :=
  ⟨fun h => isOdd_bk_of_isEven h hd, fun h => isEven_bk_of_isOdd h hd⟩

/-! ## Part B. Log coordinates: the sectors are Neumann / Dirichlet at the Fricke point -/

/-- The log chart `φ_f(v) = e^{v/2} f(eᵛ)`; this is the dilation orbit `v ↦ (U_v f)(1)`. -/
noncomputable def logChart (f : ℝ → ℝ) (v : ℝ) : ℝ := exp (v / 2) * f (exp v)

/-- The chart is the throat flow evaluated at the Fricke point: `φ_f(v) = (U_v f)(1)`. -/
theorem logChart_eq_dilate (f : ℝ → ℝ) (v : ℝ) : logChart f v = dilate v f 1 := by
  simp [logChart, dilate]

/-- In the chart the Fricke reflection is the reflection of the line: `φ_{R f}(v) = φ_f(−v)`. -/
theorem logChart_fricke (f : ℝ → ℝ) (v : ℝ) : logChart (fricke f) v = logChart f (-v) := by
  have h1 : exp (v / 2) * (exp v)⁻¹ = exp (-v / 2) := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  simp only [logChart, fricke, exp_neg]
  rw [← mul_assoc, h1, ← exp_neg]

/-- In the chart `A` is `d/dv`: `φ_f′ = φ_{A f}` (`f` differentiable at `eᵛ`). -/
theorem hasDerivAt_logChart {f : ℝ → ℝ} {v : ℝ} (hf : DifferentiableAt ℝ f (exp v)) :
    HasDerivAt (logChart f) (logChart (bk f) v) v := by
  have h1 : HasDerivAt (fun y => exp (y / 2)) (exp (v / 2) * (1 / 2)) v :=
    ((hasDerivAt_id v).div_const 2).exp
  have h2 : HasDerivAt (fun y => f (exp y)) (deriv f (exp v) * exp v) v :=
    hf.hasDerivAt.comp v (Real.hasDerivAt_exp v)
  refine (h1.mul h2).congr_deriv ?_
  simp only [logChart, bk]
  ring

/-- **Sector ⟺ parity of the chart (even).** `f` is in the even sector iff `φ_f` is an even function of `v`. -/
theorem isEven_iff_logChart {f : ℝ → ℝ} : IsEven f ↔ ∀ v, logChart f (-v) = logChart f v := by
  constructor
  · intro h v
    rw [← logChart_fricke]
    simp only [logChart, h (exp v) (exp_pos v)]
  · intro h u hu
    have := h (log u)
    rw [← logChart_fricke] at this
    simp only [logChart, exp_log hu] at this
    exact mul_left_cancel₀ (exp_pos _).ne' this

/-- **Sector ⟺ parity of the chart (odd).** `f` is in the odd sector iff `φ_f` is an odd function of `v`. -/
theorem isOdd_iff_logChart {f : ℝ → ℝ} : IsOdd f ↔ ∀ v, logChart f (-v) = -logChart f v := by
  constructor
  · intro h v
    rw [← logChart_fricke]
    simp only [logChart, h (exp v) (exp_pos v)]; ring
  · intro h u hu
    have := h (log u)
    rw [← logChart_fricke] at this
    simp only [logChart, exp_log hu] at this
    have h3 : exp (log u / 2) * fricke f u = exp (log u / 2) * (-f u) := by rw [this]; ring
    exact mul_left_cancel₀ (exp_pos _).ne' h3

/-- **Dirichlet datum.** An odd-sector function vanishes at the Fricke point: `f(1) = 0`, i.e. `φ_f(0) = 0`. -/
theorem dirichlet_of_isOdd {f : ℝ → ℝ} (hf : IsOdd f) : f 1 = 0 ∧ logChart f 0 = 0 := by
  have h := hf 1 one_pos
  simp only [fricke, inv_one, one_mul] at h
  have h0 : f 1 = 0 := by linarith
  exact ⟨h0, by simp [logChart, h0]⟩

/-- **Neumann datum.** An even-sector function has `(A f)(1) = f′(1) + f(1)/2 = 0`, i.e. `φ_f′(0) = 0`
(differentiability of `f` on `(0, ∞)` assumed). -/
theorem neumann_of_isEven {f : ℝ → ℝ} (hf : IsEven f) (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    bk f 1 = 0 ∧ deriv f 1 + f 1 / 2 = 0 ∧ HasDerivAt (logChart f) 0 0 := by
  have h := isOdd_bk_of_isEven hf hd 1 one_pos
  simp only [fricke, inv_one, one_mul] at h
  have h0 : bk f 1 = 0 := by linarith
  refine ⟨h0, by simpa [bk] using h0, ?_⟩
  have := hasDerivAt_logChart (v := 0) (by simpa using hd 1 one_pos)
  simpa [logChart, h0] using this

/-- **The rest of the dictionary: the parity of `A f` is the opposite of that of `f`, in the chart this is
"the derivative of an even function is odd, of an odd function even".** -/
theorem logChart_bk_parity {f : ℝ → ℝ} (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    (IsEven f → ∀ v, logChart (bk f) (-v) = -logChart (bk f) v) ∧
    (IsOdd f → ∀ v, logChart (bk f) (-v) = logChart (bk f) v) :=
  ⟨fun h => isOdd_iff_logChart.mp (isOdd_bk_of_isEven h hd),
   fun h => isEven_iff_logChart.mp (isEven_bk_of_isOdd h hd)⟩

/-! ### Gluing: boundary datum ⟺ regularity of the sector extension -/

/-- The even extension `v ↦ g |v|` of a function on the half-line `v ≥ 0` (the Neumann/image-charge extension). -/
noncomputable def evenExt (g : ℝ → ℝ) (v : ℝ) : ℝ := g |v|

/-- The odd extension of a function on the half-line `v ≥ 0` (the Dirichlet/anti-image extension). -/
noncomputable def oddExt (g : ℝ → ℝ) (v : ℝ) : ℝ := if 0 ≤ v then g v else -g (-v)

/-- **Neumann gluing.** If `g` has right derivative `d` at `0`, the even extension is differentiable at `0`
iff `d = 0` — the even sector is exactly the Neumann class `φ′(0) = 0`. -/
theorem evenExt_differentiableAt_iff {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivWithinAt g d (Ici (0 : ℝ)) 0) :
    DifferentiableAt ℝ (evenExt g) 0 ↔ d = 0 := by
  have hR : HasDerivWithinAt (evenExt g) d (Ici (0 : ℝ)) 0 :=
    hg.congr (fun x hx => by simp [evenExt, abs_of_nonneg (show 0 ≤ x from hx)]) (by simp [evenExt])
  have hL : HasDerivWithinAt (evenExt g) (-d) (Iic (0 : ℝ)) 0 := by
    have hg' : HasDerivWithinAt g d (Ici (0 : ℝ)) (-(0 : ℝ)) := by simpa using hg
    have h1 : HasDerivWithinAt (g ∘ fun v : ℝ => -v) (d * -1) (Iic (0 : ℝ)) 0 :=
      hg'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun x (hx : x ∈ Iic (0 : ℝ)) => (show (0 : ℝ) ≤ -x by simpa using hx))
    refine (h1.congr (fun x hx => ?_) (by simp [evenExt])).congr_deriv (by ring)
    simp [evenExt, abs_of_nonpos (show x ≤ 0 from hx)]
  constructor
  · intro hdiff
    have h := hdiff.hasDerivAt
    have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h.hasDerivWithinAt hR
    have e2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h.hasDerivWithinAt hL
    linarith
  · intro hd
    subst hd
    rw [neg_zero] at hL
    have hU := hR.union hL
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hU
    exact hU.differentiableAt

/-- **Dirichlet gluing, necessity.** If the odd extension of `g` is continuous at `0`, then `g 0 = 0`. -/
theorem oddExt_continuousAt_imp {g : ℝ → ℝ} (hc : ContinuousAt (oddExt g) 0) : g 0 = 0 := by
  have hc2 : ContinuousAt (fun v => oddExt g (-v) + oddExt g v) 0 := by
    have hn : ContinuousAt (fun v : ℝ => -v) 0 := continuous_neg.continuousAt
    have : ContinuousAt (fun v => oddExt g (-v)) 0 := ContinuousAt.comp (g := oddExt g) (by simpa using hc) hn
    exact this.add hc
  have h : Tendsto (fun v => oddExt g (-v) + oddExt g v) (𝓝[>] (0 : ℝ)) (𝓝 (oddExt g (-0) + oddExt g 0)) :=
    hc2.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun v => oddExt g (-v) + oddExt g v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : (0 : ℝ) < v := hv
    simp [oddExt, hv'.le, not_le.mpr (neg_lt_zero.mpr hv')]
  have := tendsto_nhds_unique h h0
  simp only [neg_zero, oddExt, le_refl, if_true] at this
  linarith

/-- **Dirichlet gluing, sufficiency.** If `g 0 = 0` and `g` has right derivative `d` at `0`, the odd extension
is differentiable at `0` with derivative `d` (the odd sector is the Dirichlet class `φ(0) = 0`). -/
theorem oddExt_hasDerivAt {g : ℝ → ℝ} {d : ℝ} (h0 : g 0 = 0) (hg : HasDerivWithinAt g d (Ici (0 : ℝ)) 0) :
    HasDerivAt (oddExt g) d 0 := by
  have hR : HasDerivWithinAt (oddExt g) d (Ici (0 : ℝ)) 0 :=
    hg.congr (fun x hx => by simp [oddExt, show 0 ≤ x from hx]) (by simp [oddExt])
  have hg' : HasDerivWithinAt g d (Ici (0 : ℝ)) (-(0 : ℝ)) := by simpa using hg
  have h1 : HasDerivWithinAt (g ∘ fun v : ℝ => -v) (d * -1) (Iic (0 : ℝ)) 0 :=
    hg'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (fun x (hx : x ∈ Iic (0 : ℝ)) => (show (0 : ℝ) ≤ -x by simpa using hx))
  have hL : HasDerivWithinAt (oddExt g) d (Iic (0 : ℝ)) 0 := by
    refine (h1.neg.congr (fun x hx => ?_) (by simp [oddExt, h0])).congr_deriv (by ring)
    rcases (show x ≤ 0 from hx).lt_or_eq with h | h
    · simp [oddExt, not_le.mpr h]
    · subst h; simp [oddExt, h0]
  have hU := hR.union hL
  rw [Ici_union_Iic, hasDerivWithinAt_univ] at hU
  exact hU

/-! ## Part C. The deficiency crux: `−i d/dv` on the half-line -/

section Analytic

open scoped ContDiff

/-- Integrals of functions vanishing off `U` do not see the restriction to `U`. -/
theorem integral_restrict_eq {U : Set ℝ} (hU : MeasurableSet U) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ → E} (hG : ∀ x, x ∉ U → G x = 0) :
    ∫ x, G x ∂(volume.restrict U) = ∫ x, G x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hG

/-- **Fundamental lemma on an open set** (restricted-measure form): a locally integrable `h` with
`∫ θ h = 0` for every real test function `θ ∈ C_c^∞(U)` vanishes almost everywhere on `U`. -/
theorem fund_lemma {U : Set ℝ} (hU : IsOpen U) {h : ℝ → ℂ}
    (hl : LocallyIntegrable h (volume.restrict U))
    (h0 : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ x, θ x • h x ∂(volume.restrict U) = 0) :
    h =ᵐ[volume.restrict U] 0 := by
  have hl' : LocallyIntegrableOn h U volume := locallyIntegrableOn_of_locallyIntegrable_restrict hl
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl' (fun θ h1 h2 h3 => by
    rw [← integral_restrict_eq hU.measurableSet (G := fun x => θ x • h x) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun hh => hx (h3 hh))])]
    exact h0 θ h1 h2 h3)
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [key] with x hx hxU using hx hxU

/-- A smooth compactly supported function (inside an interval `U`) with integral `0` has a smooth compactly
supported primitive inside `U`. -/
theorem exists_primitive {U : Set ℝ} (hc : U.OrdConnected) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (hFU : tsupport F ⊆ U) (hint : ∫ x, F x = 0) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ HasCompactSupport Θ ∧ tsupport Θ ⊆ U ∧ deriv Θ = F := by
  rcases (tsupport F).eq_empty_or_nonempty with hK | hK
  · have hF0 : F = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (by simp [hK])
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_⟩
    simp [hF0]
  obtain ⟨a, ha⟩ := hFc.isCompact.exists_isLeast hK
  obtain ⟨b, hb⟩ := hFc.isCompact.exists_isGreatest hK
  have hIcc : Icc a b ⊆ U := hc.out (hFU ha.1) (hFU hb.1)
  have hF0 : ∀ t, t ∉ Icc a b → F t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun hh => ht ⟨ha.2 hh, hb.2 hh⟩)
  set Θ : ℝ → ℝ := fun v => ∫ t in (a - 1)..v, F t with hΘ
  have hd : ∀ v, HasDerivAt Θ (F v) v := fun v =>
    (hF.continuous.integral_hasStrictDerivAt (a - 1) v).hasDerivAt
  have hderiv : deriv Θ = F := funext fun v => (hd v).deriv
  have hlow : ∀ v, v < a → Θ v = 0 := by
    intro v hv
    simp only [hΘ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      have : t < a := by
        rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.2]
      exact hF0 t (fun hh => absurd hh.1 (not_le.mpr this))
  have hhigh : ∀ v, b ≤ v → Θ v = 0 := by
    intro v hv
    simp only [hΘ]
    have hab : a ≤ b := ha.2 hb.1
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [integral_restrict_eq measurableSet_Ioc (G := F) (fun t ht => hF0 t (fun hh => ht ⟨by linarith [hh.1], by linarith [hh.2]⟩))]
    exact hint
  have hsupp : tsupport Θ ⊆ Icc a b := by
    refine closure_minimal (fun v hv => ?_) isClosed_Icc
    refine ⟨?_, ?_⟩
    · by_contra h; exact hv (hlow v (not_le.mp h))
    · by_contra h; exact hv (hhigh v (not_le.mp h).le)
  refine ⟨Θ, ?_, ?_, hsupp.trans hIcc, hderiv⟩
  · exact contDiff_infty_iff_deriv.mpr ⟨fun v => (hd v).differentiableAt, by rw [hderiv]; exact hF⟩
  · exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp

/-- **du Bois-Reymond.** On an open interval `U`, a locally integrable `h` with zero weak derivative
(`∫ θ′ h = 0` for all real `θ ∈ C_c^∞(U)`) is a.e. constant. -/
theorem dbr {U : Set ℝ} (hU : IsOpen U) (hc : U.OrdConnected) {h : ℝ → ℂ}
    (hl : LocallyIntegrable h (volume.restrict U))
    (h0 : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ x, deriv θ x • h x ∂(volume.restrict U) = 0) :
    ∃ c : ℂ, h =ᵐ[volume.restrict U] fun _ => c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by rw [Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set θ₀ : ℝ → ℝ := b.normed volume with hθ₀
  have hθ0s : ContDiff ℝ ∞ θ₀ := b.contDiff_normed
  have hθ0c : HasCompactSupport θ₀ := b.hasCompactSupport_normed
  have hθ0U : tsupport θ₀ ⊆ U := by
    rw [hθ₀, b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (show b.rOut < r by simp [b]; linarith)).trans hball
  have hθ0i : ∫ x, θ₀ x = 1 := b.integral_normed
  set c : ℂ := ∫ x, θ₀ x • h x ∂(volume.restrict U) with hcdef
  refine ⟨c, ?_⟩
  have hl2 : LocallyIntegrable (fun x => h x - c) (volume.restrict U) :=
    hl.sub (locallyIntegrable_const c)
  have key := fund_lemma hU hl2 (fun ρ hρs hρc hρU => by
    set m : ℝ := ∫ x, ρ x with hm
    have hρi : Integrable ρ := hρs.continuous.integrable_of_hasCompactSupport hρc
    have hθi : Integrable θ₀ := hθ0s.continuous.integrable_of_hasCompactSupport hθ0c
    have hFs : ContDiff ℝ ∞ (fun x => ρ x - m * θ₀ x) := hρs.sub (contDiff_const.mul hθ0s)
    have hFc : HasCompactSupport (fun x => ρ x - m * θ₀ x) := hρc.sub (hθ0c.mul_left)
    have hFU : tsupport (fun x => ρ x - m * θ₀ x) ⊆ U :=
      (tsupport_sub _ _).trans (union_subset hρU ((tsupport_mul_subset_right).trans hθ0U))
    have hFi : ∫ x, (ρ x - m * θ₀ x) = 0 := by
      rw [integral_sub hρi (hθi.const_mul m), integral_const_mul, hθ0i]; simp [hm]
    obtain ⟨Θ, hΘs, hΘc, hΘU, hΘd⟩ := exists_primitive hc hFs hFc hFU hFi
    have h1 := h0 Θ hΘs hΘc hΘU
    rw [hΘd] at h1
    have i1 : Integrable (fun x => ρ x • h x) (volume.restrict U) :=
      hl.integrable_smul_left_of_hasCompactSupport hρs.continuous hρc
    have i2 : Integrable (fun x => θ₀ x • h x) (volume.restrict U) :=
      hl.integrable_smul_left_of_hasCompactSupport hθ0s.continuous hθ0c
    have e1 : ∫ x, (ρ x - m * θ₀ x) • h x ∂(volume.restrict U) =
        ∫ x, ρ x • h x ∂(volume.restrict U) - m • c := by
      have e : (fun x => (ρ x - m * θ₀ x) • h x) = fun x => ρ x • h x - m • (θ₀ x • h x) := by
        funext x; simp [sub_smul, mul_smul]
      have := integral_sub i1 (i2.smul m)
      simp only [Pi.smul_apply] at this
      rw [e, this, integral_smul]
    have hρU' : ∫ x, ρ x ∂(volume.restrict U) = m :=
      integral_restrict_eq hU.measurableSet (fun x hx => image_eq_zero_of_notMem_tsupport
        (fun hh => hx (hρU hh)))
    have e2 : ∫ x, ρ x • (h x - c) ∂(volume.restrict U) =
        ∫ x, ρ x • h x ∂(volume.restrict U) - m • c := by
      simp_rw [smul_sub]
      rw [integral_sub i1 ((hρs.continuous.integrable_of_hasCompactSupport hρc).integrableOn.smul_const c)]
      rw [integral_smul_const, hρU']
    rw [e2, ← e1]; exact h1)
  filter_upwards [key] with x hx
  simpa [sub_eq_zero] using hx

end Analytic

/-! ### The operator `T = −i d/dv` on `C_c^∞(U) ⊂ L²(U)` as a Mathlib `LinearPMap` -/

section Operator

open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- Complex test functions on `U`: smooth, compactly supported, with topological support inside `U`. -/
def testFns (U : Set ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
  add_mem' := fun {a b} ha hb =>
    ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, (tsupport_add a b).trans (union_subset ha.2.2 hb.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c φ hφ =>
    ⟨contDiff_const.smul hφ.1, hφ.2.1.comp_left (g := fun z : ℂ => c • z) (smul_zero c),
      (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩

theorem testFns_mem {U : Set ℝ} {φ : ℝ → ℂ} :
    φ ∈ testFns U ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U := Iff.rfl

/-- The derivative of a test function is a test function. -/
noncomputable def dTest (U : Set ℝ) : testFns U →ₗ[ℂ] testFns U where
  toFun φ := ⟨deriv (φ : ℝ → ℂ), (contDiff_infty_iff_deriv.mp φ.2.1).2, φ.2.2.1.deriv,
    tsupport_deriv_subset.trans φ.2.2.2⟩
  map_add' φ ψ := by
    apply Subtype.ext; funext x
    exact deriv_add ((contDiff_infty_iff_deriv.mp φ.2.1).1 x) ((contDiff_infty_iff_deriv.mp ψ.2.1).1 x)
  map_smul' c φ := by
    apply Subtype.ext; funext x
    exact deriv_const_smul c ((contDiff_infty_iff_deriv.mp φ.2.1).1 x)

theorem dTest_coe {U : Set ℝ} (φ : testFns U) : ((dTest U φ : testFns U) : ℝ → ℂ) = deriv (φ : ℝ → ℂ) := rfl

theorem testFns_continuous {U : Set ℝ} (φ : testFns U) : Continuous (φ : ℝ → ℂ) := φ.2.1.continuous

theorem testFns_zero_off {U : Set ℝ} (φ : testFns U) {x : ℝ} (hx : x ∉ U) : (φ : ℝ → ℂ) x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (φ.2.2.2 h))

theorem memLp_test {U : Set ℝ} (φ : testFns U) : MemLp (φ : ℝ → ℂ) 2 (volume.restrict U) :=
  (testFns_continuous φ).memLp_of_hasCompactSupport φ.2.2.1

/-- A test function as an element of `L²(U)`. -/
noncomputable def toL2 (U : Set ℝ) : testFns U →ₗ[ℂ] Lp ℂ 2 (volume.restrict U) where
  toFun φ := (memLp_test φ).toLp φ
  map_add' φ ψ := (MemLp.toLp_add (memLp_test φ) (memLp_test ψ)).symm
  map_smul' c φ := (MemLp.toLp_const_smul c (memLp_test φ)).symm

theorem toL2_ae {U : Set ℝ} (φ : testFns U) : (toL2 U φ : ℝ → ℂ) =ᵐ[volume.restrict U] φ :=
  MemLp.coeFn_toLp (memLp_test φ)

/-- The pairing `⟨z, φ⟩_{L²(U)} = ∫_U conj z · φ` of an `L²` class with a test function. -/
theorem inner_toL2 {U : Set ℝ} (z : Lp ℂ 2 (volume.restrict U)) (φ : testFns U) :
    ⟪z, toL2 U φ⟫_ℂ = ∫ x, conj (z x) * (φ : ℝ → ℂ) x ∂(volume.restrict U) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae φ] with x hx
  rw [hx, RCLike.inner_apply']

theorem toL2_injective {U : Set ℝ} (hU : IsOpen U) : Function.Injective (toL2 U) := by
  intro φ ψ h
  have hae : (φ : ℝ → ℂ) =ᵐ[volume.restrict U] ψ := by
    have h1 : (toL2 U φ : ℝ → ℂ) =ᵐ[volume.restrict U] (toL2 U ψ : ℝ → ℂ) := by rw [h]
    exact (toL2_ae φ).symm.trans (h1.trans (toL2_ae ψ))
  have := Measure.eqOn_open_of_ae_eq hae hU (testFns_continuous φ).continuousOn
    (testFns_continuous ψ).continuousOn
  apply Subtype.ext; funext x
  by_cases hx : x ∈ U
  · exact this hx
  · rw [testFns_zero_off φ hx, testFns_zero_off ψ hx]

/-- **The operator `T = −i d/dv` with domain `C_c^∞(U)`**, as a partially defined operator on `L²(U)`
(Mathlib's `LinearPMap`). -/
noncomputable def Top {U : Set ℝ} (hU : IsOpen U) : Lp ℂ 2 (volume.restrict U) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict U) where
  domain := LinearMap.range (toL2 U)
  toFun := ((toL2 U).comp ((-Complex.I) • dTest U)).comp
    (LinearEquiv.ofInjective (toL2 U) (toL2_injective hU)).symm.toLinearMap

theorem Top_apply {U : Set ℝ} (hU : IsOpen U) (φ : testFns U) (x : (Top hU).domain)
    (hx : (x : Lp ℂ 2 (volume.restrict U)) = toL2 U φ) :
    Top hU x = toL2 U ((-Complex.I) • dTest U φ) := by
  have hx' : x = LinearEquiv.ofInjective (toL2 U) (toL2_injective hU) φ := Subtype.ext hx
  rw [hx']
  show ((toL2 U).comp ((-Complex.I) • dTest U)) ((LinearEquiv.ofInjective (toL2 U) (toL2_injective hU)).symm
    ((LinearEquiv.ofInjective (toL2 U) (toL2_injective hU)) φ)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable {U : Set ℝ}

theorem memLp_conj_rep (z : Lp ℂ 2 (volume.restrict U)) :
    MemLp (fun x => conj ((z : ℝ → ℂ) x)) 2 (volume.restrict U) := (Lp.memLp z).star

theorem locInt_conj_rep (z : Lp ℂ 2 (volume.restrict U)) :
    LocallyIntegrable (fun x => conj ((z : ℝ → ℂ) x)) (volume.restrict U) :=
  (memLp_conj_rep z).locallyIntegrable (by norm_num)

/-- **`C_c^∞(U)` is dense in `L²(U)`** (`U` open), via the fundamental lemma of the calculus of variations. -/
theorem Top_dense (hU : IsOpen U) : Dense ((Top hU).domain : Set (Lp ℂ 2 (volume.restrict U))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have h0 : ∀ φ : testFns U, ∫ x, conj ((z : ℝ → ℂ) x) * (φ : ℝ → ℂ) x ∂(volume.restrict U) = 0 := by
    intro φ
    rw [← inner_toL2]
    have := (Submodule.mem_orthogonal _ _).mp hz (toL2 U φ) ⟨φ, rfl⟩
    rw [← inner_conj_symm, this, map_zero]
  have hae := fund_lemma hU (locInt_conj_rep z) (fun θ hθ hθc hθU => by
    have hmem : (fun x => ((θ x : ℝ) : ℂ)) ∈ testFns U :=
      ⟨Complex.ofRealCLM.contDiff.comp hθ, hθc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp),
        (tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) (by simp) θ).trans hθU⟩
    have := h0 ⟨_, hmem⟩
    simpa [Complex.real_smul, mul_comm] using this)
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hae] with x hx
  simpa using hx

/-- **The defining identity of the adjoint, on test functions.** -/
theorem adj_pair (hU : IsOpen U) (ψ : ((Top hU)†).domain) (φ : testFns U) :
    ⟪(Top hU)† ψ, toL2 U φ⟫_ℂ = ⟪(ψ : Lp ℂ 2 (volume.restrict U)), toL2 U ((-Complex.I) • dTest U φ)⟫_ℂ := by
  have := LinearPMap.adjoint_isFormalAdjoint (Top_dense hU) ψ ⟨toL2 U φ, ⟨φ, rfl⟩⟩
  rw [Top_apply hU φ _ rfl] at this
  exact this

/-- **Membership in the adjoint domain from the pairing identity.** -/
theorem mem_adj (hU : IsOpen U) (ψ w : Lp ℂ 2 (volume.restrict U))
    (h : ∀ φ : testFns U, ⟪w, toL2 U φ⟫_ℂ = ⟪ψ, toL2 U ((-Complex.I) • dTest U φ)⟫_ℂ) :
    ∃ hψ : ψ ∈ ((Top hU)†).domain, (Top hU)† ⟨ψ, hψ⟩ = w := by
  have hx : ∀ x : (Top hU).domain, ⟪w, (x : Lp ℂ 2 (volume.restrict U))⟫_ℂ = ⟪ψ, Top hU x⟫_ℂ := by
    intro x
    obtain ⟨φ, hφ⟩ := x.2
    have e : (x : Lp ℂ 2 (volume.restrict U)) = toL2 U φ := hφ.symm
    rw [e, Top_apply hU φ x e]
    exact h φ
  have hψ := LinearPMap.mem_adjoint_domain_of_exists ψ ⟨w, hx⟩
  exact ⟨hψ, LinearPMap.adjoint_apply_eq (Top_dense hU) ⟨ψ, hψ⟩ hx⟩

/-- The real exponential `x ↦ e^{a x}`, as a complex-valued function. -/
noncomputable def expC (a x : ℝ) : ℂ := ((Real.exp (a * x) : ℝ) : ℂ)

theorem expC_hasDerivAt (a x : ℝ) : HasDerivAt (expC a) (a * expC a x) x := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (a * x)) (Real.exp (a * x) * a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).exp
  have h2 := h.ofReal_comp
  show HasDerivAt (fun x : ℝ => ((Real.exp (a * x) : ℝ) : ℂ)) _ x
  convert h2 using 1
  simp [expC, mul_comm]

theorem expC_contDiff (a : ℝ) : ContDiff ℝ ∞ (expC a) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem conj_expC (a x : ℝ) : conj (expC a x) = expC a x := Complex.conj_ofReal _

theorem expC_mul_expC (a x : ℝ) : expC a x * expC (-a) x = 1 := by
  simp only [expC]
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem expC_ne_zero (a x : ℝ) : expC a x ≠ 0 := by
  simp [expC, Real.exp_ne_zero]

theorem one_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- Integration by parts against a compactly supported `C¹` function (whole line). -/
theorem ibp_test {u v : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ x, u x * deriv v x = -∫ x, deriv u x * v x := by
  have hu1 : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hv1 : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hu' : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (hu1 x).hasDerivAt)
    (fun x _ => (hv1 x).hasDerivAt)
    (Continuous.integrable_of_hasCompactSupport (hu.continuous.mul hv') hvc.deriv.mul_left)
    (Continuous.integrable_of_hasCompactSupport (hu'.mul hv.continuous) hvc.mul_left)
    (Continuous.integrable_of_hasCompactSupport (hu.continuous.mul hv.continuous) hvc.mul_left)

theorem coe_dTest_smul (φ : testFns U) (x : ℝ) :
    (((-Complex.I) • dTest U φ : testFns U) : ℝ → ℂ) x = -Complex.I * deriv (φ : ℝ → ℂ) x := rfl

/-- Pairing an `L²` class with a test function, computed on any representative. -/
theorem rep_integral (z : Lp ℂ 2 (volume.restrict U)) (hU : IsOpen U) (g : ℝ → ℂ)
    (hzg : (z : ℝ → ℂ) =ᵐ[volume.restrict U] g) (φ : testFns U) :
    ⟪z, toL2 U φ⟫_ℂ = ∫ x, conj (g x) * (φ : ℝ → ℂ) x := by
  rw [inner_toL2]
  rw [integral_congr_ae (g := fun x => conj (g x) * (φ : ℝ → ℂ) x)
    (by filter_upwards [hzg] with x hx; rw [hx])]
  exact integral_restrict_eq hU.measurableSet (fun x hx => by simp [testFns_zero_off φ hx])

/-- **`ψ_κ(v) = e^{−κ v}`, when it lies in `L²(U)`, is an eigenvector of `T†` with eigenvalue `iκ`.** -/
theorem exp_mem_adj (hU : IsOpen U) (κ : ℝ) (hmem : MemLp (expC (-κ)) 2 (volume.restrict U)) :
    ∃ hψ : hmem.toLp (expC (-κ)) ∈ ((Top hU)†).domain,
      (Top hU)† ⟨_, hψ⟩ = ((κ : ℂ) * Complex.I) • hmem.toLp (expC (-κ)) := by
  apply mem_adj
  intro φ
  have hψ : ((hmem.toLp (expC (-κ)) : Lp ℂ 2 (volume.restrict U)) : ℝ → ℂ) =ᵐ[volume.restrict U] expC (-κ) :=
    MemLp.coeFn_toLp hmem
  rw [inner_smul_left, rep_integral _ hU _ hψ φ, rep_integral _ hU _ hψ ((-Complex.I) • dTest U φ)]
  simp only [conj_expC, coe_dTest_smul]
  have E := ibp_test ((expC_contDiff (-κ)).of_le one_le_inf) (φ.2.1.of_le one_le_inf) φ.2.2.1
  have hd : ∀ x, deriv (expC (-κ)) x = (-κ : ℝ) * expC (-κ) x := fun x => (expC_hasDerivAt (-κ) x).deriv
  simp_rw [hd] at E
  have h1 : ∫ x, expC (-κ) x * (-Complex.I * deriv (φ : ℝ → ℂ) x) =
      -Complex.I * ∫ x, expC (-κ) x * deriv (φ : ℝ → ℂ) x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have h2 : ∫ x, ((-κ : ℝ) : ℂ) * expC (-κ) x * (φ : ℝ → ℂ) x =
      ((-κ : ℝ) : ℂ) * ∫ x, expC (-κ) x * (φ : ℝ → ℂ) x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [h1, E, h2]
  simp [map_mul, Complex.conj_ofReal]
  ring

/-- **Every eigenvector of `T†` with eigenvalue `iκ` is a constant multiple of `e^{−κ v}`** (on an interval `U`):
the pairing identity says `g = conj ψ` has `(g e^{κ v})′ = 0` weakly, and du Bois–Reymond finishes. -/
theorem adj_eigen_form (hU : IsOpen U) (hc : U.OrdConnected) (κ : ℝ) (ψ : ((Top hU)†).domain)
    (h : (Top hU)† ψ = ((κ : ℂ) * Complex.I) • (ψ : Lp ℂ 2 (volume.restrict U))) :
    ∃ c : ℂ, ((ψ : Lp ℂ 2 (volume.restrict U)) : ℝ → ℂ) =ᵐ[volume.restrict U]
      fun x => c * expC (-κ) x := by
  set z : Lp ℂ 2 (volume.restrict U) := (ψ : Lp ℂ 2 (volume.restrict U)) with hz
  set g : ℝ → ℂ := fun x => conj ((z : ℝ → ℂ) x) with hg
  have hgl : LocallyIntegrable g (volume.restrict U) := locInt_conj_rep z
  -- Step 1: the pairing identity in integral form
  have step1 : ∀ φ : testFns U, ∫ x, g x * deriv (φ : ℝ → ℂ) x ∂(volume.restrict U) =
      κ * ∫ x, g x * (φ : ℝ → ℂ) x ∂(volume.restrict U) := by
    intro φ
    have hp := adj_pair hU ψ φ
    rw [h, inner_smul_left, inner_toL2, inner_toL2] at hp
    simp only [coe_dTest_smul] at hp
    have e1 : ∫ x, conj ((z : ℝ → ℂ) x) * (-Complex.I * deriv (φ : ℝ → ℂ) x) ∂(volume.restrict U) =
        -Complex.I * ∫ x, g x * deriv (φ : ℝ → ℂ) x ∂(volume.restrict U) := by
      rw [← integral_const_mul]; congr 1; funext x; simp only [hg]; ring
    rw [e1] at hp
    have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    rw [← hp]
    simp only [hg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  -- Step 2: weak derivative of `h = g e^{κ v}` vanishes
  set hh : ℝ → ℂ := fun x => g x * expC κ x with hhh
  have hhl : LocallyIntegrable hh (volume.restrict U) :=
    hgl.mul_continuous (expC_contDiff κ).continuous
  have step2 : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ x, deriv θ x • hh x ∂(volume.restrict U) = 0 := by
    intro θ hθ hθc hθU
    have hθd : ∀ x, HasDerivAt θ (deriv θ x) x := fun x =>
      ((contDiff_infty_iff_deriv.mp hθ).1 x).hasDerivAt
    set φf : ℝ → ℂ := fun x => ((θ x : ℝ) : ℂ) * expC κ x with hφf
    have hmem : φf ∈ testFns U :=
      ⟨(Complex.ofRealCLM.contDiff.comp hθ).mul (expC_contDiff κ),
        (hθc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right,
        (tsupport_mul_subset_left).trans
          ((tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) (by simp) θ).trans hθU)⟩
    have hφd : ∀ x, deriv φf x = ((deriv θ x : ℝ) : ℂ) * expC κ x + ((θ x : ℝ) : ℂ) * (κ * expC κ x) :=
      fun x => (((hθd x).ofReal_comp).mul (expC_hasDerivAt κ x)).deriv
    have s1 := step1 ⟨φf, hmem⟩
    simp only at s1
    have i1 : Integrable (fun x => g x * deriv φf x) (volume.restrict U) := by
      have := hgl.integrable_smul_left_of_hasCompactSupport
        (((contDiff_infty_iff_deriv.mp hmem.1).2).continuous) hmem.2.1.deriv
      simpa [mul_comm] using this
    have i2 : Integrable (fun x => g x * φf x) (volume.restrict U) := by
      have := hgl.integrable_smul_left_of_hasCompactSupport hmem.1.continuous hmem.2.1
      simpa [mul_comm] using this
    have key : ∫ x, deriv θ x • hh x ∂(volume.restrict U) =
        ∫ x, g x * deriv φf x ∂(volume.restrict U) - κ * ∫ x, g x * φf x ∂(volume.restrict U) := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      congr 1; funext x
      rw [hφd]; simp only [hhh, hφf, Complex.real_smul]; ring
    rw [key, s1]; ring
  obtain ⟨c', hc'⟩ := dbr hU hc hhl step2
  refine ⟨conj c', ?_⟩
  filter_upwards [hc'] with x hx
  have : g x = c' * expC (-κ) x := by
    have hx' : g x * expC κ x = c' := hx
    rw [← hx', mul_assoc, expC_mul_expC, mul_one]
  have h2 : (z : ℝ → ℂ) x = conj (g x) := by simp [hg]
  rw [h2, this]
  simp [map_mul, conj_expC]

/-! ### Exponentials are not in `L²` on a half-line -/

/-- A function of norm `≥ 1` on a set of infinite measure inside `U` is not in `L²(U)`. -/
theorem not_memLp_of_ge_one {S : Set ℝ} (hSU : S ⊆ U) (hS : MeasurableSet S) (hinf : volume S = ⊤)
    {f : ℝ → ℂ} (hf : ∀ x ∈ S, 1 ≤ ‖f x‖) : ¬ MemLp f 2 (volume.restrict U) := by
  intro hm
  have hm' : MemLp f 2 (volume.restrict S) := hm.mono_measure (Measure.restrict_mono hSU le_rfl)
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict S) := hm'.norm.integrable_sq
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict S) := by
    refine hi.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    have := hf x hx
    simp only [norm_one]
    nlinarith
  rw [integrable_const_iff] at h1
  rcases h1 with h | h
  · exact one_ne_zero h
  · have := h.measure_univ_lt_top
    simp [Measure.restrict_apply_univ, hinf] at this

theorem norm_expC (a x : ℝ) : ‖expC a x‖ = Real.exp (a * x) := by
  rw [expC, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `e^{a v}` with `a > 0` is not in `L²(U)` if `U ⊇ (0, ∞)`. -/
theorem not_memLp_expC_pos (hU : Ioi (0 : ℝ) ⊆ U) {a : ℝ} (ha : 0 < a) :
    ¬ MemLp (expC a) 2 (volume.restrict U) :=
  not_memLp_of_ge_one hU measurableSet_Ioi (by simp) (fun x hx => by
    rw [norm_expC]; exact Real.one_le_exp (by have : (0 : ℝ) < x := hx; positivity))

/-- `e^{a v}` with `a < 0` is not in `L²(U)` if `U ⊇ (−∞, 0)`. -/
theorem not_memLp_expC_neg (hU : Iio (0 : ℝ) ⊆ U) {a : ℝ} (ha : a < 0) :
    ¬ MemLp (expC a) 2 (volume.restrict U) :=
  not_memLp_of_ge_one hU measurableSet_Iio (by simp) (fun x hx => by
    rw [norm_expC]; exact Real.one_le_exp (by have : x < (0 : ℝ) := hx; nlinarith))

/-- `e^{−v}` is in `L²(0, ∞)`. -/
theorem memLp_expC_neg_one : MemLp (expC (-1)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq_norm (expC_contDiff (-1)).continuous.aestronglyMeasurable]
  have := exp_neg_integrableOn_Ioi (0 : ℝ) (b := 2) (by norm_num)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [norm_expC]
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- If `ψ = c · e^{a v}` a.e. and `e^{a v} ∉ L²`, then `ψ = 0`. -/
theorem eq_zero_of_ae_expC {a : ℝ} (hna : ¬ MemLp (expC a) 2 (volume.restrict U))
    (ψ : Lp ℂ 2 (volume.restrict U)) (c : ℂ)
    (h : (ψ : ℝ → ℂ) =ᵐ[volume.restrict U] fun x => c * expC a x) : ψ = 0 := by
  by_cases hc : c = 0
  · subst hc
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    filter_upwards [h] with x hx using by simpa using hx
  · exfalso
    apply hna
    have h1 : MemLp (fun x => c * expC a x) 2 (volume.restrict U) := (Lp.memLp ψ).ae_eq h
    have h2 := h1.const_mul c⁻¹
    refine h2.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp [← mul_assoc, inv_mul_cancel₀ hc]

/-- **`T` is symmetric**: `⟨T x, y⟩ = ⟨x, T y⟩` on its domain `C_c^∞(U)`. -/
theorem Top_symmetric (hU : IsOpen U) (x y : (Top hU).domain) :
    ⟪Top hU x, (y : Lp ℂ 2 (volume.restrict U))⟫_ℂ = ⟪(x : Lp ℂ 2 (volume.restrict U)), Top hU y⟫_ℂ := by
  obtain ⟨φ, hφ⟩ := x.2
  obtain ⟨χ, hχ⟩ := y.2
  have ex : (x : Lp ℂ 2 (volume.restrict U)) = toL2 U φ := hφ.symm
  have ey : (y : Lp ℂ 2 (volume.restrict U)) = toL2 U χ := hχ.symm
  rw [Top_apply hU φ x ex, Top_apply hU χ y ey, ex, ey]
  rw [rep_integral _ hU _ (toL2_ae _) χ, rep_integral _ hU _ (toL2_ae φ) ((-Complex.I) • dTest U χ)]
  simp only [coe_dTest_smul]
  have hcd : ContDiff ℝ 1 (fun x => conj ((φ : ℝ → ℂ) x)) :=
    (Complex.conjCLE.contDiff.comp φ.2.1).of_le one_le_inf
  have hd : ∀ x, deriv (fun x => conj ((φ : ℝ → ℂ) x)) x = conj (deriv (φ : ℝ → ℂ) x) := fun x => by
    have := (((contDiff_infty_iff_deriv.mp φ.2.1).1 x).hasDerivAt).star
    simpa [Complex.star_def] using this.deriv
  have E := ibp_test hcd (χ.2.1.of_le one_le_inf) χ.2.2.1
  simp_rw [hd] at E
  have h1 : ∫ x, conj (-Complex.I * deriv (φ : ℝ → ℂ) x) * (χ : ℝ → ℂ) x =
      Complex.I * ∫ x, conj (deriv (φ : ℝ → ℂ) x) * (χ : ℝ → ℂ) x := by
    rw [← integral_const_mul]; congr 1; funext x; simp [map_mul]; ring
  have h2 : ∫ x, conj ((φ : ℝ → ℂ) x) * (-Complex.I * deriv (χ : ℝ → ℂ) x) =
      -Complex.I * ∫ x, conj ((φ : ℝ → ℂ) x) * deriv (χ : ℝ → ℂ) x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [h1, h2, E]; ring

end Operator

/-! ### Headline results: half-line and full line -/

section Headline

open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- The half-line operator `T = −i d/dv` on `C_c^∞(0, ∞) ⊂ L²(0, ∞)`. -/
noncomputable abbrev Thalf : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  Top isOpen_Ioi

/-- The full-line operator `T = −i d/dv` on `C_c^∞(ℝ) ⊂ L²(ℝ)`. -/
noncomputable abbrev Tfull : Lp ℂ 2 (volume.restrict (univ : Set ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (univ : Set ℝ)) :=
  Top isOpen_univ

/-- The `L²` class of `e^{−v}` on the half-line. -/
noncomputable def psiPlus : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_expC_neg_one.toLp (expC (-1))

theorem psiPlus_ae : (psiPlus : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] expC (-1) :=
  MemLp.coeFn_toLp memLp_expC_neg_one

theorem psiPlus_ne_zero : psiPlus ≠ 0 := by
  intro h
  have h0 : (psiPlus : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by rw [h]; exact Lp.coeFn_zero _ _ _
  have : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [psiPlus_ae, h0] with x h1 h2
    exact expC_ne_zero (-1) x (h1 ▸ h2)
  rw [ae_iff] at this
  simp at this

/-- **`e^{−v}` solves `T† ψ = i ψ`** on the half-line: it lies in the domain of the adjoint of
`T = −i d/dv` on `C_c^∞(0, ∞)` and is an eigenvector with eigenvalue `+i`. -/
theorem halfLine_adjoint_eigen_plus :
    ∃ hψ : psiPlus ∈ (Thalf†).domain, Thalf† ⟨psiPlus, hψ⟩ = Complex.I • psiPlus := by
  obtain ⟨hψ, h⟩ := exp_mem_adj isOpen_Ioi 1 memLp_expC_neg_one
  refine ⟨hψ, ?_⟩
  simp only [Complex.ofReal_one, one_mul] at h
  exact h

/-- **Deficiency space `N₊ = ker (T† − i)` is exactly the line spanned by `e^{−v}`** (dimension 1). -/
theorem halfLine_ker_plus (ψ : (Thalf†).domain)
    (h : Thalf† ψ = Complex.I • (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) :
    ∃ c : ℂ, (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) = c • psiPlus := by
  obtain ⟨c, hc⟩ := adj_eigen_form isOpen_Ioi (ordConnected_Ioi) 1 ψ (by simpa using h)
  refine ⟨c, Lp.ext ?_⟩
  filter_upwards [hc, Lp.coeFn_smul c psiPlus, psiPlus_ae] with x h1 h2 h3
  rw [h1, h2]
  simp [h3]

/-- **Deficiency space `N₋ = ker (T† + i)` is zero** on the half-line: the only candidate `e^{+v}` is not in
`L²(0, ∞)`. Together with `halfLine_ker_plus`: deficiency indices `(1, 0)`. -/
theorem halfLine_ker_minus (ψ : (Thalf†).domain)
    (h : Thalf† ψ = (-Complex.I) • (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) :
    (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) = 0 := by
  obtain ⟨c, hc⟩ := adj_eigen_form isOpen_Ioi (ordConnected_Ioi) (-1) ψ (by simpa using h)
  exact eq_zero_of_ae_expC (not_memLp_expC_pos (subset_refl _) one_pos) _ c (by simpa using hc)

/-- **Full line, no boundary: deficiency `(0, 0)` on the `+i` side.** `T† ψ = i ψ` has only the zero solution
in `L²(ℝ)`, because `e^{−v}` blows up at `−∞`. -/
theorem fullLine_ker_plus (ψ : (Tfull†).domain)
    (h : Tfull† ψ = Complex.I • (ψ : Lp ℂ 2 (volume.restrict (univ : Set ℝ)))) :
    (ψ : Lp ℂ 2 (volume.restrict (univ : Set ℝ))) = 0 := by
  obtain ⟨c, hc⟩ := adj_eigen_form isOpen_univ (Set.ordConnected_univ) 1 ψ (by simpa using h)
  exact eq_zero_of_ae_expC (not_memLp_expC_neg (subset_univ _) (a := -1) (by norm_num)) _ c (by simpa using hc)

/-- **Full line, no boundary: deficiency `(0, 0)` on the `−i` side**, because `e^{+v}` blows up at `+∞`. -/
theorem fullLine_ker_minus (ψ : (Tfull†).domain)
    (h : Tfull† ψ = (-Complex.I) • (ψ : Lp ℂ 2 (volume.restrict (univ : Set ℝ)))) :
    (ψ : Lp ℂ 2 (volume.restrict (univ : Set ℝ))) = 0 := by
  obtain ⟨c, hc⟩ := adj_eigen_form isOpen_univ (Set.ordConnected_univ) (-1) ψ (by simpa using h)
  exact eq_zero_of_ae_expC (not_memLp_expC_pos (subset_univ _) one_pos) _ c (by simpa using hc)

/-- An eigenvalue of an unbounded self-adjoint operator is real (copied from `BKOperator.lean`). -/
theorem eigenvalue_real_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    {μ : ℂ} (v : A.domain) (hv : (v : E) ≠ 0) (hAv : A v = μ • (v : E)) : μ.im = 0 := by
  have hfa := LinearPMap.adjoint_isFormalAdjoint (T := A) hA.dense_domain
  rw [show A.adjoint = A from hA] at hfa
  have h := hfa v v
  rw [hAv, inner_smul_left, inner_smul_right] at h
  have hvv : ⟪(v : E), (v : E)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  have hc : (starRingEnd ℂ) μ = μ := mul_right_cancel₀ hvv h
  exact Complex.conj_eq_iff_im.mp hc

/-- **The adjoint of the half-line operator is not self-adjoint** (it has the non-real eigenvalue `i`), so `T†` is
not even symmetric and `T` is not essentially self-adjoint. -/
theorem halfLine_adjoint_not_isSelfAdjoint : ¬ IsSelfAdjoint (Thalf†) := by
  intro hA
  obtain ⟨hψ, h⟩ := halfLine_adjoint_eigen_plus
  have := eigenvalue_real_of_isSelfAdjoint hA (μ := Complex.I) ⟨psiPlus, hψ⟩ psiPlus_ne_zero h
  simp at this

/-- **`T†` is not symmetric on the half-line**: for `ψ = e^{−v}`, `⟨T†ψ, ψ⟩ = −i‖ψ‖²` but `⟨ψ, T†ψ⟩ = +i‖ψ‖²`. -/
theorem halfLine_adjoint_not_symmetric :
    ∃ ψ : (Thalf†).domain, ⟪Thalf† ψ, (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))⟫_ℂ ≠
      ⟪(ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))), Thalf† ψ⟫_ℂ := by
  obtain ⟨hψ, h⟩ := halfLine_adjoint_eigen_plus
  refine ⟨⟨psiPlus, hψ⟩, ?_⟩
  rw [h, inner_smul_left, inner_smul_right]
  have hn : ⟪psiPlus, psiPlus⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr psiPlus_ne_zero
  intro heq
  have := mul_right_cancel₀ hn heq
  simp [Complex.ext_iff] at this
  norm_num at this

end Headline

end RH.Plans.BerryKeating.Boundary
