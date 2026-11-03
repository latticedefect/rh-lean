import Mathlib
import Vendor.Nov02.NaturalHodge
import Vendor.Nov02.HodgeRealisation
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_CMStrip_StripLevel_Qlevel_edges
import Theorems.Thm_RH_CMStrip_StripLevel_Qlevel_self_re_nonneg
import Theorems.Thm_RH_CMStrip_StripLevel_Qlevel_eq_zero_sum

/-!
# door_cascade (2026-11-03): the cascade / Hodge-realisation door, what Lean can say exactly

Intake file, not built with `lake`; checked with lean-lsp only. No `sorry`, no axiom. RH is NOT proved here and no
`CascadeBridge` / `HodgeRealisation` term is constructed. Every theorem below is a precise statement about a *shape* a
realisation would have to take; the open inputs are the named `Prop`s / hypotheses.

* Part A  reflection positivity (Osterwalder-Schrader) in the abstract, and why it is vacuous on windows (Fricke-fixed).
* Part B  the rank-4 (2,2) Hom-lattice form: `W` swapping the planes is an ANTI-isometry; a `W`-invariant subspace on which
          the edge form is positive semidefinite is isotropic.
* Part C  `Q^(X)` stated through the sealed `StripLevel.Qlevel`, its prime-side (edge) form and its zero sum; positivity from
          zeros on the level's line.
* Part D  the limit step (c): positive semidefiniteness is closed; Weyl stability; why the convergence is not enough.
* Part E  the edge coefficient table is not `W`-symmetric (`c41 = -c14/2`), so `W` is not a symmetry of the edge.
* Part F  the curves source: Hodge index gives a PSD Gram on primitive parts; the curve-tower limit statement is exactly RH.
-/

open scoped RealInnerProductSpace
open Filter Topology

namespace RH.DoorCascade

/-! ## Part A. Reflection positivity in the abstract -/

section OS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **OS splitting.** For an isometry `θ`, the reflection form `⟨θx, x⟩` is `‖x₊‖² − ‖x₋‖²`
(`x± = (x ± θx)/2`): reflection positivity on a set of vectors means exactly that `x₊` dominates `x₋` there. -/
theorem os_split (θ : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪θ x, θ y⟫ = ⟪x, y⟫) (x : E) :
    ⟪θ x, x⟫ = ‖(1 / 2 : ℝ) • (x + θ x)‖ ^ 2 - ‖(1 / 2 : ℝ) • (x - θ x)‖ ^ 2 := by
  rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real]
  have h1 : ‖θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hiso]
  rw [h1, real_inner_comm]
  simp only [Real.norm_eq_abs]
  have : |(1 / 2 : ℝ)| ^ 2 = 1 / 4 := by norm_num [abs_of_pos]
  rw [this]
  ring

/-- On a `θ`-fixed vector the reflection form is the norm: no information. -/
theorem os_fixed (θ : E →ₗ[ℝ] E) {x : E} (hx : θ x = x) : ⟪θ x, x⟫ = ‖x‖ ^ 2 := by
  rw [hx]; exact real_inner_self_eq_norm_sq x

end OS

section FrickeVacuous
open RH.Thesis RH.WeilCS RH.NaturalHodge

/-- **`W`-reflection positivity on windows is the positivity itself.** In a natural Hodge realisation the Fricke
involution fixes `U g` for every photon-free window (`F_U_fix`), so the reflection form `−B(F(Ug), Ug)` IS the Weil form.
A reflection-positive structure with `θ = W` the Fricke map cannot supply the sign: on windows it is the identity. -/
theorem weil_eq_reflection_form {C : HodgeCore} (n : NatData C) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilForm x g = -(C.B x (n.F x (C.U x g)) (C.U x g)) := by
  rw [n.F_U_fix hx hg hM]
  exact C.weil_eq x hx g hg hM

end FrickeVacuous

/-! ## Part B. The rank-4 (2,2) form: `W` swaps the planes and flips the sign -/

section Hyperbolic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The edge form on the rank-4 Hom lattice, in the splitting `J plane x dual CM plane`:
`q(a, b) = |a|² − |b|²` (the signature-(2,2) form `(108/p) n(β) − Q*(ξ)` of `shell_lattice`). -/
def qHyp (x : E × E) : ℝ := ‖x.1‖ ^ 2 - ‖x.2‖ ^ 2

/-- `W = ι = (u ↦ 1/u)` exchanges the two planes. -/
def Wswap (x : E × E) : E × E := (x.2, x.1)

/-- The grading (Krein fundamental symmetry): `+1` on the J plane, `−1` on the CM plane. -/
def Sgrade (x : E × E) : E × E := (x.1, -x.2)

theorem qHyp_Wswap (x : E × E) : qHyp (Wswap x) = -qHyp x := by
  simp [qHyp, Wswap]

/-- `W` anticommutes with the grading: the reflection that makes the form positive-semidefinite on a half is `S`, not `W`. -/
theorem Wswap_Sgrade_anticomm (x : E × E) : Wswap (Sgrade x) = -Sgrade (Wswap x) := by
  simp [Wswap, Sgrade]

/-- **A `W`-invariant subspace on which the edge form is positive semidefinite is isotropic.** -/
theorem qHyp_isotropic_of_W_invariant (S : Set (E × E)) (hW : ∀ x ∈ S, Wswap x ∈ S)
    (hpos : ∀ x ∈ S, 0 ≤ qHyp x) : ∀ x ∈ S, qHyp x = 0 := by
  intro x hx
  have h1 := hpos x hx
  have h2 := hpos _ (hW x hx)
  rw [qHyp_Wswap] at h2
  linarith

end Hyperbolic

/-! ## Part C. `Q^(X)` through the sealed `Qlevel` -/

section QX
open RH.CMStrip RH.CMStrip.StripLevel RH.ArgumentPrinciple

variable {Tg : StripTarget}

/-- **`Q^(X)`**: the window form of the level restricted to the zeros with `Re s ≥ 2 − X` (the rectangle `[2 − X, b] × [−T, T]`),
`Qlevel` of the sealed development at `a = 2 − X`. -/
noncomputable def QX (L : StripLevel Tg) (X b T : ℝ) (Φ Ψ : ℂ → ℂ) : ℂ := L.Qlevel (2 - X) b T Φ Ψ

/-- **(a) The prime-side form of `Q^(X)`** (the record's `level_explicit_truncated`, from the sealed `Qlevel_edges`): the zero
sum equals the two horizontal edges, the right vertical edge (`ζ`-free: the level's own von Mangoldt series) and the left vertical
edge `Re s = 2 − X`, which is the dual row's prime side `−(log Λ_D)'(X − iy)`. Hypotheses: `Λ` has no zero on the horizontal
edges and on the left line (the contour does not pass through a zero). -/
theorem QX_prime_side (L : StripLevel Tg) {X b T : ℝ} (hab : 2 - X ≤ b) (hb : 9 / 2 < b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, 2 - X ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = 2 - X → |s.im| ≤ T → L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QX L X b T Φ Ψ = (2 * Real.pi * Complex.I)⁻¹ *
      (L.hEdge (2 - X) b (-T) (hPair Φ Ψ) - L.hEdge (2 - X) b T (hPair Φ Ψ)
        + Complex.I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ ((b : ℂ) + y * Complex.I) *
            (Complex.log (((Real.sqrt L.q / (2 * Real.pi) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * Complex.I)
              - LSeries ⇑(WeilWindow.vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * Complex.I)))
        - Complex.I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ (((2 - X : ℝ) : ℂ) + y * Complex.I) *
            (-logDeriv (Theta.completed L.D L.coeff L.q) (2 - (((2 - X : ℝ) : ℂ) + y * Complex.I))))) :=
  L.Qlevel_edges hab hb hT hhor hleft hΦ hΨ

/-- **`Q^(X)` is the zero sum** over the zeros of `Λ_S` in the rectangle. -/
theorem QX_eq_zero_sum (L : StripLevel Tg) {X b T : ℝ} (hab : 2 - X ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc (2 - X) T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QX L X b T Φ Ψ = ∑ ρ ∈ L.zerosIn (2 - X) b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1) / Complex.I))) * Ψ ((ρ - 1) / Complex.I)) :=
  L.Qlevel_eq_zero_sum hab hT hbd hΦ hΨ

/-- **Zeros on the level's line give `Q^(X) ≥ 0`.** The converse (positivity on all `Φ` forces the line) is the visible-zeros
theorem; so a reflection-positive structure for `Q^(X)` would prove that every zero of `Λ_S` with `Re s ≥ 2 − X` and
`|Im s| ≤ T` lies on `Re s = 1`: it contains the level's strip zeros, which are the content of the problem. -/
theorem QX_self_nonneg_of_line (L : StripLevel Tg) {X b T : ℝ} (hab : 2 - X ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc (2 - X) T) (urc b T), L.Lam s ≠ 0) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    (hline : ∀ ρ ∈ L.zerosIn (2 - X) b T, ρ.re = 1) :
    0 ≤ ∑ ρ ∈ L.zerosIn (2 - X) b T, (analyticOrderNatAt L.Lam ρ : ℝ) * Complex.normSq (Φ (ρ.im : ℂ)) :=
  (L.Qlevel_self_re_nonneg hab hT hbd hΦ hline).2

end QX

/-! ## Part D. The limit step (c) and Weyl stability -/

section Limit

/-- Positive semidefiniteness of a symmetric matrix as non-negativity of its quadratic form. -/
def QuadNonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop := ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (M.mulVec v)

theorem continuous_quad {m : ℕ} (v : Fin m → ℝ) :
    Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => v ⬝ᵥ (M.mulVec v)) := by
  unfold dotProduct Matrix.mulVec
  fun_prop

/-- **Closedness of positive semidefiniteness.** If matrices `Q^(X)_p|V` (on a fixed span `V`) are eventually positive
semidefinite along a filter and converge entrywise to `Q_η|V`, then `Q_η|V` is positive semidefinite. This is the whole of
step (c): eventual positivity of the truncated forms on each fixed span, plus the (receipted) convergence
`Q^(X)_p → Q_η`, gives positivity of the target's Weil form on that span. -/
theorem quadNonneg_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ}
    {Mseq : ι → Matrix (Fin m) (Fin m) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hlim : Tendsto Mseq l (𝓝 M)) (hpos : ∀ᶠ i in l, QuadNonneg (Mseq i)) : QuadNonneg M := by
  intro v
  have h1 : Tendsto (fun i => v ⬝ᵥ ((Mseq i).mulVec v)) l (𝓝 (v ⬝ᵥ (M.mulVec v))) :=
    ((continuous_quad v).tendsto M).comp hlim
  exact ge_of_tendsto h1 (hpos.mono fun i hi => hi v)

/-- **Weyl stability, quadratic-form version.** If `qM ≥ λ qA`, the perturbation satisfies `|qE| ≤ ε qA` and `ε ≤ λ`, then
`qM + qE ≥ 0`. The receipts say why this is not available: `λ_min(Q_η|V)` against the A0-form decays like `1e-13` on spans
of support `a ≥ 3`, while the error `‖Q^(X)_p − Q_η‖` is only a few percent of the NORM. -/
theorem weyl_stability {α : Type*} (qM qA qE : α → ℝ) (lam eps : ℝ)
    (hA : ∀ v, 0 ≤ qA v) (hM : ∀ v, lam * qA v ≤ qM v) (hE : ∀ v, |qE v| ≤ eps * qA v) (hle : eps ≤ lam) :
    ∀ v, 0 ≤ qM v + qE v := by
  intro v
  have h1 := (abs_le.mp (hE v)).1
  have h2 := hM v
  have h3 : eps * qA v ≤ lam * qA v := mul_le_mul_of_nonneg_right hle (hA v)
  linarith

end Limit

/-! ## Part E. The edge table is not `W`-symmetric -/

section Edge

/-- A finite two-sided edge `g(u) = u⁻¹ Σ_{(j,m) ∈ s} c_{jm} e^{−X(ju + m/u)}`. -/
noncomputable def edge (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (X u : ℝ) : ℝ :=
  u⁻¹ * ∑ jm ∈ s, c jm * Real.exp (-X * (jm.1 * u + jm.2 / u))

/-- `ι g (u) = u⁻² g(1/u)`: the Fricke reflection `s ↔ 2 − s` on a theta-type function. -/
noncomputable def iota (f : ℝ → ℝ) (u : ℝ) : ℝ := u⁻¹ ^ 2 * f u⁻¹

/-- `ι` of the edge is the edge with the indices swapped. -/
theorem iota_edge (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (X : ℝ) {u : ℝ} (hu : u ≠ 0) :
    iota (edge s c X) u = u⁻¹ * ∑ jm ∈ s, c jm * Real.exp (-X * (jm.1 / u + jm.2 * u)) := by
  unfold iota edge
  have : ∀ jm ∈ s, c jm * Real.exp (-X * ((jm.1 : ℝ) * u⁻¹ + jm.2 / u⁻¹)) = c jm * Real.exp (-X * (jm.1 / u + jm.2 * u)) := by
    intro jm _
    congr 2
    rw [div_inv_eq_mul]; ring
  rw [Finset.sum_congr rfl this]
  field_simp

/-- **`ι g − g` for a swap-closed index set** is the edge with the antisymmetrised coefficients `c_{mj} − c_{jm}`. -/
theorem iota_edge_sub (s : Finset (ℕ × ℕ)) (hs : ∀ jm ∈ s, (jm.2, jm.1) ∈ s) (c : ℕ × ℕ → ℝ) (X : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    iota (edge s c X) u - edge s c X u =
      u⁻¹ * ∑ jm ∈ s, (c (jm.2, jm.1) - c jm) * Real.exp (-X * (jm.1 * u + jm.2 / u)) := by
  rw [iota_edge s c X hu]
  unfold edge
  have hsw : ∑ jm ∈ s, c jm * Real.exp (-X * ((jm.1 : ℝ) / u + jm.2 * u))
      = ∑ jm ∈ s, c (jm.2, jm.1) * Real.exp (-X * ((jm.1 : ℝ) * u + jm.2 / u)) := by
    refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
    · rintro ⟨a, b⟩
      constructor
      · intro h; exact hs (a, b) h
      · intro h; exact hs (b, a) h
    · intro jm _
      simp [Equiv.prodComm, add_comm]
  rw [hsw, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun jm _ => ?_
  ring

/-- The two leading odd-channel shells `(1,4),(4,1)`, with the receipted closed form `c41 = −c14/2`
(`shell_lattice` (3): `c14 = 8√(p/108) cos(2πb/27)`). -/
theorem edge_odd_two_shell (X u c14 : ℝ) (hu : u ≠ 0) :
    iota (edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X) u
      - edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X u
    = u⁻¹ * (-(3 / 2) * c14) * (Real.exp (-X * (u + 4 / u)) - Real.exp (-X * (4 * u + 1 / u))) := by
  rw [iota_edge_sub _ (by decide) _ X hu]
  simp [Finset.sum_pair]
  ring_nf

/-- **The edge is not `W`-invariant at `u = 2` unless `c14 = 0`** (for `X > 0`): the `W`-odd part is nonzero, matching the receipted
`g_odd(2) ≠ 0` (−9.9e−7 at 5003). -/
theorem edge_odd_two_shell_ne_zero {X c14 : ℝ} (hX : 0 < X) (hc : c14 ≠ 0) :
    iota (edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X) 2
      - edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X 2 ≠ 0 := by
  rw [edge_odd_two_shell X 2 c14 (by norm_num)]
  have hexp : Real.exp (-X * (4 * 2 + 1 / 2)) < Real.exp (-X * (2 + 4 / 2)) := by
    apply Real.exp_lt_exp.mpr; nlinarith
  have : Real.exp (-X * (2 + 4 / 2)) - Real.exp (-X * (4 * 2 + 1 / 2)) ≠ 0 := by linarith
  have h4 : Real.exp (-X * (2 + 4 / 2)) - Real.exp (-X * (4 * 2 + 1 / 2)) ≠ 0 := this
  intro h
  have : (2 : ℝ)⁻¹ * (-(3 / 2) * c14) * (Real.exp (-X * (2 + 4 / 2)) - Real.exp (-X * (4 * 2 + 1 / 2))) = 0 := by
    simpa using h
  rcases mul_eq_zero.mp this with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · norm_num at h6
    · apply hc; linarith
  · exact h4 h5

end Edge

/-! ## Part F. The curves source -/

section Curves
open RH.Thesis RH.WeilCS

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The primitive part of a class: its projection to `H^⊥` along `H`. -/
noncomputable def prim (B : LinearMap.BilinForm ℝ V) (H D : V) : V := D - (B D H / B H H) • H

theorem prim_orth {B : LinearMap.BilinForm ℝ V} {H : V} (hpos : 0 < B H H) (D : V) :
    B (prim B H D) H = 0 := by
  unfold prim
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **Hodge index gives a non-positive primitive square**: the Hodge data of one curve level (or of any level) makes
`−B(D⊥, D⊥)` a non-negative real for EVERY class `D`. -/
theorem hodge_prim_nonpos {B : LinearMap.BilinForm ℝ V} {H : V} (hpos : 0 < B H H) (hH : HodgeHyp B H) (D : V) :
    B (prim B H D) (prim B H D) ≤ 0 :=
  hH _ (prim_orth hpos D)

/-- `a` is realised as `−B(D⊥, D⊥)` by SOME Hodge datum (a symmetric form with an ample photon class). -/
def IsHodgeNeg (a : ℝ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (B : LinearMap.BilinForm ℝ V) (H D : V),
    0 < B H H ∧ HodgeHyp B H ∧ a = -(B (prim B H D) (prim B H D))

theorem IsHodgeNeg.nonneg {a : ℝ} (h : IsHodgeNeg a) : 0 ≤ a := by
  obtain ⟨V, _, _, B, H, D, hpos, hH, rfl⟩ := h
  have := hodge_prim_nonpos hpos hH D
  linarith

/-- **The curve-tower statement**: every photon-free window's Weil value is a limit of Hodge negatives (one curve level per
term of the sequence; no linearity of `g ↦ D_n(g)` is asked). -/
def CurveTowerLimit : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∃ a : ℕ → ℝ, (∀ n, IsHodgeNeg (a n)) ∧ Tendsto a atTop (𝓝 (weilForm x g))

theorem rh_of_curveTowerLimit (h : CurveTowerLimit) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  obtain ⟨a, ha, hlim⟩ := h x hx g hg hM
  exact ge_of_tendsto' hlim fun n => (ha n).nonneg

/-- Every non-negative real is a Hodge negative (the rank-2 model `B = diag(1, −1)`, `H = (1,0)`, `D = (0, √a)`). -/
theorem isHodgeNeg_of_nonneg {a : ℝ} (ha : 0 ≤ a) : IsHodgeNeg a := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance,
    LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ => p.1 * q.1 - p.2 * q.2)
      (by intro a b c; simp; ring) (by intro k a c; simp; ring)
      (by intro a b c; simp; ring) (by intro k a c; simp; ring), (1, 0), (0, Real.sqrt a), ?_, ?_, ?_⟩
  · simp
  · intro D hD
    simp at hD ⊢
    nlinarith [sq_nonneg D.2]
  · unfold prim
    simp [Real.sq_sqrt ha, Real.mul_self_sqrt ha]

/-- **The curve-tower statement is exactly RH**: given RH the constant sequence works. So the content of a curves proof is the
CONSTRUCTION of the classes `D_n(g)` (a map from windows to the Néron–Severi group of `C_n × C_n` whose primitive square tends
to `W(g)`), never the limit step. -/
theorem curveTowerLimit_of_rh (h : _root_.RiemannHypothesis) : CurveTowerLimit := by
  intro x hx g hg hM
  have hpf : 0 ≤ weilForm x g := by
    have := (RH.Hub.leaf_iff_photonFree).mp ((RH.Hub.leaf_iff_mathlibRH).mpr h)
    exact this x hx g hg hM
  exact ⟨fun _ => weilForm x g, fun _ => isHodgeNeg_of_nonneg hpf, tendsto_const_nhds⟩

end Curves

end RH.DoorCascade
