import Mathlib
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_LineCount_Wire
import Theorems.Thm_riemannHypothesis_of_re_logDeriv_xi_nonneg
import Theorems.Thm_zeroFree_of_re_logDeriv_xi_nonneg
import Theorems.Thm_rungs_iff_zeroFree

/-!
# The map over the rungs

The rung `D` (`2 < D ≤ 4`) of the fold is the line `Re w = D/4`; the rungs in `(D, 4]` are definite exactly when every
zero of `ξ` has real part at most `D/4` (`rungs_iff_zeroFree`). This file states the map over the rungs as a
reproducing-kernel realisation: at rung `D`, a complex inner product space `E` and a map `U` from the points to the right
of the midpoint into `E` whose Gram kernel is the rung kernel
`K_D(s, t) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − D/2)`.
On the diagonal `K_D(s, s) = Re ξ'/ξ(s) / (Re s − D/4)`, so a realisation makes `Re ξ'/ξ ≥ 0` right of the midpoint;
the sealed Lagarias criterion and `rungs_iff_zeroFree` then give the rungs above `D` and, over all rungs, RH.
`rungMap_all` is the input of the route; `rungMap_of_zeroFree` is the converse of `zeroFree_of_rungMap`, so that the
map at rung `D` is equivalent to the zero-free region `Re s > D/4`.
-/

noncomputable section

open RH.Thesis RH.Thesis.Xi Complex

namespace RH.RungRoute

/-- The rung kernel `K_D(s, t) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − D/2)`. Proof path: the rung route through
Lagarias's criterion; the kernel whose realisation at every rung gives `Re ξ'/ξ ≥ 0` right of `Re s = 1/2`. -/
def rungKernel (D : ℝ) (s t : ℂ) : ℂ :=
  (logDeriv xi s + starRingEnd ℂ (logDeriv xi t)) / (s + starRingEnd ℂ t - (D : ℂ) / 2)

/-- The map at rung `D`: a complex inner product space `E` and `U : ℂ → E` with `⟪U t, U s⟫ = K_D(s, t)` for all `s, t`
with real part above `D/4` and `ξ s, ξ t ≠ 0`. Proof path: the rung route through Lagarias's criterion; the realisation
asked at each rung `D ∈ (2, 4]`. -/
def RungMap (D : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (U : ℂ → E),
    ∀ s t : ℂ, D / 4 < s.re → D / 4 < t.re → xi s ≠ 0 → xi t ≠ 0 → inner ℂ (U t) (U s) = rungKernel D s t

/-- On the diagonal the rung kernel is the real number `2 Re ξ'/ξ(s) / (2 Re s − D/2)`. Proof path: the rung route
through Lagarias's criterion; the diagonal of the rung kernel, which carries `Re ξ'/ξ`. -/
theorem rungKernel_self (D : ℝ) (s : ℂ) :
    rungKernel D s s = ((2 * (logDeriv xi s).re / (2 * s.re - D / 2) : ℝ) : ℂ) := by
  unfold rungKernel
  rw [Complex.add_conj, Complex.add_conj]
  push_cast
  ring

/-- A map at rung `D` makes `Re ξ'/ξ(s) ≥ 0` at every `s` with `Re s > D/4` and `ξ s ≠ 0`. Proof path: the rung route
through Lagarias's criterion; the positivity the realisation gives right of the midpoint. -/
theorem re_logDeriv_xi_nonneg_of_rungMap {D : ℝ} (h : RungMap D) {s : ℂ} (hs : D / 4 < s.re) (hx : xi s ≠ 0) :
    0 ≤ (logDeriv xi s).re := by
  obtain ⟨E, _, _, U, hU⟩ := h
  have h1 := hU s s hs hs hx hx
  rw [rungKernel_self, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖U s‖ ^ 2 = 2 * (logDeriv xi s).re / (2 * s.re - D / 2) := by
    rw [← RCLike.ofReal_pow] at h1
    exact RCLike.ofReal_injective h1
  have hden : 0 < 2 * s.re - D / 2 := by linarith
  have h3 : 0 ≤ 2 * (logDeriv xi s).re / (2 * s.re - D / 2) := h2 ▸ sq_nonneg _
  have h4 := (div_nonneg_iff.mp h3).resolve_right (fun h => by linarith [h.2])
  linarith [h4.1]

/-- A map at rung `D` puts every zero of `ξ` at real part at most `D/4`. Proof path: the rung route through Lagarias's
criterion; the zero-free region `Re s > D/4` from the map at rung `D`. -/
theorem zeroFree_of_rungMap {D : ℝ} (h : RungMap D) (u : XiZeros) : u.val.re ≤ D / 4 :=
  zeroFree_of_re_logDeriv_xi_nonneg (fun _ hs hx => re_logDeriv_xi_nonneg_of_rungMap h hs hx) u

/-- For `2 ≤ D ≤ 4`, a map at rung `D` makes every rung in `(D, 4]` definite. Proof path: the rung route through
Lagarias's criterion; the map at one rung certifies every rung above it. -/
theorem rungDefinite_of_rungMap {D : ℝ} (h2 : 2 ≤ D) (h4 : D ≤ 4) (h : RungMap D) :
    ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D' :=
  (rungs_iff_zeroFree h2 h4).2 (zeroFree_of_rungMap h)

/-- A map at every rung `D ∈ (2, 4]` gives the Riemann hypothesis. Proof path: the rung route through Lagarias's
criterion; the door of the rung route. -/
theorem riemannHypothesis_of_rungMaps (h : ∀ D : ℝ, 2 < D → D ≤ 4 → RungMap D) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_re_logDeriv_xi_nonneg fun s hs hx => ?_
  have hD2 : 2 < min 4 (2 * s.re + 1) := lt_min (by norm_num) (by linarith)
  have hDs : min 4 (2 * s.re + 1) / 4 < s.re := by
    rcases le_total 4 (2 * s.re + 1) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  exact re_logDeriv_xi_nonneg_of_rungMap (h _ hD2 (min_le_left _ _)) hDs hx

/-- A map at every rung `D ∈ (2, 4]`. Proof path: the rung route through Lagarias's criterion; the single input, from
which `riemannHypothesis_of_rungMaps` concludes `RiemannHypothesis`. -/
theorem rungMap_all : ∀ D : ℝ, 2 < D → D ≤ 4 → RungMap D := by
  sorry

/-- If every zero of `ξ` has real part at most `D/4`, there is a map at rung `D`. Proof path: the rung route through
Lagarias's criterion; the converse of `zeroFree_of_rungMap`, so the map at rung `D` is equivalent to the zero-free region
`Re s > D/4`. -/
theorem rungMap_of_zeroFree {D : ℝ} (h : ∀ u : XiZeros, u.val.re ≤ D / 4) : RungMap D := by
  sorry

/-- The Riemann hypothesis from `rungMap_all`. Proof path: the rung route through Lagarias's criterion; the door applied
to its input. -/
theorem riemannHypothesis_of_rungMap_all : _root_.RiemannHypothesis :=
  riemannHypothesis_of_rungMaps rungMap_all

end RH.RungRoute

end

#print axioms RH.RungRoute.rungKernel_self
#print axioms RH.RungRoute.re_logDeriv_xi_nonneg_of_rungMap
#print axioms RH.RungRoute.zeroFree_of_rungMap
#print axioms RH.RungRoute.rungDefinite_of_rungMap
#print axioms RH.RungRoute.riemannHypothesis_of_rungMaps
#print axioms RH.RungRoute.riemannHypothesis_of_rungMap_all
