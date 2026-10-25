import OAI.Bridge.WardGrassmann
import OAI.Bridge.PhotonCollective
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Cornering the Grassmann route (2026-10-22)

`WardGrassmann` reduces RH to `WardConvergence`: the Ward-renormalized Grassmann products
`R_n(s) = ∏_{p<n}(1 − p^{−s}) · e^{K_{log n}(s)}` converge locally uniformly on `Re s > ½`. This file corners that
input.

* `eulerPartial_ne_zero`, `wardProduct_ne_zero` (**proved**): every finite Grassmann product is zero-free on
  `Re s > 0`. Each prime factor `1 − p^{−s}` vanishes only on `Re s = 0` (Pauli / Lee–Yang, one prime at a time), and
  the Ward factor is an exponential. So every finite stage already has no zero anywhere in the strip.
* `wardConvergence_of_bounded` (**proved**, Vitali via `TauCeti.vitali`): if the family `{R_n}` is locally bounded on
  `Re s > ½`, it converges locally uniformly there. Pointwise convergence on `Re s > 1` is `tendsto_wardProduct`.
* `bounded_of_wardConvergence` (**proved**): conversely, locally uniform convergence gives local boundedness.
* `wardConvergence_iff_bounded`, `riemannHypothesis_of_wardBounded` (**proved**).

So the Grassmann route needs exactly one thing beyond what is proved: **a bound on `|R_n(s)|`, uniform in `n`, on each
compact subset of `Re s > ½`** (`WardBounded`). Every finite product is zero-free; the missing piece is control of the
whole product over all the primes at once, not any single prime.

**Plücker on the levels** (`collective_plucker`, **proved**). The levels' collective kernel
`D(a, b) = ∫_0^∞ C_j(a + b) j^{(b−a)/2 − 1} dj = Λ_b(a) Λ_b(b)` (`PhotonCollective.double_mellin`) is rank one, so it
satisfies every Plücker relation `D(a,b) D(c,d) = D(a,d) D(c,b)` (in particular the thesis's symmetric-square relation
`φ₋₄ φ₀ = φ₋₂²`, `16_riemann_hypothesis/sage/67`). These hold identically: at a zero `ρ` of `Λ_b` the whole row
`D(ρ, ·)` vanishes and every relation still holds. So Plücker relations alone do not exclude zeros.
-/

namespace OAI

noncomputable section
open Complex Filter Topology Set

namespace Bridge.Corner
open Bridge.WardGrassmann

/-- **One prime factor vanishes only on `Re s = 0`.** -/
theorem prime_factor_ne_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re] at h1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  linarith

/-- **Every finite Grassmann product is zero-free on `Re s > 0`.** -/
theorem eulerPartial_ne_zero (n : ℕ) {s : ℂ} (hs : 0 < s.re) : eulerPartial n s ≠ 0 := by
  unfold eulerPartial
  refine Finset.prod_ne_zero_iff.mpr fun p hp => prime_factor_ne_zero ?_ hs
  exact (Nat.prime_of_mem_primesBelow hp).two_le

/-- **Every Ward product is zero-free on `Re s > 0`.** -/
theorem wardProduct_ne_zero (n : ℕ) {s : ℂ} (hs : 0 < s.re) : wardProduct n s ≠ 0 :=
  mul_ne_zero (eulerPartial_ne_zero n hs) (Complex.exp_ne_zero _)

/-- **The cornered input:** the Ward products are locally bounded on `Re s > ½`. -/
def WardBounded : Prop := TauCeti.IsLocallyBoundedOn (fun n s => wardProduct n s) Uh

lemma isOpen_Uh : IsOpen Uh := isOpen_lt continuous_const Complex.continuous_re

lemma accPt_two : AccPt (2 : ℂ) (𝓟 D1) := by
  rw [accPt_iff_nhds]
  intro U hU
  have h2 : (2 : ℂ) ∈ D1 := by show (1 : ℝ) < (2 : ℂ).re; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (isOpen_D1.mem_nhds h2))
  refine ⟨(2 : ℂ) + ((ε / 2 : ℝ) : ℂ), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith

/-- **Vitali:** locally bounded Ward products converge locally uniformly on `Re s > ½`. -/
theorem wardConvergence_of_bounded (hb : WardBounded) : WardConvergence := by
  have hconn : IsPreconnected Uh := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hD : D1 ⊆ Uh := fun s hs => by
    have : (1 : ℝ) < s.re := hs
    show (1 : ℝ) / 2 < s.re
    linarith
  obtain ⟨g, _, hg⟩ := TauCeti.vitali isOpen_Uh hconn
    (fun n => (wardProduct_differentiable n).differentiableOn) hb hD
    (show (2 : ℂ) ∈ Uh by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) accPt_two
    (fun z hz => ⟨_, tendsto_wardProduct hz⟩)
  exact ⟨g, hg⟩

/-- **Conversely**, locally uniform convergence makes the family locally bounded. -/
theorem bounded_of_wardConvergence (h : WardConvergence) : WardBounded := by
  obtain ⟨F, hF⟩ := h
  have hFc : ContinuousOn F Uh :=
    hF.continuousOn (Frequently.of_forall fun n => (wardProduct_differentiable n).continuous.continuousOn)
  intro K hKU hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hFc.mono hKU)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Uh).mp hF K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu 1 one_pos)
  have hfin : ∀ n, ∃ C, ∀ z ∈ K, ‖wardProduct n z‖ ≤ C := fun n =>
    hK.exists_bound_of_continuousOn (wardProduct_differentiable n).continuous.continuousOn
  choose C hC using hfin
  refine ⟨max (B + 1) (∑ m ∈ Finset.range N, |C m|), fun n z hz => ?_⟩
  by_cases hn : N ≤ n
  · have hd := hN n hn z hz
    rw [dist_eq_norm] at hd
    have htri : ‖wardProduct n z‖ ≤ ‖F z‖ + ‖F z - wardProduct n z‖ := by
      calc ‖wardProduct n z‖ = ‖F z - (F z - wardProduct n z)‖ := by ring_nf
        _ ≤ ‖F z‖ + ‖F z - wardProduct n z‖ := norm_sub_le _ _
    calc ‖wardProduct n z‖ ≤ B + 1 := by linarith [hB z hz]
      _ ≤ _ := le_max_left _ _
  · push Not at hn
    calc ‖wardProduct n z‖ ≤ C n := hC n z hz
      _ ≤ |C n| := le_abs_self _
      _ ≤ ∑ m ∈ Finset.range N, |C m| :=
          Finset.single_le_sum (f := fun m => |C m|) (fun m _ => abs_nonneg _) (Finset.mem_range.mpr hn)
      _ ≤ _ := le_max_right _ _

/-- **The corner:** the Grassmann route's input is exactly local boundedness. -/
theorem wardConvergence_iff_bounded : WardConvergence ↔ WardBounded :=
  ⟨bounded_of_wardConvergence, wardConvergence_of_bounded⟩

/-- **RH from locally bounded Ward products.** -/
theorem riemannHypothesis_of_wardBounded (hb : WardBounded) : RiemannHypothesis :=
  riemannHypothesis_of_wardConvergence (wardConvergence_of_bounded hb)

/-- **The Plücker relations of the levels' collective kernel.** For `a, b, c, d` in the critical strip,
`D(a,b) D(c,d) = D(a,d) D(c,b)` with `D(a, b) = ∫_0^∞ C_j(a+b) j^{(b−a)/2−1} dj`. -/
theorem collective_plucker {a b c d : ℂ} (ha : 0 < a.re ∧ a.re < 1) (hb : 0 < b.re ∧ b.re < 1)
    (hc : 0 < c.re ∧ c.re < 1) (hd : 0 < d.re ∧ d.re < 1) :
    mellin (fun j => PhotonCollective.conn j (a + b)) ((b - a) / 2) *
        mellin (fun j => PhotonCollective.conn j (c + d)) ((d - c) / 2) =
      mellin (fun j => PhotonCollective.conn j (a + d)) ((d - a) / 2) *
        mellin (fun j => PhotonCollective.conn j (c + b)) ((b - c) / 2) := by
  have key : ∀ u v : ℂ, 0 < u.re → u.re < 1 → 0 < v.re → v.re < 1 →
      mellin (fun j => PhotonCollective.conn j (u + v)) ((v - u) / 2) =
        Bridge.PhotonLevels.PhotonTarget.completed Bridge.PhotonEta0.photonTargetEta0 u *
          Bridge.PhotonLevels.PhotonTarget.completed Bridge.PhotonEta0.photonTargetEta0 v := by
    intro u v hu0 hu1 hv0 hv1
    have e1 : (u + v) / 2 - (v - u) / 2 = u := by ring
    have e2 : (u + v) / 2 + (v - u) / 2 = v := by ring
    have h := (PhotonCollective.double_mellin (s := u + v) (z := (v - u) / 2)
      (by rw [e1]; exact hu0) (by rw [e1]; exact hu1) (by rw [e2]; exact hv0) (by rw [e2]; exact hv1)).2
    rw [h, e1, e2]
  rw [key a b ha.1 ha.2 hb.1 hb.2, key c d hc.1 hc.2 hd.1 hd.2, key a d ha.1 ha.2 hd.1 hd.2,
    key c b hc.1 hc.2 hb.1 hb.2]
  ring

end Bridge.Corner

end

end OAI

#print axioms OAI.Bridge.Corner.wardProduct_ne_zero
#print axioms OAI.Bridge.Corner.wardConvergence_iff_bounded
#print axioms OAI.Bridge.Corner.riemannHypothesis_of_wardBounded
#print axioms OAI.Bridge.Corner.collective_plucker
