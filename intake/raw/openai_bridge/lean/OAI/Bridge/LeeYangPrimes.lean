import OAI.Bridge.LevelTower
import OAI.Bridge.GraphRH

/-!
# Lee–Yang over the primes, and the window tail (2026-10-21)

Tom's Lee–Yang route (`thesis_final/14_number_theory/rh_proof/lean/RHProof/LeeYang.lean`, `SchurClosure.lean`),
put on the Bridge's own local factors. Each prime is a site with fugacity `z_p = p^{½−s}`. The squeezed local
factor `1 − a p^{−s} + p·p^{−2s}` (`PhotonRenorm.heckePoly`, `a² ≤ 4p`) is the site polynomial `1 − c z_p + z_p²` with
`c = a/√p`, `c² ≤ 4`.

Proved here (standard axioms):
* `site`: **base case.** `1 − c w + w²` with `c² ≤ 4` has no zero with `|w| < 1` (`PhotonRenorm.quad_ne_zero`).
* `prod_sites`: **induction step.** Over any finite set of sites the product is Lee–Yang, i.e. nonzero whenever every
  `|z_i| < 1`. Proved by `Finset.induction_on`: empty product `1`, then one site at a time.
* `site_eq_heckePoly`: at `z_p = p^{½−s}` the site polynomial is exactly `heckePoly a p s`.
* `euler_sites_nonzero`: for `Re s > ½` every `|z_p| = p^{½−Re s} < 1`, so every finite product of squeezed prime
  factors is nonzero there.

This is the induction, and it holds at every finite stage. It does not reach the zeros. The finite stages are
(inverse) partial Euler products, which represent the L-function only for `Re s > 1`. Their convergence on
`Re s > ½` is the Deep Riemann Hypothesis, stronger than RH.

**The window tail.** The photon levels do reach the strip: `LevelTower` and the front give convergence on
`Re s > ½`. Each is multiplicative only below its window `N_k`. After Ward, the one non-multiplicative piece is the
window tail `Δ` in `PhotonLevel.R_sub_L_eq`. `TailSubordinate` is the statement that the tail never breaks the
level's nonvanishing on the boxes. It is the hypothesis of `LevelTower.riemannHypothesis_of_level_boxes`, named in
these terms, and `riemannHypothesis_of_tailSubordinate` gives RH from it.

**Open.** By the front (`PhotonFrontAny.photon_zero_pinned_eta0`), the level zeros in the boxes are pinned to zeros of
`L(η₀)`. So `TailSubordinate` holds exactly when `L(η₀) = ζ·L(χ₋₃)` has no zeros on the boxes, with the mild growth
`OpenAI`'s `polynomial_reciprocal_bound` supplies once it does. This is RH for `ζ·L(χ₋₃)`. It is not proved here.
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.LeeYangPrimes
open SevenEighths SevenEighths.HeckeFamily Bridge.PhotonRenorm Bridge.PhotonWallBox Bridge.LevelTower
  Bridge.PhotonLevelSignal Bridge.PhotonEta0 Bridge.PhotonLevels

/-- **Lee–Yang on the open polydisc:** nonzero whenever every fugacity has `|z_i| < 1`. -/
def LeeYang {ι : Type*} (P : (ι → ℂ) → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) → P z ≠ 0

/-- **Base case: one squeezed site.** -/
theorem site (c : ℝ) (hc : c ^ 2 ≤ 4) {w : ℂ} (hw : ‖w‖ < 1) : 1 - (c : ℂ) * w + w ^ 2 ≠ 0 := by
  have h := quad_ne_zero (a := c) (p := 1) one_pos (by linarith) (T := w)
    (by nlinarith [norm_nonneg w])
  simpa using h

/-- **The induction over sites.** -/
theorem prod_sites {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ F, c i ^ 2 ≤ 4) :
    LeeYang (fun z : ι → ℂ => ∏ i ∈ F, (1 - (c i : ℂ) * z i + z i ^ 2)) := by
  intro z hz
  show (∏ i ∈ F, (1 - (c i : ℂ) * z i + z i ^ 2)) ≠ 0
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.prod_insert hj]
    exact mul_ne_zero (site (c j) (hc j (Finset.mem_insert_self j F)) (hz j))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

/-- The fugacity of the prime `p` at `s`: `z_p = p^{½−s}`. -/
def fugacity (p : ℕ) (s : ℂ) : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - s)

theorem norm_fugacity {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖fugacity p s‖ = (p : ℝ) ^ ((1 / 2 : ℝ) - s.re) := by
  rw [fugacity, Complex.norm_natCast_cpow_of_pos hp]
  congr 1
  simp

theorem norm_fugacity_lt_one {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 1 / 2 < s.re) : ‖fugacity p s‖ < 1 := by
  rw [norm_fugacity (zero_lt_one.trans hp)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (by linarith)

/-- **The site polynomial at `z_p = p^{½−s}` is the local Hecke polynomial.** -/
theorem site_eq_heckePoly (a : ℝ) {p : ℕ} (hp : 0 < p) (s : ℂ) :
    1 - ((a / Real.sqrt p : ℝ) : ℂ) * fugacity p s + fugacity p s ^ 2 = heckePoly a p s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsq : (((Real.sqrt p : ℝ)) : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      Complex.ofReal_cpow hpr.le]
    norm_num
  have hz : fugacity p s = ((Real.sqrt p : ℝ) : ℂ) * (p : ℂ) ^ (-s) := by
    rw [fugacity, hsq, ← Complex.cpow_add _ _ hp0]
    ring_nf
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpr).ne'
  have hs2 : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpr.le]; norm_cast
  unfold heckePoly
  rw [hz]
  push_cast
  field_simp
  rw [hs2]
  ring

/-- **Every finite product of squeezed prime factors is nonzero on `Re s > ½`**, through the Lee–Yang induction. -/
theorem euler_sites_nonzero (F : Finset ℕ) (a : ℕ → ℝ) (hF : ∀ p ∈ F, 1 < p)
    (ha : ∀ p ∈ F, a p ^ 2 ≤ 4 * p) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∏ p ∈ F, heckePoly (a p) p s ≠ 0 := by
  classical
  have hc : ∀ p ∈ F, (a p / Real.sqrt p) ^ 2 ≤ 4 := fun p hp => by
    have hpr : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans (hF p hp))
    rw [div_pow, Real.sq_sqrt hpr.le, div_le_iff₀ hpr]
    exact ha p hp
  have hLY := prod_sites F (fun p => a p / Real.sqrt p) hc
  -- fugacities off `F` are set to `0`
  set z : ℕ → ℂ := fun p => if p ∈ F then fugacity p s else 0
  have hz : ∀ p, ‖z p‖ < 1 := fun p => by
    by_cases hp : p ∈ F
    · simp only [z, if_pos hp]; exact norm_fugacity_lt_one (hF p hp) hs
    · simp [z, hp]
  have h := hLY z hz
  have e : ∏ p ∈ F, (1 - (((a p / Real.sqrt p : ℝ)) : ℂ) * z p + z p ^ 2) =
      ∏ p ∈ F, heckePoly (a p) p s :=
    Finset.prod_congr rfl fun p hp => by
      simp only [z, if_pos hp]
      exact site_eq_heckePoly (a p) (zero_lt_one.trans (hF p hp)) s
  rw [← e]
  exact h

/-! ## Every level's own sites (GraphRH → Lee–Yang) -/

/-- **Lee–Yang on a level's own local data.** Deligne (`GraphRH.deligne_sq_le`, `λ_f(ℓ)² ≤ 4ℓ`) puts every cusp
eigenvalue of every level in the squeezed range, so the Lee–Yang induction runs over any finite set of primes. -/
theorem level_sites_nonzero (L : CMWindow.Level) (f : L.ι) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 1 / 2 < s.re) : ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0 :=
  euler_sites_nonzero F (L.lam f) (fun p hp => (hF p hp).one_lt)
    (fun p hp => GraphRH.deligne_sq_le L f (hF p hp)) hs

/-- **The whole level:** the product over all cusp forms and any finite set of primes is Lee–Yang on `Re s > ½`.
At one prime this is `GraphRH.level_graphRH`. -/
theorem level_euler_sites_nonzero (L : CMWindow.Level) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 1 / 2 < s.re) : ∏ f, ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun f _ => level_sites_nonzero L f F hF hs

/-! ## The window tail -/

section Tail
variable (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ}

/-- **The window tail is subordinate:** on every box `[½ + ω, 3] × [−√(5 log N_k), √(5 log N_k)]`, the level's
reciprocal extends analytically (its pole at `s = 1`, the photon, becomes a zero) and stays below `M e^{(Im w)²/2}`,
with one `M` per `ω`. This is the hypothesis of `LevelTower.riemannHypothesis_of_level_boxes`. -/
def TailSubordinate : Prop :=
  ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∃ Gt : ℂ → ℂ,
    DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N)) ∧
    (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
    ∀ w ∈ box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)

/-- **RH from the subordinate tail**, through the level tower, the boxes, `RHTie` and OpenAI's chain at `½`. -/
theorem riemannHypothesis_of_tailSubordinate (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (htail : TailSubordinate levels) : RiemannHypothesis :=
  riemannHypothesis_of_level_boxes levels hα hS hN hq htail

end Tail

end Bridge.LeeYangPrimes

end

end OAI

#print axioms OAI.Bridge.LeeYangPrimes.prod_sites
#print axioms OAI.Bridge.LeeYangPrimes.site_eq_heckePoly
#print axioms OAI.Bridge.LeeYangPrimes.euler_sites_nonzero
#print axioms OAI.Bridge.LeeYangPrimes.riemannHypothesis_of_tailSubordinate
#print axioms OAI.Bridge.LeeYangPrimes.level_euler_sites_nonzero
