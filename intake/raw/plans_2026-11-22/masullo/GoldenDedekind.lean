import RH_StoppedHole
import Vendor.Whole.Nov08.GoldenResidue

/-!
# Masullo's Dedekind-zeta target at the golden field

`DedekindZetaZerosOnLine` (mccorvie/riemann-masullo `Statements.lean`, copied in the shape below) asks, for every number field
`K` and every meromorphic `f` on `ℂ` equal to `dedekindZeta K` on `Re s > 1`, that every point of the open critical strip where
`f` has positive order lie on `Re s = ½`. At `K = ℚ(√5)` (`RH.GoldenResidue.K`) it follows from the GRH root statement
`RH.AlpoClose.EveryCharacter`: `ζ_{ℚ(√5)} = ζ · L(χ₅)` on `Re s > 1` (`RH.GoldenResidue.dedekindZeta_eq`), the identity theorem
for meromorphic functions on `ℂ ∖ {1}` makes `f` agree with `ζ · L(χ₅)` near every point, and a zero of `ζ · L(χ₅)` in the strip
is a zero of `ζ` or of `L(χ₅)`, on the line by GRH.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MasulloGolden

open Filter Topology NumberField RH.GoldenResidue Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- `χ₅` is primitive: its conductor divides the prime `5` and is not `1`, since `χ₅ ≠ 1`. -/
theorem chi5_isPrimitive : RH.Golden.chi5.IsPrimitive := by
  have hd := RH.Golden.chi5.conductor_dvd_level
  have h1 : RH.Golden.chi5.conductor ≠ 1 := fun h =>
    chi5_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h)
  rcases (Nat.dvd_prime Nat.prime_five).1 hd with h | h
  · exact absurd h h1
  · exact h

/-- `ζ · L(χ₅)` is analytic at every `z ≠ 1`. -/
theorem analyticAt_zetaL {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ (fun w => riemannZeta w * DirichletCharacter.LFunction RH.Golden.chi5 w) z := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hζ : AnalyticAt ℂ riemannZeta z :=
    (DifferentiableOn.analyticAt (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      (hU.mem_nhds hz))
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction RH.Golden.chi5) z :=
    (DirichletCharacter.differentiable_LFunction chi5_ne_one).analyticAt z
  exact hζ.mul hL

/-- **Masullo's `DedekindZetaZerosOnLine` at `K = ℚ(√5)`, from GRH**: for every meromorphic `f` on `ℂ` with `f = ζ_{ℚ(√5)}` on
`Re s > 1`, every `s` with `0 < Re s < 1` at which `f` has positive order has `Re s = ½`. On the proof path: the golden field's
Dedekind zeta through the GRH root statement. -/
theorem golden_dedekindZeta_zeros_re (h : RH.AlpoClose.EveryCharacter) (f : ℂ → ℂ)
    (hf : MeromorphicOn f Set.univ) (hfK : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hord : 0 < meromorphicOrderAt f s) : s.re = 1 / 2 := by
  set g : ℂ → ℂ := fun w => riemannZeta w * DirichletCharacter.LFunction RH.Golden.chi5 w with hg
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  -- `f − g` is meromorphic on `ℂ ∖ {1}` and vanishes near `2`, so it vanishes near every point of `ℂ ∖ {1}`.
  have hmer : MeromorphicOn (f - g) ({1}ᶜ : Set ℂ) := fun z hz =>
    (hf z (Set.mem_univ z)).sub (analyticAt_zetaL hz).meromorphicAt
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have htop2 : meromorphicOrderAt (f - g) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem] with w hw
    simp only [Pi.sub_apply, hg]
    rw [hfK w hw, dedekindZeta_eq w hw, sub_self]
  have htops : meromorphicOrderAt (f - g) s = ⊤ := by
    by_contra hne
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected hconn hs1 h2 hne htop2
  have hfg : f =ᶠ[𝓝[≠] s] g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htops] with w hw
    exact sub_eq_zero.1 hw
  -- so `g` has positive order at `s`, and `g` is analytic there: `g s = 0`.
  have hgord : 0 < meromorphicOrderAt g s := by rwa [← meromorphicOrderAt_congr hfg]
  have hga := analyticAt_zetaL hs1
  have hgs : g s = 0 := by
    by_contra hne
    have h0' : analyticOrderAt g s = 0 := hga.analyticOrderAt_eq_zero.2 hne
    rw [hga.meromorphicOrderAt_eq, h0'] at hgord
    simp at hgord
  rcases mul_eq_zero.1 hgs with hz | hz
  · refine RH.AlpoClose.riemannHypothesis_of_everyCharacter h s hz ?_ hs1
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at h0
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · exact RH.GRHWire.grhChi_of_everyCharacter h RH.Golden.chi5 chi5_isPrimitive s h0 h1 hz

/-- The same from the outside proof's two inputs (`RH.AlpoTopShape.everyCharacter_of_vWin_hyps`). -/
theorem golden_dedekindZeta_zeros_re_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) (f : ℂ → ℂ)
    (hf : MeromorphicOn f Set.univ) (hfK : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hord : 0 < meromorphicOrderAt f s) : s.re = 1 / 2 :=
  golden_dedekindZeta_zeros_re (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) f hf hfK s h0 h1 hord

end RH.MasulloGolden
