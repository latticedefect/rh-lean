import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov19.HeatStep
import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov16.HorizonWindow
import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov16.Winding
import Vendor.Whole.Nov17.HeckeReality
import Vendor.Whole.Nov20.AlpoClose
import Theorems.Thm_RH_Connections_rungDefinite_all_iff_rh
import Theorems.Thm_RH_Counting_D_rh_iff_strip
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip
import Theorems.Thm_RH_Paths_Scattering_rh_iff_resonances_quarter
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Theorems.Thm_RH_riemann_hypothesis

/-!
# The Kerr picture from any proof of the Riemann hypothesis

`KerrPicture` bundles the right-hand sides of the record's equivalences `RiemannHypothesis ↔ X` that read the zeros
of `ζ` as black-hole, light-cone and scattering data. `kerrPicture_of_rh` turns any `h : RiemannHypothesis` into the
whole picture; `kerrPicture_iff_rh` says the picture is RH.
-/

noncomputable section

namespace RH.KerrOfRH

open Complex

/-- The Kerr / spacetime reading of the zeros of `ζ`: each field is a statement the record proves equivalent to
Mathlib's `RiemannHypothesis`. On the proof path it is the dictionary that any proof of the root makes unconditional. -/
structure KerrPicture : Prop where
  /-- Every zero of `ξ` has its Hecke pair `q^ρ + q^{1−ρ}` within the Ramanujan circle `|·|² ≤ 4q` at every prime `q`. -/
  pairs_within : ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime → RH.BoundGivesHeat.PairWithin p u.val
  /-- Every zero of `ξ` pays its heat by its turn at every prime `q`:
  `sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ · log q)`. -/
  heat_paid_by_turn : ∀ u : RH.Thesis.Xi.XiZeros, ∀ p : ℕ, p.Prime →
    Real.sinh ((u.val.re - 1 / 2) * Real.log p) ^ 2 ≤ Real.sin (u.val.im * Real.log p) ^ 2
  /-- The window form of the Ramanujan bound `W(T_q v) ≤ 4q · W(v)` holds at every prime `q`. -/
  ramanujan_at : ∀ q : ℕ, q.Prime → RH.BoundGivesHeat.RamanujanAt q
  /-- The record's Ramanujan bound holds. -/
  ramanujan_bound : RH.Companion.RamanujanBound
  /-- At every integer level `n ≥ 4`, every zero pair off the line pays its heat with its own cold. -/
  pays_heat : ∀ n : ℕ, 4 ≤ n → RH.HeatStep.PaysHeatAt n
  /-- Up to every height `T ≥ 0`, the zeros owed in the strip are no more than the coin's zeros on the line. -/
  coin_pays : ∀ T : ℝ, 0 ≤ T → (RH.CoinDoor.Owed T).encard ≤ (RH.CoinDoor.Paid T).encard
  /-- Every rung `D > 2` in the confined phase (`z(y_D) ≤ 1`) is definite. -/
  confined_rungs : ∀ D : ℝ, 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) ≤ 1 → RH.FoldOrbits.RungDefinite D
  /-- Every rung `D > 2` strictly in the confined phase (`z(y_D) < 1`) is definite. -/
  strictly_confined_rungs :
    ∀ D : ℝ, 2 < D → RH.HawkingPage.z (RH.HawkingPage.yRung D) < 1 → RH.FoldOrbits.RungDefinite D
  /-- Every rung whose temperature lies in the window `(2√2, 3)` is definite. -/
  window_rungs : ∀ D : ℝ, 2 * √2 < RH.HorizonWindow.rungTemp D → RH.HorizonWindow.rungTemp D < 3 →
    RH.FoldOrbits.RungDefinite D
  /-- The two horizons of every nontrivial zero coincide: `‖2^{−s}‖ = ‖2^{s−1}‖`. -/
  zero_horizons_coincide : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    ‖((2 : ℝ) : ℂ) ^ (-s)‖ = ‖((2 : ℝ) : ℂ) ^ (s - 1)‖
  /-- Every nontrivial zero is confined on the light cone at `p = 2`: `λ = 2^s + 2^{1−s}` is real with `λ² ≤ 8`. -/
  zeros_confined : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    (RH.LightCone.lam 2 s).im = 0 ∧ (RH.LightCone.lam 2 s).re ^ 2 ≤ 4 * 2
  /-- Every nontrivial zero is confined on the light cone of every base `p > 1`: `λ = p^s + p^{1−s}` is real with
  `λ² ≤ 4p`. -/
  zeros_confined_every_base : ∀ p : ℝ, 1 < p → ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) →
    s ≠ 1 → (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p
  /-- Every rung `D` with `2 < D ≤ 4` is definite. -/
  rungs_definite : ∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D
  /-- Every nontrivial zero (open strip) lies on the line `Re = ½`. -/
  nontrivial_zeros_on_line : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ρ.re = 1 / 2
  /-- Every zero of `ζ` in the open strip lies on the line `Re = ½`. -/
  strip_zeros_on_line : ∀ ρ : ℂ, RH.FoldOrbits.StripZero ρ → ρ.re = 1 / 2
  /-- Every scattering resonance of the modular surface (a pole `s` of `φ` with `0 < Re s < ½`) has `Re s = ¼`. -/
  resonances_quarter : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
    s.re = 1 / 4
  /-- Every nontrivial zero sits in the gap between the slits: `3 − (2^ρ + 2^{1−ρ})` is real and in
  `[e^{−2 arsinh 1}, e^{2 arsinh 1}]`. -/
  zeros_in_gap : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → (RH.Bootstrap.Kerr.slitVar ρ).im = 0 ∧
    Real.exp (-(2 * Real.arsinh 1)) ≤ (RH.Bootstrap.Kerr.slitVar ρ).re ∧
    (RH.Bootstrap.Kerr.slitVar ρ).re ≤ Real.exp (2 * Real.arsinh 1)
  /-- At every nontrivial zero some level `ℓ > 1` keeps all its windings within `C (√ℓ)^k`. -/
  winding_bound : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ C : ℝ, ∀ k : ℕ,
    ‖((ℓ : ℂ) ^ ρ) ^ k + ((ℓ : ℂ) ^ (1 - ρ)) ^ k‖ ≤ C * Real.sqrt ℓ ^ k
  /-- At every nontrivial zero the Hecke values at the primes 2 and 3 are real. -/
  real_hecke_two_three : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ →
    (((2 : ℝ) : ℂ) ^ ρ + ((2 : ℝ) : ℂ) ^ (1 - ρ)).im = 0 ∧
    (((3 : ℝ) : ℂ) ^ ρ + ((3 : ℝ) : ℂ) ^ (1 - ρ)).im = 0
  /-- The thesis statement of RH holds. -/
  thesis_rh : RH.Thesis.RiemannHypothesis

/-- Mathlib's `RiemannHypothesis` gives the whole Kerr picture. On the proof path it is the one line that turns any
proof of the root into every field of the dictionary. -/
theorem kerrPicture_of_rh (h : RiemannHypothesis) : KerrPicture where
  pairs_within := RH.BoundGivesHeat.rh_iff_pairsWithin.mp h
  heat_paid_by_turn := fun u p hp =>
    (RH.BoundGivesHeat.pairWithin_iff hp.pos u.val).mp (RH.BoundGivesHeat.rh_iff_pairsWithin.mp h u p hp)
  ramanujan_at := fun _ hq => (RH.BoundGivesHeat.rh_iff_ramanujanAt hq).mp h
  ramanujan_bound := RH.BoundGivesHeat.rh_iff_ramanujanBound.mp h
  pays_heat := RH.HeatStep.rh_iff_paysHeat.mp h
  coin_pays := RH.CoinDoor.rh_iff_coin_pays.mp h
  confined_rungs := RH.HawkingPage.rh_iff_confined_rungs.mp h
  strictly_confined_rungs := RH.HawkingPage.rh_iff_strictly_confined_rungs.mp h
  window_rungs := RH.HorizonWindow.rh_iff_window_rungs.mp h
  zero_horizons_coincide := RH.HorizonWindow.rh_iff_zero_horizons_coincide.mp h
  zeros_confined := RH.LightCone.rh_iff_zeros_confined.mp h
  zeros_confined_every_base := fun _ hp s hs hn h1 =>
    (RH.LightCone.re_half_iff_confined hp s).mp (h s hs hn h1)
  rungs_definite := RH.Connections.rungDefinite_all_iff_rh.mpr h
  nontrivial_zeros_on_line := RH.Counting.D.rh_iff_strip.mp h
  strip_zeros_on_line := RH.FoldOrbits.rh_iff_strip.mp h
  resonances_quarter := RH.Paths.Scattering.rh_iff_resonances_quarter.mp h
  zeros_in_gap := RH.Bootstrap.Kerr.rh_iff_zeros_in_gap.mp h
  winding_bound := RH.Bootstrap.Winding.rh_iff_winding_bound.mp h
  real_hecke_two_three := RH.WalkAngle.TwoPrimes.riemannHypothesis_iff_real_hecke_two_three.mp h
  thesis_rh := RH.Connections.thesisRH_iff_rh.mpr h

/-- The Kerr picture gives Mathlib's `RiemannHypothesis` (from its field `zero_horizons_coincide` alone). On the proof
path it says the picture is no weaker than the root. -/
theorem rh_of_kerrPicture (k : KerrPicture) : RiemannHypothesis :=
  RH.HorizonWindow.rh_iff_zero_horizons_coincide.mpr k.zero_horizons_coincide

/-- The Kerr picture holds iff Mathlib's `RiemannHypothesis` holds. On the proof path it is the dictionary as one
equivalence with the root. -/
theorem kerrPicture_iff_rh : KerrPicture ↔ RiemannHypothesis :=
  ⟨rh_of_kerrPicture, kerrPicture_of_rh⟩

/-- No Dirichlet `L`-function vanishes right of `Re = ½` (`EveryCharacter`) gives the whole Kerr picture. On the proof
path it is the picture from GRH for Dirichlet characters, through `riemannHypothesis_of_everyCharacter`. -/
theorem kerrPicture_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) : KerrPicture :=
  kerrPicture_of_rh (RH.AlpoClose.riemannHypothesis_of_everyCharacter h)

/-- Mathlib's `RiemannHypothesis` gives that the two horizons `‖2^{−s}‖` and `‖2^{s−1}‖` of every nontrivial zero
coincide. On the proof path it is the horizon field of the picture, cited alone. -/
theorem zero_horizons_coincide_of_rh (h : RiemannHypothesis) (s : ℂ) (hs : riemannZeta s = 0)
    (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    ‖((2 : ℝ) : ℂ) ^ (-s)‖ = ‖((2 : ℝ) : ℂ) ^ (s - 1)‖ :=
  (kerrPicture_of_rh h).zero_horizons_coincide s hs hn h1

/-- Mathlib's `RiemannHypothesis` gives that every zero of `ξ` has its Hecke pair within the Ramanujan circle at every
prime. On the proof path it is the pair field of the picture, cited alone. -/
theorem pairs_within_of_rh (h : RiemannHypothesis) (u : RH.Thesis.Xi.XiZeros) (p : ℕ) (hp : p.Prime) :
    RH.BoundGivesHeat.PairWithin p u.val :=
  (kerrPicture_of_rh h).pairs_within u p hp

/-- Mathlib's `RiemannHypothesis` gives that every zero of `ξ` pays its heat by its turn at every prime `q`:
`sinh²((Re ρ − ½) log q) ≤ sin²(Im ρ · log q)`. On the proof path it is the heat field of the picture, cited alone. -/
theorem heat_paid_by_turn_of_rh (h : RiemannHypothesis) (u : RH.Thesis.Xi.XiZeros) (p : ℕ) (hp : p.Prime) :
    Real.sinh ((u.val.re - 1 / 2) * Real.log p) ^ 2 ≤ Real.sin (u.val.im * Real.log p) ^ 2 :=
  (kerrPicture_of_rh h).heat_paid_by_turn u p hp

/-- Mathlib's `RiemannHypothesis` gives that every nontrivial zero is confined on the light cone of every base
`p > 1`. On the proof path it is the light-cone field of the picture, cited alone. -/
theorem zeros_confined_of_rh (h : RiemannHypothesis) (p : ℝ) (hp : 1 < p) (s : ℂ) (hs : riemannZeta s = 0)
    (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p :=
  (kerrPicture_of_rh h).zeros_confined_every_base p hp s hs hn h1

/-- The Kerr picture off the repository's root `RH.riemann_hypothesis`. On the proof path it is the picture that
becomes unconditional when the root closes. -/
theorem kerrPicture : KerrPicture := kerrPicture_of_rh RH.riemann_hypothesis

end RH.KerrOfRH

#print axioms RH.KerrOfRH.kerrPicture_of_rh
#print axioms RH.KerrOfRH.rh_of_kerrPicture
#print axioms RH.KerrOfRH.kerrPicture_iff_rh
#print axioms RH.KerrOfRH.kerrPicture_of_everyCharacter
#print axioms RH.KerrOfRH.zero_horizons_coincide_of_rh
#print axioms RH.KerrOfRH.pairs_within_of_rh
#print axioms RH.KerrOfRH.heat_paid_by_turn_of_rh
#print axioms RH.KerrOfRH.zeros_confined_of_rh
#print axioms RH.KerrOfRH.kerrPicture
