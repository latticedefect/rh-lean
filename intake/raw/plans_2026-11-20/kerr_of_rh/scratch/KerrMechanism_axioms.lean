import Vendor.Whole.Nov16.StepThree
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.Winding
import Vendor.Whole.Nov16.Bootstrap
import Theorems.Thm_RH_Paths_Scattering_isPole_phi_iff
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov16.HorizonWindow
import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov19.CoinDoor
import KerrOrbits
import LadderBridge
import QuaternionLadder
import GoldenTree
import E8Block
import GoldenArithmetic

/-!
# The Kerr mechanism: the part of the Kerr package that needs no hypothesis

`KerrMechanism` bundles the identities of the record's Kerr / spacetime dictionary that hold whether or not the
Riemann hypothesis does: the Kerr black hole of a rung and its ergospheres touching, the Hecke pair of a zero as
heat against rotation and its light cone, the ladder of eigenvalue pairs, the lattices behind the rungs, the golden
ladder, and the coin. Each field of each sub-structure is exactly the statement of a named theorem, and
`kerrMechanism : KerrMechanism` is proved with no hypothesis.

`RH.KerrOfRH.KerrPicture`, in `KerrOfRH.lean` beside this file, is the part of the same dictionary that is
equivalent to the Riemann hypothesis.
-/

-- The fields keep the source theorems' hypothesis names, which a `∀` statement does not reference.
set_option linter.unusedVariables false
-- `RH.KerrMechanism.KerrMechanism` repeats the namespace by the name it was asked for.
set_option linter.dupNamespace false

noncomputable section

namespace RH.KerrMechanism

section KerrRung

open RH.Hammer.WeilCohnElkies RH.KerrComplexTime RH.Bootstrap.Winding RH.HawkingPage RH.HorizonWindow RH.Paths.Scattering

/-- The Kerr black hole of a rung and its orbits touching: the flip, the ergospheres meeting at an imaginary angle,
the prime as the ratio of the surface gravities, the windings as rungs, the Boltzmann variable of a rung, the rung
temperature and its window, and the poles of the scattering phase. Each field is the statement of the named theorem,
which holds with no hypothesis. -/
structure KerrRung : Prop where
  /-- The flipped term of a Kerr black hole `0 < a < M`: `1 + poissonK(a/r₊, θ) = (r₊ − a cos θ)/(M − a cos θ)`, the
  outer horizon in the numerator (`RH.Bootstrap.StepThree.kerr_one_add_poisson`). -/
  kerr_one_add_poisson : ∀ {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ), 1 + poissonK (a / RH.KerrComplexTime.rp M a) θ
      = (RH.KerrComplexTime.rp M a - a * Real.cos θ) / (M - a * Real.cos θ)
  /-- The flip `r ↦ r₊ + r₋ − r` exchanges the two horizons in the kernel term: `(r₋ − ρ)/(M − ρ)` at the flipped
  radius is `(r₊ − ρ)/(M − ρ)` (`RH.Bootstrap.StepThree.kerr_flip_term`). -/
  kerr_flip_term : ∀ {M a ρ : ℝ} (hρ : ρ ≠ M), (RH.KerrComplexTime.rm M a - (RH.KerrComplexTime.rp M a +
      RH.KerrComplexTime.rm M a - ρ)) / (M - (RH.KerrComplexTime.rp M a + RH.KerrComplexTime.rm M a - ρ)) =
      (RH.KerrComplexTime.rp M a - ρ) / (M - ρ)
  /-- The flipped term `1 + poissonK` is positive at every angle (`RH.Bootstrap.StepThree.kerr_flipped_term_pos`). -/
  kerr_flipped_term_pos : ∀ {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ), 0 < 1 + poissonK (a / RH.KerrComplexTime.rp M
      a) θ
  /-- The Poisson kernel times its twist by `π` is the squared horizon half-gap over the squared ergosurface half-gap:
  `(M² − a²)/(M² − a² cos²θ)` (`RH.Bootstrap.StepThree.kerr_poisson_twist`). -/
  kerr_poisson_twist : ∀ {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ), poissonK (a / RH.KerrComplexTime.rp M a) θ *
      poissonK (a / RH.KerrComplexTime.rp M a) (θ + Real.pi) = (M ^ 2 - a ^ 2) / (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)
  /-- On the rung of a prime `p` (`M = (p + 1)/4`, `a = √p/2`), `a cosh(½ log p) = M`: the two ergosurfaces meet at
  the imaginary angle `i · ½ log p` (`RH.Bootstrap.StepThree.rung_touch`). -/
  rung_touch : ∀ {p : ℝ} (hp : 1 < p), Real.sqrt p / 2 * Real.cosh (Real.log p / 2) = (p + 1) / 4
  /-- At the touching angle the denominator `M − a cos θ` of the prime's term vanishes and its numerator `r₋ − a cos
  θ` is `−(p − 1)/4` (`RH.Bootstrap.StepThree.euler_pole_at_touch`). -/
  euler_pole_at_touch : ∀ {p : ℝ} (hp : 1 < p), (p + 1) / 4 - Real.sqrt p / 2 * Real.cosh (Real.log p / 2) = 0 ∧
      RH.KerrComplexTime.rm ((p + 1) / 4) (Real.sqrt p / 2) - Real.sqrt p / 2 * Real.cosh (Real.log p / 2) = -((p - 1)
      / 4)
  /-- The mode of the pole `s = 1` of `ζ` puts every prime `ℓ` at its touching angle: `ω(1) · log ℓ = −i · ½ log ℓ`
  (`RH.Bootstrap.StepThree.touch_is_photon`). -/
  touch_is_photon : ∀ (ℓ : ℝ), RH.KerrModeMap.omega 1 * (Real.log ℓ : ℂ) = -(Complex.I * ((Real.log ℓ / 2 : ℝ) : ℂ))
  /-- The flip is the half-period shift of the strip: `e^{−2π(b + i/2)} = −e^{−2πb}`
  (`RH.Bootstrap.StepThree.flip_is_half_period`). -/
  flip_is_half_period : ∀ (b : ℂ), Complex.exp (-(2 * Real.pi * (b + Complex.I / 2))) = -Complex.exp (-(2 * Real.pi *
      b))
  /-- The flip `X ↦ −X` sends a value at or above `(√ℓ − 1)²` out of that range: the flip is not a symmetry of the
  Kerr range (`RH.Bootstrap.StepThree.kerr_range_flip_disjoint`). -/
  kerr_range_flip_disjoint : ∀ {ℓ : ℝ} (hℓ : 1 < ℓ) {X : ℝ} (hX : (Real.sqrt ℓ - 1) ^ 2 ≤ X), ¬ ((Real.sqrt ℓ - 1) ^ 2
      ≤ -X)
  /-- The ergospheres of a Kerr black hole touch at an imaginary angle: with `y = ½ log(r₊/r₋)`, `a cosh y = M` and
  `M² − a² cos²(iy) = 0` (`RH.KerrComplexTime.ergo_touch`). -/
  ergo_touch : ∀ {M a : ℝ} (h : a < M) (ha : 0 < a), a * Real.cosh (Real.log (rp M a / rm M a) / 2) = M ∧ ((M : ℂ) ^ 2
      - (a : ℂ) ^ 2 * Complex.cos (Complex.I * (Real.log (rp M a / rm M a) / 2 : ℝ)) ^ 2 = 0)
  /-- On the rung of `p`, the ratio of the inner to the outer surface gravity is `p`: the prime's loop frequency `log
  p` is `log(κ₋/κ₊)` (`RH.Bootstrap.Winding.prime_is_kappa_ratio`). -/
  prime_is_kappa_ratio : ∀ {p : ℝ} (hp : 1 < p), RH.KerrComplexTime.km ((p + 1) / 4) (Real.sqrt p / 2) /
      RH.KerrComplexTime.kp ((p + 1) / 4) (Real.sqrt p / 2) = p
  /-- The `k`-th winding of a prime's loop on the critical line, `p^{−k/2} cos(kτ log p)`, is the real part of
  `p^{−w}` on the corner line of the rung `D = 2k`: winding `k` is dimension `2k`
  (`RH.Bootstrap.Winding.winding_rung`). -/
  winding_rung : ∀ {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (τ : ℝ), ((p : ℂ) ^ (-((((2 * k : ℕ) : ℝ) : ℂ) / 4 + (((k : ℝ) * τ :
      ℝ) : ℂ) * Complex.I))).re = (1 / Real.sqrt p) ^ k * Real.cos (k * (τ * Real.log p))
  /-- `k` windings of a prime reach the touching angle of the level `p^k`: `k · ½ log p = ½ log(p^k)`
  (`RH.Bootstrap.Winding.winding_touch`). -/
  winding_touch : ∀ (p : ℝ) (k : ℕ), (k : ℝ) * (Real.log p / 2) = Real.log (p ^ k) / 2
  /-- The weight of a winding is a Boltzmann factor: `(1/√p)^k = e^{−½ k log p}`, energy `k log p` at inverse
  temperature `½` (`RH.Bootstrap.Winding.loop_boltzmann`). -/
  loop_boltzmann : ∀ {p : ℝ} (hp : 0 < p) (k : ℕ), (1 / Real.sqrt p) ^ k = Real.exp (-(1 / 2) * (k * Real.log p))
  /-- On the critical line, rung `D = 2`, the Kerr rung of `p` is `p + 1` (`RH.Bootstrap.Winding.kerrRung_two`). -/
  kerrRung_two : ∀ (p : ℝ), kerrRung p 2 = p + 1
  /-- The level `p^k` on rung `D` is the level `p` on rung `kD` (`RH.Bootstrap.Winding.kerrRung_pow`). -/
  kerrRung_pow : ∀ {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (D : ℝ), kerrRung (p ^ k) D = kerrRung p (k * D)
  /-- `k` windings of the critical line at `p` are the Kerr rung `p^k + 1` (`RH.Bootstrap.Winding.kerrRung_winding`). -/
  kerrRung_winding : ∀ (p k : ℕ), kerrRung (p : ℝ) (2 * (k : ℝ)) = ((p ^ k : ℕ) : ℝ) + 1
  /-- The spectral curve `cosh 2πp + cosh 2πb = 2` at `u = e^{2πb} = 1/(t t*)`, `v = e^{2πp} = −t*/t`, the dual pair
  of the Hawking–Page duality (`RH.Bootstrap.Kerr.spectral_curve_kw`). -/
  spectral_curve_kw : ∀ (t : ℝ) (ht : 1 < t), ((t - 1) / (t * (t + 1)) + ((t - 1) / (t * (t + 1)))⁻¹) / 2 + (-((t + 1)
      / (t * (t - 1))) + (-((t + 1) / (t * (t - 1))))⁻¹) / 2 = 2
  /-- In `0 < Re s < ½`, the scattering phase `φ` of the modular surface has a pole at `s` exactly when `ζ(2s) = 0`:
  the zeros are resonances (`RH.Paths.Scattering.isPole_phi_iff`). -/
  isPole_phi_iff : ∀ {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2), IsPole phi s ↔ riemannZeta (2 * s) = 0
  /-- The Boltzmann variable of rung `D` is `tanh` of half the touching angle `½ log(r₊/r₋)` of its ergospheres
  (`RH.HawkingPage.yRung_eq_tanh_touch`). -/
  yRung_eq_tanh_touch : ∀ {D : ℝ} (hD : 2 < D), yRung D = Real.tanh (Real.log (RH.KerrComplexTime.rp (D / 4)
      (Real.sqrt (D - 1) / 2) / RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2)) / 2 / 2)
  /-- The inner horizon's surface gravity of rung `D` is `sech(β_D/2)`, `β_D` the rung's inverse temperature
  (`RH.HawkingPage.sech_betaRung`). -/
  sech_betaRung : ∀ {D : ℝ} (hD : 2 < D), (Real.cosh (betaRung D / 2))⁻¹ = RH.KerrComplexTime.km (D / 4) (Real.sqrt (D
      - 1) / 2)
  /-- The inner horizon's angular velocity of rung `D` is `tanh(β_D/2)` (`RH.HawkingPage.tanh_betaRung`). -/
  tanh_betaRung : ∀ {D : ℝ} (hD : 2 < D), Real.tanh (betaRung D / 2) = RH.KerrComplexTime.omm (D / 4) (Real.sqrt (D -
      1) / 2)
  /-- The duality `t ↦ t* = (t + 1)/(t − 1)` of the rung variable is an involution of `t > 1` with `sinh τ · sinh τ* =
  1` (`RH.HawkingPage.kw_duality`). -/
  kw_duality : ∀ (t : ℝ) (ht : 1 < t), 1 < (t + 1) / (t - 1) ∧ ((t + 1) / (t - 1) + 1) / ((t + 1) / (t - 1) - 1) = t ∧
      (t - t⁻¹) / 2 * (((t + 1) / (t - 1) - ((t + 1) / (t - 1))⁻¹) / 2) = 1
  /-- The Boltzmann variable of a rung is `1/t*`, the inverse of the dual of `t = √(D − 1)`
  (`RH.HawkingPage.yRung_eq_dual`). -/
  yRung_eq_dual : ∀ (D : ℝ), yRung D = ((Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) - 1))⁻¹
  /-- The fermion sign `y ↦ −y` sends rung `D` to rung `D/(D − 1)`, with `1/D + 1/D′ = 1` and `√(D′ − 1) = 1/√(D −
  1)`: the exchange of the two horizons (`RH.HawkingPage.twist_dual_rung`). -/
  twist_dual_rung : ∀ {D : ℝ} (hD : 1 < D), -yRung D = yRung (D / (D - 1)) ∧ 1 / D + 1 / (D / (D - 1)) = 1 ∧ Real.sqrt
      (D / (D - 1) - 1) = (Real.sqrt (D - 1))⁻¹
  /-- The Hecke factor `1 − (p^s + p^{1−s}) t + p t²` of a mode splits with roots the two horizons `p^{−s}`, `p^{s−1}`
  (`RH.HorizonWindow.hecke_factor_split`). -/
  hecke_factor_split : ∀ {p : ℝ} (hp : 0 < p) (s t : ℂ), 1 - ((p : ℂ) ^ s + (p : ℂ) ^ (1 - s)) * t + p * t ^ 2 = (1 -
      (p : ℂ) ^ s * t) * (1 - (p : ℂ) ^ (1 - s) * t)
  /-- At `p > 1` the two horizons of a mode have the same modulus exactly when `Re s = ½`
  (`RH.HorizonWindow.horizons_coincide_iff`). -/
  horizons_coincide_iff : ∀ {p : ℝ} (hp : 1 < p) (s : ℂ), ‖(p : ℂ) ^ (-s)‖ = ‖(p : ℂ) ^ (s - 1)‖ ↔ s.re = 1 / 2
  /-- The temperature of rung `D` is `u + 2/u` with `u = 2^{D/4}` (`RH.HorizonWindow.rungTemp_eq`). -/
  rungTemp_eq : ∀ (D : ℝ), rungTemp D = (2 : ℝ) ^ (D / 4) + 2 / (2 : ℝ) ^ (D / 4)
  /-- The mirror `D ↦ 4 − D`, small and large black hole exchanged, keeps the temperature
  (`RH.HorizonWindow.rungTemp_reflect`). -/
  rungTemp_reflect : ∀ (D : ℝ), rungTemp (4 - D) = rungTemp D
  /-- The photon rung `D = 4` is at the Hawking–Page temperature `3` (`RH.HorizonWindow.rungTemp_four`). -/
  rungTemp_four : rungTemp 4 = 3
  /-- A rung is below the Hawking–Page temperature exactly when `0 < D < 4`
  (`RH.HorizonWindow.rungTemp_lt_three_iff`). -/
  rungTemp_lt_three_iff : ∀ (D : ℝ), rungTemp D < 3 ↔ 0 < D ∧ D < 4
  /-- A rung is above the minimum temperature `2√2`, where the horizons coincide, exactly when `D ≠ 2`
  (`RH.HorizonWindow.minTemp_lt_rungTemp_iff`). -/
  minTemp_lt_rungTemp_iff : ∀ (D : ℝ), 2 * √2 < rungTemp D ↔ D ≠ 2
  /-- A rung is strictly between the minimum and the Hawking–Page temperature exactly when `0 < D < 4`, `D ≠ 2`
  (`RH.HorizonWindow.window_iff`). -/
  window_iff : ∀ (D : ℝ), (2 * √2 < rungTemp D ∧ rungTemp D < 3) ↔ (0 < D ∧ D < 4 ∧ D ≠ 2)

/-- The identities of `KerrRung` hold: each field is its source theorem. -/
theorem kerrRung_holds : KerrRung where
  kerr_one_add_poisson := @RH.Bootstrap.StepThree.kerr_one_add_poisson
  kerr_flip_term := @RH.Bootstrap.StepThree.kerr_flip_term
  kerr_flipped_term_pos := @RH.Bootstrap.StepThree.kerr_flipped_term_pos
  kerr_poisson_twist := @RH.Bootstrap.StepThree.kerr_poisson_twist
  rung_touch := @RH.Bootstrap.StepThree.rung_touch
  euler_pole_at_touch := @RH.Bootstrap.StepThree.euler_pole_at_touch
  touch_is_photon := @RH.Bootstrap.StepThree.touch_is_photon
  flip_is_half_period := @RH.Bootstrap.StepThree.flip_is_half_period
  kerr_range_flip_disjoint := @RH.Bootstrap.StepThree.kerr_range_flip_disjoint
  ergo_touch := @RH.KerrComplexTime.ergo_touch
  prime_is_kappa_ratio := @RH.Bootstrap.Winding.prime_is_kappa_ratio
  winding_rung := @RH.Bootstrap.Winding.winding_rung
  winding_touch := @RH.Bootstrap.Winding.winding_touch
  loop_boltzmann := @RH.Bootstrap.Winding.loop_boltzmann
  kerrRung_two := @RH.Bootstrap.Winding.kerrRung_two
  kerrRung_pow := @RH.Bootstrap.Winding.kerrRung_pow
  kerrRung_winding := @RH.Bootstrap.Winding.kerrRung_winding
  spectral_curve_kw := @RH.Bootstrap.Kerr.spectral_curve_kw
  isPole_phi_iff := @RH.Paths.Scattering.isPole_phi_iff
  yRung_eq_tanh_touch := @RH.HawkingPage.yRung_eq_tanh_touch
  sech_betaRung := @RH.HawkingPage.sech_betaRung
  tanh_betaRung := @RH.HawkingPage.tanh_betaRung
  kw_duality := @RH.HawkingPage.kw_duality
  yRung_eq_dual := @RH.HawkingPage.yRung_eq_dual
  twist_dual_rung := @RH.HawkingPage.twist_dual_rung
  hecke_factor_split := @RH.HorizonWindow.hecke_factor_split
  horizons_coincide_iff := @RH.HorizonWindow.horizons_coincide_iff
  rungTemp_eq := @RH.HorizonWindow.rungTemp_eq
  rungTemp_reflect := @RH.HorizonWindow.rungTemp_reflect
  rungTemp_four := @RH.HorizonWindow.rungTemp_four
  rungTemp_lt_three_iff := @RH.HorizonWindow.rungTemp_lt_three_iff
  minTemp_lt_rungTemp_iff := @RH.HorizonWindow.minTemp_lt_rungTemp_iff
  window_iff := @RH.HorizonWindow.window_iff

end KerrRung

section ZeroPairKinematics

open MeasureTheory RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree RH.OneSided RH.LevinsonReflection RH.BoundGivesHeat RH.LightCone

/-- The Hecke pair of a zero: heat against rotation at each prime, and the light cone of the eigenvalue `p^s +
p^{1−s}`. Each field is the statement of the named theorem, which holds with no hypothesis. -/
structure ZeroPairKinematics : Prop where
  /-- The squared size of the Hecke pair `q^ρ + q^{1−ρ}` is `4q (sinh²((Re ρ − ½) log q) + cos²(Im ρ log q))`: heat
  plus rotation (`RH.BoundGivesHeat.normSq_heckePair`). -/
  normSq_heckePair : ∀ {q : ℕ} (hq : 0 < q) (ρ : ℂ), Complex.normSq (heckePair q ρ) = 4 * q * (Real.sinh ((ρ.re - 1 /
      2) * Real.log q) ^ 2 + Real.cos (ρ.im * Real.log q) ^ 2)
  /-- The pair is within the Ramanujan circle `4q` exactly when its heat `sinh²((Re ρ − ½) log q)` is paid by its turn
  `sin²(Im ρ log q)` (`RH.BoundGivesHeat.pairWithin_iff`). -/
  pairWithin_iff : ∀ {q : ℕ} (hq : 0 < q) (ρ : ℂ), PairWithin q ρ ↔ Real.sinh ((ρ.re - 1 / 2) * Real.log q) ^ 2 ≤
      Real.sin (ρ.im * Real.log q) ^ 2
  /-- A point on the critical line is within the circle at every `q` (`RH.BoundGivesHeat.pairWithin_onLine`). -/
  pairWithin_onLine : ∀ {q : ℕ} (hq : 0 < q) {ρ : ℂ} (hρ : ρ.re = 1 / 2), PairWithin q ρ
  /-- Each `q > 1` clears a band: a point with `|Re ρ − ½| log q ≥ 1` is outside the circle at `q`
  (`RH.BoundGivesHeat.not_pairWithin_of_band`). -/
  not_pairWithin_of_band : ∀ {q : ℕ} (hq : 1 < q) {ρ : ℂ} (h : 1 ≤ |ρ.re - 1 / 2| * Real.log q), ¬ PairWithin q ρ
  /-- Within the circle at `q`, a point is within `1/log q` of the line (`RH.BoundGivesHeat.band_of_pairWithin`). -/
  band_of_pairWithin : ∀ {q : ℕ} (hq : 1 < q) {ρ : ℂ} (h : PairWithin q ρ), |ρ.re - 1 / 2| < 1 / Real.log q
  /-- No single `q` decides: some point off the line is within the circle at `q`
  (`RH.BoundGivesHeat.exists_offLine_pairWithin`). -/
  exists_offLine_pairWithin : ∀ {q : ℕ} (hq : 1 < q), ∃ ρ : ℂ, ρ.re ≠ 1 / 2 ∧ PairWithin q ρ
  /-- On each zero the window's Hecke operator is the pair: the transform of `T_q g` at `ρ − ½` is `(q^ρ + q^{1−ρ})`
  times that of `g` (`RH.BoundGivesHeat.lap_heckeW`). -/
  lap_heckeW : ∀ {α β : ℝ} {g : ℝ → ℝ} (hg : IsBump α β g) {q : ℕ} (hq : 0 < q) (ρ : ℂ), lap (RH.NaturalHodge.heckeW q
      g) (ρ - 1 / 2) = heckePair q ρ * lap g (ρ - 1 / 2)
  /-- For `p > 1`, `Re s = ½` exactly when the energy `p^s + p^{1−s}` is real with square at most `4p`: confined to
  the light cone (`RH.LightCone.re_half_iff_confined`). -/
  re_half_iff_confined : ∀ {p : ℝ} (hp : 1 < p) (s : ℂ), s.re = 1 / 2 ↔ (lam p s).im = 0 ∧ (lam p s).re ^ 2 ≤ 4 * p
  /-- For real `σ` the energy is `2√p cosh` of the rapidity `(σ − ½) log p` (`RH.LightCone.lam_real_eq_cosh`). -/
  lam_real_eq_cosh : ∀ {p : ℝ} (hp : 0 < p) (σ : ℝ), p ^ σ + p ^ (1 - σ) = 2 * √p * Real.cosh ((σ - 1 / 2) * Real.log
      p)
  /-- For real `σ` the energy is at least the mass `2√p`, with equality exactly at rest, `σ = ½`
  (`RH.LightCone.rest_frame`). -/
  rest_frame : ∀ {p : ℝ} (hp : 1 < p) (σ : ℝ), 2 * √p ≤ p ^ σ + p ^ (1 - σ) ∧ (p ^ σ + p ^ (1 - σ) = 2 * √p ↔ σ = 1 /
      2)
  /-- With invariant mass squared `uv < Δ²`, some boost brings the energy `(u + v)/2` below `Δ`
  (`RH.LightCone.lightCone_cover`). -/
  lightCone_cover : ∀ {Δ u v : ℝ} (hΔ : 0 < Δ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * v < Δ ^ 2), ∃ c : ℝ, 0 < c ∧ (c * u
      + v / c) / 2 < Δ

/-- The identities of `ZeroPairKinematics` hold: each field is its source theorem. -/
theorem zeroPairKinematics_holds : ZeroPairKinematics where
  normSq_heckePair := @RH.BoundGivesHeat.normSq_heckePair
  pairWithin_iff := @RH.BoundGivesHeat.pairWithin_iff
  pairWithin_onLine := @RH.BoundGivesHeat.pairWithin_onLine
  not_pairWithin_of_band := @RH.BoundGivesHeat.not_pairWithin_of_band
  band_of_pairWithin := @RH.BoundGivesHeat.band_of_pairWithin
  exists_offLine_pairWithin := @RH.BoundGivesHeat.exists_offLine_pairWithin
  lap_heckeW := @RH.BoundGivesHeat.lap_heckeW
  re_half_iff_confined := @RH.LightCone.re_half_iff_confined
  lam_real_eq_cosh := @RH.LightCone.lam_real_eq_cosh
  rest_frame := @RH.LightCone.rest_frame
  lightCone_cover := @RH.LightCone.lightCone_cover

end ZeroPairKinematics

section Ladder

open YangMills.KerrOrbits YangMills.LadderBridge LadderGap YangMills.QuaternionLadder YangMills.HalfBlock

/-- The ladder `(x + y)²/(xy)` of a pair of eigenvalues: `4` is the edge, lattice half-steps are on the rotation side
`≤ 4`, a boost with different eigenvalues is past the edge. Each field is the statement of the named theorem, which
holds with no hypothesis. -/
structure Ladder : Prop where
  /-- The Kerr horizon polynomial of mass `(x + y)/2` and spin squared `xy` has the two eigenvalues as its horizons
  (`YangMills.KerrOrbits.horizon_factor`). -/
  horizon_factor : ∀ {x y : ℝ} (r : ℝ), kerrHorizon (mass x y) (spinSq x y) r = (r - x) * (r - y)
  /-- For positive eigenvalues the ladder value is at least the edge `4` (`YangMills.KerrOrbits.ladder_ge_four`). -/
  ladder_ge_four : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y), 4 ≤ ladder x y
  /-- It is `4` exactly when the eigenvalues coincide: the extremal hole (`YangMills.KerrOrbits.ladder_eq_four_iff`). -/
  ladder_eq_four_iff : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y), ladder x y = 4 ↔ x = y
  /-- The distance from the edge is `(x − y)²/(xy)` (`YangMills.LadderBridge.ladder_sub_four`). -/
  ladder_sub_four : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y), ladder x y - 4 = (x - y) ^ 2 / (x * y)
  /-- Different positive eigenvalues, a boost, are past the edge (`YangMills.LadderBridge.four_lt_ladder`). -/
  four_lt_ladder : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y), 4 < ladder x y
  /-- For the boosted pair `g e^τ`, `g e^{−τ}` the ladder value is `4cosh²τ` (`YangMills.LadderBridge.ladder_param`). -/
  ladder_param : ∀ {g : ℝ} (hg : 0 < g) (τ : ℝ), ladder (g * Real.exp τ) (g * Real.exp (-τ)) = 4 * Real.cosh τ ^ 2
  /-- Over a period `N` the rapidity is `N` times half the log gap: ladder value `4cosh²(N (log a − log b)/2)`
  (`YangMills.LadderBridge.ladder_pow`). -/
  ladder_pow : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ), ladder (a ^ N) (b ^ N) = 4 * Real.cosh (N * ((Real.log a
      - Real.log b) / 2)) ^ 2
  /-- The ladder value of the corner of order `2` is `0` (`YangMills.LadderBridge.ladderS_two`). -/
  ladderS_two : ladderS 2 = 0
  /-- The ladder value of the corner of order `3` is `1` (`YangMills.LadderBridge.ladderS_three`). -/
  ladderS_three : ladderS 3 = 1
  /-- The ladder value of the corner of order `4` is `2` (`YangMills.LadderBridge.ladderS_four`). -/
  ladderS_four : ladderS 4 = 2
  /-- The ladder value of the corner of order `6` is `3` (`YangMills.LadderBridge.ladderS_six`). -/
  ladderS_six : ladderS 6 = 3
  /-- `2 < 2√2 < 3` (`YangMills.LadderBridge.two_lt_edge`). -/
  two_lt_edge : (2 : ℝ) < 2 * √2 ∧ 2 * √2 < 3
  /-- Every lattice quaternion half-step is on the rotation side of the edge, `tr²/N ≤ 4`
  (`YangMills.QuaternionLadder.ladderOf_le_four`). -/
  ladderOf_le_four : ∀ (x : Q4), ladderOf x ≤ 4
  /-- The rotation energy of a half-step `α` is the norm of `α − 1`
  (`YangMills.QuaternionLadder.rotEnergy_eq_normSq`). -/
  rotEnergy_eq_normSq : ∀ (x : Q4) (hx : 0 < normSq x), rotEnergy (normSq x : ℝ) (angle x) = (normSq (x - one) : ℝ)
  /-- A lattice half-step other than `1` is at distance at least one from `1`: the rotation energy has a gap
  (`YangMills.QuaternionLadder.one_le_normSq_sub_one`). -/
  one_le_normSq_sub_one : ∀ {x : Q4} (hx : x ≠ one), 1 ≤ normSq (x - one)
  /-- A unit sits on a corner of `(2,3,∞)`: ladder value `0`, `1` or the cusp `4`
  (`YangMills.QuaternionLadder.unit_corner`). -/
  unit_corner : ∀ (x : Q4) (hx : normSq x = 4), ladderOf x = ladderS 2 ∨ ladderOf x = ladderS 3 ∨ ladderOf x = 4

/-- The identities of `Ladder` hold: each field is its source theorem. -/
theorem ladder_holds : Ladder where
  horizon_factor := @YangMills.KerrOrbits.horizon_factor
  ladder_ge_four := @YangMills.KerrOrbits.ladder_ge_four
  ladder_eq_four_iff := @YangMills.KerrOrbits.ladder_eq_four_iff
  ladder_sub_four := @YangMills.LadderBridge.ladder_sub_four
  four_lt_ladder := @YangMills.LadderBridge.four_lt_ladder
  ladder_param := @YangMills.LadderBridge.ladder_param
  ladder_pow := @YangMills.LadderBridge.ladder_pow
  ladderS_two := @YangMills.LadderBridge.ladderS_two
  ladderS_three := @YangMills.LadderBridge.ladderS_three
  ladderS_four := @YangMills.LadderBridge.ladderS_four
  ladderS_six := @YangMills.LadderBridge.ladderS_six
  two_lt_edge := @YangMills.LadderBridge.two_lt_edge
  ladderOf_le_four := @YangMills.QuaternionLadder.ladderOf_le_four
  rotEnergy_eq_normSq := @YangMills.QuaternionLadder.rotEnergy_eq_normSq
  one_le_normSq_sub_one := @YangMills.QuaternionLadder.one_le_normSq_sub_one
  unit_corner := @YangMills.QuaternionLadder.unit_corner

end Ladder

section RungLattices

open RH.HawkingPage RH.E8Absorption

/-- The lattices behind the rungs: rung `4` is `ℤ⁴`, rung `8` is `E₈` glued from `D₄`, and the letters of `S³` count
the rung. Each field is the statement of the named theorem, which holds with no hypothesis. -/
structure RungLattices : Prop where
  /-- Rung `4` is the spectral zeta of the lattice `ℤ⁴`, up to its factor at `2` (`RH.HawkingPage.rung_four_is_Z4`). -/
  rung_four_is_Z4 : ∀ {s : ℂ} (hs : 2 < s.re), RH.DLadder.Four.ZZ4 s = 8 * (1 - (4 : ℂ) ^ (1 - s)) *
      RH.FoldOrbits.rungM 4 s
  /-- Rung `8` is the spectral zeta of the lattice `E₈`, with no factor at `2` (`RH.HawkingPage.rung_eight_is_E8`). -/
  rung_eight_is_E8 : ∀ {s : ℂ} (hs : 4 < s.re), RH.E8Absorption.ZE8 s = 240 * (2 : ℂ) ^ (-s) * RH.FoldOrbits.rungM 8 s
  /-- The theta function of `E₈` is that of two copies of `D₄` glued along the four classes, on every shell
  (`RH.HawkingPage.e8_glue_all_shells`). -/
  e8_glue_all_shells : ∀ {t : ℝ} (ht : 0 < t), 1 + thetaP Qz t = thD4 t ^ 2 + thV t ^ 2 + thS t ^ 2 + thS t ^ 2
  /-- Triality: the vector and the spinor coset of `D₄` have the same theta function (`RH.HawkingPage.triality`). -/
  triality : ∀ {t : ℝ} (ht : 0 < t), thV t = thS t
  /-- `E₈` is two copies of `D₄` and three times the glue: `Θ_{E₈} = Θ_{D₄}² + 3Θ_{D₄+v}²`
  (`RH.HawkingPage.e8_glue_three`). -/
  e8_glue_three : ∀ {t : ℝ} (ht : 0 < t), 1 + thetaP Qz t = thD4 t ^ 2 + 3 * thV t ^ 2
  /-- Gluing two rungs: the surface-gravity ratio of rung `D₁ + D₂` is the sum of the two ratios plus one, and the
  spin axes add with `½` (`RH.HawkingPage.rung_join`). -/
  rung_join : ∀ {D₁ D₂ : ℝ} (h1 : 2 < D₁) (h2 : 2 < D₂), RH.KerrComplexTime.km ((D₁ + D₂) / 4) (Real.sqrt (D₁ + D₂ -
      1) / 2) / RH.KerrComplexTime.kp ((D₁ + D₂) / 4) (Real.sqrt (D₁ + D₂ - 1) / 2) = RH.KerrComplexTime.km (D₁ / 4)
      (Real.sqrt (D₁ - 1) / 2) / RH.KerrComplexTime.kp (D₁ / 4) (Real.sqrt (D₁ - 1) / 2) + RH.KerrComplexTime.km (D₂ /
      4) (Real.sqrt (D₂ - 1) / 2) / RH.KerrComplexTime.kp (D₂ / 4) (Real.sqrt (D₂ - 1) / 2) + 1 ∧
      RH.FoldOrbits.spinAxis (D₁ + D₂) = RH.FoldOrbits.spinAxis D₁ + RH.FoldOrbits.spinAxis D₂ + 1 / 2 ∧ (D₁ + D₂) / 2
      - 1 = (D₁ / 2 - 1) + (D₂ / 2 - 1) + 1
  /-- The rung is a thermal count: `(D − 2)/4 = y/(1 − y)² = Σ k y^k` at its Boltzmann variable
  (`RH.HawkingPage.rung_count`). -/
  rung_count : ∀ {D : ℝ} (hD : 2 < D), yRung D / (1 - yRung D) ^ 2 = (D - 2) / 4 ∧ HasSum (fun k : ℕ => (k : ℝ) *
      yRung D ^ k) ((D - 2) / 4)
  /-- The Hagedorn point `z(y) = 1` is the count `y/(1 − y)² = ½` (`RH.HawkingPage.hagedorn_iff_count`). -/
  hagedorn_iff_count : ∀ (y : ℝ) (h0 : 0 < y) (h1 : y < 1), z y = 1 ↔ y / (1 - y) ^ 2 = 1 / 2
  /-- The single-letter partition function of `S³`: `z(y) = Σ_{k ≥ 2} 2(k² − 1) y^k`
  (`RH.HawkingPage.letters_hasSum`). -/
  letters_hasSum : ∀ (y : ℝ) (hy : |y| < 1), HasSum (fun n : ℕ => 2 * (((n : ℝ) + 2) ^ 2 - 1) * y ^ (n + 2)) (z y)
  /-- The spectral zeta of the letters of `S³` is `2^{s+1}(ζ(s − 2) − ζ(s))` (`RH.HawkingPage.letters_dirichlet`). -/
  letters_dirichlet : ∀ (s : ℂ) (hs : 3 < s.re), ∑' k : ℕ, (2 * ((k : ℂ) ^ 2 - 1)) * (1 / ((k : ℂ) / 2) ^ s) = 2 ^ (s
      + 1) * (riemannZeta (s - 2) - riemannZeta s)
  /-- With the fermion sign each zeta picks up its factor at `2` (`RH.HawkingPage.letters_dirichlet_twisted`). -/
  letters_dirichlet_twisted : ∀ (s : ℂ) (hs : 3 < s.re), ∑' k : ℕ, (-1 : ℂ) ^ k * ((2 * ((k : ℂ) ^ 2 - 1)) * (1 / ((k
      : ℂ) / 2) ^ s)) = 2 ^ (s + 1) * ((1 - 2 ^ (1 - s)) * riemannZeta s - (1 - 2 ^ (3 - s)) * riemannZeta (s - 2))

/-- The identities of `RungLattices` hold: each field is its source theorem. -/
theorem rungLattices_holds : RungLattices where
  rung_four_is_Z4 := @RH.HawkingPage.rung_four_is_Z4
  rung_eight_is_E8 := @RH.HawkingPage.rung_eight_is_E8
  e8_glue_all_shells := @RH.HawkingPage.e8_glue_all_shells
  triality := @RH.HawkingPage.triality
  e8_glue_three := @RH.HawkingPage.e8_glue_three
  rung_join := @RH.HawkingPage.rung_join
  rung_count := @RH.HawkingPage.rung_count
  hagedorn_iff_count := @RH.HawkingPage.hagedorn_iff_count
  letters_hasSum := @RH.HawkingPage.letters_hasSum
  letters_dirichlet := @RH.HawkingPage.letters_dirichlet
  letters_dirichlet_twisted := @RH.HawkingPage.letters_dirichlet_twisted

end RungLattices

section GoldenLadder

open YangMills.GoldenTree YangMills.E8Block YangMills.E8Block.Ico RH.GoldenResidue
open scoped goldenRatio

/-- The golden ladder: the tree kernel at the golden weight `φ⁻²`, its contraction by `φ⁻¹` and its gap `2 log φ`; the
step by `φ` on the icosian lattice; the gap as the regulator of `ℚ(√5)`. Each field is the statement of the named
theorem, which holds with no hypothesis. -/
structure GoldenLadder : Prop where
  /-- The golden weight `φ⁻²` is positive (`YangMills.GoldenTree.goldenWeight_pos`). -/
  goldenWeight_pos : 0 < goldenWeight
  /-- The golden weight is below `1`: a contraction (`YangMills.GoldenTree.goldenWeight_lt_one`). -/
  goldenWeight_lt_one : goldenWeight < 1
  /-- `u⁻¹ + u = 3` at the golden weight: the trace of the golden class (`YangMills.GoldenTree.golden_trace`). -/
  golden_trace : goldenWeight⁻¹ + goldenWeight = 3
  /-- `u⁻¹ − u = √5` at the golden weight (`YangMills.GoldenTree.golden_sub`). -/
  golden_sub : goldenWeight⁻¹ - goldenWeight = √5
  /-- The amplitude `u/(1 − u²)` at the golden weight is `1/√5` (`YangMills.GoldenTree.golden_amplitude`). -/
  golden_amplitude : goldenWeight / (1 - goldenWeight ^ 2) = 1 / √5
  /-- The gap `−log u` at the golden weight is `2 log φ` (`YangMills.GoldenTree.golden_gap`). -/
  golden_gap : -Real.log goldenWeight = 2 * Real.log Real.goldenRatio
  /-- The Kerr weight `(1 − κ)/(1 + κ)` at `κ = 1/√5` is the golden weight (`YangMills.GoldenTree.kerr_weight`). -/
  kerr_weight : (1 - 1 / √5) / (1 + 1 / √5) = goldenWeight
  /-- The amplitude returns the ratio exactly at `κ = 1/√5` (`YangMills.GoldenTree.amplitude_fixed_point`). -/
  amplitude_fixed_point : ∀ {κ : ℝ} (h0 : 0 < κ), (1 - κ) / (1 + κ) / (1 - ((1 - κ) / (1 + κ)) ^ 2) = κ ↔ κ = 1 / √5
  /-- The golden tree kernel is `φ^{−2d(x,y)}/√5` (`YangMills.GoldenTree.golden_kernel`). -/
  golden_kernel : ∀ {q : ℕ} (x y : Vertex q), kernel (1 / √5) goldenWeight x y = ((Real.goldenRatio ^ 2)⁻¹) ^ dist x y
      / √5
  /-- The golden kernel is the Green's function of `(6 − √5) − A` on the 4-regular tree
  (`YangMills.GoldenTree.golden_greens_function`). -/
  golden_greens_function : ∀ (x y : Vertex 3), (6 - √5) * kernel (1 / √5) goldenWeight x y - adj (fun z => kernel (1 /
      √5) goldenWeight z y) x = if x = y then 1 else 0
  /-- At the golden weight the internal map contracts by exactly `φ⁻¹`, and physical minus internal is `φ⁻¹` times
  physical: the gap `1 − φ⁻² = φ⁻¹` of the golden fold (`YangMills.GoldenTree.golden_fold`). -/
  golden_fold : ∀ {q : ℕ} (S : Finset (List (Fin q))) (f : List (Fin q) → ℂ), (∀ z : ℂ, ‖internal goldenWeight z‖ =
      Real.goldenRatio⁻¹ * ‖z‖) ∧ ‖physical (1 / √5) goldenWeight S f‖ ^ 2 - ‖internal goldenWeight (physical (1 / √5)
      goldenWeight S f)‖ ^ 2 = Real.goldenRatio⁻¹ * ‖physical (1 / √5) goldenWeight S f‖ ^ 2
  /-- The `E₈` form along the levels: `A(φx) + A(φ⁻¹x) = 3A(x)` (`YangMills.E8Block.Ico.three_term`). -/
  three_term : ∀ (x : Ico), A (up x) + A (down x) = 3 * A x
  /-- The `E₈` form is log-convex in the level with the field norm as the defect: `A(φx)A(φ⁻¹x) − A(x)² = N(x)`
  (`YangMills.E8Block.Ico.A_up_mul_A_down`). -/
  A_up_mul_A_down : ∀ (x : Ico), A (up x) * A (down x) - A x ^ 2 = N x
  /-- `A(x)² ≤ A(φx)A(φ⁻¹x)` (`YangMills.E8Block.Ico.A_sq_le`). -/
  A_sq_le : ∀ (x : Ico), A x ^ 2 ≤ A (up x) * A (down x)
  /-- The field norm is the same one level up (`YangMills.E8Block.Ico.N_up`). -/
  N_up : ∀ (x : Ico), N (up x) = N x
  /-- The field norm is the same one level down (`YangMills.E8Block.Ico.N_down`). -/
  N_down : ∀ (x : Ico), N (down x) = N x
  /-- The step up a level stretches the first four-dimensional space: squared length times `φ²`
  (`YangMills.E8Block.Ico.par_up`). -/
  par_up : ∀ (x : Ico), par (up x) = φ ^ 2 * par x
  /-- and shrinks the second: squared length times `ψ² = φ⁻²` (`YangMills.E8Block.Ico.perp_up`). -/
  perp_up : ∀ (x : Ico), perp (up x) = ψ ^ 2 * perp x
  /-- The field norm is the product of the two squared lengths (`YangMills.E8Block.Ico.N_eq_par_mul_perp`). -/
  N_eq_par_mul_perp : ∀ (x : Ico), (N x : ℝ) = par x * perp x
  /-- The gap of the golden kernel is twice the regulator of `ℚ(√5)` (`YangMills.GoldenTree.golden_gap_eq_regulator`). -/
  golden_gap_eq_regulator : -Real.log goldenWeight = 2 * NumberField.Units.regulator K
  /-- The amplitude `1/√5` is `1/√|d|`, `d` the discriminant of `ℚ(√5)`
  (`YangMills.GoldenTree.golden_amplitude_eq_discr`). -/
  golden_amplitude_eq_discr : (1 : ℝ) / √5 = 1 / Real.sqrt |((NumberField.discr K : ℤ) : ℝ)|
  /-- Amplitude times gap is the residue of `ζ_{ℚ(√5)}` at `s = 1`
  (`YangMills.GoldenTree.golden_residue_eq_dedekind`). -/
  golden_residue_eq_dedekind : 1 / √5 * (-Real.log goldenWeight) = NumberField.dedekindZeta_residue K
  /-- Amplitude times gap is `L(1, χ₅)` (`YangMills.GoldenTree.golden_residue_eq_LFunction`). -/
  golden_residue_eq_LFunction : ((1 / √5 * (-Real.log goldenWeight) : ℝ) : ℂ) = DirichletCharacter.LFunction
      RH.Golden.chi5 1

/-- The identities of `GoldenLadder` hold: each field is its source theorem. -/
theorem goldenLadder_holds : GoldenLadder where
  goldenWeight_pos := @YangMills.GoldenTree.goldenWeight_pos
  goldenWeight_lt_one := @YangMills.GoldenTree.goldenWeight_lt_one
  golden_trace := @YangMills.GoldenTree.golden_trace
  golden_sub := @YangMills.GoldenTree.golden_sub
  golden_amplitude := @YangMills.GoldenTree.golden_amplitude
  golden_gap := @YangMills.GoldenTree.golden_gap
  kerr_weight := @YangMills.GoldenTree.kerr_weight
  amplitude_fixed_point := @YangMills.GoldenTree.amplitude_fixed_point
  golden_kernel := @YangMills.GoldenTree.golden_kernel
  golden_greens_function := @YangMills.GoldenTree.golden_greens_function
  golden_fold := @YangMills.GoldenTree.golden_fold
  three_term := @YangMills.E8Block.Ico.three_term
  A_up_mul_A_down := @YangMills.E8Block.Ico.A_up_mul_A_down
  A_sq_le := @YangMills.E8Block.Ico.A_sq_le
  N_up := @YangMills.E8Block.Ico.N_up
  N_down := @YangMills.E8Block.Ico.N_down
  par_up := @YangMills.E8Block.Ico.par_up
  perp_up := @YangMills.E8Block.Ico.perp_up
  N_eq_par_mul_perp := @YangMills.E8Block.Ico.N_eq_par_mul_perp
  golden_gap_eq_regulator := @YangMills.GoldenTree.golden_gap_eq_regulator
  golden_amplitude_eq_discr := @YangMills.GoldenTree.golden_amplitude_eq_discr
  golden_residue_eq_dedekind := @YangMills.GoldenTree.golden_residue_eq_dedekind
  golden_residue_eq_LFunction := @YangMills.GoldenTree.golden_residue_eq_LFunction

end GoldenLadder

section Coin

open Complex Set RH.CoinDoor

/-- The coin: the completed zeta function on the critical line, and the finiteness of the zeros it owes. Each field is
the statement of the named theorem, which holds with no hypothesis. -/
structure Coin : Prop where
  /-- The coin at height `t` is real and is the completed zeta function `Λ(½ + it)` itself (`RH.CoinDoor.coin_eq`). -/
  coin_eq : ∀ (t : ℝ), ((coin t : ℝ) : ℂ) = completedRiemannZeta (1 / 2 + (t : ℂ) * I)
  /-- The coin lands on zero at height `t` exactly when `ζ(½ + it) = 0` (`RH.CoinDoor.coin_eq_zero_iff`). -/
  coin_eq_zero_iff : ∀ (t : ℝ), coin t = 0 ↔ riemannZeta (1 / 2 + (t : ℂ) * I) = 0
  /-- Up to any height finitely many zeros in the strip are owed (`RH.CoinDoor.owed_finite`). -/
  owed_finite : ∀ (T : ℝ), (Owed T).Finite

/-- The identities of `Coin` hold: each field is its source theorem. -/
theorem coin_holds : Coin where
  coin_eq := @RH.CoinDoor.coin_eq
  coin_eq_zero_iff := @RH.CoinDoor.coin_eq_zero_iff
  owed_finite := @RH.CoinDoor.owed_finite

end Coin

/-- The Kerr mechanism: the six groups of unconditional identities of the Kerr dictionary. On the proof path it is
the part of the Kerr package that holds with no hypothesis, beside `RH.KerrOfRH.KerrPicture`, the part equivalent to
the Riemann hypothesis. -/
structure KerrMechanism : Prop where
  /-- The Kerr black hole of a rung, its ergospheres touching, its temperature window. -/
  kerrRung : KerrRung
  /-- The Hecke pair of a zero: heat against rotation, and the light cone. -/
  zeroPairKinematics : ZeroPairKinematics
  /-- The ladder: lattice half-steps rotate, a boost is past the edge. -/
  ladder : Ladder
  /-- The lattices `ℤ⁴`, `D₄`, `E₈` behind the rungs, and the letters of `S³`. -/
  rungLattices : RungLattices
  /-- The golden ladder: contraction by `φ⁻¹`, gap `2 log φ`, the step by `φ`, the arithmetic of `ℚ(√5)`. -/
  goldenLadder : GoldenLadder
  /-- The coin: the completed zeta function on the critical line. -/
  coin : Coin

/-- The Kerr mechanism holds, with no hypothesis. -/
theorem kerrMechanism : KerrMechanism :=
  ⟨kerrRung_holds, zeroPairKinematics_holds, ladder_holds, rungLattices_holds, goldenLadder_holds, coin_holds⟩

end RH.KerrMechanism
#print axioms RH.KerrMechanism.kerrRung_holds
#print axioms RH.KerrMechanism.zeroPairKinematics_holds
#print axioms RH.KerrMechanism.ladder_holds
#print axioms RH.KerrMechanism.rungLattices_holds
#print axioms RH.KerrMechanism.goldenLadder_holds
#print axioms RH.KerrMechanism.coin_holds
#print axioms RH.KerrMechanism.kerrMechanism
