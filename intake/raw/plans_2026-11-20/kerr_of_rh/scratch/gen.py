"""Generate KerrMechanism.lean: each field's statement is copied as text from its source theorem (extract.py);
the proof of each field is the source theorem itself, so Lean checks that the copy is that statement."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
from extract import find_decl

V16 = 'Vendor/Whole/Nov16/'; V19 = 'Vendor/Whole/Nov19/'; Y = 'intake/raw/plans_2026-11-17/ym_gap_newer/'
KCT = 'Vendor/Whole/Nov07/KerrComplexTime.lean'
SC = 'Theorems/Thm_RH_Paths_Scattering_isPole_phi_iff.lean'

# (field = source name, file, qualified source, prefix binders, docstring)
GROUPS = [
 ('KerrRung',
  'The Kerr black hole of a rung and its orbits touching: the flip, the ergospheres meeting at an imaginary angle, '
  'the prime as the ratio of the surface gravities, the windings as rungs, the Boltzmann variable of a rung, the '
  'rung temperature and its window, and the poles of the scattering phase.',
  'RH.Hammer.WeilCohnElkies RH.KerrComplexTime RH.Bootstrap.Winding RH.HawkingPage RH.HorizonWindow RH.Paths.Scattering',
  [
  ('kerr_one_add_poisson', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.kerr_one_add_poisson', '',
   'The flipped term of a Kerr black hole `0 < a < M`: `1 + poissonK(a/r₊, θ) = (r₊ − a cos θ)/(M − a cos θ)`, the '
   'outer horizon in the numerator (`RH.Bootstrap.StepThree.kerr_one_add_poisson`).'),
  ('kerr_flip_term', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.kerr_flip_term', '',
   'The flip `r ↦ r₊ + r₋ − r` exchanges the two horizons in the kernel term: `(r₋ − ρ)/(M − ρ)` at the flipped '
   'radius is `(r₊ − ρ)/(M − ρ)` (`RH.Bootstrap.StepThree.kerr_flip_term`).'),
  ('kerr_flipped_term_pos', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.kerr_flipped_term_pos', '',
   'The flipped term `1 + poissonK` is positive at every angle (`RH.Bootstrap.StepThree.kerr_flipped_term_pos`).'),
  ('kerr_poisson_twist', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.kerr_poisson_twist', '',
   'The Poisson kernel times its twist by `π` is the squared horizon half-gap over the squared ergosurface half-gap: '
   '`(M² − a²)/(M² − a² cos²θ)` (`RH.Bootstrap.StepThree.kerr_poisson_twist`).'),
  ('rung_touch', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.rung_touch', '',
   'On the rung of a prime `p` (`M = (p + 1)/4`, `a = √p/2`), `a cosh(½ log p) = M`: the two ergosurfaces meet at the '
   'imaginary angle `i · ½ log p` (`RH.Bootstrap.StepThree.rung_touch`).'),
  ('euler_pole_at_touch', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.euler_pole_at_touch', '',
   'At the touching angle the denominator `M − a cos θ` of the prime\'s term vanishes and its numerator '
   '`r₋ − a cos θ` is `−(p − 1)/4` (`RH.Bootstrap.StepThree.euler_pole_at_touch`).'),
  ('touch_is_photon', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.touch_is_photon', '',
   'The mode of the pole `s = 1` of `ζ` puts every prime `ℓ` at its touching angle: `ω(1) · log ℓ = −i · ½ log ℓ` '
   '(`RH.Bootstrap.StepThree.touch_is_photon`).'),
  ('flip_is_half_period', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.flip_is_half_period', '',
   'The flip is the half-period shift of the strip: `e^{−2π(b + i/2)} = −e^{−2πb}` '
   '(`RH.Bootstrap.StepThree.flip_is_half_period`).'),
  ('kerr_range_flip_disjoint', V16+'StepThree.lean', 'RH.Bootstrap.StepThree.kerr_range_flip_disjoint', '',
   'The flip `X ↦ −X` sends a value at or above `(√ℓ − 1)²` out of that range: the flip is not a symmetry of the '
   'Kerr range (`RH.Bootstrap.StepThree.kerr_range_flip_disjoint`).'),
  ('ergo_touch', KCT, 'RH.KerrComplexTime.ergo_touch', '',
   'The ergospheres of a Kerr black hole touch at an imaginary angle: with `y = ½ log(r₊/r₋)`, `a cosh y = M` and '
   '`M² − a² cos²(iy) = 0` (`RH.KerrComplexTime.ergo_touch`).'),
  ('prime_is_kappa_ratio', V16+'Winding.lean', 'RH.Bootstrap.Winding.prime_is_kappa_ratio', '',
   'On the rung of `p`, the ratio of the inner to the outer surface gravity is `p`: the prime\'s loop frequency '
   '`log p` is `log(κ₋/κ₊)` (`RH.Bootstrap.Winding.prime_is_kappa_ratio`).'),
  ('winding_rung', V16+'Winding.lean', 'RH.Bootstrap.Winding.winding_rung', '',
   'The `k`-th winding of a prime\'s loop on the critical line, `p^{−k/2} cos(kτ log p)`, is the real part of `p^{−w}` '
   'on the corner line of the rung `D = 2k`: winding `k` is dimension `2k` (`RH.Bootstrap.Winding.winding_rung`).'),
  ('winding_touch', V16+'Winding.lean', 'RH.Bootstrap.Winding.winding_touch', '',
   '`k` windings of a prime reach the touching angle of the level `p^k`: `k · ½ log p = ½ log(p^k)` '
   '(`RH.Bootstrap.Winding.winding_touch`).'),
  ('loop_boltzmann', V16+'Winding.lean', 'RH.Bootstrap.Winding.loop_boltzmann', '',
   'The weight of a winding is a Boltzmann factor: `(1/√p)^k = e^{−½ k log p}`, energy `k log p` at inverse '
   'temperature `½` (`RH.Bootstrap.Winding.loop_boltzmann`).'),
  ('kerrRung_two', V16+'Winding.lean', 'RH.Bootstrap.Winding.kerrRung_two', '',
   'On the critical line, rung `D = 2`, the Kerr rung of `p` is `p + 1` (`RH.Bootstrap.Winding.kerrRung_two`).'),
  ('kerrRung_pow', V16+'Winding.lean', 'RH.Bootstrap.Winding.kerrRung_pow', '',
   'The level `p^k` on rung `D` is the level `p` on rung `kD` (`RH.Bootstrap.Winding.kerrRung_pow`).'),
  ('kerrRung_winding', V16+'Winding.lean', 'RH.Bootstrap.Winding.kerrRung_winding', '',
   '`k` windings of the critical line at `p` are the Kerr rung `p^k + 1` (`RH.Bootstrap.Winding.kerrRung_winding`).'),
  ('spectral_curve_kw', V16+'Bootstrap.lean', 'RH.Bootstrap.Kerr.spectral_curve_kw', '',
   'The spectral curve `cosh 2πp + cosh 2πb = 2` at `u = e^{2πb} = 1/(t t*)`, `v = e^{2πp} = −t*/t`, the dual pair of '
   'the Hawking–Page duality (`RH.Bootstrap.Kerr.spectral_curve_kw`).'),
  ('isPole_phi_iff', SC, 'RH.Paths.Scattering.isPole_phi_iff', '',
   'In `0 < Re s < ½`, the scattering phase `φ` of the modular surface has a pole at `s` exactly when `ζ(2s) = 0`: the '
   'zeros are resonances (`RH.Paths.Scattering.isPole_phi_iff`).'),
  ('yRung_eq_tanh_touch', V16+'HawkingPage.lean', 'RH.HawkingPage.yRung_eq_tanh_touch', '',
   'The Boltzmann variable of rung `D` is `tanh` of half the touching angle `½ log(r₊/r₋)` of its ergospheres '
   '(`RH.HawkingPage.yRung_eq_tanh_touch`).'),
  ('sech_betaRung', V16+'HawkingPage.lean', 'RH.HawkingPage.sech_betaRung', '',
   'The inner horizon\'s surface gravity of rung `D` is `sech(β_D/2)`, `β_D` the rung\'s inverse temperature '
   '(`RH.HawkingPage.sech_betaRung`).'),
  ('tanh_betaRung', V16+'HawkingPage.lean', 'RH.HawkingPage.tanh_betaRung', '',
   'The inner horizon\'s angular velocity of rung `D` is `tanh(β_D/2)` (`RH.HawkingPage.tanh_betaRung`).'),
  ('kw_duality', V16+'HawkingPage.lean', 'RH.HawkingPage.kw_duality', '',
   'The duality `t ↦ t* = (t + 1)/(t − 1)` of the rung variable is an involution of `t > 1` with '
   '`sinh τ · sinh τ* = 1` (`RH.HawkingPage.kw_duality`).'),
  ('yRung_eq_dual', V16+'HawkingPage.lean', 'RH.HawkingPage.yRung_eq_dual', '',
   'The Boltzmann variable of a rung is `1/t*`, the inverse of the dual of `t = √(D − 1)` '
   '(`RH.HawkingPage.yRung_eq_dual`).'),
  ('twist_dual_rung', V16+'HawkingPage.lean', 'RH.HawkingPage.twist_dual_rung', '',
   'The fermion sign `y ↦ −y` sends rung `D` to rung `D/(D − 1)`, with `1/D + 1/D′ = 1` and `√(D′ − 1) = 1/√(D − 1)`: '
   'the exchange of the two horizons (`RH.HawkingPage.twist_dual_rung`).'),
  ('hecke_factor_split', V16+'HorizonWindow.lean', 'RH.HorizonWindow.hecke_factor_split', '',
   'The Hecke factor `1 − (p^s + p^{1−s}) t + p t²` of a mode splits with roots the two horizons `p^{−s}`, `p^{s−1}` '
   '(`RH.HorizonWindow.hecke_factor_split`).'),
  ('horizons_coincide_iff', V16+'HorizonWindow.lean', 'RH.HorizonWindow.horizons_coincide_iff', '',
   'At `p > 1` the two horizons of a mode have the same modulus exactly when `Re s = ½` '
   '(`RH.HorizonWindow.horizons_coincide_iff`).'),
  ('rungTemp_eq', V16+'HorizonWindow.lean', 'RH.HorizonWindow.rungTemp_eq', '',
   'The temperature of rung `D` is `u + 2/u` with `u = 2^{D/4}` (`RH.HorizonWindow.rungTemp_eq`).'),
  ('rungTemp_reflect', V16+'HorizonWindow.lean', 'RH.HorizonWindow.rungTemp_reflect', '',
   'The mirror `D ↦ 4 − D`, small and large black hole exchanged, keeps the temperature '
   '(`RH.HorizonWindow.rungTemp_reflect`).'),
  ('rungTemp_four', V16+'HorizonWindow.lean', 'RH.HorizonWindow.rungTemp_four', '',
   'The photon rung `D = 4` is at the Hawking–Page temperature `3` (`RH.HorizonWindow.rungTemp_four`).'),
  ('rungTemp_lt_three_iff', V16+'HorizonWindow.lean', 'RH.HorizonWindow.rungTemp_lt_three_iff', '',
   'A rung is below the Hawking–Page temperature exactly when `0 < D < 4` (`RH.HorizonWindow.rungTemp_lt_three_iff`).'),
  ('minTemp_lt_rungTemp_iff', V16+'HorizonWindow.lean', 'RH.HorizonWindow.minTemp_lt_rungTemp_iff', '',
   'A rung is above the minimum temperature `2√2`, where the horizons coincide, exactly when `D ≠ 2` '
   '(`RH.HorizonWindow.minTemp_lt_rungTemp_iff`).'),
  ('window_iff', V16+'HorizonWindow.lean', 'RH.HorizonWindow.window_iff', '',
   'A rung is strictly between the minimum and the Hawking–Page temperature exactly when `0 < D < 4`, `D ≠ 2` '
   '(`RH.HorizonWindow.window_iff`).'),
  ]),
 ('ZeroPairKinematics',
  'The Hecke pair of a zero: heat against rotation at each prime, and the light cone of the eigenvalue '
  '`p^s + p^{1−s}`.',
  'MeasureTheory RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree RH.OneSided RH.LevinsonReflection '
  'RH.BoundGivesHeat RH.LightCone',
  [
  ('normSq_heckePair', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.normSq_heckePair', '',
   'The squared size of the Hecke pair `q^ρ + q^{1−ρ}` is `4q (sinh²((Re ρ − ½) log q) + cos²(Im ρ log q))`: heat '
   'plus rotation (`RH.BoundGivesHeat.normSq_heckePair`).'),
  ('pairWithin_iff', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.pairWithin_iff', '',
   'The pair is within the Ramanujan circle `4q` exactly when its heat `sinh²((Re ρ − ½) log q)` is paid by its turn '
   '`sin²(Im ρ log q)` (`RH.BoundGivesHeat.pairWithin_iff`).'),
  ('pairWithin_onLine', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.pairWithin_onLine', '',
   'A point on the critical line is within the circle at every `q` (`RH.BoundGivesHeat.pairWithin_onLine`).'),
  ('not_pairWithin_of_band', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.not_pairWithin_of_band', '',
   'Each `q > 1` clears a band: a point with `|Re ρ − ½| log q ≥ 1` is outside the circle at `q` '
   '(`RH.BoundGivesHeat.not_pairWithin_of_band`).'),
  ('band_of_pairWithin', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.band_of_pairWithin', '',
   'Within the circle at `q`, a point is within `1/log q` of the line (`RH.BoundGivesHeat.band_of_pairWithin`).'),
  ('exists_offLine_pairWithin', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.exists_offLine_pairWithin', '',
   'No single `q` decides: some point off the line is within the circle at `q` '
   '(`RH.BoundGivesHeat.exists_offLine_pairWithin`).'),
  ('lap_heckeW', V19+'BoundGivesHeat.lean', 'RH.BoundGivesHeat.lap_heckeW', '',
   'On each zero the window\'s Hecke operator is the pair: the transform of `T_q g` at `ρ − ½` is '
   '`(q^ρ + q^{1−ρ})` times that of `g` (`RH.BoundGivesHeat.lap_heckeW`).'),
  ('re_half_iff_confined', V16+'LightCone.lean', 'RH.LightCone.re_half_iff_confined', '',
   'For `p > 1`, `Re s = ½` exactly when the energy `p^s + p^{1−s}` is real with square at most `4p`: confined to '
   'the light cone (`RH.LightCone.re_half_iff_confined`).'),
  ('lam_real_eq_cosh', V16+'LightCone.lean', 'RH.LightCone.lam_real_eq_cosh', '',
   'For real `σ` the energy is `2√p cosh` of the rapidity `(σ − ½) log p` (`RH.LightCone.lam_real_eq_cosh`).'),
  ('rest_frame', V16+'LightCone.lean', 'RH.LightCone.rest_frame', '',
   'For real `σ` the energy is at least the mass `2√p`, with equality exactly at rest, `σ = ½` '
   '(`RH.LightCone.rest_frame`).'),
  ('lightCone_cover', V16+'LightCone.lean', 'RH.LightCone.lightCone_cover', '',
   'With invariant mass squared `uv < Δ²`, some boost brings the energy `(u + v)/2` below `Δ` '
   '(`RH.LightCone.lightCone_cover`).'),
  ]),
 ('Ladder',
  'The ladder `(x + y)²/(xy)` of a pair of eigenvalues: `4` is the edge, lattice half-steps are on the rotation side '
  '`≤ 4`, a boost with different eigenvalues is past the edge.',
  'YangMills.KerrOrbits YangMills.LadderBridge LadderGap YangMills.QuaternionLadder YangMills.HalfBlock',
  [
  ('horizon_factor', Y+'KerrOrbits.lean', 'YangMills.KerrOrbits.horizon_factor', '{x y : ℝ}',
   'The Kerr horizon polynomial of mass `(x + y)/2` and spin squared `xy` has the two eigenvalues as its horizons '
   '(`YangMills.KerrOrbits.horizon_factor`).'),
  ('ladder_ge_four', Y+'KerrOrbits.lean', 'YangMills.KerrOrbits.ladder_ge_four', '{x y : ℝ}',
   'For positive eigenvalues the ladder value is at least the edge `4` (`YangMills.KerrOrbits.ladder_ge_four`).'),
  ('ladder_eq_four_iff', Y+'KerrOrbits.lean', 'YangMills.KerrOrbits.ladder_eq_four_iff', '{x y : ℝ}',
   'It is `4` exactly when the eigenvalues coincide: the extremal hole (`YangMills.KerrOrbits.ladder_eq_four_iff`).'),
  ('ladder_sub_four', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladder_sub_four', '',
   'The distance from the edge is `(x − y)²/(xy)` (`YangMills.LadderBridge.ladder_sub_four`).'),
  ('four_lt_ladder', Y+'LadderBridge.lean', 'YangMills.LadderBridge.four_lt_ladder', '',
   'Different positive eigenvalues, a boost, are past the edge (`YangMills.LadderBridge.four_lt_ladder`).'),
  ('ladder_param', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladder_param', '',
   'For the boosted pair `g e^τ`, `g e^{−τ}` the ladder value is `4cosh²τ` (`YangMills.LadderBridge.ladder_param`).'),
  ('ladder_pow', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladder_pow', '',
   'Over a period `N` the rapidity is `N` times half the log gap: ladder value `4cosh²(N (log a − log b)/2)` '
   '(`YangMills.LadderBridge.ladder_pow`).'),
  ('ladderS_two', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladderS_two', '',
   'The ladder value of the corner of order `2` is `0` (`YangMills.LadderBridge.ladderS_two`).'),
  ('ladderS_three', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladderS_three', '',
   'The ladder value of the corner of order `3` is `1` (`YangMills.LadderBridge.ladderS_three`).'),
  ('ladderS_four', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladderS_four', '',
   'The ladder value of the corner of order `4` is `2` (`YangMills.LadderBridge.ladderS_four`).'),
  ('ladderS_six', Y+'LadderBridge.lean', 'YangMills.LadderBridge.ladderS_six', '',
   'The ladder value of the corner of order `6` is `3` (`YangMills.LadderBridge.ladderS_six`).'),
  ('two_lt_edge', Y+'LadderBridge.lean', 'YangMills.LadderBridge.two_lt_edge', '',
   '`2 < 2√2 < 3` (`YangMills.LadderBridge.two_lt_edge`).'),
  ('ladderOf_le_four', Y+'QuaternionLadder.lean', 'YangMills.QuaternionLadder.ladderOf_le_four', '',
   'Every lattice quaternion half-step is on the rotation side of the edge, `tr²/N ≤ 4` '
   '(`YangMills.QuaternionLadder.ladderOf_le_four`).'),
  ('rotEnergy_eq_normSq', Y+'QuaternionLadder.lean', 'YangMills.QuaternionLadder.rotEnergy_eq_normSq', '',
   'The rotation energy of a half-step `α` is the norm of `α − 1` '
   '(`YangMills.QuaternionLadder.rotEnergy_eq_normSq`).'),
  ('one_le_normSq_sub_one', Y+'QuaternionLadder.lean', 'YangMills.QuaternionLadder.one_le_normSq_sub_one', '',
   'A lattice half-step other than `1` is at distance at least one from `1`: the rotation energy has a gap '
   '(`YangMills.QuaternionLadder.one_le_normSq_sub_one`).'),
  ('unit_corner', Y+'QuaternionLadder.lean', 'YangMills.QuaternionLadder.unit_corner', '',
   'A unit sits on a corner of `(2,3,∞)`: ladder value `0`, `1` or the cusp `4` '
   '(`YangMills.QuaternionLadder.unit_corner`).'),
  ]),
 ('RungLattices',
  'The lattices behind the rungs: rung `4` is `ℤ⁴`, rung `8` is `E₈` glued from `D₄`, and the letters of `S³` count '
  'the rung.',
  'RH.HawkingPage RH.E8Absorption',
  [
  ('rung_four_is_Z4', V16+'HawkingPage.lean', 'RH.HawkingPage.rung_four_is_Z4', '',
   'Rung `4` is the spectral zeta of the lattice `ℤ⁴`, up to its factor at `2` (`RH.HawkingPage.rung_four_is_Z4`).'),
  ('rung_eight_is_E8', V16+'HawkingPage.lean', 'RH.HawkingPage.rung_eight_is_E8', '',
   'Rung `8` is the spectral zeta of the lattice `E₈`, with no factor at `2` (`RH.HawkingPage.rung_eight_is_E8`).'),
  ('e8_glue_all_shells', V16+'HawkingPage.lean', 'RH.HawkingPage.e8_glue_all_shells', '',
   'The theta function of `E₈` is that of two copies of `D₄` glued along the four classes, on every shell '
   '(`RH.HawkingPage.e8_glue_all_shells`).'),
  ('triality', V16+'HawkingPage.lean', 'RH.HawkingPage.triality', '',
   'Triality: the vector and the spinor coset of `D₄` have the same theta function (`RH.HawkingPage.triality`).'),
  ('e8_glue_three', V16+'HawkingPage.lean', 'RH.HawkingPage.e8_glue_three', '',
   '`E₈` is two copies of `D₄` and three times the glue: `Θ_{E₈} = Θ_{D₄}² + 3Θ_{D₄+v}²` '
   '(`RH.HawkingPage.e8_glue_three`).'),
  ('rung_join', V16+'HawkingPage.lean', 'RH.HawkingPage.rung_join', '',
   'Gluing two rungs: the surface-gravity ratio of rung `D₁ + D₂` is the sum of the two ratios plus one, and the '
   'spin axes add with `½` (`RH.HawkingPage.rung_join`).'),
  ('rung_count', V16+'HawkingPage.lean', 'RH.HawkingPage.rung_count', '',
   'The rung is a thermal count: `(D − 2)/4 = y/(1 − y)² = Σ k y^k` at its Boltzmann variable '
   '(`RH.HawkingPage.rung_count`).'),
  ('hagedorn_iff_count', V16+'HawkingPage.lean', 'RH.HawkingPage.hagedorn_iff_count', '',
   'The Hagedorn point `z(y) = 1` is the count `y/(1 − y)² = ½` (`RH.HawkingPage.hagedorn_iff_count`).'),
  ('letters_hasSum', V16+'HawkingPage.lean', 'RH.HawkingPage.letters_hasSum', '',
   'The single-letter partition function of `S³`: `z(y) = Σ_{k ≥ 2} 2(k² − 1) y^k` (`RH.HawkingPage.letters_hasSum`).'),
  ('letters_dirichlet', V16+'HawkingPage.lean', 'RH.HawkingPage.letters_dirichlet', '',
   'The spectral zeta of the letters of `S³` is `2^{s+1}(ζ(s − 2) − ζ(s))` (`RH.HawkingPage.letters_dirichlet`).'),
  ('letters_dirichlet_twisted', V16+'HawkingPage.lean', 'RH.HawkingPage.letters_dirichlet_twisted', '',
   'With the fermion sign each zeta picks up its factor at `2` (`RH.HawkingPage.letters_dirichlet_twisted`).'),
  ]),
 ('GoldenLadder',
  'The golden ladder: the tree kernel at the golden weight `φ⁻²`, its contraction by `φ⁻¹` and its gap `2 log φ`; '
  'the step by `φ` on the icosian lattice; the gap as the regulator of `ℚ(√5)`.',
  'YangMills.GoldenTree YangMills.E8Block YangMills.E8Block.Ico RH.GoldenResidue',
  [
  ('goldenWeight_pos', Y+'GoldenTree.lean', 'YangMills.GoldenTree.goldenWeight_pos', '',
   'The golden weight `φ⁻²` is positive (`YangMills.GoldenTree.goldenWeight_pos`).'),
  ('goldenWeight_lt_one', Y+'GoldenTree.lean', 'YangMills.GoldenTree.goldenWeight_lt_one', '',
   'The golden weight is below `1`: a contraction (`YangMills.GoldenTree.goldenWeight_lt_one`).'),
  ('golden_trace', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_trace', '',
   '`u⁻¹ + u = 3` at the golden weight: the trace of the golden class (`YangMills.GoldenTree.golden_trace`).'),
  ('golden_sub', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_sub', '',
   '`u⁻¹ − u = √5` at the golden weight (`YangMills.GoldenTree.golden_sub`).'),
  ('golden_amplitude', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_amplitude', '',
   'The amplitude `u/(1 − u²)` at the golden weight is `1/√5` (`YangMills.GoldenTree.golden_amplitude`).'),
  ('golden_gap', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_gap', '',
   'The gap `−log u` at the golden weight is `2 log φ` (`YangMills.GoldenTree.golden_gap`).'),
  ('kerr_weight', Y+'GoldenTree.lean', 'YangMills.GoldenTree.kerr_weight', '',
   'The Kerr weight `(1 − κ)/(1 + κ)` at `κ = 1/√5` is the golden weight (`YangMills.GoldenTree.kerr_weight`).'),
  ('amplitude_fixed_point', Y+'GoldenTree.lean', 'YangMills.GoldenTree.amplitude_fixed_point', '',
   'The amplitude returns the ratio exactly at `κ = 1/√5` (`YangMills.GoldenTree.amplitude_fixed_point`).'),
  ('golden_kernel', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_kernel', '{q : ℕ}',
   'The golden tree kernel is `φ^{−2d(x,y)}/√5` (`YangMills.GoldenTree.golden_kernel`).'),
  ('golden_greens_function', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_greens_function', '',
   'The golden kernel is the Green\'s function of `(6 − √5) − A` on the 4-regular tree '
   '(`YangMills.GoldenTree.golden_greens_function`).'),
  ('golden_fold', Y+'GoldenTree.lean', 'YangMills.GoldenTree.golden_fold', '{q : ℕ}',
   'At the golden weight the internal map contracts by exactly `φ⁻¹`, and physical minus internal is `φ⁻¹` times '
   'physical: the gap `1 − φ⁻² = φ⁻¹` of the golden fold (`YangMills.GoldenTree.golden_fold`).'),
  ('three_term', Y+'E8Block.lean', 'YangMills.E8Block.Ico.three_term', '',
   'The `E₈` form along the levels: `A(φx) + A(φ⁻¹x) = 3A(x)` (`YangMills.E8Block.Ico.three_term`).'),
  ('A_up_mul_A_down', Y+'E8Block.lean', 'YangMills.E8Block.Ico.A_up_mul_A_down', '',
   'The `E₈` form is log-convex in the level with the field norm as the defect: `A(φx)A(φ⁻¹x) − A(x)² = N(x)` '
   '(`YangMills.E8Block.Ico.A_up_mul_A_down`).'),
  ('A_sq_le', Y+'E8Block.lean', 'YangMills.E8Block.Ico.A_sq_le', '',
   '`A(x)² ≤ A(φx)A(φ⁻¹x)` (`YangMills.E8Block.Ico.A_sq_le`).'),
  ('N_up', Y+'E8Block.lean', 'YangMills.E8Block.Ico.N_up', '',
   'The field norm is the same one level up (`YangMills.E8Block.Ico.N_up`).'),
  ('N_down', Y+'E8Block.lean', 'YangMills.E8Block.Ico.N_down', '',
   'The field norm is the same one level down (`YangMills.E8Block.Ico.N_down`).'),
  ('par_up', Y+'E8Block.lean', 'YangMills.E8Block.Ico.par_up', '',
   'The step up a level stretches the first four-dimensional space: squared length times `φ²` '
   '(`YangMills.E8Block.Ico.par_up`).'),
  ('perp_up', Y+'E8Block.lean', 'YangMills.E8Block.Ico.perp_up', '',
   'and shrinks the second: squared length times `ψ² = φ⁻²` (`YangMills.E8Block.Ico.perp_up`).'),
  ('N_eq_par_mul_perp', Y+'E8Block.lean', 'YangMills.E8Block.Ico.N_eq_par_mul_perp', '',
   'The field norm is the product of the two squared lengths (`YangMills.E8Block.Ico.N_eq_par_mul_perp`).'),
  ('golden_gap_eq_regulator', Y+'GoldenArithmetic.lean', 'YangMills.GoldenTree.golden_gap_eq_regulator', '',
   'The gap of the golden kernel is twice the regulator of `ℚ(√5)` (`YangMills.GoldenTree.golden_gap_eq_regulator`).'),
  ('golden_amplitude_eq_discr', Y+'GoldenArithmetic.lean', 'YangMills.GoldenTree.golden_amplitude_eq_discr', '',
   'The amplitude `1/√5` is `1/√|d|`, `d` the discriminant of `ℚ(√5)` '
   '(`YangMills.GoldenTree.golden_amplitude_eq_discr`).'),
  ('golden_residue_eq_dedekind', Y+'GoldenArithmetic.lean', 'YangMills.GoldenTree.golden_residue_eq_dedekind', '',
   'Amplitude times gap is the residue of `ζ_{ℚ(√5)}` at `s = 1` '
   '(`YangMills.GoldenTree.golden_residue_eq_dedekind`).'),
  ('golden_residue_eq_LFunction', Y+'GoldenArithmetic.lean', 'YangMills.GoldenTree.golden_residue_eq_LFunction', '',
   'Amplitude times gap is `L(1, χ₅)` (`YangMills.GoldenTree.golden_residue_eq_LFunction`).'),
  ]),
 ('Coin',
  'The coin: the completed zeta function on the critical line, and the finiteness of the zeros it owes.',
  'Complex Set RH.CoinDoor',
  [
  ('coin_eq', V19+'CoinDoor.lean', 'RH.CoinDoor.coin_eq', '',
   'The coin at height `t` is real and is the completed zeta function `Λ(½ + it)` itself (`RH.CoinDoor.coin_eq`).'),
  ('coin_eq_zero_iff', V19+'CoinDoor.lean', 'RH.CoinDoor.coin_eq_zero_iff', '',
   'The coin lands on zero at height `t` exactly when `ζ(½ + it) = 0` (`RH.CoinDoor.coin_eq_zero_iff`).'),
  ('owed_finite', V19+'CoinDoor.lean', 'RH.CoinDoor.owed_finite', '',
   'Up to any height finitely many zeros in the strip are owed (`RH.CoinDoor.owed_finite`).'),
  ]),
]

FIELD_OF = {'KerrRung': 'kerrRung', 'ZeroPairKinematics': 'zeroPairKinematics', 'Ladder': 'ladder',
            'RungLattices': 'rungLattices', 'GoldenLadder': 'goldenLadder', 'Coin': 'coin'}
EXTRA_OPEN = {'GoldenLadder': 'open scoped goldenRatio\n'}

def wrap(text, indent, width=118, first=0):
    words, lines, cur = text.split(), [], ''
    for w in words:
        lead = first if not lines else len(indent)
        if cur and lead + len(cur) + 1 + len(w) > width:
            lines.append(cur); cur = w
        else:
            cur = w if not cur else cur + ' ' + w
    lines.append(cur)
    return ('\n' + indent).join(lines)

def stmt(binders, concl, indent, first):
    c = ' '.join(concl.split())
    s = (f'∀ {binders}, {c}' if binders else c)
    return wrap(s, indent + '    ', first=first)

def main(root):
    out = []
    w = out.append
    imports = ['Vendor.Whole.Nov16.StepThree', 'Vendor.Whole.Nov07.KerrComplexTime', 'Vendor.Whole.Nov16.Winding',
               'Vendor.Whole.Nov16.Bootstrap', 'Theorems.Thm_RH_Paths_Scattering_isPole_phi_iff',
               'Vendor.Whole.Nov16.HawkingPage', 'Vendor.Whole.Nov16.HorizonWindow', 'Vendor.Whole.Nov16.LightCone',
               'Vendor.Whole.Nov19.BoundGivesHeat', 'Vendor.Whole.Nov19.CoinDoor', 'KerrOrbits', 'LadderBridge',
               'QuaternionLadder', 'GoldenTree', 'E8Block', 'GoldenArithmetic']
    for i in imports: w(f'import {i}')
    w(open(os.path.join(os.path.dirname(__file__), 'header.txt'), encoding='utf-8').read())
    for g, gdoc, opens, items in GROUPS:
        w(f'section {g}\n\nopen {opens}\n' + EXTRA_OPEN.get(g, ''))
        w(f'/-- {wrap(gdoc + " Each field is the statement of the named theorem, which holds with no hypothesis.", "", first=4)} -/')
        w(f'structure {g} : Prop where')
        for name, f, q, pre, doc in items:
            d, b, c = find_decl(os.path.join(root, f), name)
            binders = ' '.join(x for x in [pre, b] if x)
            w(f'  /-- {wrap(doc, "  ", first=6)} -/')
            w(f'  {name} : {stmt(binders, c, "  ", len(name) + 5)}')
        w('')
        w(f'/-- The identities of `{g}` hold: each field is its source theorem. -/')
        w(f'theorem {FIELD_OF[g]}_holds : {g} where')
        for name, f, q, pre, doc in items:
            w(f'  {name} := @{q}')
        w(f'\nend {g}\n')
    w(open(os.path.join(os.path.dirname(__file__), 'footer.txt'), encoding='utf-8').read())
    sys.stdout.write('\n'.join(out))

main(sys.argv[1])
