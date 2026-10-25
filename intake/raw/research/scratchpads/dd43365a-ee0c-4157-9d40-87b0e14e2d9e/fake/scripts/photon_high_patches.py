import re

"""Hand edits applied after `gen_photon_high.py` renames and substitutes: (module suffix or None for every module,
old text, new text). Each is a place where a constant of OpenAI's proof is a *derived* number at their geometry,
or where the photon geometry needs the certificate of `Bridge/PhotonGeometry.lean`."""

PATCHES = [
    # the exponent relative to θ + c (OpenAI: −331/16000 + (2/3 + 1/8000)δ + q/6); from `sourceExponent_photon` by ring
    ('Detector/CentralExponent', '-331/16000+(2/3+1/8000)*δ+q/6-', '-13/800+(131/200)*δ+(31/200)*q-'),
    ('Detector/CentralExponent', 'import OAI.NumberTheory.DirichletL.Detector.CentralExponent\n',
     'import OAI.NumberTheory.DirichletL.Detector.CentralExponent\nimport OAI.Bridge.PhotonGeometry\n'),
    # balanced bins: the photon-geometry certificate in place of OpenAI's `new_balanced_endpoint_margin`
    ('Detector/CentralExponent',
     '  have hb := Endpoint.new_balanced_endpoint_margin hδ hδ1\n',
     '  have hb := Bridge.PhotonGeometry.photon_balanced hδ hδ1\n'),
    ('Detector/CentralExponent',
     '  unfold Endpoint.newBalancedExponent Endpoint.balancedExponent at hb\n',
     '  unfold Bridge.PhotonGeometry.photonExponent Bridge.PhotonGeometry.sourceExponentAt\n'
     '    Bridge.PhotonGeometry.offsetAt Bridge.PhotonGeometry.lxP Bridge.PhotonGeometry.lyP\n'
     '    Bridge.PhotonGeometry.ellP Bridge.PhotonGeometry.thetaP at hb\n'
     '  have hq : (1/2-(1/2-x))*δ = δ*x := by ring\n'
     '  rw [hq] at hb\n'),
    # high bins: −13/800 − (2/25)δ at the photon geometry (OpenAI: −331/16000 − (499/8000)δ, 499/8000 = b/2)
    (None, '-331/16000-(499/8000)*δ', '-13/800-(2/25)*δ'),
    # the slot length ℓ passed positionally or bounding the slot product `∏ N(p_j) ≤ b^K Z^ℓ`
    ('PrimeRows/CubeNormalizer', 'Z (1/6) hZ (fun j _=>hmass.1 j)', 'Z (31/200) hZ (fun j _=>hmass.1 j)'),
    ('PrimeRows/CentralFiniteError', '(128*b)^K*Z^(1/6:ℝ)', '(128*b)^K*Z^(31/200:ℝ)'),
    ('PrimeRows/CentralErrorSaving', 'b^K*Z^(1/6:ℝ)', 'b^K*Z^(31/200:ℝ)'),
    # `Z^6 · (Z^ℓ)^3 = Z^{13/2}` at ℓ = 1/6; at ℓ = 31/200 it is `≤` (Z ≥ 1), and OpenAI's statement is kept
    ('PrimeRows/CentralErrorSaving',
     """    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hZ0.le,←Real.rpow_natCast Z 6]
      have heq : Z^(6:ℝ)*Z^((1/6:ℝ)*(3:ℕ))=Z^(13/2:ℝ) := by rw [←Real.rpow_add hZ0];norm_num
      rw [←heq]
      norm_num only [Nat.cast_ofNat]
      ring""",
     """    _ ≤ _ := by
      have hle : Z^(6:ℕ)*(Z^(31/200:ℝ))^3 ≤ Z^(13/2:ℝ) := by
        rw [← Real.rpow_natCast (Z^(31/200:ℝ)) 3, ← Real.rpow_mul hZ0.le, ← Real.rpow_natCast Z 6,
          ← Real.rpow_add hZ0]
        exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
      calc (η.modulus.absNorm:ℝ)^2*Z^6*(b^K*Z^(31/200:ℝ))^3
          = (η.modulus.absNorm:ℝ)^2*(b^K)^3*(Z^(6:ℕ)*(Z^(31/200:ℝ))^3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)"""),
    ('PrimeRows/CubeFiniteError', 'show (1/6:ℝ)≤1 by norm_num', 'show (31/200:ℝ)≤1 by norm_num'),
    # OpenAI's slot length ℓ = 1/6 inside the slot exponents: ∏ (Z^{ell_j})^{−4/25 + g_j + mesh} = Z^{ℓ(q − 4/25) + ℓ mesh}
    # with q the ell-weighted mean of g; floor amplitude 1/100 gives ℓ(1/100 − 4/25) (OpenAI: −1/40)
    (None, re.compile(r'1/\(6\*d\)'), '(31/200)/d'),
    (None, re.compile(r'(weightedMean \S+ \(fun j=>ell j/d\) g)=6\*\('), r'\1=(200/31)*('),
    (None, re.compile(r'-\(2/75:ℝ\)\+weightedMean (\S+) \(fun j=>ell j/d\) g/6\+mesh/6'),
     r'-(31/1250:ℝ)+weightedMean \1 (fun j=>ell j/d) g*(31/200)+(31/200)*mesh'),
    (None, re.compile(r'-2/75\+q/6\+mesh/6'), '-31/1250+(31/200)*q+(31/200)*mesh'),
    (None, re.compile(r'-1/40\+mesh/6'), '-93/4000+(31/200)*mesh'),
    (None, re.compile(r'mesh/6'), '(31/200)*mesh'),
    (None, re.compile(r'\+t\+t/6'), '+t+(31/200)*t'),
    # dmax, the largest row scale, which OpenAI sets to the same number as θ. The prime supply
    # (`physical_slot_widths`: ℓ/dmax ≥ 7/37) needs dmax ≤ 37ℓ/7 = 1147/1400 < θ; the conductor needs dmax ≥ 13/16 + 3t
    ('ParametersHighData', '(41500/48000)*rmin≤ell j', '(1147/1400)*rmin≤ell j'),
    ('ParametersHighData', 'sigma+e≤(41500/48000)*((41500/48000)*rmin)', 'sigma+e≤(41500/48000)*((1147/1400)*rmin)'),
    ('Detector/FinalAssemblyFixedHigh', '(13/16:ℝ)+D.t+2*D.t≤41500/48000', '(13/16:ℝ)+D.t+2*D.t≤1147/1400'),
    ('Detector/FinalAssemblyFixedHigh', 'D.t (1/200) (41500/48000) D.rmin', 'D.t (1/200) (1147/1400) D.rmin'),
    ('Detector/FinalAssemblyFixedHigh', 'sourceDyad_geometry_eventually (1/200) (41500/48000)',
     'sourceDyad_geometry_eventually (1/200) (1147/1400)'),
    ('PrimeRows/CubeSlotExponent', '(∑j∈slots,ell j/d)=(31/200)/d := by\n  rw [←Finset.sum_div,hell]\n  ring\n',
     '(∑j∈slots,ell j/d)=(31/200)/d := by\n  rw [←Finset.sum_div,hell]\n'),
    ('Detector/FinalAssemblyMomentInput', '(1/200:ℝ)≤d → d≤41500/48000 →', '(1/200:ℝ)≤d → d≤1147/1400 →'),
    ('Detector/FinalAssemblyMomentInput', 'Z d a D.ε τ (41500/48000) 2 D.t D.t i z Δ', 'Z d a D.ε τ (1147/1400) 2 D.t D.t i z Δ'),
    # Δ = β − θ ≤ 6001/48000 (OpenAI's bound, from β ≤ 1 at their θ); here from OpenAI's theorem β ≤ 41999/48000
    ('Detector/FinalAssemblyHigh', 'HeckeZeroSupremum.beta-41500/48000≤6001/48000 := by linarith [HeckeZeroSupremum.beta_le_one]',
     'HeckeZeroSupremum.beta-41500/48000≤6001/48000 := by linarith [Bridge.TailOpenAI.beta_le]'),
    ('PrimeRows/HighFromMoments', 'HeckeZeroSupremum.beta-41500/48000≤6001/48000 := by linarith [HeckeZeroSupremum.beta_le_one]',
     'HeckeZeroSupremum.beta-41500/48000≤6001/48000 := by linarith [Bridge.TailOpenAI.beta_le]'),
    (None, re.compile(r'\n\n/-! Photon-geometry copy of `(OAI\.NumberTheory\.DirichletL\.(?:Detector\.FinalAssemblyHigh|PrimeRows\.HighFromMoments))`'),
     r'\nimport OAI.Bridge.TailOpenAI\n\n/-! Photon-geometry copy of `\1`'),
    # slots ell_j = (93/100)·w_j/(6A): sum (93/100)/6 = 31/200, each below OpenAI's 2/(6A)
    ('ParametersSlotLengths', """  let ell : Fin N→ℝ := fun j=>w j/(6*A)
  refine ⟨N,hNnat,ell,?_,?_,?_⟩
  · intro j k he
    have hden : 6*A≠0 := by positivity
    have hwjk : w j=w k := (div_left_inj' hden).mp he""", """  let ell : Fin N→ℝ := fun j=>(93/100)*(w j/(6*A))
  refine ⟨N,hNnat,ell,?_,?_,?_⟩
  · intro j k he
    have hden : 6*A≠0 := by positivity
    have he0 : w j/(6*A)=w k/(6*A) := by dsimp only [ell] at he; linarith
    have hwjk : w j=w k := (div_left_inj' hden).mp he0"""),
    ('ParametersSlotLengths', """    · exact div_pos (by linarith [(hw j).1]) (by positivity)
    · calc
        ell j < 2/(6*A) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (hw j).2""", """    · exact mul_pos (by norm_num) (div_pos (by linarith [(hw j).1]) (by positivity))
    · have hpos : 0<w j/(6*A) := div_pos (by linarith [(hw j).1]) (by positivity)
      calc
        ell j ≤ w j/(6*A) := by dsimp only [ell]; linarith
        _ < 2/(6*A) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (hw j).2"""),
    ('ParametersSlotLengths', """    rw [←Finset.sum_div]
    change A/(6*A)=1/6
    field_simp""", """    rw [←Finset.mul_sum,←Finset.sum_div]
    change (93/100)*(A/(6*A))=31/200
    field_simp
    ring"""),
    # dmax in the central budget and the HighData construction (see the HighData/fixed_high_bound patches)
    ('ParametersCentralBudget', '(13/16:ℝ)+t+2*t≤41500/48000 ∧ (41500/48000:ℝ)≤1147/1400',
     '(13/16:ℝ)+t+2*t≤1147/1400 ∧ (1147/1400:ℝ)≤1147/1400'),
    ('ParametersHighData', 'exists_physical_slot_lengths_photon (1/200) (41500/48000)',
     'exists_physical_slot_lengths_photon (1/200) (1147/1400)'),
    ('ParametersHighData', 'let ellMin := (41500/48000:ℝ)*rmin', 'let ellMin := (1147/1400:ℝ)*rmin'),
    ('ParametersHighDataFine', 'exists_physical_slot_lengths_photon (1/200) (41500/48000)',
     'exists_physical_slot_lengths_photon (1/200) (1147/1400)'),
    ('ParametersHighDataFine', 'let ellMin := (41500/48000:ℝ)*rmin', 'let ellMin := (1147/1400:ℝ)*rmin'),
    # OpenAI's low clause: the photon chain (`LowPhotonChain`, copied at this geometry) in place of `F.probe_low`
    ('Detector/FinalAssembly', 'F.probe_low loss hloss η', 'Bridge.LowPhotonChain.probe_low_photon_photon F loss hloss η'),
    ('Detector/FinalAssemblyChosenData', 'F.probe_low loss hloss η',
     'Bridge.LowPhotonChain.probe_low_photon_photon F loss hloss η'),
    (None, re.compile(r'\n\n/-! Photon-geometry copy of `(OAI\.NumberTheory\.DirichletL\.Detector\.(?:FinalAssembly|FinalAssemblyChosenData))`'),
     r'\nimport OAI.Bridge.PhotonHigh.Bridge.LowPhotonChain\n\n/-! Photon-geometry copy of `\1`'),
    # the slot tuple count Z^ℓ times the row length Z^M: ℓ + M = 1
    ('Detector/LowRemoteMass', '(Z^(1/6:ℝ)*Z^(169/200:ℝ))', '(Z^(31/200:ℝ)*Z^(169/200:ℝ))'),
    ('Detector/LowRemoteMass', 'show (1/6:ℝ)+169/200≤1 by norm_num', 'show (31/200:ℝ)+169/200≤1 by norm_num'),
    # the slot tuple norm bound ∏ N(p_j) ≤ b^K Z^ℓ, wherever it appears
    (None, re.compile(r'(\^K\*Z\^\()1/6(:ℝ\))'), r'\g<1>31/200\g<2>'),
    # the unselected length d ≤ ℓ and the selected length ≤ ℓ − d (`lowLength_bounds`)
    (None, re.compile(r'(lowUnselectedLength ell J\s*≤\s*)1/6(?![\d.])'), r'\g<1>31/200'),
    (None, re.compile(r'≤1/6-lowUnselectedLength'), '≤31/200-lowUnselectedLength'),
    # l_x = (1 − h) + ℓ with 1 − h = 3/16 unchanged
    (None, 'Z^(3/16:ℝ)*Z^(1/6:ℝ)', 'Z^(3/16:ℝ)*Z^(31/200:ℝ)'),
    # the photon chain: unselected slot product L ≤ B Z^ℓ ≤ Z^{11/400} Z^ℓ = Z^{2l_x − l_y} (OpenAI: Z^{1/16}Z^{1/6} = Z^{11/48})
    ('Bridge/LowPhotonChain', 'L≤B*Z^(1/6:ℝ)', 'L≤B*Z^(31/200:ℝ)'),
    ('Bridge/LowPhotonChain', '(show 0<(1/16:ℝ) by norm_num)', '(show 0<(11/400:ℝ) by norm_num)'),
    ('Bridge/LowPhotonChain', '_≤Z^(1/16:ℝ)*Z^(1/6:ℝ)', '_≤Z^(11/400:ℝ)*Z^(31/200:ℝ)'),
    ('Bridge/LowPhotonChain', '    rw [←Real.rpow_mul hz.le,←Real.rpow_add hz]\n    congr 1\n    ring\n  rw [←hp]\n  ring\n',
     '    rw [←Real.rpow_mul hz.le,←Real.rpow_add hz]\n  rw [←hp]\n  ring\n'),
]

# OpenAI's low chain with `P^{1/6}` (the `b/12`): superseded by the photon chain, not copied
SKIP = {'OAI.SevenEighths.ProbePhysical.' + n for n in [
    'source_gram_sqrt_power', 'source_gram_power', 'source_compensated_gram_scale', 'source_compensated_gram_sqrt',
    'lowGramFactor_source_bound', 'eventually_compensated_source_scales', 'eventually_original_slot_scales',
    'low_central_compensated_tuple', 'low_central_gaussian_dyad', 'low_central_gaussian_dyads', 'low_all_gaussian_dyads',
    'compensatedPhysicalProbe_low', 'original_ray_compensatedPhysicalProbe_low',
    'original_ray_compensatedPhysicalProbe_low_loss', 'original_normalized_compensatedPhysicalProbe_low']} | {
    'OAI.SevenEighths.ProbeFinalAssembly.normalizedProbe_low', 'OAI.SevenEighths.ProbeFinalAssembly.SourceData.probe_low'}
