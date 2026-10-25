import re

"""Common hand edits for `gen_half.py`: OpenAI's chain at a boundary θ below 41999/48000. OpenAI uses 41999/48000 both
for θ and for dmax, the largest row scale (prime supply `ℓ/dmax ≥ 7/37`, conductor `13/16 + 3t ≤ dmax`); the generator
sets every 41999/48000 to θ and these patches put dmax back (the places `photon_high_patches.py` found). OpenAI's
`8999/48000` is `θ + c` (`c = −11/16`) except in its source exponent, which is a geometric number. The Δ range
`Δ = β − θ ≤ 6001/48000` of OpenAI's row counts comes from `prev`, a proof of `β ≤ θ + 6001/48000` (the descent)."""


def lits(theta, tc, tc2):
    return [('41999', '48000', theta), ('8999', '48000', tc), ('8999', '24000', tc2)]


def patches(t, tc, suffix, prev, prev_import):
    return [
        ('ParametersHighData', f'({t})*rmin≤ell j', '(41999/48000)*rmin≤ell j'),
        ('ParametersHighData', f'sigma+e≤({t})*(({t})*rmin)', f'sigma+e≤({t})*((41999/48000)*rmin)'),
        ('Detector/FinalAssemblyFixedHigh', f'(13/16:ℝ)+D.t+2*D.t≤{t}', '(13/16:ℝ)+D.t+2*D.t≤41999/48000'),
        ('Detector/FinalAssemblyFixedHigh', f'D.t (1/200) ({t}) D.rmin', 'D.t (1/200) (41999/48000) D.rmin'),
        ('Detector/FinalAssemblyFixedHigh', f'sourceDyad_geometry_eventually (1/200) ({t})',
         'sourceDyad_geometry_eventually (1/200) (41999/48000)'),
        ('Detector/FinalAssemblyMomentInput', f'(1/200:ℝ)≤d → d≤{t} →', '(1/200:ℝ)≤d → d≤41999/48000 →'),
        ('Detector/FinalAssemblyMomentInput', f'Z d a D.ε τ ({t}) 2 D.t D.t i z Δ',
         'Z d a D.ε τ (41999/48000) 2 D.t D.t i z Δ'),
        ('ParametersCentralBudget', f'(13/16:ℝ)+t+2*t≤{t} ∧ ({t}:ℝ)≤37/42',
         '(13/16:ℝ)+t+2*t≤41999/48000 ∧ (41999/48000:ℝ)≤37/42'),
        (None, re.compile(r'(exists_physical_slot_lengths(?:_' + suffix + r')?) \(1/200\) \(' + re.escape(t) + r'\)'),
         r'\1 (1/200) (41999/48000)'),
        (None, f'let ellMin := ({t}:ℝ)*rmin', 'let ellMin := (41999/48000:ℝ)*rmin'),
        # OpenAI's source exponent is geometric (`41999/48000 − 11/16` at its lengths), not θ + c
        ('Detector/CentralExponent', f'sourceExponent a d R q={tc}+relativeExponent (2*a-1) d R q',
         'sourceExponent a d R q=8999/48000+relativeExponent (2*a-1) d R q'),
        # the Δ range from the previous step of the descent
        (None, f'have hΔ1 : HeckeZeroSupremum.beta-{t}≤6001/48000 := by linarith [HeckeZeroSupremum.beta_le_one]',
         f'have hΔ1 : HeckeZeroSupremum.beta-{t}≤6001/48000 := by linarith [{prev}]'),
        (None, re.compile(r'\n\n/-! Boundary copy of `(OAI\.NumberTheory\.DirichletL\.(?:Detector\.FinalAssemblyHigh|'
                          r'PrimeRows\.HighFromMoments))`'),
         '\nimport ' + prev_import + r'\n\n/-! Boundary copy of `\1`'),
    ]
