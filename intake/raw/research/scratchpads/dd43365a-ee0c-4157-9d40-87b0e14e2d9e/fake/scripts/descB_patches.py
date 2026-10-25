import re
from boundary import lits, patches

"""Descent step at θ = 30001/48000: OpenAI's chain there (`boundary.py`); the Δ range from the first step, β ≤ 36002/48000."""

THETA = '30001/48000'
LITS = lits('30001/48000', '-2999/48000', '-2999/24000')
DST_PREFIX = 'OAI.Bridge.DescentB.'
SUFFIX = 'descB'

PATCHES = patches('30001/48000', '-2999/48000', 'descB', 'Bridge.DescentAMotive.beta_le_descA', 'OAI.Bridge.DescentAMotive')

# OpenAI's principal and region slot errors `‖slot + 1‖ ≤ 1440 Q^{−θ}` (`principal_marked_error_bounds`,
# `region_marked_error_bounds`): their `B·R` terms are `Q^{3 − 5 Re s}` and `Q^{4 − 5 Re s − 6 Re z} ≤ Q^{3.01 − 5θ}`, which
# are `Q^{−θ}` only for `θ ≥ 3/4` (`4θ ≥ 301/100`). At `θ_B` they are `Q^{−0.1251}` and `Q^{−0.1151}`, so the slot chains
# carry the exponent `γ_B = 23/200` instead of `θ_B`.
_SLOT_FILES = ['PrincipalSlotEstimate', 'PrincipalSignalComparison', 'Detector/FiniteProductBounds',
               'Detector/PrincipalRemainderBounds']
for _pm in _SLOT_FILES:
    PATCHES.append((_pm, re.compile(r'\(-\(30001/48000 ?: ?ℝ\)\)'), '(-(23/200 : ℝ))'))

# OpenAI's selected unramified factor `≤ 961` takes the first-region bound at `eps = 1/4`, which needs `x + w ≥ 5/4`
# (`θ ≥ 3/4` with `Re w ≥ ½`). At `θ_B` it takes `eps = 1/8` (`θ_B + ½ ≥ 9/8`); the bound uses only `min eps (1/50)`.
PATCHES.append(('Detector/HighRowsSelectedUnramified', re.compile(
    r'(?s)(lemma unramifiedSelected_bound_descB\b.*?)\(1/4\)(.*?)\(1/4:ℝ\)'), r'\1(1/8)\2(1/8:ℝ)'))

# The principal window carries the slot rate: OpenAI's `window_budget : σ + e ≤ θ·ellMin` and the principal error
# `Z^{β − 11/16 + e − θ·ellMin}`. At `θ_B` the rate is `γ_B`, and OpenAI's free choice `σ = min(t/2, ellMin/4)` becomes
# `σ = min(t/2, ellMin/10)`, so that `σ + e ≤ γ_B·ellMin`.
_WINDOW_FILES = ['ParametersHighData', 'ParametersHighDataFine', 'PrimeRows/NonfloorTransport',
                 'PrimeRows/NormalizedTransportSaving', 'PrimeRows/NormalizedTransport', 'Detector/FinalAssemblyHigh',
                 'Detector/PrincipalNormalized', 'Detector/RayPoolThresholds', 'Detector/PrincipalResidueActual']
for _pm in _WINDOW_FILES:
    PATCHES.append((_pm, re.compile(r'\(30001/48000\)\*(?=ellMin|\(\(41999/48000\)\*rmin\)|\(dmax\*rmin\))'), '(23/200)*'))
    PATCHES.append((_pm, re.compile(r'\(-\(30001/48000( ?: ?ℝ)\)'), r'(-(23/200\1)'))
    PATCHES.append((_pm, re.compile(r'\(0:ℝ\)<30001/48000\)'), '(0:ℝ)<23/200)'))
# `exists_detector_scales` uses its `ellMin` argument only for `e ≤ ellMin/4`: pass `ellMin/10` (so `e ≤ ellMin/40`).
for _pm in ['ParametersHighData', 'ParametersHighDataFine']:
    PATCHES.append((_pm, re.compile(r'\(ellMin/4\)'), '(ellMin/20)'))
    PATCHES.append((_pm, re.compile(r'sigma≤ ?ellMin/4\b'), 'sigma≤ ellMin/20'))
    PATCHES.append((_pm, re.compile(r'(exists_detector_scales t rmin t \(1/200\) t) ellMin (small 0\s+ht\.le hr ht \(by norm_num\) ht) hmin'),
                    r'\1 (ellMin/10) \2 (by positivity)'))

SKIP = set()

# Proofs that fail at this θ: short declaration name → why (filled from the build).
SORRY = {
    'sourceRowTerm_selected_base_descB':
        'OpenAI\'s local row-term bound `≤ 2 N(p)^{−Re x + max(1 − Re w, 0)}`: the `(e, l) = (0, 1)` term has exponent '
        '`3/2 − 3 Re x`, below it only for `Re x ≥ 3/4` (at `θ_B` it is `−0.375` against `−0.625`).',
    'continuedRowOnLines_x_transport_descB':
        'AUTO: fails at this θ (PrimeRows/SourceTransport.lean).',
    'continuedRowOnLines_z_transport_descB':
        'AUTO: fails at this θ (PrimeRows/WZTransport.lean).',
    'calibrated_physical_tuple_sum_descB':
        'AUTO: fails at this θ (PrimeRows/PhysicalBound.lean).',
    'unramifiedClosed_open_region_bound_descB':
        'AUTO: fails at this θ (Detector/GlobalRegion.lean).',
    'unramifiedClosed_second_region_bound_descB':
        'AUTO: fails at this θ (Detector/EulerRegion.lean).',
    'source_gram_power_descB':
        'AUTO: fails at this θ (Detector/LowGramScale.lean).',
    'balanced_source_margin_descB':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
    'high_source_margin_descB':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
    'floor_source_margin_descB':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
}
