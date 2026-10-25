import re
from boundary import lits, patches

"""Descent step at θ = 18001/24000: OpenAI's chain there (`boundary.py`); the Δ range from OpenAI's own β ≤ 41999/48000."""

THETA = '18001/24000'
LITS = lits('18001/24000', '1501/24000', '1501/12000') + [
    # OpenAI's Euler-region exponents recomputed at θ_A (each is a lower bound for the true exponent):
    # second region R: 6θ − 301/100, K: θ − 1/20, T = min(products) = R's 149/100;
    # open region R: 6θ − 76/25, K: θ − 1/10, T = R's 73/50. All above 1, so the per-prime defects stay summable.
    ('2239', '1000', '149/100'), ('8249', '10000', '7/10'), ('18149', '10000', '149/100'),
    ('2209', '1000', '73/50'), ('7749', '10000', '13/20')]
DST_PREFIX = 'OAI.Bridge.DescentA.'
SUFFIX = 'descA'

PATCHES = patches('18001/24000', '1501/24000', 'descA', 'Bridge.TailOpenAI.beta_le', 'OAI.Bridge.TailOpenAI') + [
    # the open-region per-prime bound `Q^{−17/10}` becomes `Q^{−73/50}` at θ_A
    ('Detector/GlobalRegion', '17/10', '73/50'), ('Detector/GlobalCorrection', '17/10', '73/50'),
    ('PrimeRows/Product', '17/10', '73/50')]

# OpenAI's region slot error `‖regionSlot + 1‖ ≤ 1440 Q^{−θ}` (`region_marked_error_bounds`): its `B·R` term is
# `Q^{4 − 5 Re s − 6 Re z} ≤ Q^{3.01 − 5θ}`, which is `Q^{−θ}` only for `4θ ≥ 301/100`. At `θ_A` it is `Q^{−0.74021}`, so the
# region chain carries the exponent `γ_A = 37/50` instead of `θ_A`. Downstream it enters only the constant
# `slotConstant = (3/2) ∏ (1 + 1440·480^{−γ}) …`.
_REGION_DECLS = {
    'PrincipalSlotEstimate': 'region_marked_error_bounds|region_replacement_error|region_slot_error|region_raw_slot_error|'
                             'region_slot_norm_le|weighted_region_slot_norm|actual_region_slot_error',
    'Detector/FiniteProductBounds': 'slot_norm_bound_sharp|combined_slot_bound_sharp',
    'Detector/PrincipalRemainderBounds': 'slotConstant|window_sharp_bound',
}
def _gamma(mo):
    return re.sub(r'\(-\(18001/24000 ?: ?ℝ\)\)', '(-(37/50 : ℝ))', mo.group(0))
for _pm, _names in _REGION_DECLS.items():
    PATCHES.append((_pm, re.compile(
        r'(?ms)^(?:theorem|lemma|def) (?:' + _names + r')_descA\b.*?(?=^(?:theorem|lemma|def|end|/--|private|@\[|'
        r'noncomputable|section|variable|include|open|namespace)\b|\Z)'), _gamma))

SKIP = set()

# Proofs that fail at this θ: short declaration name → why (filled from the build).
SORRY = {
    'source_gram_power_descA':
        'AUTO: fails at this θ (Detector/LowGramScale.lean).',
    'balanced_source_margin_descA':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
    'high_source_margin_descA':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
    'floor_source_margin_descA':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
}
