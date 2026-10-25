import re
from boundary import lits, patches

"""θ = ½: OpenAI's chain at the boundary ½ (`boundary.py` for the common edits). The Δ range comes from the descent's
second step (`Bridge.DescentBMotive.beta_le_descB : β ≤ 30001/48000`)."""

THETA = '1/2'
LITS = lits('1/2', '-3/16', '-3/8')
DST_PREFIX = 'OAI.Bridge.HalfChain.'
SUFFIX = 'half'

PATCHES = patches('1/2', '-3/16', 'half', 'Bridge.DescentBMotive.beta_le_descB', 'OAI.Bridge.DescentBMotive') + [
    # OpenAI's terminal certificate needs 51/100 ≤ β: the band ½ < β < 51/100, as one named input
    ('Detector/FinalAssemblyUnconditional', 'theorem detector_certified_bands_half:', """/-- **Open input at θ = ½: the band below `51/100`.** OpenAI's terminal energy certificate
(`CenteredMomentEnergyCertifiedExistence.terminal_certificate`, hypothesis `hbeta`) needs `51/100 ≤ β`; at θ = ½ the case
`½ < β < 51/100` is not covered. -/
theorem terminal_band_half (hβ : 1/2 < HeckeZeroSupremum.beta) : (51/100:ℝ) ≤ HeckeZeroSupremum.beta := by
  sorry

theorem detector_certified_bands_half:"""),
    ('Detector/FinalAssemblyUnconditional', '  · linarith\n  · unfold kappaPlain_half',
     '  · linarith [terminal_band_half hβ]\n  · unfold kappaPlain_half'),
]

SKIP = set()

# Proofs that fail at θ = ½: short declaration name → why (filled from the build).
SORRY = {
    'source_gram_power_half':
        'AUTO: fails at θ = ½ (Detector/LowGramScale.lean).',
    'balanced_source_margin_half':
        'AUTO: fails at θ = ½ (Detector/CentralExponent.lean).',
    'high_source_margin_half':
        'AUTO: fails at θ = ½ (Detector/CentralExponent.lean).',
    'floor_source_margin_half':
        'AUTO: fails at θ = ½ (Detector/CentralExponent.lean).',
    'source_compensated_gram_sqrt_half':
        'AUTO: fails at θ = ½ (Detector/LowSourceScales.lean).',
    'unramifiedClosed_second_region_bound_half':
        'OpenAI\'s Euler-region bound `‖unramifiedClosed − 1‖ ≤ 240 Q^{−18149/10000}` on `Re x ≥ ½` (OpenAI proves it on '
        '`Re x ≥ 41999/48000`; its coordinate exponents `−2239/1000`, `−8249/10000` come from θ).',
    'unramifiedClosed_open_region_bound_half':
        'OpenAI\'s Euler bound on the open region (`Re w ≥ 9/10`, `Re z ≥ 4/25`), `≤ 240 Q^{−17/10}`, on `Re x ≥ ½` '
        '(OpenAI: `Re x ≥ 41999/48000`).',
    'principal_marked_error_bounds_half':
        'OpenAI\'s principal Euler correction `‖marked + D‖ ≤ 28 Q^{−θ}` at θ = ½: the marked factor carries '
        '`‖coordR‖ ≤ Q^{3 − 6 Re s}`, which no longer decays at `Re s = ½` (the motive `∏(1 − A N^{3−6s})^{−1}`).',
    'region_marked_error_bounds_half':
        'The same Euler correction on OpenAI\'s region (`Re w ≥ 19/20`, `Re z ≥ 33/200`) at θ = ½.',
    'open_region_denominators_half':
        'OpenAI\'s Euler denominators `1 − R, 1 − V, 1 − D ≠ 0` on the open region at `Re x ≥ ½` (`‖R‖ ≤ ½` needs '
        '`Re x` above ½).',
    'sourceRowTerm_selected_base_half':
        'OpenAI\'s local row-term bound `≤ 2 N(p)^{−Re x + max(1 − Re w, 0)}` on `Re x, Re w ≥ ½` (OpenAI: `≥ 41999/48000`).',
    'principalSlot_differentiableAt_half':
        'Analyticity of OpenAI\'s principal slot factor at `Re s ≥ ½` (its denominators need `Re s` above ½).',
    'marked_bound_half':
        'OpenAI\'s marked Euler factor `‖regionMarked‖ ≤ 16` on `Re x ≥ ½`.',
    'unramifiedSelected_bound_half':
        'OpenAI\'s unramified selected factor `≤ 961` on `Re x, Re w ≥ ½`.',
    'rowClosedMarked_selected_bound_half':
        'OpenAI\'s closed marked row factor `≤ 128 N(p)^{−Re x + max(1 − Re w, 0)}` on `Re x, Re w ≥ ½`.',
    'ramifiedSelected_bound_half':
        'OpenAI\'s ramified selected factor `≤ 385 N(p)^{max(1 − Re w, 0)}` on `Re x, Re w ≥ ½`.',
    'calibrated_physicalRow_w_growth_half':
        'OpenAI\'s growth bound `≤ C(3 + |Im w|)²` for a free row on `Re x, Re w ≥ ½` (OpenAI: `≥ 41999/48000`).',
    'continued_selected_tuple_with_correction_half':
        'OpenAI\'s continued selected-tuple sum with its Euler correction on `Re x, Re w ≥ ½`.',
    'nonprincipal_w_integral_eq_half':
        'Moving a free row\'s `w`-contour between `Re w = l` and `r` for `l ≥ ½` (OpenAI: `l ≥ 41999/48000`).',
    'calibrated_physical_tuple_sum_half':
        'OpenAI\'s bound on the calibrated free-row tuple sum on `Re x, Re w ≥ ½`.',
    'continuedRowOnLines_z_transport_half':
        "Moving a free row's `z`-contour: OpenAI's integrability needs the `x`-line `σ ≥ 51/100` and `σ + υ ≥ 5/4`; at θ = ½ the lines are only `≥ ½`.",
    'continuedRowOnLines_x_transport_half':
        "Moving a free row's `x`-contour: the same region `l ≥ 51/100`, `l + υ ≥ 5/4`, with lines only `≥ ½` at θ = ½.",
}

# The ½ chain's Δ range `β ≤ 30001/48000` as a hypothesis `hB` of the high bound, so the motive route can supply it from
# its own `NoCommonZeroAt (½)` (`DescentBMotive.beta_le_descB_of`, `noCommonZero_descB_of_half`); the strict route keeps
# `DescentBMotive.beta_le_descB`.
PATCHES = PATCHES + [
    ('Detector/FinalAssemblyHigh', 'theorem actual_high_probe_from_raw_moments_half (N : ℕ)',
     'theorem actual_high_probe_from_raw_moments_half (hB : HeckeZeroSupremum.beta≤30001/48000) (N : ℕ)'),
    ('Detector/FinalAssemblyHigh', 'linarith [Bridge.DescentBMotive.beta_le_descB]', 'linarith [hB]'),
    ('Detector/FinalAssemblyFixedHigh', 'theorem fixed_high_bound_half (hβ',
     'theorem fixed_high_bound_half (hB : HeckeZeroSupremum.beta≤30001/48000) (hβ'),
    ('Detector/FinalAssemblyFixedHigh', 'actual_high_probe_from_raw_moments_half F.modulus ⊤ le_top D.N',
     'actual_high_probe_from_raw_moments_half F.modulus ⊤ le_top hB D.N'),
    ('Detector/FinalAssemblyChosenData', 'fixed_high_bound_half hβ D F counts',
     'fixed_high_bound_half Bridge.DescentBMotive.beta_le_descB hβ D F counts'),
]

# Per-agent edit sets (2026-10-24): the ½ chain's Euler leaves and its free-row lines.
from half_euler_patches import PATCHES as _EP, UNSORRY as _EU, SORRY as _ES
from half_lines_patches import PATCHES as _LP, UNSORRY as _LU, SORRY as _LS
PATCHES = PATCHES + _EP + _LP
for _k in _EU | _LU:
    SORRY.pop(_k, None)
SORRY.update(_ES)
SORRY.update(_LS)
