import re

"""Edits to the ½ chain owned by one agent (merged into `half_patches` at its end).
PATCHES: extra (module, old, new) edits. UNSORRY: SORRY names this module's work removes. SORRY: new named inputs.

The ½ chain's Euler leaves (2026-10-24). Helper lemmas live in `OAI/Bridge/HalfEuler*.lean`, which the copies import
through the patches below."""


def _import(mod, extra='OAI.Bridge.HalfEuler'):
    """Add `import <extra>` to the copy of `mod` (the generator's import block ends before the module docstring)."""
    orig = 'OAI.NumberTheory.DirichletL.' + mod.replace('/', '.')
    return (mod, f'\n\n/-! Boundary copy of `{orig}`', f'\nimport {extra}\n\n/-! Boundary copy of `{orig}`')


PATCHES = []
UNSORRY = set()
SORRY = {}

# --- principalSlot_differentiableAt_half -------------------------------------------------------------------------
# OpenAI's principal slot factor `principalReplacement / unramifiedClosed` at `w = 1`, `z = 1/6` has the denominators
# `1 − V`, `1 − D`, `1 − R` and `unramifiedClosed = residualClosed / (1 − R)`. On `Re s > ½` they are all nonzero
# (`‖R‖ ≤ Q^{3 − 6 Re s} < 1`, `‖residualClosed − 1‖ ≤ 20/Q`): `HalfEuler.principalSlot_differentiableAt_strict`.
# At `Re s = ½` `R = 1` is possible, so the statement becomes strict; its one consumer, `slotRatio_continuous_line_half`,
# is applied by `slotResidue_bound_of_reciprocal_bound_half` on a line `½ < a` (it passed `ha.le`).
UNSORRY.add('principalSlot_differentiableAt_half')
PATCHES += [
    _import('PrincipalSignalComparison'),
    ('PrincipalSignalComparison', re.compile(
        r'(?s)theorem principalSlot_differentiableAt_half \{Q : ℝ\}.*?(?=\ntheorem slotRatio_continuous_line_half)'),
     lambda mo: """/-- OpenAI's principal slot factor is differentiable on `Re s > ½`
(`Bridge.HalfEuler.principalSlot_differentiableAt_strict`: its correction is `residualClosed / (1 − R)` with `‖R‖ < 1`).
OpenAI's version asks `Re s ≥ θ`; at θ = ½ its consumer `slotRatio_continuous_line_half` is used on lines `½ < a`. -/
theorem principalSlot_differentiableAt_half {Q : ℝ} {A η s : ℂ}
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (principalSlot Q A η) s :=
  Bridge.HalfEuler.principalSlot_differentiableAt_strict hQ hA hη hs
"""),
    ('PrincipalSignalComparison', re.compile(r'(?s)(theorem slotRatio_continuous_line_half.*?\(ha : 1/2) ≤ a\)'),
     r'\1 < a)'),
    ('PrincipalSignalComparison', 'have hc := slotRatio_continuous_line_half S T w Q A η h ha.le',
     'have hc := slotRatio_continuous_line_half S T w Q A η h ha'),
]

# --- the six Euler leaves that stay: each is false as stated, refuted in `OAI/Bridge/HalfEulerWalls.lean` ----------
# (the `example`s there check that each refuted statement is exactly the leaf's). Their docstrings say what fails.
_W = 'Bridge.HalfEulerWalls.'
SORRY.update({
    'unramifiedClosed_second_region_bound_half':
        'OpenAI\'s second-region bound `‖U − 1‖ ≤ 240 Q^{−18149/10000}` on `Re x ≥ ½`. **False as stated** (`' + _W +
        'unramifiedClosed_second_region_bound_half_false`: at `x = ½`, `z = 1/6`, `A = −1` the motive coordinate is '
        '`R = −1` and `U = residualClosed/(1 − R) ≈ ½`). Used only by the principal and region slot errors, which fail '
        'anyway below `Re s = 3/5` (`principal_marked_error_bounds_half`).',
    'unramifiedClosed_open_region_bound_half':
        'OpenAI\'s open-region bound `‖U − 1‖ ≤ 240 Q^{−17/10}` (`Re w ≥ 9/10`, `Re z ≥ 4/25`) on `Re x ≥ ½`. **False as '
        'stated** (`' + _W + 'unramifiedClosed_open_region_bound_half_false`, same point). The per-prime factor is '
        '`residualClosed/(1 − R)` with `|R| = Q^{4 − 6 Re x − 6 Re z}`; the product of `(1 − R)⁻¹` over primes '
        'converges absolutely only for `Re(x + z) > 5/6`, while the ½ chain\'s lines are `Re x = β + e ≤ 0.626`, so '
        'OpenAI\'s global correction (a `tprod`) is not its Euler product there. The route is its continuation '
        '`motiveL · ∏ residualClosed` with polynomial bounds, as `Bridge.DescentBGlobalCont` does at step B. At ½ the '
        'residual product itself needs `Re(x + z) > 2/3`: on `Re z ≥ 4/25` that is `Re x > 38/75` '
        '(`Bridge.HalfEuler.residualClosed_band_bound`: defect `20 Q^{−51/50}` at `Re x ≥ 51/100`), more than the lines '
        '`Re x > ½ + e` give.',
    'open_region_denominators_half':
        'OpenAI\'s denominators `1 − R, 1 − V, 1 − D ≠ 0` on `Re x ≥ ½`, `Re z ≥ 4/25`. **False as stated** (`' + _W +
        'open_region_denominators_half_false`: `R = 1` at `x = ½`, `z = 1/6`, `A = 1`). True on `Re x ≥ 51/100` '
        '(`Bridge.HalfEuler.open_region_denominators_band`; it needs `Re x > 38/75`), which the ½ chain\'s lines '
        '`Re x = β + e` do not reach. Its consumers are the global correction\'s analyticity (behind '
        '`unramifiedClosed_open_region_bound_half`) and the slot multipliers.',
    'marked_bound_half':
        'OpenAI\'s marked-factor bound `‖regionMarked‖ ≤ 16` on `Re x ≥ ½`. **False as stated** (`' + _W +
        'marked_bound_half_false`: `95/4` at `Q = 4`, `R = 19/20`): the marked factor carries `(1 − R)⁻¹`, unbounded '
        'as `|R| → 1`. True on `Re x ≥ 51/100` for `Q ≥ 2^20` (`Bridge.HalfEuler.marked_bound_band`); its consumer '
        '`local_norm_bound_half` also uses the per-prime correction bound behind `unramifiedClosed_open_region_bound_half`.',
    'principal_marked_error_bounds_half':
        'OpenAI\'s principal slot error `‖P + D‖, ‖B‖‖P + D‖ ≤ 28 Q^{−θ}` at θ = ½. **False as stated** (`' + _W +
        'principal_marked_error_bounds_half_false`: `Q = 484`, `A = −1`, `s = ½`). Not the Euler factor: in closed form '
        '(`' + _W + 'principalSlot_add_one_eq`) `principalSlot + 1 = B·R·(1 − q²)·(1 + O(Q^{−1/2})) + O(Q^{−1/2})`, with '
        '`B = η̄ Q^s` OpenAI\'s slot replacement and `R = A Q^{3 − 6s}`, so `|slot + 1| ≈ Q^{3 − 5 Re s}`: it decays only '
        'for `Re s > 3/5`. A wall of OpenAI\'s slot design on `½ < Re s ≤ 3/5`.',
    'region_marked_error_bounds_half':
        'OpenAI\'s region slot error (`Re w ≥ 19/20`, `Re z ≥ 33/200`) at θ = ½. **False as stated** (`' + _W +
        'region_marked_error_bounds_half_false`: at `w = 1`, `z = 1/6` it is the principal one). Its `B·R` term is '
        '`Q^{4 − 5 Re s − 6 Re z}`, which decays only for `Re s > 301/500` on `Re z ≥ 33/200`.',
})
