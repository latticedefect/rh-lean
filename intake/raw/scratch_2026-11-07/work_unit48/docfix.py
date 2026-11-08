import re, sys
p = 'intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean'
t = open(p, encoding='utf-8').read(); orig = t
R = [
("""reproducing-kernel realisation: at rung `D`, a complex inner product space `E` and a map `U` from the points to the right
of the midpoint into `E` whose Gram kernel is the rung kernel""",
"""reproducing-kernel realisation: at rung `D`, a complex inner product space `E` and a map `U` from the points to the right
of the rung into `E` whose Gram kernel is the rung kernel"""),
("""On the diagonal `K_D(s, s) = Re ξ'/ξ(s) / (Re s − D/4)`, so a realisation makes `Re ξ'/ξ ≥ 0` right of the midpoint;""",
"""On the diagonal `K_D(s, s) = Re ξ'/ξ(s) / (Re s − D/4)`, so a realisation makes `Re ξ'/ξ ≥ 0` right of the rung;"""),
("""through Lagarias's criterion; the positivity the realisation gives right of the midpoint. -/""",
"""through Lagarias's criterion; the positivity the realisation gives on `Re s > D/4`. -/"""),
("""/-- `‖cay a n‖² = 2/‖a+1‖² · (‖(a−1)/(a+1)‖²)ⁿ`. Proof path: the rung route through Lagarias's criterion; square-
summability of the Cayley coordinates. -/""",
"""/-- `‖cay a n‖² = 2/‖a+1‖² · (‖(a−1)/(a+1)‖²)ⁿ`. Proof path: the rung route through Lagarias's criterion; the
square-summability of the Cayley coordinates. -/"""),
("""/-- The coordinates of the map at rung `D` with `θ = D/4`: `√m_ρ/(s−ρ)` at `ρ`, and `√(2 m_ρ (θ − Re ρ))/(s−ρ) · cay
(s−θ) n` at `(ρ, n)`. Proof path: the rung route through Lagarias's criterion; the map whose Gram kernel is the rung
kernel when every zero has real part at most `θ`. -/""",
"""/-- The coordinates `rungVec θ s`: `√m_ρ/(s−ρ)` at `ρ`, and `√(2 m_ρ (θ − Re ρ))/(s−ρ) · cay (s−θ) n` at `(ρ, n)`.
Proof path: the rung route through Lagarias's criterion; with `θ = D/4`, the map at rung `D`, whose Gram kernel is the
rung kernel when every zero has real part at most `θ`. -/"""),
("""/-- The `ρ`-term of the Gram kernel of `rungVec` is `m_ρ (1/(s−ρ) + conj (1/(t−ρ))) / (s + conj t − 2θ)`. Proof path:
the rung route through Lagarias's criterion; the termwise identity behind the map at rung `D`. -/""",
"""/-- For `ξ s, ξ t ≠ 0`, `s + conj t − 2θ ≠ 0` and a zero `ρ` with `Re ρ ≤ θ`: the `ρ`-term of the Gram kernel of
`rungVec θ`, its Cayley sum taken as `1/((s − θ) + conj (t − θ))`, is `m_ρ (1/(s−ρ) + conj (1/(t−ρ))) / (s + conj t − 2θ)`.
Proof path: the rung route through Lagarias's criterion; the termwise identity behind the map at rung `D`. -/"""),
("""/-- If every zero has real part at most `θ`, `Re s, Re t > θ` and `ξ s, ξ t ≠ 0`, then `Σ_i rungVec θ s i · conj
(rungVec θ t i) = (ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − 2θ)`. Proof path: the rung route through Lagarias's
criterion; the Gram kernel of the map at rung `D` is the rung kernel. -/""",
"""/-- If every zero has real part at most `θ`, `Re s, Re t > θ`, `ξ s, ξ t ≠ 0` and `Σ_i rungVec θ s i · conj (rungVec θ t i)`
is summable, then its sum is `(ξ'/ξ(s) + conj (ξ'/ξ(t))) / (s + conj t − 2θ)`. Proof path: the rung route through Lagarias's
criterion; the Gram kernel of the map at rung `D` is the rung kernel. -/"""),
("""/-- The Cayley image `z = (s − θ − 1)/(s − θ + 1)` of the half-plane `Re s > θ` in the unit disc.
Proof path: the rung route through Lagarias's criterion; the variable of the operator doors. -/""",
"""/-- The Cayley variable `cayD θ s = (s − θ − 1)/(s − θ + 1)`.
Proof path: the rung route through Lagarias's criterion; the variable of the operator doors, which takes `Re s > θ` into the unit disc. -/"""),
("""Proof path: the rung route through Lagarias's criterion; the resolvents of a contraction exist at every point right of the midpoint. -/""",
"""Proof path: the rung route through Lagarias's criterion; the resolvents of the operator doors exist at every `s` with `Re s > θ`. -/"""),
("""/-- `1 − cayD θ s = 2/(s − θ + 1)`. Proof path: the rung route through Lagarias's criterion; unfolding lemma for the Cayley image. -/""",
"""/-- For `Re s > θ`, `1 − cayD θ s = 2/(s − θ + 1)`. Proof path: the rung route through Lagarias's criterion; the factor `1 − z` of the operator doors. -/"""),
("""/-- For an isometry `W` and `‖z‖ < 1`, `x − zWx = v` has a solution (Neumann series).""",
"""/-- For an isometry `W` of a complex Hilbert space and `‖z‖ < 1`, `x − zWx = v` has a solution (Neumann series)."""),
("""is a contraction, `‖W‖ ≤ 1`. Proof path: the rung route through Lagarias's criterion; the contraction of the contraction door. -/""",
"""is a contraction, `‖W‖ ≤ 1`. Proof path: the rung route through Lagarias's criterion; the defect identity makes `W` a contraction, so the resolvents of the contraction door exist. -/"""),
("""/-- For a contraction `W` and `‖z‖ < 1`, `x − zWx = v` has a solution (Neumann series).""",
"""/-- For a contraction `W` of a complex Hilbert space and `‖z‖ < 1`, `x − zWx = v` has a solution (Neumann series)."""),
("""/-- The vector of the contraction door: `(1 − z) x` at index `0` and `(1 − z) zⁿ Dw x` at index `n ≥ 1`. Proof path:
the rung route through Lagarias's criterion; the map `U s` of the contraction door. -/""",
"""/-- `doorVec z x dx`: `(1 − z) x` at index `0` and `(1 − z) zⁿ dx` at index `n ≥ 1`. Proof path: the rung route through
Lagarias's criterion; with `dx = Dw x`, the map `U s` of the contraction door. -/"""),
("""/-- The contraction door: for `W` with defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`), `v` and real `c`, if""",
"""/-- The contraction door: for `W` with defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`) on a complex Hilbert
space, `v` and real `c`, if"""),
]
for a, b in R:
    assert t.count(a) == 1, ('not exactly once', a[:80], t.count(a)); t = t.replace(a, b)
def strip(x): return re.sub(r'/-[-!].*?-/', '', x, flags=re.S)
assert strip(t) == strip(orig), 'code outside docstrings changed'
open(p, 'w', encoding='utf-8').write(t)
print('applied', len(R), 'docstring edits; code outside docstrings byte-identical')
