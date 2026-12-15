# frey_collapse — 2026-12-14

Tom, 2026-12-14: "so it looks to me that frey curve on abc is like have the frobiense as dimensional collpase and then
it creates the galois oribits", "so its like a inversion twist", "Yes, build it".

The Lean is `Vendor/Whole/Dec14/FreyCollapse/FreyCollapse.lean` (`RH.FreyCollapse`). This run checks its statements on
ten abc triples with Sage's own elliptic-curve data and by brute-force counts. No earlier receipt under
`compute/receipts/` counts the Frey curve's nodal reduction or tests the Cayley map.

## Proposal (written before the run)
- QUESTION: For the abc triples 1+8=9, 5+27=32, 3+125=128, 1+2·3⁷=5⁴·7, 1+48=49, 1+63=64, 1+80=81, 1+242=243,
  32+49=81, 2+3¹⁰·109=23⁵, at each odd prime p | ABC: is the Frey curve `y² = x(x − A)(x + B)` mod p a node of the
  split / non-split type that `RH.FreyCollapse` predicts (split iff `ε = (c/p) = 1`, `c = freyC`), with
  `#E_ns(𝔽_{pᵏ}) = pᵏ − εᵏ` for k = 1, 2, 3, Sage's `a_p = ε` and conductor exponent 1? Does the Cayley map
  `u = (t − s)/(t + s)` carry the chord-tangent law to multiplication, `−P` to `u⁻¹`, with `x = 4c/(u + 1/u − 2)`
  (split, over 𝔽_p), and into `μ_{p+1}` of 𝔽_{p²} (non-split)? At the first six good odd primes:
  `a_p = p + 1 − #E(𝔽_p)`, `|a_p| < 2√p`, `Δ ≢ 0`, conductor exponent 0.
- HYPOTHESIS: all of the above hold at every (triple, p) tested.
- REFUTES (a Lean statement contradicted, stop): any bad p with `Δ ≢ 0`, `c₄ ≡ 0`, a count `#E_ns(𝔽_{pᵏ}) ≠ pᵏ − εᵏ`,
  Sage's split/non-split disagreeing with ε, Sage's `a_p ≠ ε`, conductor exponent ≠ 1, the casewise c differing from
  `(B − A)(2A + B)(A + 2B)/(2(A² + AB + B²))`, a pair with `u(P + Q) ≠ u(P)u(Q)`, `u(−P) ≠ u(P)⁻¹` or
  `x ≠ 4c/(u + 1/u − 2)`, a non-split image outside `μ_{p+1}`; at a good p, `|a_p| ≥ 2√p` or a brute-force count
  disagreeing with Sage's `a_p`.
- NODES: (none)

## Run
- command: `sage -python compute/sage/frey_collapse/frey_collapse.py > compute/receipts/2026-12-14_frey_collapse/log.txt`
- Sage: SageMath 10.9 (2026-05-04), its Python 3.14.3
- machine: Darwin arm64
- repo commit: 248260fb45d0e2f0e0004f08df0364e1cd58ecdb (script, Lean module and this file uncommitted at the run)
- parameters: counts over 𝔽_{pᵏ} by the square test on every x (all fields up to 2·10⁶ elements; the largest is
  𝔽_{109³}, 1 295 029 elements); the Cayley test over all pairs of smooth points of the standard node
  `y² = x²(x + c)` with Mathlib's addition formulas re-implemented (slope, `addX = ℓ² − c − x₁ − x₂`,
  `addY = −(ℓ(x₃ − x₁) + y₁)`); `s = √c` in 𝔽_p (split) or 𝔽_{p²} (non-split); six good odd primes per triple
- wall time: 5.0 s (16 s with Sage start-up)
- log: log.txt. One run.
