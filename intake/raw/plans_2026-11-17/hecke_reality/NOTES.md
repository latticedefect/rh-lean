# hecke_reality (2026-11-17)

Tom: "having everything be in the ramagan cricle or it break symetry", "Yes, save it".

The Hecke value of a zero `ρ` at a prime `p` is `p^ρ + p^(1 − ρ)`. This folder holds one door: if the values at 2 and at
3 are real for every nontrivial zero, Mathlib's `RiemannHypothesis` holds. No bound on their size is asked.

| file | what |
|---|---|
| `HeckeReality.lean` | `RH.WalkAngle.TwoPrimes`, 5 theorems, no `sorry` |
| `HeckeReality.out` | `lake env lean` output: one `#print axioms` line per theorem, each `[propext, Classical.choice, Quot.sound]` (24 s) |

## 1. The statements

| theorem | statement |
|---|---|
| `im_eq_zero_of_sin_log_two_three` | `sin (t log 2) = 0` and `sin (t log 3) = 0` give `t = 0` (`3^a = 2^b` forces `a = b = 0`) |
| `re_eq_half_of_real_two_three` | a nontrivial zero whose Hecke values at 2 and 3 are real has `Re = ½` |
| `riemannHypothesis_of_real_hecke_two_three` | the door: reality at 2 and 3 at every nontrivial zero ⇒ `RiemannHypothesis` |
| `real_hecke_of_re_eq_half` | on the line the Hecke value at every real `q > 1` is real |
| `riemannHypothesis_iff_real_hecke_two_three` | the equivalence |

Applied: the sealed `RH.WalkAngle.tree_real_iff` (the value at `q` is real iff `Re s = ½` or `sin (Im s · log q) = 0`),
`RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo` (no zero on the real segment `(0, 1)`), `RH.Connections.thesisRH_iff_rh`.

## 2. Wiring

Route: Kerr / scattering (`dag/STATE.md` §4). The door lands on Mathlib's `RiemannHypothesis` through the sealed
`thesisRH_iff_rh`. Its open input is its hypothesis, and by the equivalence that hypothesis is RH itself. It is not a
reduction.

## 3. What was looked up (2026-11-17)

Searched `dag/routes.jsonl` (7,494 sealed statements) and `dag/intake_graph.jsonl` (2,813 intake theorems, generated
15:20 the same day) for doors and equivalences whose hypothesis asks `.im = 0`. Found, nearest first:

- `RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound` (sealed): at one `ℓ > 1` for each zero, the Hecke value real
  and of modulus at most `2√ℓ`. The band is what excludes `sin (Im ρ · log ℓ) = 0` there; two primes do it here.
- `RH.Bootstrap.Kerr.rh_iff_zeros_in_gap`, `riemannHypothesis_of_zeros_in_kerr_range` (sealed whole): the same at
  `ℓ = 2` in the bootstrap paper's coordinate, with the gap.
- `RH.Shot.rh_of_selfAdjoint`, `RH.Thesis.GraphCasimir.rh_iff_casimir_real` (sealed): reality of `s (1 − s)` at every
  zero, no bound. The same shape in the Casimir coordinate.
- `RH.LightCone.rh_iff_zeros_confined` (intake): at 2, real and `Re² ≤ 8`.

No door with reality of the Hecke value at two primes and no bound was found. Not searched: intake files committed
after 15:20 on 2026-11-17, and the notes of the other folders.

## 4. Reading (mine, not Lean)

`p^ρ + p^(1 − ρ) = √p · (p^{iγ} + p^{−iγ})` for `ρ = ½ + iγ`. Real `γ` puts `p^{iγ}` on the unit circle and the value in
the band; a zero off the line makes the value at 2 or at 3 non-real. So "on the circle" can be asked as "real at two
primes". This restates RH; it gives no mechanism for the reality.

## 5. Not established

Nothing about `ζ`'s zeros. The door's hypothesis is equivalent to RH (`riemannHypothesis_iff_real_hecke_two_three`).
