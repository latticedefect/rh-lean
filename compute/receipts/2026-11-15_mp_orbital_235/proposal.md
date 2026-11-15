# mp_orbital_235 — proposal (registered 2026-11-15, before any computation)

Tom: "try the oritbtial frequenesies from the kerr but it will change based on dimension and their interaction"; "Yes, test
it" (to: fetch a source and test the frequencies for black holes in more dimensions); then, on my report of the
four-dimensional run: "what do you mean not allowed", "you are amking up assumptions here", "vs. findingin the path or
potential... very negative and skipping over the finds".

## What this is
A map of where the match is, dimension by dimension. `kerr_orbital_235` found that `log 2, log 3, log 5` are exactly the three
orbital frequencies (radial, vertical, azimuthal; prograde) at spin `1.04025 M`, radius `2.49627 M`, and are 4.5% away on the
extremal black hole; I called the exact spin "not allowed". That holds only for a four-dimensional hole. This run follows the
find into the dimensions the record itself names.

## What the record has (read 2026-11-15)
* `compute/receipts/2026-11-15_kerr_orbital_235` (the find above; NEG by its own rule). `2026-10-31_kerr_235` (the cell
  `{2, 3, 5}`; Tom: "2,3,5 is one kerr everthing else transfer orbots pro grade retro"; NEG). No other run on orbital
  frequencies (`compute/INDEX.md` searched for Kerr, orbit).
* Intake `RH.KerrComplexTime`: the four-dimensional ladder (`a = √(D−1)/2`, `r₊ = (D−1)/2`, `r₋ = ½`); and
  `myersPerry_at_most_one_horizon`: with one spin in `D = n + 5 ≥ 5` dimensions `Δ_D(r) = r² + a² − μ/rⁿ` has one horizon.
* Intake `thesis_lean_framework/Framework/Brandt/MatterBridgeHecke.lean`, `myers_perry_spin_rank` (not in the DAG): "the
  8D/16D/24D extremal equal-spin Kerr cells have `⌊(d−1)/2⌋` equal-spin axes", 3, 7, 11. So in the record the cells in more
  dimensions are extremal, with every axis spinning equally; I read "dimension and their interaction" with this.
* `plans_2026-11-01/throat/Throat.lean` (the n-dimensional throat: a product state, not the metric); the thesis script
  `sage/57_myers_perry_oblate_prolate_wick.sage` is cited in two sealed docstrings and is not in this repository.
* Not read: the thesis's own Myers–Perry material outside this repository; hints register beyond H100.

## Sources opened (2026-11-15; through a page reader's extraction, not end to end)
* Emparan, Reall, "Black Holes in Higher Dimensions", Living Rev. Relativity 11 (2008) 6, arXiv:0801.3471, §4.1–4.2:
  eqs. (32)–(36) (one spin) and (42)–(45) (general): the metric below, the horizon equations, and: one spin has the bound
  `a ≤ μ/2` in `d = 4`, `a² < μ` in `d = 5`, none in `d ≥ 6`; with all spins nonzero there is an extremality bound.
* Igata, "Stable bound orbits in six-dimensional Myers–Perry black holes", Phys. Rev. D 92 (2015) 024002, arXiv:1411.6102,
  eqs. (64)–(66): in `d = 6`, one spin, on the rotation axis, stable bound orbits exist exactly for
  `a ≥ a* = (15√(2√10 − 5)/4 · μ)^{1/3} = 1.628… μ^{1/3}`, at `r* = ((5 + √10)/4 · μ)^{1/3}`; introduction: no stable bound
  orbit has been found in five dimensions.

## Objects (fixed before the run)
* **Metric** (Emparan–Reall (42)–(44)), `μ = 1`, `N = ⌊(d−1)/2⌋` rotation planes with spins `a_i`, direction cosines `μ_i`
  (and `α` in even `d`), `ε = 1` (even `d`) or `2` (odd `d`):
  `ds² = −dt² + (r^ε/(ΠF))(dt − Σ a_i μ_i² dφ_i)² + (ΠF/(Π − r^ε)) dr² + Σ (r² + a_i²)(dμ_i² + μ_i² dφ_i²) [+ r² dα²]`,
  `Π = ∏(r² + a_i²)`, `F = 1 − Σ a_i² μ_i²/(r² + a_i²)`. Horizon: the largest root of `Π = r^ε`.
* **Orbits:** a test particle on a circular geodesic in one rotation plane (`μ_1 = 1`), both directions.
* **Frequencies, computed from the metric and nothing else** (no formula from memory): with `u = (1, Ω)` the orbit's
  velocity and `G` the metric, the linearised geodesic flow at fixed energy and angular momentum has
  `H_qq = uᵀ(∂G)G⁻¹(∂G)u − ½uᵀ(∂∂G)u`, `H_qp = −G⁻¹(∂G)u`, `H_pp = G⁻¹`; its eigenfrequencies per unit `t` are: the orbital
  `Ω`; the radial `ω_r`; for a second rotation plane, the pair `ω_±` (split by that plane's spin); in even `d`, `ω_α`.
* **Cases:** (A) one spin, orbit in the spinning plane, `d = 4 … 11`: `Ω, ω_r, ω_⊥`. (B) one spin, orbit in a plane that
  does not spin, `d = 5 … 11`: `Ω, ω_r, ω_+, ω_−`. (E) every plane spinning equally (the record's cells), `d = 5 … 11` and
  `16, 24`: `Ω, ω_r, ω_+, ω_−` and `ω_α` in even `d`; the extremal spin is `a_ext = r_e√(2N/ε − 1)`, `r_e = (ε/2N)^{N/(2N−ε)}`.
* **Ranges:** spin `0 < a ≤ 1.5` (`d = 4`, i.e. `a/M ≤ 3`), `≤ 3` (`d = 5`), `≤ 30` (`d ≥ 6`) for A and B; `0 < a ≤ 2 a_ext`
  for E. Radius from the horizon (from `0.02` where there is none) to `100·max(1, a)`. Configurations without a horizon are
  mapped and marked.
* **Match:** three of the real frequencies of one orbit proportional to `log 2, log 3, log 5`, every choice and order.
  Mismatch `δ`: the larger relative error of the two frequency ratios, taken to `Ω` when `Ω` is one of the three (as in
  `kerr_orbital_235`), else to the frequency assigned `log 5`.

## What is reported
* **M1, where the frequencies are real:** per dimension and case, the spins and radii where every frequency is real (stable
  circular orbits), with the threshold spins.
* **M2, the exact matches:** every solution `(a, r)` of the two ratio equations, per dimension, case, direction and choice:
  spin, radius, which frequencies, horizon or not, `a/r₊`, `r/r₊`, `a/a_ext` (E), and the rung of the four-dimensional
  ladder with the same `a/r₊`, `D* = 1 + (r₊/a)²` (a label of mine, for comparison only).
* **M3, the extremal equal-spin cells:** per dimension, the least `δ` over the radius for every choice and direction (the
  continuation of the 4.5% found at `d = 4`), and the nearest misses.

## What counts as a find (fixed now)
* **F1:** an extremal equal-spin cell in some `d ∈ {5, …, 11, 16, 24}` with `δ ≤ 10⁻³` (one free number, the radius, against
  two ratios). With it the script reports the chance rate: the share of 1000 random targets (two ratios drawn uniformly
  within ±50% of `log 3/log 2`, `log 5/log 2`, seed 20261115) reaching the same `δ` in the same cell over the same choices.
* **F2:** an exact match on a black hole with a horizon in some `d ≥ 5` (two free numbers against two ratios: where stable
  orbits exist a match somewhere is not by itself surprising; what it carries is which dimension, which spin, which order).
* VERDICT: POS if F1 with chance rate ≤ 1%; MIXED if F2 without such an F1; NEG if neither; INCONCLUSIVE if a control fails.
  The map M1–M3 is the result in every case and is written up first.

## Controls
* **C1 (four dimensions, and the earlier run's formulas):** case A at `d = 4` equals the Kerr closed forms of
  `kerr_orbital_235` at `(a/M, r/M) = (0.5, 8), (0.9, 4), (−0.5, 10)` to `10⁻¹⁰`, and reproduces its `0.0454` at `a = M`
  and its three exact solutions to the digits it quotes.
* **C2 (the metric is a vacuum solution):** at `d = 5, 6, 7` with unequal random spins, at one random point each (seed
  20261115), the Ricci tensor (60 digits, finite differences) is below `10⁻²⁵` of the squared connection; with the wrong
  power (`ε + 1`) it is above `10⁻⁸`.
* **C3 (the frequencies):** (i) the block formulas equal the eigenvalues of the whole linearised flow at five random points
  each of A (`d = 5`), B (`d = 6`), E (`d = 7`): `10⁻¹⁰`; (ii) geodesics integrated directly (the full flow, tolerance
  `10⁻¹²`) from a displacement of `10⁻⁶`: `d = 4`, `a/M = 0.9`, `r = 6M`, prograde (radial, vertical), and case B at `d = 6`
  at the first spin of `2, 2.5, 3, 4` with a radius where all its frequencies are real, at the middle of that window
  (radial and the pair): `10⁻⁵`.
* **C4 (Igata):** in case B at `d = 6` the least spin with a marginally stable circular orbit and its radius equal
  `1.628…` and `((5 + √10)/4)^{1/3}` to `10⁻⁶`.

## Choices that are mine (to be corrected)
1. The three frequencies are `log 2, log 3, log 5`, and a match means proportional.
2. "Orbital frequencies": a test particle on a circular orbit in a rotation plane, and its small oscillations. Not eccentric
   or inclined orbits, not the hole's own ringing, not gravitational-wave emission.
3. Two spin patterns only: one spin (the record's `myersPerry_at_most_one_horizon`) and all equal (the record's cells).
   Unequal several spins are not mapped.
4. An unstable direction (an imaginary frequency) is mapped in M1 and not used in a match.
5. `μ = 1`; the label `D*`.

## Disclosure
Nothing was computed before this registration. From the sources, not computed by me: no stable circular orbit at zero spin
in `d ≥ 5`; none found in `d = 5`; in `d = 6` stable orbits on the axis above `1.628`. I do not know whether any match
exists in `d ≥ 5`.
