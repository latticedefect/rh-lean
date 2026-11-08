# openai_near_kerr — intake notes (2026-11-07)

Source: `github.com/openai/math`, `preprints/Quantitative-Near-Kerr-Evolution-and-Generic-C2-Future-Inextendibility-September-23-2026/`
(`paper.pdf`, 1 249 375 bytes; `README.md`), last commit on that path `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. OpenAI, September 23, 2026; 140+ pages, no Lean.
Tom pasted the link; copied in under the standing intake rule (copy, read against the DAG, report; no ports).

## What it proves
Theorem 1.2 (local C² strong cosmic censorship): for fixed `M > 0`, `0 < a < M`, there is `ε > 0` such that, among smooth vacuum data
within `p₁₀`-distance `ε` of the complete two-ended Kerr bridge data (weighted seminorms, symbol-bounded tails, no symmetry), the data
whose maximal globally hyperbolic development has a C² future extension form a meagre set. Method: each possible regular exit gives
countably many closed finite tests (proper time and curvature along timelike geodesics in parallel frames); near every datum with a
regular exit a small vacuum perturbation violates one, by the blueshift of a late oscillatory signal approaching an interior branch.
Exterior control: stationary estimates on a horizon-crossing slicing (ellipticity on a cone in the cotangent bundle, even in the
ergoregion) plus weighted energy currents on the far ends; interior: a two-ended double-null comparison region.

## Read against the DAG (corrected 2026-11-07, Tom: "would fucking look a bit harder.. the whole RH is based off kerr spacetime")
My first reading here ("the paper discharges nothing", "`RH.Thesis.Kerr` names the Γ-factor phase, not the Kerr metric") was too
quick. The project's picture is built on Kerr spacetime (the photon, the flip / sheet swap, the thermal circle `β = 2π`, vacuum
stability). What the paper gives, in that picture:
- **No flip by evolution.** Theorem 1.2: continuation through the inner (Cauchy) horizon is generically not even C²; the mechanism is
  the blueshift `e^{κ₋T}` (Lemma 9.2), `κ₋ = (r₊ − r₋)/(2(r₋² + a²))` (§7.1). Tom: "the collapse of spacetime and no flipping, e.g. no
  photon no em anymore". The repo reaches the other sheet by an involution, the sealed sheet swap `σ` (`RH.SheetSwap`), not by evolution.
- **Formalised from it** (`plans_2026-11-07/kerr_complex_time/KerrComplexTime.lean`, 19 theorems): the horizons as the two fixed points
  of `Δ`, `κ₊r₊ = κ₋r₋`, `κ₋/κ₊ = r₊/r₋`, the exact tortoise split over the two fixed points, the boost as a rotation of period `2π/κ`
  in complex time, and golden Kerr (`a = 2M/√5`, `κ₋/κ₊ = φ²`) whose two horizons `σ` exchanges.
- Still open: which open node or door takes an input of the paper's form; nothing here is tested against an RH statement.
