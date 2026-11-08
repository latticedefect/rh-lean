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

## Read against the DAG
- No open statement, structure field or door in `Definitions/`, `Theorems/`, `dag/nodes.yaml` is about Kerr spacetime, Cauchy
  horizons or inextendibility. The repo's `RH.Thesis.Kerr` (`gammaFactor`, `rsTheta`; intake `kerr_throat`) names the Γ-factor
  phase (`θ′ = archKernel/2`), not the Kerr metric. So the paper discharges nothing here.
- Nearest repo material: `openai_knp/` (Kerr–Newman Penrose counterexample, its radial dictionary `Dictionary.lean`: `w = log r`,
  the Schwarzschild profile `e^{w/2}(1 + e^{−w}) = 2 cosh(w/2)`, the pole weight of the window forms) and hints H100, H101 (Tom's
  lattice of tiny Kerr cells). Those are readings, UNTESTED.
- Possible echoes, not tested: the blueshift rate at the Cauchy horizon is the inner surface gravity, and the bifurcation sphere of
  the two-ended bridge is where the Euclidean (Wick-rotated) geometry has period `2π/κ`, the repo's `β = 2π` thermal circle
  (`ellipticKernel_imageSum`). The paper uses no Euclidean methods.
