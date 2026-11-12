# prolate_harmonics — proposal (registered 2026-11-12, before any computation)

Tom: "you are seeing shells and harmonics", "Register it", "Register the Sage test". The reading, post hoc on
`door_ground_states`'s data (`intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`, "Shells and harmonics"): inside the zero-free
gap `|τ| < γ₁` the `n`-th state of the door's form is the `n`-th prolate spheroidal function of the window `[−a, a]` and the band
`[−γ₁, γ₁]`, `c = a γ₁`. This run tests it at every stored level, tests whether the band is `γ₁` (and not another scale), and
reports the prolate concentration eigenvalues beside the margins. It proves nothing.

## Data (fixed, already computed, read only)
`compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl` (`J = 64`: rung 1 `ζ` at 201 levels `x ∈ [1.5, 4]`, rung 2 `ℚ(i)`
at 361 levels `x ∈ [2, 20]`) and `conv.jsonl` (`J = 80`, 7 levels). Per row: the four lowest eigenvalues and eigenvectors of the
door's form in the even and the odd sector.

## Objects
* `γ₁ = 14.134725141734695` (rung 1), `6.020948904697597` (rung 2); `a = ½ log x`.
* States 1–4: the four lowest of the eight stored eigenvalues (both sectors merged), each with its parity and eigenvector; the
  transform `ĝ(τ) = Σ v_i 2a (−1)^i j_{2i+p}(a|τ|) · sign(τ)^p` (`p` the parity), as in `door_ground_states.ghat`.
* `S_n(c, η)`: the prolate angular function `pro_ang1(0, n, c, η)` (scipy), `|η| < 1`. State `k` is compared with `n = k − 1`.
* `ρ_n(x; Ω, T)`: `|⟨ĝ_{n+1}, S_n(aΩ, τ/Ω)⟩| / (‖ĝ_{n+1}‖ ‖S_n‖)`, the sums over 199 equally spaced `τ ∈ [−T, T]`.
* The fit: `ρ_n(x) = ρ_n(x; γ₁, 0.98 γ₁)`. The band: `Ω*_n(x)` = the `Ω ∈ {0.80, 0.81, …, 1.50} · γ₁` maximising
  `ρ_n(x; Ω, 0.78 γ₁)` (one range for every `Ω`, inside every band of the scan).
* `L`: the levels with `c₁ = a γ₁ ≥ 4` (rung 1 `x ≥ 1.76`, rung 2 `x ≥ 3.78`).

## Disclosure
Seen before: `ρ_n` for `n = 0 … 3` at six levels (`ζ` at `x = 2, 3, 4`, `ℚ(i)` at 5, 10, 20; all `≥ 0.94` except `ℚ(i)` level 5,
states 3 and 4: 0.825, 0.754); the parity order of the six lowest states and their node counts in the gap at every level. Not seen:
`ρ_n` at any other level, any `Ω` other than `γ₁`, the node-based band, the concentration eigenvalues.

## HYPOTHESIS
* **HP1** (prolate harmonics): on each rung, for each `n ∈ {0, 1, 2}`, `ρ_n(x) ≥ 0.98` at no fewer than 90% of the levels of `L`.
* **HP2** (the band is the gap below the first zero): on each rung, `|Ω*_0(x)/γ₁ − 1| ≤ 0.05` at no fewer than 90% of the levels
  of `L`.

## WHAT WOULD REFUTE IT
* **RP1**: on some rung, `ρ_0(x) < 0.9` at 10% or more of the levels of `L`.
* **RP2**: on some rung, `|Ω*_0(x)/γ₁ − 1| > 0.2` at 10% or more of the levels of `L` (a band at `γ₂` included: `γ₂/γ₁ = 1.49`
  on rung 1, 1.70 on rung 2, the latter outside the scan, which then ends at its edge 1.50).

## Verdict rule
Positive if HP1 and HP2 hold and every control passes; negative if RP1 or RP2 holds and every control passes; inconclusive
otherwise. Reported with no verdict: `ρ_3`; `Ω*_1`, `Ω*_2`; the node band `Ω_node` (state 3's first positive transform zero `τ₁`
below `γ₁ − 0.05`, solved from `τ₁ = Ω η₁(aΩ)`, `η₁(c)` the positive zero of `S_2(c, ·)`); the concentration eigenvalues
`λ_n(c₁)` (the sinc kernel `sin(c(u − v))/(π(u − v))` on `[−1, 1]`) with `1 − λ_n` beside the state energies `μ_n`; everything at
`J = 80` beside `J = 64`.

## Controls (any failure makes the verdict inconclusive)
* C1: `S_n` from `pro_ang1` against an independent computation (the eigenvectors of the prolate operator
  `−d/dη((1 − η²) d/dη) + c²η²` in the normalised Legendre basis), at `c = 3, 6, 9`, `n = 0 … 3`: eigenvalues against `pro_cv` to
  relative `10⁻⁸`, functions to correlation `1 − 10⁻⁸`.
* C2: the transforms recomputed from the stored eigenvectors reproduce state 1's stored transform zero nearest `γ₁` to `10⁻⁹` at
  every level.
* C3: `J = 64` against `J = 80` at the seven stored levels: `ρ_n` (`n ≤ 2`) to `10⁻³`, `Ω*_0` to `0.01 γ₁`.
* C4: `ρ_0(x)` with 199 against 399 points to `10⁻⁴` at ten levels per rung.
* C5: the concentration eigenvalues with 200 against 300 Gauss–Legendre nodes to `10⁻¹²` (absolute) at every `c₁` reported.

## NODES
None in the DAG. Context: intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`; the open
`RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound` (the prolate side of Connes–Consani). No statement edited.
