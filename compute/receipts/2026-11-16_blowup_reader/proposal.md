# blowup_reader — proposal (registered 2026-11-16, before any computation)

Tom: "there should be a way to take the prime and get a banach fixed point to a polynomimila or closed form", then
"fix it.. blow ups tell us something". Each prime's map `f ↦ h + D_p f` contracts in the strip norm with fixed point the local
Euler factor; the product over all primes stops contracting in the strip, and the partial products blow up. Question: if every
blow-up that is an explicit singularity is removed exactly, does the rate of what remains read the zeros, `β` and `γ`, from the
primes alone, below the line as well as above it?

## Earlier runs of the idea (read 2026-11-16)
* `2026-11-14_ward_sections` (POS, reach short): the Ward-corrected product in mean square on lines `σ ≥ ½`, decay
  `P^{1−2σ}/log²P`; nothing below `½`, nothing per zero.
* `2026-10-30_deep_bridge` (NEG): raw partial Euler products on and just right of the line (`ε ∈ {0, 0.01, 0.05}`), no Ward term.
* `2026-10-26_ward_identity` (NEG), `grassmann_ward` (2026-10-22): the counterterm as an identity, mean square against `1/ζ`.
* LIVE_PROOF §7 (Bridge): `WardGrassmann.riemannHypothesis_of_wardConvergence`, `WardConvergence ↔ WardBounded` (not in this DAG).
None removed the prime-square blow-up or read a rate at a single zero.

## Objects (fixed before the run)
* `s = σ + it`; primes `p ≤ P`, `P ∈ {10³, 10^{3.5}, …, 10⁸}` (not prime powers: `P = ⌊10^e⌋ + ½`).
* `h_P(s) = log|ζ(s)| + Σ_{p≤P} log|1 − p^{−s}| − Re E₁((s−1) log P) + Re M_P(s)`, with
  `M_P(s) = Σ_{p≤P} Σ_{k≥2, p^k>P} p^{−ks}/k` (the prime powers the product's tail misses; explicit, finite up to `p^{−kσ} < 10⁻¹⁶`).
  `−E₁((s−1)log P) = li(P^{1−s})` is the Ward term; its real part is branch-free.
* By the explicit formula (`ψ(u) = u − Σ_ρ u^ρ/ρ − log 2π − ½log(1 − u⁻²)`), `h_P(s) = −Re Σ_ρ Z_ρ(s) + O(P^{−2−σ})` with
  `Z_ρ(s) = ∫_P^∞ u^{ρ−1−s}/log u du = E₁((s − ρ) log P)` (continued); at `t = γ` and `σ < β` the diagonal term is
  `Ei((β−σ) log P) ≈ P^{β−σ}/((β−σ) log P)`.
* Zeros: the first 2000 from `compute/receipts/2026-10-26_kappa_resonance/data/zeros_gate.json` (first 400 by mpmath).
* Reading: at `t = γ_k`, `k = 1 … 5`, and `σ ∈ {0.30, 0.35, 0.40, 0.45}`, the slope `b` of `log(h_P · log P)` against
  `log P` over `P = 10⁵ … 10⁸`; the read real part is `β̂ = σ + b`. Also the location `t̂` of the maximum of `h_P(σ + it)` for
  `|t − γ_k| ≤ 1` at `P = 10⁸`, `σ = 0.4`.
* Second object (control C2): `L(s, χ₋₄)`, no pole, no Ward term, its own `M_P`; zeros `γ = 6.0209, 10.2437, 12.9880` (mpmath).

## Hypotheses and decision rules
* **H1 (the blow-up is the zeros):** POS if `|β̂ − ½| ≤ 0.05` for every `k ≤ 5`, `σ` tested, and `|t̂ − γ_k| ≤ 0.05`;
  NEG if some `|β̂ − ½| > 0.15` or `|t̂ − γ_k| > 0.3`; else UNDECIDED.
* **H2 (the fix is needed):** without `M_P` the rate at `t = γ_k`, `σ ≤ 0.45` is the prime-square rate `1 − 2σ`, not `½ − σ`
  (POS if the slope without `M_P` is within 0.1 of `1 − 2σ` at `σ = 0.30`).
* VERDICT: POS if H1 POS and controls pass; NEG if H1 NEG and controls pass; else INCONCLUSIVE. A POS reads the first five
  zeros' real parts from the primes; it is not a proof of anything beyond the heights and `P` tested.

## Controls
* **C1 (explicit formula):** at `σ = 0.9` and `σ = 0.4`, `t ∈ {3, 14.1347, 17, 21.0220, 30}`, `P = 10⁶`: `h_P` against
  `−Re Σ_{k≤2000}(Z_{ρ_k} + Z_{ρ̄_k})` agrees to `0.02` absolute plus `2%` relative (zero-sum truncation).
* **C2 (second Euler product):** H1's reading for `L(s, χ₋₄)` at its first three zeros, `σ = 0.4`: `|β̂ − ½| ≤ 0.05`.
* **C3 (an injected zero):** adding `−Re(Z_{ρ*} + Z_{1−ρ̄*})` for a fake `ρ* = 0.7 + 20i` to `h_P`, the reader returns
  `β̂ ∈ [0.65, 0.75]` at `t = 20`, `σ = 0.4` (the reader can see an off-line zero).
* **C4 (precision):** `h_P` at `P = 10⁸` by numpy double cumulative sums against `math.fsum` at three points: `≤ 10⁻⁸`.
