# delta_step — results (2026-12-14)

VERDICT: positive

Every number and every coefficient vector of `RH.DeltaStep` read from the Lean file agrees with Sage, and every
hypothesis holds. 82 checks, no failure, no stop.

| check | result |
|---|---|
| (a) codes, `m = 1..8`: (`A_{4i}` of `W₈^{3(m−j)} D^j`) lower unitriangular; unique extremal enumerator; only `A_{4i}`; `Σ A = 2^{12m}` | all eight |
| (a) `c₀ = 1`, `c₁ = −42m` | all eight (`extC_zero_one` is the general-`m` Lean) |
| (a) `c` for `m = 1, 2, 3` | `(1, −42)`, `(1, −84, 246)`, `(1, −126, 3015, −4398)` = Lean `extC_one/two/three` |
| (a) `A_{4i}` for `m = 1, 2, 3` | = Lean `L24`, `L48`, `L72` |
| (a) `A_{4m+4}`, `m = 1..8` (Mallows–Sloane, cited) | 759, 17296, 249849, 3217056, 39703755, 481008528, 5776211364, 69065734464, all positive |
| (b) Lean `golayGen`, extended QR(23) | `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24` = extremal `m = 1`; `d = 8` |
| (b) extended QR(47) (built as `extQRGen 47`) | `1, 17296, 535095, 3995376, 7681680, 3995376, 535095, 17296, 1` at `0, 12, …, 48` = extremal `m = 2`; `d = 12` |
| (b) control: `W₈⁶` (Hamming⁶) | `A₄ = 84`: not extremal |
| (c) lattices, `m = 1..4`: (`qⁱ` of `E₄^{3(m−j)} Δ^j`) unitriangular; extremal form = Sage's Victor Miller `f₀` of weight `12m` to `q³⁰` | all four |
| (c) `dim M_{12m}(SL₂ℤ) = m + 1`, `m = 1..10` (Sage) | all ten (Lean: `finrank_weight_twelve_mul`, every `m`) |
| (c) `c` for `m = 1, 2, 3` | `(1, −720)`, `(1, −1440, 125280)`, `(1, −2160, 965520, −27302400)` = Lean `latExt_one/two/three` |
| (c) `q⁰ … q¹¹` for `m = 1, 2, 3` | = Lean `LT24`, `LT48`, `LT72` |
| (c) weight 12: extremal = `E₁₂ − (65520/691)Δ` to `q³⁰` | equal |
| (c) kissing numbers | `q² = 196560` (24), `q³ = 52416000` (48, with `q⁴ = 39007332000`), `q⁴ = 6218175600` (72) |
| (d) `W₈(θ₃(2τ), θ₂(2τ)) = E₄`, `D(θ₃(2τ), θ₂(2τ)) = 16Δ`, only powers of `q` | to `q³⁰` (Lean: to `q¹¹`, `theta_gen`) |
| (d) image of the extremal enumerator = `Σ 16^j cⱼ E₄^{3(m−j)} Δ^j`, `m = 1, 2, 3` | to `q³⁰` |
| (d) image `q¹ = 48m`; extremal form `q¹ = 0` | 48, 96, 144 against 0 |
| (d) images `q⁰ … q¹¹` for `m = 2, 3` | = Lean `LI48`, `LI72` |
| (d) Golay image − Leech form | `48Δ` to `q³⁰` |
| (d) shell readings | 48: `q² = 4512 = 4·C(48, 2)`, `q³ = 70982784 = 2¹²·17296 + 8·C(48, 3)`; 72: `q⁴ = 16390564848 = 2¹⁶·249849 + 16·C(72, 4) + 2·72` |
| (e) Construction A of Golay, `½ x·y`: vectors of norm 2, 4 (PARI) | 48, 195408 = image `q¹`, `q²` |
| (e) Construction A of QR(47)^: vectors of norm 2, 4 (PARI) | 96, 4512 = image `q¹`, `q²` |

Read: the Δ-step is the same unitriangular solve twice. On the code side it gives Golay at 24 and, at 48, exactly
QR(47)^'s distribution (`d = 12`), so QR(47)^ is an extremal code; at 72 the enumerator exists with `A₁₆ = 249849 > 0`
(whether a code has it is open). On the lattice side it gives the Leech form at weight 12 and the extremal forms of
weight 24 and 36 (Sage's Victor Miller `f₀`), with kissing numbers 196560, 52416000, 6218175600. The theta map
`W₈ ↦ E₄`, `D ↦ 16Δ` holds well past the Lean's `q¹¹` (to `q³⁰` here) and carries `cⱼ` to `16^j cⱼ`; the extremal code's
image is not the extremal form: its `q¹` is `48m`, the `2·24m` vectors `±2eᵢ` that every Construction A carries, as
PARI's direct count of the norm-2 vectors confirms at 24 (48) and 48 (96). The weight-12 words of QR(47)^ give vectors
of norm 6, the extremal 48-dimensional minimum, but in a lattice whose minimum is 2.
