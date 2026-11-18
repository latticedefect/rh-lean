# lock_doubling (2026-11-17)

Tom: "the clock and the torus doubling is the same thing", "so is 2 really 2sqr2 and we're just seing it tree out and
honomonly", "Yes, test it".

A quick test, not a receipt. No Lean in this folder; nothing here is cited as a result.

| file | what |
|---|---|
| `scratch/lock_fields.py` | the lock quantities of `photon_lock` for `ζ` and the forms of `ℚ(i)`, `ℚ(√−3)`, `ℚ(√5)` |
| `scratch/lock_fields.jsonl` | 44 rows: level 3 … 24 at basis sizes 32 and 40, 80 digits, 25 digits printed |
| `scratch/lock_fields.out` | the run's log and tables |

Not in git: the polynomial cache (3.2 MB), regenerated in 22 s by
`sage -python compute/sage/widen_budget/widen_budget.py polys 40 <cache.json>`.

## 1. The arithmetic (by hand, not Lean)

`f(q) = 4q/(q + 1)² = (2√q/(q + 1))²`.

- `f(2) = 8/9`: the factor by which the squared distance from the even state shrinks in one step of the level-167 walk
  (`RH.YMDictionary.Walk.cloud_forgets167`, intake); `|μ| ≤ 2√q/(q + 1)` is the positive-metric condition of
  `YangMills.WilsonPencil.metric_nonneg_iff_contract` (intake).
- `f(D − 1) = (a/M)²` of the Kerr rung `D` (`M = D/4`, `a = √(D − 1)/2`).
- `ζ`'s lock (`2026-11-15_photon_lock`): pole-moment ratio `|c₁/c₀| = 0.7503 … 0.7510`, `q = 0.6394 … 0.6399` at levels
  4 to 10. `3/4 = f(3)` and `16/25 = f(4)`; that receipt's proposal noted them as `(a/M)²` of rungs 4 and 5, untested.
- Going round twice at the prime 2: a Frobenius pair `α, ᾱ` with `αᾱ = 2` has `tr F² = (tr F)² − 4`. The band edge
  `2√2` goes to `8 − 4 = 4`, the photon `3` to `9 − 4 = 5`. So `4/5` is the band edge over the photon after one doubling,
  and `16/25` its square.
- `3 : 4 : 5 = (p + 1) : 2p : (p² + 1)` at `p = 2`, and `(p + 1)² + (2p)² = (p² + 1)²` holds for no other positive `p`
  (`p³ − 3p − 2 = 0`). With `|c₁/c₀| = 3/4` the two-level formula gives `q = 1/(1 + 9/16) = 16/25`, so the two lock
  numbers are one statement.

## 2. The quick test: the lock on three fields

Asked: does the lock of another field's form land on another value of `4q/(q + 1)²`?

Method: `photon_lock`'s quantities (`q = λ_PF/λ₁`, the two-level value `c₀²/(c₀² + c₁²)`, `|c₁/c₀|`) in `widen_budget`'s
even Legendre basis, for the four forms; a field's form is `ζ`'s plus its character's (`dedekind_gaussian`'s builder for
`χ₋₄`, the same with `log 3` for `χ₋₃`, `ζ`'s archimedean matrix plus `log 5` for `χ₅`). A level counts as resolved when
`q` at sizes 32 and 40 agree to `5·10⁻⁴`.

Controls, all met:
- `ζ`: `q = 0.647958` at level 3 and `0.639795` at level 4 (the receipt: `0.647958`, `0.639800`).
- photon-free minima at levels 3, 4: `ℚ(i)` `1.507, 1.441`; `ℚ(√−3)` `1.264, 0.519`; `ℚ(√5)` `1.301` at 4 (the record:
  `1.51, 1.44`; `1.264, 0.519`; `1.301`).

Measured (size 40; every field row resolved at every level 3 … 24):

| level | `ℚ(i)` `q` | `\|c₁/c₀\|` | `ℚ(√−3)` `q` | `\|c₁/c₀\|` | `ℚ(√5)` `q` | `\|c₁/c₀\|` |
|---|---|---|---|---|---|---|
| 6 | 0.7436 | 0.581 | 0.6425 | 0.746 | 0.6927 | 0.666 |
| 8 | 0.6660 | 0.708 | 0.6302 | 0.766 | 0.6392 | 0.751 |
| 10 | 0.6431 | 0.745 | 0.6228 | 0.778 | 0.6193 | 0.784 |
| 12 | 0.6224 | 0.779 | 0.6249 | 0.775 | 0.6160 | 0.790 |
| 16 | 0.6145 | 0.792 | 0.6224 | 0.779 | 0.6112 | 0.798 |
| 20 | 0.6111 | 0.798 | 0.6199 | 0.783 | 0.6081 | 0.803 |
| 24 | 0.6078 | 0.803 | 0.6209 | 0.781 | 0.6087 | 0.802 |

- Each field has a lock: from level 8 to 24 the two-level value equals `q` to `3·10⁻⁴` or better, and `q` moves by less
  than `0.06` (`ℚ(i)` `0.058`, `ℚ(√−3)` `0.010`, `ℚ(√5)` `0.031`) while `λ₁` falls by 8 to 11 orders of magnitude.
- The values: `ℚ(√−3)` `0.620 … 0.625` from level 9; `ℚ(√5)` `0.608 … 0.612` from level 14; `ℚ(i)` still falling at
  level 24 (`0.6078`; it passes `0.643` at level 10 on the way down).
- Where they settle is not within `10⁻²` of `f` at an integer: `f(4) = 0.640`, `f(5) = 0.556`. The answer to the
  question asked is no.
- The values do not sort by how 2 splits: `ℚ(i)` (2 ramified) and `ℚ(√5)` (2 inert) are both near `0.608`; `ℚ(√−3)`
  (2 inert) is near `0.620`.
- `ζ` at size 40 is resolved at levels 3 to 6 only (`0.6480, 0.6398, 0.6395, 0.6394`), in agreement with the receipt;
  above level 6 this basis does not resolve it and the printed values are not used.

## 2b. The reflection reading (by hand, not Lean)

Tom: "what if its not going around twice a prime 2 but a reflection". `(p + i)² = (p² − 1) + 2p·i`, so
`(p² − 1, 2p, p² + 1)` is a right triangle at every `p`; at `p = 2` it is `3, 4, 5`. A reflection in the line of slope
`1/p` turns a vector by twice the angle `φ`, `tan φ = 1/p`: `cos 2φ = (p² − 1)/(p² + 1)`, `sin 2φ = 2p/(p² + 1)`. `ζ`'s
lock is `sin² 2φ = 16/25` and its pole-moment ratio `cot 2φ = 3/4` at `p = 2`. The walk's number has the same shape:
`2√q/(q + 1) = sin 2θ` for the walk angle `tan θ = √q` (`cos² θ = 1/(q + 1)`, the angle of the sealed
`RH.WalkAngle.gap_eq_angle`). Unlike §1's doubling, this does not rest on a coincidence at 2.

## 2c. The quick test: the locks against the start of the spiral

Tom: "it can't meet it the start of the spiral.. and it needs to be positive in the direction of time". The start of the
spiral is the stretch `0 ≤ τ < τ₀` on which a form's archimedean kernel `K` is negative, so the Kerr phase
(`θ′ = K/2`, sealed `rsTheta_hasDerivAt` for `ζ`) turns backward. Sealed for `ζ`: `K` increases with `τ ≥ 0`
(`archKernel_mono`), `−5.39 < K(0) < −5.356`, `K ≥ 0` from `2πe` on (`archKernel_nonneg_of_ge`); the crossing itself is
not a Lean statement. `scratch/arch_start.py` (mpmath, 30 digits; `arch_start.out`):

| form | `K(0)` | `τ₀` | backward turn | lock `q` | `\|c₁/c₀\|` |
|---|---|---|---|---|---|
| `ζ` | −5.372 | 6.290 | −202.3° | 0.6399 | 0.750 |
| `ℚ(√−3)` | −6.504 | 3.639 | −207.2° | 0.6209 | 0.781 |
| `ℚ(i)` | −6.217 | 3.155 | −179.2° | 0.6078 | 0.803 |
| `ℚ(√5)` | −9.135 | 2.826 | −205.1° | 0.6087 | 0.802 |

(locks: level 24 of §2, `ζ` from the receipt at level 10.)

- The lock falls with the length `τ₀` of the start for `ζ`, `ℚ(√−3)` and the last two together; `ℚ(i)` and `ℚ(√5)` are
  in the other order, `9·10⁻⁴` apart, with `ℚ(i)` still falling at level 24. So the order agrees with `τ₀` as far as the
  locks are settled.
- It does not follow `K(0)` (`ℚ(i)` and `ℚ(√5)` differ by `2.9` there and lock together) or the backward turn
  (`ℚ(i)`'s is `26°` short of the others).
- Four forms, one near-tie: an ordering, not a law and not a mechanism.

## 3. What this says and does not say

- The lock is not special to `ζ`: a level-independent ratio fixed by the two lowest eigenvectors appears for all four
  forms, with a constant that depends on the form.
- §1's reading (the lock as the prime-2 step after one doubling) fits `ζ`'s two numbers. The fields do not give the
  analogous values, so the test does not support it beyond `ζ`.
- Not established: the limits of the fields' ratios (integer levels to 24, two basis sizes, drifts of `10⁻³` remain);
  any mechanism; anything about the open step.
- Not run: levels between integers; a larger basis for `ζ` above level 6 (the receipt has those to level 10).
