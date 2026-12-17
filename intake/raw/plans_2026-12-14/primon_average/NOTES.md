# primon_average: the Plancherel average of the horizon factor, Hartnoll–Yang's primon formula and where it stops (2026-12-14)

Tom, 2026-12-14: "put it all in the tree".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/PrimonAverage/PrimonAverage.lean`, module
`Vendor.Whole.Dec14.PrimonAverage.PrimonAverage`, namespace `RH.PrimonAverage`. It imports `RH.HeckeAngleLaw`
(`Vendor/Whole/Dec14/HeckeAngleLaw/HeckeAngleLaw.lean`, new and uncommitted at the time of writing; read from the working
tree, its `.olean` built from that file), `RH.HorizonHecke` and Mathlib. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`).
Built with `lake build Vendor.Whole.Dec14.PrimonAverage.PrimonAverage`; `Axioms.lean` here prints the axioms of its 56
theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`.
It is not yet imported by `Vendor.lean` (a shared file; the parent session adds the line).

No receipt was written, on Tom's instruction for this module. Everything below marked proved is proved in Lean.

## Sources

* Hartnoll–Yang, arXiv:2502.02661 §6.2, eqs. (88)–(91), as read in `new-physics/thesis_final`
  `DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md`: §A.3 lines 105–122 (the Kesten–McKay law (88) and the averaged
  `⟨log L_k(s)⟩ = Σ_p ((p − 1)/2) log(1 − p^{−(2s+1)})`, (89)–(91)), §B2 lines 245–286 (HY's (91) read at `p = 2` as
  `⟨log(1 − cr + r²)⟩ = −((p − 1)/2) log(1 − r²/p)`, the framework's mode sum being HY's ensemble direction).
* The reader's numerical checks, in the session scratch (not in the tree):
  `../thesis_dig/scratch/blackholes/checks.py` §3a lines 57–63 (the two closed forms and the jumps of their derivatives at `1/√q`,
  symbolic), §3 lines 64–73 (quadrature of `A` against the inside form at `q = 2, 3, 7, 11`, `ρ = 0.2, 0.5, 0.9`);
  `../thesis_dig/scratch/blackholes/checks2.py` lines 4–10 (quadrature against the outside form, including `ρ = 1` at `q = 2`). Re-run
  in this session (read only, no receipt): the inside form matches the quadrature to `~1e−17` inside `1/√q` and is above
  it at every point between `1/√q` and `1` (differences `−0.048` to `−6.07`); the outside form matches every quadrature
  point; the symbolic jumps of orders 0, 1, 2, 3 are `0, 0, 0, −8(q + 1)q^{5/2}/(q − 1)²`. The Lean proves the same
  constant.
* In the tree: `RH.HeckeAngleLaw` (`plancherel`, `plancherel_mass`, `continuous_law`, `letter_pos`, `letter_eq`,
  `plancherel_cos_odd`, `plancherel_cos_even`), `RH.HorizonHecke` (`degree`, `hecke`, `hecke_eq`, `hecke_min`,
  `ramanujan_le_hecke`, `hecke_eq_ramanujan_iff`, `matter_le_hecke`).

## What it says

`λ = 2√q cos θ`, `μ_q = plancherel q` on `[0, π]`, `W = witten q ρ θ = 1 − λρ + qρ²`,
`A(ρ) = primonAverage q ρ = ∫₀^π log W dμ_q`, `insideForm q ρ = −((q − 1)/2) log(1 − ρ²)`,
`outsideForm q ρ = log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²))`. All statements for real `q > 1` unless stated.

| Theorem | Statement |
|---|---|
| `witten_eq_sq`, `witten_nonneg`, `sin_sq_le_witten` | `W = (√q ρ − cos θ)² + sin²θ`, so `sin²θ ≤ W` and `W ≥ 0` (`q ≥ 0`) |
| `witten_pos` | `qρ² ≠ 1` ⇒ `W > 0` for every `θ` |
| `witten_reflect` | the reflection: `W(ρ) = qρ² W(1/(qρ))` (`q, ρ ≠ 0`) |
| `hasSum_log_witten` | the pointwise series: `qρ² < 1` ⇒ `Σ_n (√q ρ)ⁿ cos(nθ)/n = −½ log W` (from `log|1 − √q ρ e^{iθ}|²`) |
| `continuous_plancherel`, `plancherel_nonneg`, `abs_cos_div_natCast_le` | the law is continuous and `≥ 0`; `|cos y/n| ≤ 1` |
| `primonAverage_inside` | **HY (91), one prime**: `qρ² < 1` ⇒ `A(ρ) = −((q − 1)/2) log(1 − ρ²)`, by term-by-term integration under dominated convergence |
| `continuous_witten`, `continuous_witten_radius`, `reflect_sq` | continuity of `W` in `θ` and in `ρ`; `q(1/(qρ))² = 1/(qρ²)` |
| `primonAverage_reflect` | `A(ρ) = log(qρ²) + A(1/(qρ))` for `ρ ≠ 0` |
| `primonAverage_outside` | `qρ² > 1` ⇒ `A(ρ) = log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²))` |
| `outsideForm_eq_reflect` | `outsideForm q ρ = log(qρ²) + insideForm q (1/(qρ))` |
| `plancherel_le`, `abs_log_witten_mul_le` | `μ_q ≤ C_q sin²θ`; for `|ρ| ≤ R`, `|log W · μ_q| ≤ C_q(log((1 + √q R)²) + 1)` |
| `continuous_primonAverage` | `A` is continuous on all of `ℝ`, across the Ramanujan radius |
| `continuousAt_insideForm` | the inside form is continuous where `ρ² < 1` |
| `primonAverage_eq_insideForm` | `qρ² ≤ 1` ⇒ `A = insideForm` (on the radius by continuity) |
| `insideForm_eq_outsideForm` | on `qρ² = 1` the two forms agree |
| `primonAverage_eq_outsideForm` | `qρ² ≥ 1` ⇒ `A = outsideForm` |
| `primonAverage_eq` | every `ρ`: `A(ρ) = if qρ² ≤ 1 then insideForm else outsideForm` |
| `hasDerivAt_insideForm`, `hasDerivAt_inside₁`, `hasDerivAt_inside₂` | the inside form's first three derivatives on `ρ² < 1`: `(q − 1)ρ/(1 − ρ²)`, `(q − 1)(1 + ρ²)/(1 − ρ²)²`, `2(q − 1)ρ(ρ² + 3)/(1 − ρ²)³` |
| `hasDerivAt_outsideForm`, `hasDerivAt_outside₁`, `hasDerivAt_outside₂` | the outside form's first three derivatives on `ρ > 1/q` (`q > 0`), explicit rational functions |
| `iteratedDeriv_eq_of_hasDerivAt`, `iteratedDeriv_insideForm`, `iteratedDeriv_outsideForm` | the same as `iteratedDeriv 1, 2, 3` |
| `one_lt_sqrt_of_one_lt`, `ramanujan_sq`, `ramanujan_lt_one`, `inv_lt_ramanujan`, `one_lt_mul_sq` | `1 < √q`; `q(1/√q)² = 1`; **`1/√q < 1`** (Hawking–Page lies outside the Ramanujan radius); `1/q < 1/√q`; `1/√q < ρ` ⇒ `qρ² > 1` |
| `inside₁_ramanujan` … `outside₃_ramanujan` | the six derivatives at `ρ₀ = 1/√q`: `√q`, `√q`; `q(q + 1)/(q − 1)` twice; `2(3q + 1)q√q/(q − 1)²` and `−2(4q² + q − 1)q√q/(q − 1)²` |
| `kink_smooth` | at `ρ₀` the closed forms agree with their first and second derivatives |
| `kink_third` | **the jump**: `iteratedDeriv 3 outsideForm − iteratedDeriv 3 insideForm = −8(q + 1)q²√q/(q − 1)²` at `ρ₀`, the reader's `−8(q + 1)q^{5/2}/(q − 1)²` exactly |
| `hasDerivAt_insideForm_sub_outsideForm` | on `1/q < ρ < 1`: `d/dρ(inside − outside) = (q + 1)(qρ² − 1)²/(ρ(1 − ρ²)(q²ρ² − 1))`, a double zero at `ρ₀` |
| `outsideForm_lt_insideForm`, `primonAverage_lt_insideForm` | **the negative**: for `1/√q < ρ < 1`, `A(ρ) = outsideForm < insideForm`, strictly, on the whole window |
| `primonAverage_one`, `primonAverage_one_two` | at the Hawking–Page radius `A(1) = log q − ((q − 1)/2) log(1 − 1/q²)`; at `q = 2`, `log 2 − ½ log(3/4)` (`= 0.83699`, the reader's quadrature) |
| `tendsto_insideForm_one` | the inside form → `+∞` as `ρ → 1⁻` |
| `witten_eq_hecke` | in `RH.HorizonHecke`'s variables (`q = d/(d − 2)`): `W = ρ(λ_BH − λ)` |
| `witten_nonneg_of_matter_le_hecke` | `W ≥ 0` for `ρ > 0`, from `matter_le_hecke` |
| `witten_eq_zero_iff` | for `ρ > 0`: `W = 0` iff `ρ = 1/√q` and `cos θ = 1`: the coldest black hole (`hecke_min`) at the top of the band |
| `witten_ramanujan` | at `ρ₀`: `W = 2(1 − cos θ)` |

## Proved, cited, identified

* **Proved** (Lean): every row of the table. In particular the integral identity itself, for every radius: inside by the
  pointwise series and term-by-term integration (dominated by `Σ |√q ρ|ⁿ μ_q`), outside by the reflection, on the radius
  by continuity of `A` (dominated by a constant, using `sin²θ ≤ W`, `μ_q ≤ C_q sin²θ` and `|s log s| < 1`). The jump
  constant is the reader's, checked exactly, and the inequality `A < insideForm` holds on the whole window
  `1/√q < ρ < 1`, not only near `1`.
* **The kink is about the closed forms.** `kink_smooth` and `kink_third` are statements about the iterated derivatives of
  `insideForm` and `outsideForm` at `ρ₀`. Since `A` equals the first on `qρ² ≤ 1` and the second on `qρ² ≥ 1`
  (`primonAverage_eq`), these are `A`'s one-sided derivatives at `ρ₀`, but no one-sided-derivative statement for `A`
  itself is written. The reader's fourth-order jump `48(q + 1)q³/(q − 1)²` (printed by `checks.py` §3a) is not in the
  Lean.
* **Cited, not proved here.** That HY's average over Maaß states `k` at fixed `p` equals the integral against the
  Kesten–McKay law is Serre's equidistribution theorem (as in `RH.HeckeAngleLaw`, cited there). Here `A` is defined as
  the Plancherel integral; HY's (91) is a sum over primes of these one-prime terms, and only the one-prime term at
  `p = q` is proved.
* **Identifications, not theorems.** Calling `W` the one-prime charged-fermion Witten index is HY's reading (their
  (99)–(100)); the formula `W = 1 − 2r cos θ + r²` with `r = √q ρ` is exact. Reading `ρ` as the black hole's horizon
  radius, `ρ = 1` as Hawking–Page and `ρ₀ = 1/√q` as the coldest hole uses `RH.HorizonHecke`'s dictionary
  (`hecke_eq`, `freeEnergy_neg_iff`, `hecke_min`), which is proved there; `witten_eq_zero_iff` is the proved content of
  "the coldest black hole touches the top of the matter band". The reader's name "Ihara identity" for (91) is not
  checked here.
