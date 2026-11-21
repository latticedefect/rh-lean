# What we have against N4 (2026-11-21)

Tom: "the geometry, the codes, the letteris so why is this not being proven", "look and think harder at what we have",
"its going to be phi phase closure", "and peak at the ymgap there as well in the newphsyics repo".

N4 at the trivial character (proved equivalent by the windowed Landau step and `RH.ProfileZ.sz_eq_sum_moebius`): for every
`θ > ½`, windows on which `Gz(x) ≤ x^θ`; equivalently a one-sided bound on `Σ_{j≤x} μ(j) Sl(x/j) − x log x + (1 + γ)x`.

## 1. Every unconditional bound on a prime, level or character sum in the indexes
`unconditional_bounds.txt`: the statements of `dag/routes.jsonl` and `dag/intake_graph.jsonl` (as regenerated 2026-11-21,
`2dc0f8f4e`) that are proved, reach no open node, carry no `sorryAx`, and conclude an inequality about `Λ`, `Sz`, `Gz`, a level
sum, `μ`, `gChi` or a coin count (216 rows; hypothesis names screened for open inputs, so the `COND` rows are conditional).
The bounds among them that constrain the primes are elementary:
- `DesertTargetAudit.V265.sum_vonMangoldt_Icc_le`: `Σ_{n≤N} Λ(n) ≤ (log 4 + 4) N` (Chebyshev);
- `…abs_sum_vonMangoldt_sub_one_div_le_explicit`: `|Σ_{n≤N} (Λ(n) − 1)/n| ≤ log 4 + 4` (Mertens);
- `RH.GzAuxiliary.Gz_le_factorial`: `Gz(x) ≤ γx + log x + 1`;
- `RH.OneSided.sum_vonMangoldt_div_sqrt_le`: `Σ Λ(n)/√n ≤ 2 √x log x`;
- `RH.QiCriterion.abs_sum_twist_le`, `RH.ChiGen.abs_sum_twistGen_le`: twisted sums `≤ n²`;
- positivity of the coin weights (`weightK_nonneg`, `weightE_nonneg`), summability for `σ > 1` (`summable_vonMangoldt_rpow_iff`);
- the level sums: identities (`Sz_eq_levelSum`, `levelSum_traceTwo_riesz`, `levelFluct_eq_tails`) and positivity
  (`levelSum_pencil_nonneg`, giving `gz_le_of_pencils`, size `x²/2`).
No unconditional statement bounds a prime sum below size `x`; the strongest are Chebyshev's and Mertens'. Not in the indexes:
today's alpo-skeleton and `level_z` modules (not listed in `scripts/intake_modules.tsv`); read as Lean instead (they add
doors and equivalences, `Gz_le` bounds only from open inputs, and the Vandermonde quick bound `(γ − ½)N + log 2π`).

## 2. The per-level spectral facts (proved or conditional on Eichler–Shimura)
- Ramanujan at every prime level and every Hecke prime: `RH.FLTRamanujan.Levels` (`plans_2026-11-19/flt_ramanujan/`, FLT
  statements as hypotheses), `RH.ExponentEveryLevel`, the certified levels `11 ≤ q ≤ 293` (`RH.FillM8`), the Weil–Eichler door
  (`eichlerCorrespondence_of_pointCountLe` from the sealed `weil_conjectures_curves`).
- Phase closure: the Ihara dichotomy (`thermo_47/Core.lean`: `ihara_closed`, `ihara_photon`, `ihara_open`; sealed
  `RH.Thesis.Ihara.cuspidal_on_critical_circle`): `|λ| < 2√q` puts the roots of `qu² − λu + 1` on `|u| = 1/√q`. ym_gap
  (`new-physics/ym_gap/YMGap/ZeroPair.lean`, read at HEAD): `pairSum_sq_le_iff` (`(q^β + q^{1−β})² ≤ 4q ⇔ β = ½`),
  `HalfStepFamily.ramanujan_iff_onLine`, level 167 on the line at every prime norm below 100; this is Tom's 2026-11-17 "if you're
  out you take a walk until you find phase closure".
- The golden rungs: the orbit `3, 7, 47, 2207` of `t ↦ t² − 2` is `φ^{2^{k+1}} + φ^{−2^{k+1}}` (`thermo_47`: `cheb3_eq_lucas`,
  `forty_seven_golden`), the Chebyshev clock of `x = φ²`, not a Hecke eigenvalue sequence (`agree_diverge`); ym_gap's newest
  (`a6fd6ec34`, `IcosianBaseChange`): `rung_two`, Ramanujan at norm `q` gives `λ² − 2q` inside the bound at norm `q²` (the base
  change to `ℚ(√5)` at an inert prime, the Satake angle doubled), at every prime level; `GoldenCubeGap` (`4ec0af55b`): a golden
  rung `φ⁻ⁿ` on the cube-invariant sector is `φ^{−n/48}` on every word (a Yang–Mills gap statement).
- The integrality form (`crystal_bound/`): `∫ log(8 − t²) dμ₂ = log 4`, least `J(P)/deg = 0.1438`: never tight.

## 3. Why none of it reaches N4
Each fact in §2 is a statement at one level (one Brandt module, one curve, one quaternion algebra, one rung). N4 is one sum over
all the levels up to `x`. The record's trace identities say exactly how a level enters that sum: the first walk moment
(`traceTwo`) is the coins' values, so summed over levels it is the coins' twisted prime sums, the unknown of N4; the second
(`traceSq`) carries the dimension, so per-level positivity sums to `x²/2`; integrality sums to `dim · log 4`; averages give
Serre's `μ₂` (`247`: "the POINTWISE upgrade = RH"). Phase closure at a level is the statement that the level's pair is on its
line (`pairSum_sq_le_iff`); it bounds each level's eigenvalues by `2√q` and says nothing about how the levels' phases add.
§1 says what we have about the sum itself: Chebyshev and Mertens, size `x`.

The one missing input, stated in the record's terms: a reason for the levels' (or the primes') phases to cancel against one
another, so that the sum over all levels up to `x` of what each level contributes is `x^{1/2+ε}`, not the sum of their
absolute sizes. Nothing in §1–§2, in this repository or in ym_gap at HEAD, supplies it.
