# wilson_hecke (2026-12-16)

Tom, 2026-12-16: "Add it". Source: Seth Schultz's note on receipt `2026-12-14_hecke_angle_law` (pasted by Tom): after
matching spin ½, for every positive coupling and every `k ≥ 2`, `0 < W_k < H_k < W₁^k`, `W_k` the one-link Wilson ratio
(`RH.ClassGaugeBridge.decayRatio k β`, classically `I_{k+1}(2β)/I₁(2β)`), `H_k = (k + 1)/B_k(η)` the Hecke edge ratio
(`RH.HeckeAngleLaw.edge_ratio`), `r1 β = sech η`; and the exact `η⁴` coefficient. His PDF and source zip were on his
machine and not read here; everything below is independent.

## In the tree

`Vendor/Whole/Dec16/WilsonHecke/WilsonHecke.lean`, `RH.WilsonHecke`, 17 theorems and 2 definitions, standard axioms
(axioms.out), on `RH.BoostRotation`, `RH.ClassGaugeBridge`, `RH.HeckeAngleLaw`.

- `heckeEdge k η := (k + 1)/boostChar k η`; `boostChar_pos`, `heckeEdge_pos`.
- `boostChar_mul_sinh`: `B_k(η) sinh η = sinh((k + 1)η)` (from `boostChar_succ_succ`).
- `tanh_step`, `tanh_step_lt`: `sinh(jη) cosh η ≤ j cosh(jη) sinh η` (`tanh(jη) ≤ j tanh η`), strict for `j ≥ 2`,
  `η > 0`; induction on `j` with `sinh_add`, `cosh_add`.
- `boostChar_step`, `boostChar_step_lt`: `(n + 2) cosh η B_n ≤ (n + 1) B_{n+1}`, strict from `n = 1`: the tanh step
  times `sinh η`, through the closed form.
- `heckeEdge_succ_le`, `heckeEdge_succ_lt`: `H_{n+1} ≤ H_n sech η`, strict from `n = 1`.
- `boostChar_ge_pow`, `boostChar_gt_pow`: `(k + 1) coshᵏ η ≤ B_k(η)`, strict for `k ≥ 2`.
- `heckeEdge_le_sech_pow`, `heckeEdge_lt_sech_pow`: `H_k ≤ sechᵏ η`, strict for `k ≥ 2`.
- `edge_lt_decayRatio_one_pow`: every `β` with `r1 β = sech η`, `η > 0`: `H_k < (decayRatio 1 β)ᵏ`, `k ≥ 2`.
- `rapidity_pos`, `edge_lt_wilson_one_pow`: at `β*(q)`, every `q > 1`: `a_k(2√q)/a_k(q + 1) < (decayRatio 1 β*(q))ᵏ`.
- `WilsonBelowEdge` (a `Prop`, open): `0 < decayRatio k β < H_k(η)` when `r1 β = sech η`, `β, η > 0`, `k ≥ 2`.
  `sandwich_of_wilsonBelowEdge`: the full chain from it.

## Receipt

`compute/receipts/2026-12-16_wilson_hecke/` (script `compute/sage/wilson_hecke/wilson_hecke.py`): positive. 9,499 grid
points, no failure of either half or of the step forms; the `η⁴` coefficient `−k(k − 1)(k + 2)(k + 3)/180` derived for
symbolic `k` from the Bessel asymptotic series (formal); the earlier receipt's Wilson table reproduced.

## Open

- `WilsonBelowEdge`. Route: the step form `I_{k+1}(x)/I_k(x) < ((k + 1)/k) sinh(kη)/sinh((k + 1)η)` for `k ≥ 2`, with
  equality of the products' first factors (`I₂/I₁ = sech η`), held at every grid point. The Bessel side has the
  recurrence `I_{k−1}/I_k = 2k/x + I_{k+1}/I_k` (classical; not in Mathlib or the tree, where `decayRatio` is defined by
  integrals). Positivity `0 < W_k` is `I_{k+1}(2β) > 0`, also not in the tree.
- Novelty of the inequality: not checked.
- Seth's further remarks (a conditional variance bound, opposite effects on parallel and perpendicular fluctuations, the
  question of controlling correlations across marked links) are not touched here.
