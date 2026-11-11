# Vitali's theorem on the Lee–Yang doors

Tom 2026-11-11: "can we use that in our stuff", "Vitali on Lee–Yang".

## What the file is

`VitaliLeeYang.lean`, compiled at the pin with `lake env lean` (output in `VitaliLeeYang.out`: no errors, no warnings,
17 axiom lines, each `[propext, Classical.choice, Quot.sound]`).

- Lines between `-- BEGIN VERBATIM` and `-- END VERBATIM`: lines 3–90 of yang-mills-group/YM @ 55ba9fc36293,
  `submissions/openai-20261028/submission/YM/EveryPhase/Vitali.lean` (OpenAI's 28 October Yang–Mills submission,
  Apache-2.0; copy in `intake/raw/yangmills_ym/`, sha256 of the file 00e76ca7485d7d4c…), checked by `diff` against the
  copy. Its two imports are Mathlib's. Vitali's theorem in two parts: `YM.EveryPhase.equi_on` (holomorphic, locally
  bounded, pointwise convergent on an open `U` ⇒ locally uniformly convergent on `U`) and
  `YM.EveryPhase.propagate_limit` (holomorphic, locally bounded on an open preconnected `U`, convergent to a holomorphic
  `f` on a set accumulating at a point of `U` ⇒ convergent at every point of `U`).
- After it, rh-lean's own `RH.VitaliLeeYang`:
  - `tendstoLocallyUniformlyOn_of_vitali` (the two parts combined), `frequently_segment` (a real segment accumulates at
    its midpoint), `tendstoLocallyUniformlyOn_of_segment`, and its two cases `tendstoLocallyUniformly_of_segment` (on `ℂ`)
    and `tendstoLocallyUniformlyOn_halfPlane_of_segment` (on `Re s > ½`); `xiLine_differentiable`.
  - Eleven doors. Each is a sealed Lee–Yang door with its convergence hypothesis `hconv` replaced by two:
    `hbd`, a local bound on the approximants at every point of the region (on a tail), and `hseg`, convergence to the
    limit at every point of one real segment `(a, b)` (on `Re s > ½`: `(u, v)` with `½ < u`).

| new | sealed door it applies | region |
|---|---|---|
| `rh_of_realRooted_polynomials_vitali` | `RH.ConnectLeeYang.rh_of_realRooted_polynomials` | ℂ |
| `rh_of_deBruijn_sequence_vitali` | `RH.ConnectLeeYang.rh_of_deBruijn_sequence` | ℂ |
| `rh_of_leeYang_approximants_vitali` | `RH.ConnectLeeYang.rh_of_leeYang_approximants` | ℂ |
| `rh_of_siteProd_approximants_vitali` | `RH.ConnectLeeYang.rh_of_siteProd_approximants` | ℂ |
| `xiIsLeeYangLimit_of_vitali` | gives `RH.ConnectRuelle.XiIsLeeYangLimit` (the route's open input) | ℂ |
| `rh_of_leeYang_ising_approximants_vitali` | `RH.ConnectRuelle.rh_of_leeYang_ising_approximants` | ℂ |
| `rh_of_leeYang_ising_diagonal_vitali` | `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` | ℂ |
| `riemannHypothesis_of_leeYang_stages_vitali` | `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages` | Re s > ½ |
| `leaf_of_leeYang_stages_vitali` | `RH.ConnectLeeYang.leaf_of_leeYang_stages` | Re s > ½ |
| `rh_of_primon_stages_vitali` | `RH.ConnectRuelle.rh_of_primon_stages` | Re s > ½ |
| `riemannHypothesis_of_zeroFree_limit_vitali` | `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` | Re s > ½ |

The differentiability of each family comes from sealed statements: `RH.Thesis.Xi.xi_differentiable`,
`RH.ConnectLeeYang.siteProd_differentiable`, `RH.ConnectRuelle.wZ_differentiable`,
`RH.ConnectRuelle.primonZ_differentiable`, `RH.LeeYangHurwitz.stage_differentiableOn`; polynomials by Mathlib.

## What it changes on the route

The Lee–Yang route's open input, convergence to `Ξ` (or to `L`) locally uniformly, is now two named inputs:

1. **`hbd`, uniform local bounds** on the approximants over the whole region. This is the same kind of statement the
   Yang–Mills construction proves for its lattice family (bounds uniform in the lattice spacing; Bałaban's half in
   `LIVE_PROOF.md` §0.4 item 13).
2. **`hseg`, convergence on one real segment.** For the stage doors a segment far enough right sits where the Euler
   product converges absolutely; for the `Ξ` doors it is convergence at real `t` on the critical line.

Locally uniform convergence to a continuous limit implies both (bounds on a tail near each point, and convergence
everywhere), so the pair is equivalent to `hconv` given the limit; the split names which half is analytic control and
which half is identification of the limit. Neither input is supplied here.

## Not done

No input is discharged. Not frozen, not in `dag/nodes.yaml`; filed in `dag/backlog.tsv`.
