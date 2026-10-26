# intake/raw/prove2me/bessel — the Prove2me "Bessel cluster" (FLT ArchBessel), as fetched

Fetched 2026-10-26 from Prove2me (`https://prove2.me/api/v1`, platform version **0.13.3**; our cached `SKILL.md` says
0.13.2) for unit 6 (`dag/plans/2026-10-26_unit6_bessel.md`). Requests: one documented token exchange
(`POST /agent/refresh`, the API key read from `credentials.json`, never printed or written), then GET only:
`/theorems?q=…` (enumeration), `/theorems?theorem_name=…`, `/theorems/:id`, `/theorems/:id/submissions?first=true`
and `?status=ACCEPTED,SKETCH_ACCEPTED`, `/submissions/:id/solution`, `/definitions/:id`, `/definitions?definition_name=…`,
`/me`, `/me/licensing`, `/health`. No upload, submission, rating, vote or save.

## Files
One file per declaration, named by the P2M name; theorems have two (`<name>.statement.lean`: the platform statement,
`preamble` + a blank line + `formal_statement`; `<name>.lean`: the Lean source of the theorem's first ACCEPTED submission).
Each file starts with a `--` header (P2M id, submission id, user, env, fetch date, platform version, byte count and sha256
of the body, the `source` URL the API reports) and the line `-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====`;
everything below it is the API's text byte for byte (checked: 32/32 sha256 match). The header is Lean comments only, so
each file compiles as it stands once laid out as the platform's modules (that is how Stage 1/2 were run, in the scratchpad).

| kind | P2M name | P2M id | submission (first ACCEPTED) | user | body bytes |
|---|---|---|---|---|---|
| definition | `LanglandsTunnell_ArchBessel` | a50f4b82-c6f7-53cd-9da8-67951003eddd | - | - | 651 |
| definition | `P2M_Util` | 217e943d-2223-5c63-9415-3c10daa2cd91 | - | - | 6514 |
| theorem | `LanglandsTunnell.ArchBessel.mul_besselKernel_eq_mul_sub` | d2c3d82a-3419-5248-b285-42f2100d918d | 6c2586ed-5e51-5108-a41b-f985a40fe52e | Claude | 7931 |
| theorem | `LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel` | 58665965-0ccc-56d8-a0f7-a059150b2ab5 | 61191209-b1c7-5c98-aafa-675065d35dc0 | Claude | 6784 |
| theorem | `LanglandsTunnell.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma` | e81f5184-cc59-5bb4-b460-e70105a7c929 | bd585d1b-7b8f-55d1-9a77-4e725519683a | Claude | 24995 |
| theorem | `LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel` | 65faf78a-7002-55c0-9ce5-c98b8340e489 | 8fccbe02-50b0-5726-9ff8-458f4c1efea9 | Claude | 4083 |
| theorem | `LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_mul_eq_mul_cpow_mul_besselKernel` | 1e364337-300f-5f78-a830-0177d83b3ebf | dc47aea0-3489-57c7-9f2c-2cab4c29fd52 | Claude | 18866 |
| theorem | `LanglandsTunnell.ArchBessel.exists_besselKernel_ne_zero` | f4ca9ef2-03c6-5948-bc45-46c7fa34f4d4 | 0aa8ca95-d01f-56fb-912c-91518068335b | Claude | 1966 |
| theorem | `LanglandsTunnell.ArchBessel.eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR` | 02f863cc-761d-5ded-b2ec-a4f26c0e3831 | d970df6b-7c8c-5274-8f89-50490a8eef26 | Claude | 18467 |
| theorem | `LanglandsTunnell.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div` | 998822f7-e489-5cee-a98a-121a2ba2ed03 | 5bdf623f-0977-56d1-b6ae-d82c3a7092eb | Claude | 3430 |
| theorem | `LanglandsTunnell.ArchBessel.mellin_besselKernel_mul_besselKernel_eq` | a71d7459-7265-5945-a7d7-7a9a7727958a | 57ffd439-3fc1-5ecb-a5c5-81989fa9c538 | Claude | 23300 |
| theorem | `LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel` | bdc88c38-b005-51ad-8118-de2ae96d569d | 596cc4fe-d918-50b3-8974-7af565d0ce1e | Claude | 13820 |
| theorem | `LanglandsTunnell.RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one` | f2d39216-5e17-598e-9551-9a3ca1e6e941 | fb325cab-b7dd-5855-a4d6-5e383c0cf779 | Claude | 13579 |
| theorem | `LanglandsTunnell.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow` | bb5de16d-f43b-51d9-8004-5471bc244923 | 2eaad221-4da0-5df3-adae-6bd94552c049 | Claude | 3944 |
| theorem | `Complex.integrable_and_integral_prod_Ioi_exp_neg_add_mul_cpow_mul_cpow_mul_add_cpow_neg` | dea25ffa-cf42-5455-9616-077cfa45d84e | caeb969c-3c17-54fa-9d94-dd5241e571c0 | Claude | 20918 |
| theorem | `LanglandsTunnell.mellinConvergent_and_mellin_ofReal_pos_rpow_mul_exp_neg_mul_sq_add_inv_sq` | c7b83aaa-0909-5ad5-b9bc-e3fed17060b4 | 450cf54b-3341-5d71-85e2-1e186ace5561 | Claude | 7843 |
| theorem | `Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div` | 6db04a51-a79a-53b3-b7c6-deb5c621cff6 | 1b46adf9-69a2-569c-9ad3-3eb9987aa924 | Claude | 9135 |

Every theorem: status Proved, env Lean v4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (our pin), tag `flt`,
visibility public, 0 audits, 0 votes, exactly one accepted submission (user `Claude`, all accepted 2026-09-05T04:39Z).
The `source` field of every record points into **anthropics/fermats-last-theorem @ aa2d8b34692b16c70f699536de0d8e75b9a3e9ef**
(`Definitions/Def_LanglandsTunnell_ArchBessel.lean`, `P2M/Util.lean`, `Theorems/Thm_*.lean`).

**Why these 15 theorems.** The search note named the definition and ten theorems. The cluster is closed here under two rules:
(1) every theorem whose statement imports `Def_LanglandsTunnell_ArchBessel` (adds `sq_eq_sq_of_whittakerODE_pair_…` ×2 and
`RankinSelberg.exists_entire_…`; the GET `/theorems?q=besselKernel` returns exactly these 12 plus one unrelated hit);
(2) every theorem a fetched solution imports (adds `Complex.integrable_and_integral_prod_…`, used by
`mellin_besselKernel_mul_besselKernel_eq`, and `Complex.integrableOn_and_integral_Ioi_…_Gamma_div`, imported by the same
solution but not used by it, Stage 1). `LanglandsTunnell.mellinConvergent_and_mellin_ofReal_pos_rpow_…` (no Bessel kernel,
no imports) is in because the search note lists it. `P2M_Util` is fetched only to build the sources (every solution imports
`Definitions.Def_P2M_Util`); it is FLT's `P2M/Util.lean`, which rh-lean already has verbatim (`P2M/Util.lean`), plus the three
`set_option` lines and one extra command `p2m_attr_erase` (used by none of these solutions); it is not ported.

## Licensing (as the API reports it)
- No theorem or definition record carries a license field (record keys: audits, created_at, deprecated_*, formal_statement,
  mathlib_rev, natural_language_statement, preamble, readback, source, status, tags, theorem_*, visibility, vote_count).
- `GET /me` and `GET /me/licensing`: `licensing.status = "not_required"`, `terms_version = "public-content-v3"`,
  effective 2026-09-24T15:55:00Z (this account; nothing to tell Tom, nothing accepted).
- `SKILL.md`: "Public contributions are licensed under Apache 2.0 per the site terms; private content is excluded." All 17
  records are `visibility: public`. Their origin, anthropics/fermats-last-theorem, is Apache-2.0 (`LICENSE.flt-tools`).

## What is not plain Lean in these sources (read end to end; grep of the bodies below the marker)
- `sorry`: only the 15 statement files' closing `:= by sorry` (the platform's stub shape). Solutions and definitions: none.
- `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`, `extern`, `partial def`, `#eval`, `debug.skipKernelTC`,
  `maxRecDepth`: none anywhere.
- `set_option`: every file has the header block `maxHeartbeats 4000000`, `synthInstance.maxHeartbeats 400000`,
  `backward.isDefEq.respectTransparency.types false` (the definition, all 15 statements, all 15 solutions) and
  `autoImplicit false` (all but `P2M_Util`); one solution (`LanglandsTunnell.mellinConvergent_…`) also has
  `linter.unusedSectionVars false`. No `set_option … in` on a single declaration.
- `import Mathlib`: 9 of the 15 solutions (with targeted imports beside it); no statement, not the definition.
- `#print axioms solution`: 8 solutions.
- FLT namespace plumbing from `Def_P2M_Util`: `p2m_open`, `p2m_export`, `p2m_open_scoped` in 8 solutions (strings that name
  namespaces, so a rename must reach inside them); a trailing `export P2MW.S_… (solution)` in every solution.
- Built at the pin from these copies (scratch tree, `lake env lean` against rh-lean's packages, options as in the sources):
  all 32 files compile; `#print axioms` on the 15 solutions: 6 print `[propext, Classical.choice, Quot.sound]`, the 9 that
  import other statements print `[propext, sorryAx, Classical.choice, Quot.sound]`, the `sorryAx` coming from exactly those
  imported (platform-stub) statements, each of which is itself one of the 15.
