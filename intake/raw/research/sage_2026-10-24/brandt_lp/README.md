# brandt_lp: OpenAI's probe LP lifted onto the Brandt row family (2026-10-24)

Read `RESULTS.md` first. Every script is Sage 10.9 with the PPL backend (exact rational LPs).

Setup: `cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh && cd openai-math/research/sage_2026-10-24/brandt_lp`

| command | what | output | runtime (M5 Pro) |
|---|---|---|---|
| `sage openai_full_lp.sage` | verbatim copy of `theta_star_sage/full_lp.sage` (three variants; 'paper' is θ*) | stdout | ~10 s |
| `sage run_openai.sage` | (i) θ* through the parametric copy `openai_param_lp.sage` | `run_openai.log`, `openai_sanity.json` | 7.7 s |
| `sage brandt_lp.sage` | Model B (the Brandt probe LP): tables (ii)–(vi), exact ℚ certificates | `brandt_lp.log`, `brandt_lp.json` | 3.6 s |
| `sage brandt_template.sage` | Model T (OpenAI's LP with Brandt constants swapped in, with and without Brandt structure) | `brandt_template.log`, `brandt_template.json` | 15.8 s |
| `sage template_sneeded.sage` | Model T: sieve exponent s needed per target (bisection, 18 steps) | `template_sneeded.log`, `template_sneeded.json` | 253 s |
| `sage lnot1L.sage` | the "L, not 1/L" factor: exact local algebra + tails at D = −108 | `lnot1L.log`, `lnot1L.json` | 6.6 s |

Files: `openai_param_lp.sage` is a parametric copy of `full_lp.sage` (header says so); with default parameters it is
`full_lp.sage` variant 'paper'. Nothing outside this directory was read-modified; no git, no Lean.
