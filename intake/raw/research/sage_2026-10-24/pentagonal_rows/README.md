# pentagonal_rows: the joint Weil window form with the pentagonal rows added (2026-10-24)

Follow-up to `../joint_weil/` (LIVE_PROOF §7.11 stitch (1), §7.2 bits 11 and 13). Adds to W_0 + W_η + W_η̄ (Brandt rows
of D = −108 at p = 5003, 20021, 50021; windows N = 46, 185, 463), one at a time and together:
(a) the golden pair L(f₆, s + ½), L(f₆^σ, s + ½) (level 167, Hecke field ℚ(√5)); (b) ζ_{ℚ(√5)} = ζ·L(χ₅);
(c) the golden-census CM rows of receipt 141 (`thesis_final/11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census`),
D = −15, −43, −120, −163, every class-group character. Results: `RESULTS.md`; full tables: `tables.md`.

Inputs read, not modified: `../joint_weil/joint_weil.py` (imported for the window, bases, arch108, comb),
`../joint_weil/lambda_<p>.json` (the Brandt rows' Λ).

## Rerun

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/pentagonal_rows
sage pent_lfun.sage 40 > pent_lfun.log 2>&1          # newform, genus checks, Dokchitser FE, zeros to height 40 (29 min, 192 bits)
for p in 5003 5039 20021 50021; do sage pent_brandt.sage $p 10 > pent_brandt_$p.log 2>&1; done   # CM rows on the Brandt module (5 s - 35 s each)
python3 pentagonal_weil.py > pentagonal_weil.log      # arch gate, explicit formula per object, zero-side Gram, all configurations (~10 s)
python3 pent_tables.py > tables.md                    # markdown tables
python3 pent_diag.py > pent_diag.log                  # cosine-span residuals: quadrature doubling, near-band fraction
```

## Files
* `pent_lfun.sage` → `pent_lfun.json` (FE residuals, genus-character checks, zeros), `pent_lambda.npz` (normalized
  Λ(n), n ≤ 20000, for f₆ (both embeddings), ζ, L(χ_d), d ∈ {5, −3, −15, 40, −24, 8, −120, −43, −163}).
  Embedding order: `f6_s1` has a₂ = −φ = −1.618…, `f6_s2` has a₂ = φ − 1 = 0.618….
* `pent_brandt.sage p` → `pent_brandt_<p>.json/.log`: CM cells of disc D on BrandtModule(p) for each census D with
  (D/p) ≠ 1, the character rows, S_χ(n) = ⟪P_χ, M(n)P_χ⟫ against C·a_χ(n), cross pairings. p = 5039 is the first prime
  > 5003 at which all four D are inert (at 5003 only D = −120 is).
* `pentagonal_weil.py` → `pentagonal_weil.json/.log`: Weil forms (conventions in its docstring), the five configurations
  plus (c) per discriminant, split B and split A at τ₀ = 6.2898, both bases.
* `pent_tables.py` → `tables.md`.
