# lepton_invariant_gaps — 2026-12-14

Tom, 2026-12-14: "test the invariant gaps for the lepton mass ratios". Context: the thesis puts each lepton at a level
(electron 197, muon 263, tau 349; `thesis_final` Ch 7 l.898, l.2531, l.2367; THE_PICTURE §6) and reads its mass as
`m/mₑ = φ^(n*)`, with `n*` a fitted depth. In the boost picture (`RH.BoostRotation`) `φⁿ` is a boost and moves energy, not
rest mass; the frame-free quantities are the gaps `g = (q + 1) − λ` (vacuum minus matter, `gap_eq`, `gap_ge`) and products of
them. This run asks whether ratios of those invariant gaps give the lepton mass ratios with nothing fitted.

## Proposal (written before the run)
- QUESTION: Do the lepton mass ratios mμ/mₑ = 206.7682830, mτ/mₑ = 3477.23 (±0.23), mτ/mμ = 16.8170 (±0.0011) (PDG 2024,
  from memory) equal ratios of invariant gaps, under one fixed rule, with no fitted constant?
- GRAMMAR (fixed now):
  - Family A, the thesis's levels. Levels (e, μ, τ) = (197, 263, 349); q ∈ {2, 3}; `T_q` on the Brandt module of the prime
    level (Sage `BrandtModule(N).hecke_matrix(q)`); cusp eigenvalues λ_a (all but the Eisenstein `q + 1`); gaps
    `g_a = q + 1 − λ_a`. Statistics: S1 min g (the spectral gap), S2 max g, S3 mean g, S4 geometric mean g, S5 Π g
    (`det(q + 1 − T_q | cusp)`), S6 min g/(q + 1). Rule: `R = (S(N_heavy)/S(N_light))^k`, k ∈ {±1/2, ±1, ±2}.
    72 rules × 3 targets = 216 comparisons.
  - Family B, the shtuka's rungs. The spectral gap of the rank-16 genus (`N16(p) − λ16(p)`, `RH.ExchangeCoupling`) and of the
    rank-24 genus (`(1 + p¹¹ − τ(p))(1 + p¹¹ + τ(p))`, the Leech mode, the smallest of the 23 gaps at p = 2; rank 32 has no
    spectrum available), at p = 2, 3. Rule: `(g24/g16)^k`, same k. 12 rules × 3 targets.
- HIT: |R/target − 1| < 1% (loose) or < 0.1% (tight).
- NULL: the same rules on every ordered pair of distinct prime levels in [101, 601] (Family A). Chance per rule and target =
  the fraction of pairs that hit; expected chance hits = their sum over the 216 comparisons. Joint chance (one rule giving
  both mμ/mₑ and mτ/mₑ) = the fraction of ordered triples of distinct primes in that range that hit both.
- HYPOTHESIS: some rule of Family A, at the thesis's triple, gives both mμ/mₑ and mτ/mₑ within 1%, with a joint chance rate
  below 1%.
- REFUTES: no rule hits both at 1%; or the hits that occur are no more than the null expects.
- NODES: (none)

## Run
- command: `sage -python compute/sage/lepton_invariant_gaps/lepton_invariant_gaps.py > compute/receipts/2026-12-14_lepton_invariant_gaps/log.txt`
- python: Sage's Python (SageMath 10.9); Brandt modules by Sage's `BrandtModule`, eigenvalues as the real roots of the
  characteristic polynomial at 80 bits, each checked to have the Eisenstein value `q + 1` on top
- repo commit: 9502b157b25fc17d29e6eb58664601e20cdc609f (script and receipt uncommitted at the run)
- wall time: 20 s; run once
