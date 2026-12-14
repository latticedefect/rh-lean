# tag_pressure — 2026-12-14

Tom: "compute the pressure with tags and the chemical potentials". This follows `2026-12-14_tensor_physics`, which proved
in Lean that OpenAI's Bose density and potential are a Bose–Einstein gas (`RH.TensorPhysics`) and left the pressure with
tags uncomputed.

**Their definitions** (paper "Finite sectors and their pressure", l. 3654–3700; "The Bose measure", l. 3977–4012;
Theorem r:tagpressure, l. 5085–5100; the proof's marker accounting and Dwork step, l. 5115–5212; Lean `Pressure/Bose/*`,
`Pressure/Measure/Hyperbolic.lean`, `Pressure/Tag/Data.lean`, `Pressure/Tag/Dwork.lean`):
- **Pressure.** For a functional `Q` (geometric `H`, or a local `P` at a place), the pressure is
  `R_Q = sup limsup_N (Q(T_{N,D,k}) + b·D + c·k)/N` over sectors: `N` copies, degree totals `D`, marker degree `k`.
- **Tag inequality.** A tag-`n` mask lets the local pressure carry a marker charge `β_p/t` per marker degree while
  staying below the geometric pressure with the mask's intercepts lowered by `nβ_p`:
  `R_P(+) ≤ R_H(−) + O(t^{−1} log t)`, with `β_p = c·(p−1)/p²·log p` and `λ = c/t`.
- **Why it holds.** After the exchange, every `[S^k]` coefficient of the Dwork factor `exp(π(SX − S^pX^p))` has valuation
  `≥ k(p−1)/p²`, so `λ log F_v ≤ −k β_p/t` cancels the charge.

**The model computed.** One wire (a tap and a row at distance `T`, energy `a` per degree) carrying one Dwork tag at a
prime `p`. Every value is pinned by the rules:
- a sector is a direct sum of scalar multiples of unit wires, one per monomial;
- `H` is cold, so it counts monomials; `P` adds `λ log|c|_p` per scalar, combined by the soft-sum at width `T`.

Per copy this gives:
- geometric, no tag: `G(a) = −T log(1 − e^{−a/T})`, which is `T·potential T a` in their Lean;
- geometric with the tag's chemical potential: `G(a + μ_p)`, `μ_p = λ(p−1)/p² log p`;
- local, exact: `L_p = T log Σ_d e^{−(a d + λ v(λ_d) log p)/T}`, `λ_d = π^d c_d` the Dwork coefficients, `v` their
  valuation with `v_p(p) = 1`.

Earlier runs of the idea: none (searched `compute/INDEX.md`, `LIVE_PROOF.md` for pressure, chemical potential, Bose,
Dwork, tag). `tensor_watch` C' checked `v(λ_k) ≥ k(p−1)/p²` for `p ≤ 13`, `k ≤ 6p`.

## Proposal (written before the run)
- QUESTION:
  - (1) How sharp is the tag's slope: does `min_{k≤K} v(λ_k)/k` approach `(p−1)/p²` as `K` grows to `20p²` (`p ≤ 13`)?
  - (2) In the one-wire Bose system at a prime `p`, is the exact local pressure `L_p` below the geometric pressure with
    the tag's chemical potential, `G(a + μ_p)`, at every grid point? What effective chemical potential `μ_eff` does `L_p`
    carry against the certified `μ_p`? Is the saving `G(a) − L_p` the Bose occupation times `μ` to first order?
  - (3) At the real band primes (`q = 3`, `X = 10⁴ … 10⁸`, `m`, `A` as in `tensor_watch`), what are the chemical
    potentials per quantum (`m d_p log p` at each prime, total `mS`), the archimedean energy `(m + A) log 3`, the net
    `R = mS − (m + A) log 3`, and the Boltzmann bound `e^{1−R}` on the fraction of degree the output can carry?
- HYPOTHESIS:
  - (1) `v(λ_k) ≥ k(p−1)/p²` always, with `min v/k` falling toward `(p−1)/p²` but above it at finite `K`.
  - (2) `L_p ≤ G(a + μ_p)` everywhere, with `μ_eff ≥ μ_p`. Where every contributing degree is `< p`, `L_p` is exactly
    geometric at `μ = λ log p/(p−1)`, larger than `μ_p` by the factor `p²/(p−1)²`. The saving is
    `≈ μ·n̄`, `n̄ = 1/(e^{a/T} − 1)`.
  - (3) `R < 0` at every `X`: equal to minus the `tensor_watch` ledger loss, `−1.3 … −3.0`. So `e^{1−R} > 1` and the
    tags put no constraint on the output's powers at the true primes.
- REFUTES: (1) or (2) any `L_p > G(a + μ_p)` beyond rounding, or any `v(λ_k) < k(p−1)/p²` (either would contradict their
  Theorem r:tagpressure or `LocalData.dwork_integral`: a stop); (3) `R ≥ 0` at any `X`, which would be a prime excess at
  the true primes.
- NODES: (none)

## Run
- command: `sage compute/sage/tag_pressure/tag_pressure.sage > compute/receipts/2026-12-14_tag_pressure/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `eced656d2850e839117baee3292a408fb43a199c`
- wall time 9.9 s; peak resident memory 2.0 GB
- parameters: (1) `p ≤ 13`, `K = 20p²`; (2) `T = 1`, `a ∈ {0.1, 0.5, 1, 2}`, `λ ∈ {0.01, 0.1, 1}`,
  `p ∈ {2, 3, 5, 7, 1009, 10007}`, sums to `d ≤ 70/a + 10` at 200 bits; (3) `X = 10⁴ … 10⁸`, `q = 3`
- log: `log.txt`. Column headers containing `_sage_const_` are Sage's preparser rewriting text inside f-string braces:
  `(p-1)/p^2`, `min v/k on [K/2,K]`, `v/k at 5p^2`, `e^(1-R)`. The numbers are unaffected.
- The log's line "least slack 0.000e+00" is an initialisation artefact: the running minimum started at 0. Every one of
  the 72 slacks is positive, the smallest `2.88e−10`.
