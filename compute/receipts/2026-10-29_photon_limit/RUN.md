# photon_limit -- 2026-10-29

## Proposal
- QUESTION: Tom, 2026-10-29 ("so go try it"): Route 1, positivity transport, on the photon target η₀ (L(η₀) = ζ(s)L(s, χ₋₃) = ζ_{ℚ(√−3)}). Do the Brandt level forms of the photon row form a sequence of positive forms converging to the Weil form Q_K of ζ_K on fixed spans? (1) Q_K and its normalisation against zeros; (2) the photon-row level forms; (3) convergence and positivity; (4) whether Ramanujan alone gives each step's positivity. Fallback: truncation → limit.
- HYPOTHESIS: registered in proposal.md (13:22 EDT, before any form was computed). Tom's POS: every step PD on the pole-free subspace and rel. error → < 1 %. Mine: NEG on convergence (photon row Fricke-self-dual, N₁ = 1, the log(p/108)·A0 conductor term uncancelled, rel. error growing like log p), POS on positivity for that trivial reason; Q_η₀ − Q_K PSD; Ramanujan certifies L/8 only; truncations stationary.
- REFUTES: Tom's POS is refuted by a non-PD step on v⊥ or by a non-decreasing rel. error (or one ≥ 1 %) on fixed spans. Mine is refuted by a decreasing rel. error to Q_K.
- NODES: none analysed (context: the replan "Route 1 positivity transport", commits 560c9c2 / 96760bf on main).

Files: proposal.md, RESULTS.md (VERDICT first), tables.md (`pl_tables.py`), data/ (json + logs; class-level photon rows `rows0_<p>.npz` kept in the session scratchpad only, sha256 in `data/rows0_sha256.txt`; build logs `data/rows0_<p>.log`).

## Environment
`/usr/local/bin/sage -python` (Sage 10.9: numpy, mpmath, cypari2/PARI `lfunzeros`), `sage` for `pl_rows.sage` (run from a scratch copy, so the preparsed `.sage.py` stays out of the repository), `/usr/bin/python3` for `pl_tables.py`. Scripts `compute/sage/photon_limit/`. `pl_core.py` imports `compute/sage/link5/l5core.py` and `compute/sage/positive_chase/pcore.py` unchanged (spans, arch108, Γcorr, I_X, logderiv_coeffs).
Inputs read in place (never copied): `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz` (sha256 in positive_chase's README: e12c365c…, d1d8de5c…, 6ee88cc2…).

## Commands (repository root; SC = the session scratchpad's photon_limit/)
    R=compute/receipts/2026-10-29_photon_limit
    (cd compute/sage/photon_limit && sage -python pl_target.py ../../../$R/data/target.json | tee ../../../$R/data/target.log)
    (cd compute/sage/photon_limit && sage -python pl_levels.py ../../receipts/2026-10-29_photon_limit/data/levels_5003.json 5003)        # X = 2.5, 3, 3.5, 5
    (cd compute/sage/photon_limit && PL_XS=3,3.5 nice -n 10 sage -python pl_levels.py .../levels_20021.json 20021)   # concurrent with 50021
    (cd compute/sage/photon_limit && PL_XS=3,3.5 nice -n 10 sage -python pl_levels.py .../levels_50021.json 50021)
    cp compute/sage/photon_limit/pl_rows.sage $SC/; cd $SC; for p in 1013 1571 1889; do sage pl_rows.sage $p 12000 $SC; done; for p in 3011 10007; do sage pl_rows.sage $p 40000 $SC; done
    (cd compute/sage/photon_limit && PL_ROWS=$SC PL_XS=3,3.5 sage -python pl_levels.py .../levels_class.json 1013,1571,1889,3011,10007)
    (cd compute/sage/photon_limit && sage -python pl_trunc.py ../../receipts/2026-10-29_photon_limit/data/trunc.json > .../trunc.log)
    /usr/bin/python3 compute/sage/photon_limit/pl_tables.py $R

Wall clock: 13:15 – 13:45 EDT (proposal 13:22). pl_target 9 s; pl_levels 5003 99 s, 20021 125 s, 50021 717 s, class levels 612 s; rows ≤ 3 s per level; trunc < 10 s.
The 5003 run used `pl_levels.py` as committed in 4a716ec (fixed X list). Afterwards the X list was made an environment variable and the class-level row loader was added (95cc293). The photon and control code paths are unchanged.

## Scripts (sha256 at packaging)
    90c3e3afec1818e455f3f593f6bdbeb0e8da74adcfb9e8a6bfee8a253356c155  pl_core.py
    28ff3778598c30607b2e6aca1d909781cad2c6fea36b76ef8b0e3fbe58c5dc0b  pl_levels.py
    8f34f8ab925bf82b3694015f651565d5193b90a69122c97e2272313dccf09b1b  pl_rows.sage
    969bf245a7d5aa92f605ded05373762bdda55b2c5952efc69ec7067de210208f  pl_tables.py
    56d059d1282ca9be1dcc6858ebdf0b56f622b8646a894ee2d33d34134112d59a  pl_target.py
    8f8ee1e1583ff2e32c0d625d7fef609bb5276e964482de01aff5c89158e1a083  pl_trunc.py

## Commits on exp/photon-limit (in order)
064a767 proposal · e5c9857 target + normalisation · 4a716ec 5003 level forms · 95cc293 20021, 50021, class levels, truncation · 9de4360 tables · then RESULTS / RUN, INDEX, LIVE_PROOF §8.
