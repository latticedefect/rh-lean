# horn_dissolve -- RUN (2026-11-03)

## Proposal
- QUESTION: Tom ("sonnet for each of them ... this will work in lean ... trust me"; the horn attack, step 2): as the (2,3,n) cone point opens into the PSL2(Z) cusp (n -> infinity), do the Laplace eigenvalues of the compact orbifolds Delta(2,3,n)\H dissolve into PSL2(Z)'s continuous spectrum and resonances: does the remainder N_n(R) - N_disc^inf(R) converge to the Gamma part plus the zeta part (1/pi) Re zeta'/zeta(1+2ir) of the scattering winding, and where do the zeta features (r near gamma/2) show up?
- HYPOTHESIS: registered in `proposal.md` (written 2026-11-03 12:06:13 EST by file time, before any computation; the header line of that file says "12:10", a typo) with numeric criteria V1-V4 (validation) and C1-C4 (scored), E1-E4 exploratory.
- NODES: none.

## Run
Interpreter: `/usr/local/bin/sage -python` (Sage 10.9; numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1), float64; `/usr/bin/python3 -I` for the stdlib scripts (`cmp_V1.py`, `merge_hej.py`). Machine: Apple M5 Pro (arm64), 15 cores, up to 14 jobs in parallel. Repo commit at the run: 110caf90f15ef9e6ebba5c1897e9dded863fe7ff (working tree dirty by other work; nothing of this receipt committed).
Code (all in `compute/sage/horn_dissolve/`, written for this receipt, read by the author end to end): `tri_solver.py` (MPS for the (pi/n, pi/2, pi/3) triangle: polar expansion about one vertex, conformal-variable radial ODE, Betcke-Trefethen subspace-angle `sigma`), `run_ladder.py`, `cmp_V1.py`, `hejhal.py` (PSL2(Z) Maass forms), `merge_hej.py`, `smooth.py` (closed forms E_m, K_n, mpmath phi'/phi, psi, zeta'/zeta), `analyze.py`; `smoke/` = scratch tests run during development (results not used).

## Commands (repository root; R=compute/receipts/2026-11-03_horn_dissolve, S=compute/sage/horn_dissolve)
    # V1: n = 7, 12 from the three vertices, r <= 12                       (12:14-12:18, 94 s wall)
    xargs -L1 -P 6 sage -python $S/run_ladder.py < $R/data/jobs_V1.txt ;  python3 -I $S/cmp_V1.py $R 7,12 12 > $R/data/V1.txt
    # main ladder, vertex A (the cone point), r <= 30, kmin 7, step 0.004      (12:20-12:37; 133-985 s per n)
    xargs -L1 -P 14 sage -python $S/run_ladder.py < $R/data/jobs_main.txt        # n = 7,8,9,10,12,16,24,32,48,64,96,128,192,256
    # tail, r in [21, 30], kmin 12, kextra 30, mb_fac 4, vertex A             (12:44-12:57; 138-743 s per n)
    xargs -L1 -P 8 sage -python $S/run_ladder.py < $R/data/jobs_tail.txt
    # PSL2(Z): Hejhal, 3 parameter sets (Y, M0) = (0.8,16), (0.6,20), (0.7,18) x 3 slices of r in [8, 31.5], step 0.01      (12:49-13:08)
    xargs -L1 -P 9 sage -python $S/hejhal.py < $R/data/jobs_hej.txt ;  python3 -I $S/merge_hej.py $R
    sage -python $S/smooth.py $R                                     # data/smooth_tables.npz; prints the cont_density_split check
    sage -python $S/analyze.py $R > $R/tables.md                    # also criteria.json, eigenvalues.json, maass_psl2z.json

## Deviations from the proposal (all disclosed)
1. Rmax = 30 was run for the whole ladder (the proposal allowed it "if time permits, not for the verdict"); the verdict uses R <= 24 as registered; R <= 30 columns are reported alongside.
2. n = 512 and 1024 were not run (registered as optional); the registered C3 count "5 of the 7 values computed" is therefore evaluated over the 5 values {64, 96, 128, 192, 256} computed (5 of 5).
3. First main pass (kmin = 7, kextra = 12, acceptance sigma < 1e-6) lost 4-5 eigenvalues in r in (28, 30] for n >= 24 (their refined sigma was 1e-6 to 1e-5: truncation error at large r; seen as S_n(30) ~ -5 in an ad hoc check, before any criterion was computed). Repaired as follows: the tail run (kmin 12, kextra 30, mb_fac 4, 4 x more modes/points) for r in [21, 30], accepted at sigma < 1e-6 as everywhere; the final lists use the main run for r < 21 and the tail run for r >= 21. V4 is then the overlap check on [21, 24] where both runs accept (max |diff| 2.5e-9; all counts equal). The originally planned V4 (n = 7, 24, 256 recomputed whole) was started and killed after a few minutes without reading any output; the overlap check replaced it.
4. V3: the recalled value 20.1055 for the 11th Maass eigenvalue is wrong (the Hejhal consensus of three parameter sets is 20.106695, found by all three); the other ten recalled values agree to <= 5e-5. The registered "2e-4 on all of the recalled list" therefore fails for that one number, and I treat the recalled number, not the computation, as wrong: r_1 agrees with 9.53369526135 to 4e-11, the three Hejhal parameter sets agree, the PSL2(Z) smooth-law check passes (|S_inf| <= 2.31), and the main (Neumann/Dirichlet) data reproduce the Maass values to O(r^2/n^2) (E2b).
5. The first Hejhal job list had a quoting bug (garbled arguments); those jobs crashed at once, and the list was rewritten; no result from them exists. A 9-slice probe (Y = 0.8, M0 = 16, r in [8, 22], `data/hej_probe.json`) was run first to see the parity labels and the spurious sigma minima; the final list keeps an eigenvalue only if all three parameter sets find it (107 minima found by only one or two of the three sets rejected: 69 even, 38 odd).
6. Parity labels (finding, not deviation): in the sine ("odd", Dirichlet) sector the first Maass eigenvalue is 9.5337; my pre-run memory had it even. The convention is the one that makes sin <-> Dirichlet on the triangle (verified by hand: u = 0 on x = 0, x = 1/2, |z| = 1).
7. The V1 comparison uses the zoom lattice's resolution (final width 8e-11); exact equality of some values reflects that lattice.

## Timing / sizes
Wall clock 12:06 (proposal) to 13:22 (tables); about 75 minutes. Receipt folder < 1 MB; all files to be committed.
