# ward_identity -- 2026-10-26

## Proposal
- QUESTION: Are the three photon-line subtractions one identity of Dirichlet series (hints register C2 / H22 / H23; LIVE_PROOF 0.4 item 2, 7.5, 7.9): (a) Ward centering on the Brandt tower (PhotonWardCentering: the photon eigenvalue subtracted at T_1), (b) the Grassmann counterterm R_P(s) = prod_{l<=P}(1 - l^-s) exp(li(P^{1-s})) (WardGrassmann), (c) the photon renormalisation of the levels (PhotonRenorm, E = heckePoly 0 2 * heckePoly 1 3), checked exactly at p = 167, 1013, 5003 on the Brandt photon line Euler factor by Euler factor, on a cusp eigenform as control, on the CM(-108) row, and the Grassmann counterterm symbolically and to 60 digits?
- HYPOTHESIS: The record's: the local factors of (a), (b), (c) agree prime by prime for every l not dividing 6p, up to the counterterm's archimedean piece, so 'three coats' is an identity and the mass shift mu = -3 is its local form. Expected from reading before the run: the photon line is zeta(s)zeta(s-1)(1 - p^{1-s}) (not times E); Ward centering is additive and kills the whole photon line (C(1) = 0, not an Euler product); the pole at s = 1 is cancelled on the Brandt line by the level factor; the only exact link is (I) 1 - P^{1-s} = -(s-1) d/ds K_{log P}(s).
- REFUTES: A prime l not dividing 6p where the three local factors differ in exact arithmetic, or agreement only after a non-multiplicative correction. Identity (I) is refuted by any mismatch beyond 1e-40 at the listed s (it is a tautology of the definitions once d/ds K is computed, to be said plainly).
- NODES: (none)

The full proposal, written before any run (2026-10-26 08:09 EDT), is `proposal.md` in this folder; the block above is its condensation, also at the top of `compute/sage/ward_identity.sage`.
Register: dag/plans/2026-10-26_hints_register.md C2 and H22, H23 (with H21, H27, H30); LIVE_PROOF.md section 0.4 item 2, section 7.5 (first bullet of "What fits together already") and section 7.9 ("Photon line = principal row = Eisenstein").

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 08:09 to 08:25, about 75 min by the agent's own count including writing), executed by an Opus agent in a scratch folder
  outside this repository (`.../scratchpad/exp_ward_identity/`), by hand, script by script. It was **packaged here without rerunning anything**: the data files,
  logs, proposal.md and RESULTS.md are the agent's, copied as they were (RESULTS.md verbatim; log.txt is the eight saved logs concatenated with headers).
- **The command lines in log.txt headers and below are reconstructed**, not recorded: from each script's `Usage:` line and the `p` / `NMAX` keys in the json outputs (partA: `p NMAX` = 167 10000, 1013 2000, 5003 2000; partB: `p`; partD: none; partE: `5003`).
  The logs themselves carry no command line, no timings of the whole job and no version (the saved logs end with a line `exit 0` added by the agent). The order of the headers in log.txt is the order of the output files' timestamps (08:14 to 08:23), except that partB at 5003 (414 s) overlapped the others.
- The four scripts are copied **unchanged** into `compute/sage/ward_identity/` (byte-identical to the scratch copies, sha256 below). The `.sage.py` files Sage wrote beside them in scratch are not copied. `partE.sage` still carries the header comment of `partB.sage` (it is a copy of it, cut down to the CM row); left as written.
  `compute/sage/ward_identity.sage` is a driver written at packaging time; **it has been read and its preparsed form syntax-checked in the scratchpad, and never executed**. Its verdict rule was evaluated at packaging on the committed json files (read only, no new measurement) and returns `negative`.
- **The scripts read the Brandt level caches `level_167.npz`, `level_1013.npz`, `level_5003.npz` from a hard-coded scratch path** (`HG = '.../scratchpad/exp_hecke_generator/'` in partA, partB, partE), the caches built for the hecke_generator run. Those `.npz` files are not in git
  (see `compute/receipts/2026-10-26_hecke_generator/RUN.md`: `.gitignore` ignores `compute/receipts/**/*.npz`; their sha256 are listed there). A rerun regenerates them with `compute/sage/hecke_generator/build_level.sage` (the driver's `build` stage does so in a temporary copy and rewrites the `HG` line there).
- At 167 and 1013 partA also uses Sage's `BrandtModule(p).brandt_series(NMAX+1)` and checks it against the stored B_q and W (True at both); at 5003 it recurses from the stored B_q (q <= 43), so only 43-smooth n are tested and the p-factor (n >= 5003) is not reached.

## Run
- commands (reconstructed, cwd = the scratch folder; the caches read from the hecke_generator scratch folder):
  1. `sage partA.sage 167 10000` (13 s), `sage partA.sage 1013 2000` (59 s), `sage partA.sage 5003 2000` (149 s) -> partA_<p>.json
  2. `sage partB.sage 167` (0.5 s), `... 1013` (28 s), `... 5003` (414 s) -> partB_<p>.json
  3. `sage partD.sage` (31 s) -> partD.json
  4. `sage partE.sage 5003` (47 s) -> partE_5003.json
- levels: p = 167 (H = 15), 1013 (H = 85), 5003 (H = 418); B_q for primes q <= 47 (167, 1013) and q <= 43 (5003), exact integers; W, u, CM(-108) cells as in the hecke_generator caches.
- control eigenforms (partB): 167 the golden pair (x^2 + x - 1, W f = -f); 1013 a degree-36 eigenform (W f = -f); 5003 the cubic x^3 + x^2 - 2x - 1 (W f = +f); all Eichler-orthogonal to the all-ones vector.
- precision: parts A, B, E exact integers / exact number fields (Sage); part D symbolic Sage plus mpmath at 60 digits (worst relative error of identity (I) 7.61e-60 over three levels and six s values).
- versions: **the logs show none**. The agent's RESULTS.md and proposal name Sage 10.9. At packaging the machine has SageMath 10.9 (2026-05-04); that this is the version the run used is an assumption, not a record.
- machine: Apple M-series, macOS (Darwin 25.5.0, arm64), the same machine as packaging.
- wall time: about 75 min in total by the agent's RESULTS.md (compute 13 s + 59 s + 149 s + 0.5 s + 28 s + 414 s + 31 s + 47 s by the logs, partly in parallel; the rest is writing).
- repo commit at packaging: 4ca856da6abf3f1ba6cab00e91ff3443372e917e (main, the base of branch exp/ward-identity; the commit that adds this folder follows it). The run itself used no code of this repository except through the hecke_generator caches.
- log: log.txt

## Files
All files are under 2 MB. Nothing is left out of git.
- RESULTS.md (verdict, then the agent's RESULTS.md verbatim), proposal.md, log.txt.
- data: partA_167.json, partA_1013.json, partA_5003.json, partB_167.json, partB_1013.json, partB_5003.json, partD.json, partE_5003.json.
- identity.lean.txt: statements (W0 to W4 and the identity) as Lean text, **uncompiled**, a candidate for a future unit; the first two lines are the packaging header.
- code: compute/sage/ward_identity.sage (driver) and compute/sage/ward_identity/part{A,B,D,E}.sage.

sha256 (`shasum -a 256`, taken at packaging):

```
  8fea056401d19d18ea71095829f9a09beabfdd151e8f2fc610ad66df3978129b  partA_1013.json
  db8b76e4c6ce822bdaf5e3f6507e7a8b51e5db3c422c5a1b42a6719b54b17c88  partA_167.json
  00eb9a9a4b4fe1b9ba7ce6d0b837d2803c0a985e71e9b0cf0da8be9681b30142  partA_5003.json
  202804eb12d5d6751f10b230d9e9dd5aee2e6c2fa1a4b5f289eb25617faba768  partB_1013.json
  823b11423b15bb27c24fd040286d770c0ef6698f78020546f3984074f68dd260  partB_167.json
  496a6eb2d9d5359da8d52d7930428f671c80ffe80ed042cc05815f85424e60c2  partB_5003.json
  3aa35ade5d62430fc2a99ee102f8d41c16e0d6113230fcacedccb0203fbf2da1  partD.json
  a5aad3af35a37b5994e00639252c84510ec2bc6e2eb417418058667ade8b34f9  partE_5003.json
  c070c97bab09cd77836bda6c95a1cc5aa9febcd99c58d9e773314d3bc7304d53  proposal.md
  ab43b00f44324447336dbeaffdfe1d54f8a5b251226b8476a6cba73ff8ff0b04  identity.lean.txt
```

The agent's scripts, compute/sage/ward_identity/ (byte-identical to the scratch copies):
```
8677e701e029aa4a0285b98a2610b7a8adbf7b0a9418d83480daebfa22b5e676  partA.sage
9953ba9f30844772cfceebbd03e3b5775fd6495f20547a44841698c0100c5b73  partB.sage
fffe685560e4038a6d47fe52bca9b1943ba566d970a63b75828b5a29100673c0  partD.sage
df2d88a1f94b201552cc7ec1a9161e9a07b5262fd8458ae5b4f4428addaedb1c  partE.sage
```
