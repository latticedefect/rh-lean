# w_in_strip -- 2026-10-26

## Proposal
- QUESTION: Tom, 2026-10-26: 'w in the strip should be obvious is the connextion holds'. The Fricke involution W acts on the eta row's edge theta g = theta_S - 6 theta_a as iota: g(u) -> u^-2 g(1/u), s <-> 2 - s on the Mellin side. Split the level error E(s) = Lambda_S(s) - 6 Gamma(s) (sqrt p/2 pi)^s L(eta, s) into E+-(s) = (E(s) +- E(2-s))/2. Do E+ and E- have every zero in 0 < Re s < 2 on Re s = 1 (0 < Im s <= 40) at p = 5003 and 20021, while Lambda_S has its off-line zeros (5003: 0.534 + 7.201i, 0.557 + 8.648i, 0.560 + 9.825i, 0.470 + 10.725i)? Which pieces cancel at those zeros?
- HYPOTHESIS: Orchestrator's prediction, written before the run: if the shell picture holds, E+(s) = 2C K_{s-1}(2X) + 2(c14 + c41) cosh((s-1) log 2) K_{s-1}(4X) + ... and E-(s) = 2(c14 - c41) sinh((s-1) log 2) K_{s-1}(4X) + ..., X = 2 pi sqrt(p)/108; sinh vanishes only at s - 1 = i pi k/log 2 and K_nu(x), x > 0, vanishes only at purely imaginary nu (Polya 1926; de Bruijn 1950), so EVERY zero of E+ and of E- in 0 < Re s < 2 lies on Re s = 1, while Lambda_S has off-line zeros; the off-line zeros of the level then come only from the sum 6 Phi_target + E+ + E-. Agent's priors (proposal.md): Polya covers ONE shell and the product sinh K, not a sum of K's with different arguments; E+- line-zeroed below the turning points (2X for E+, 4X for E-) with 0.9, above them 0.5; the random-vector controls of sector_split (no window, no target) can only say whether line-zeroing of W-parity parts is generic.
- REFUTES: Agent (proposal.md): P1 all zeros of E+ and E- in 0 < Re s < 2, 0 < Im s <= 40 lie on Re s = 1 to 1e-6, at 5003 and 20021 (PASS if every zero has |Re s - 1| <= 1e-6; FAIL if any has |Re s - 1| > 1e-3, confirmed by the argument principle on a small rectangle). P2 E- = 2 Delta sinh((s-1) log 2) K_{s-1}(4X) off the line, sigma in {0.5, 0.75, 1.25, 1.5}, t < 4X, to 1e-2. P3 E+ = 2C K_{s-1}(2X), t < 2X, to 1e-3. P4 K_nu(x), x = 2X, 4X, has no zeros with Re nu != 0 in |nu| <= 40 (argument principle). P5 at each off-line zero of Lambda_S at 5003 none of Phi, E+, E- vanishes (each > 1e-3 of the largest), Phi + E+ + E- = 0. Line test E+(1+it) = Re E, E-(1+it) = i Im E to 1e-8. Control: the three random photon-free vectors at 5003, same grid. Verdict: positive if P1 passes at both levels, negative if P1 fails at either. This driver (closed forms and line test only): any item of the rule below failing at p.
- NODES: RH_CMStrip_F_sub_L_eq, RH_Mellin_inv_eq, RH_Mellin_im_eq_zero_of_inv_fixed

The full proposal, written before any computation (`proposal.md` written 2026-10-26 13:04:45; the first computation, `wis_prep.py`, ran at 13:05:27), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/w_in_strip.sage`. The NODES line is new at packaging (`proposal.md` lists none as such): `RH_CMStrip_F_sub_L_eq` is the sealed node whose three-piece form of E the run's E(s) and E(2-s) are checked against, and `RH_Mellin_inv_eq`, `RH_Mellin_im_eq_zero_of_inv_fixed` are the two Gate-A statements (iota g gives E(2-s); E+ = Re E and E- = i Im E on Re s = 1) that the line test checks numerically; no Lean was written or run.
Register: `dag/plans/2026-10-26_hints_register.md` H79, H80, H81 (and H82, new from this run); LIVE_PROOF.md section 0.4 items 8 and 9, section 0.5.

## How this receipt came to be (read first)
- The prediction tested is the **orchestrator's**, written in conversation on Tom's "w in the strip should be obvious is the connextion holds" and copied into `proposal.md` before the run; the proposal's priors, the pre-registered readings P1 - P5 and the verdict rule are the agent's. The run happened on 2026-10-26 (scratch files timestamped 13:03 to 13:29 EDT; proposal 13:04:45, first computation 13:05:27, `tables.md` 13:25:06, `confirm2.log` 13:28:37, RESULTS.md 13:29:11: 24 min from proposal to report), executed by an agent in a scratch folder outside this repository (`.../scratchpad/exp_w_in_strip/`), by hand, script by script; the agent's count is "about 30 min wall time, <= 3 processes, load 5 - 8". The model of this agent is not recorded in its files. The data (json), logs, proposal.md, tables.md and the numbers of RESULTS.md are the agent's. **At packaging the closed-form part was rerun with a new driver (`compute/sage/w_in_strip.sage`) and the agent's scripts were rerun from the regenerated node arrays, and every json compared is byte-identical to the agent's** (below).
- **Command lines.** No log records a command line; the order and the arguments are reconstructed from the scripts' headers, `ctrl_jobs.sh`, `ext_jobs.sh` and the file times, and given in `compute/sage/w_in_strip/README.md`. Two scripts, `wis_nodes.sage` and `wis_zeros.py`, were last written at 13:18:42, after the first runs that used them (nodes 13:09 - 13:11, zeros 13:14) and before the excursions: they carry the environment variables `WIS_TTOP`, `WIS_S0`, `WIS_NS`, `WIS_TMAX`, `WIS_OUT` of `ext_jobs.sh`. The copies kept are the final versions; the earlier versions are not kept, and the defaults reproduce the first runs (the packaging rerun is byte-identical at the defaults).
- **Bugs and repairs.** The agent reports none. One exploratory probe is not kept: `dbg.sage.py` (13:10:18, the preparsed copy of a script `dbg.sage` that was not saved; it compares Sage's polynomial evaluation in ball arithmetic with a manual power sum at 256 bits at the 5003 band-9 angle for four truncation degrees, printing the ball radii); its output was not saved. The agent's report says that "the ball radii that Sage reports at large alpha are pessimistic" and that all node sets were therefore recomputed at 384 bits, with midpoints agreeing to the last float64 bit (`preccheck.log`, `preccheck_ext.log`); the probe is the likely origin of that check (an inference). The radii are not rigorous bounds here (`nodes_*.log`: relative radius 1.0 from t about 24 on).
- **Rerun at packaging** (from the repository root; the agent's scripts in a work folder holding copies of them and of `fl_common.py`, `fz_common.py` from `compute/sage/front_law/`; load about 6 on 15 cores). (1) `W_OUT=<scratch> W_SAVE_NODES=1 sage compute/sage/w_in_strip.sage p [TTOP]` at p = 5003 (50.6 s), 20021 (106.3 s), 5003 with TTOP 52.6 (92.9 s), 20021 with TTOP 70.6 (306 s): the rule (6 items) prints `IDENTITIES (closed-form part) at p = <p>: hold` at all four; the eight node arrays it wrote (256 and 384 bits at the two base ranges, 256 and 384 at the two excursions) are **byte-identical** (`cmp`) to the agent's; the numbers match the agent's logs (line test 3.3e-14 / 4.0e-14 at 5003, 2.7e-13 / 1.5e-13 at 20021; closed form against mpmath 6.6e-16 ... 2.4e-15). (2) From those arrays, with the agent's unchanged scripts: `wis_zeros.py` (base, `WIS_S0=-1.99 WIS_NS=300` wide, `WIS_TMAX=51.98` and `69.98` excursions), `wis_check.py` 5003 and 20021, `wis_shell.py` 5003 and 20021, `wis_polya.py`, `wis_mech.py`, `wis_confirm.py eta_20021 20021` and `eta_5003 5003 0.04248701865994116 32.87941584259846`, `wis_prep_ctrl.py` and `ctrl_jobs.sh` (the six controls), `wis_cancel.py` 5003 and 20021 (a copy with the path of the `sector_split` zeros json changed to this worktree's copy of the same file, byte-identical to the main checkout's), `wis_pari.sage`, `wis_confirm2.py`: **every json compared is byte-identical to the agent's** and every log equal after removing the time stamps (the mpmath circle confirmation of the 5003 zero included). Not rerun: `wis_prep.py` (its output `inp_eta_<p>.npz` is the input the driver builds in memory; the control `inp_*.npz` regenerated by `wis_prep_ctrl.py` equal the agent's), `ss_control.sage` (its output `ctrl_5003.npz` is the `sector_split` receipt's file, sha256 906bbb15...), `wis_preccheck.py`, `wis_tables.py`.
- **Inputs read from outside this repository.** `fl_common.py` and `fz_common.py` of the front_law scratch folder (byte-identical to `compute/sage/front_law/`; cmp at packaging), imported from cwd; through `fl_common.load`: `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532) and `rows_20021.npz` (sha256 d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad), read-only, not copied (the scratch `inp_eta_<p>.npz` hold S, D, a as int64, all three integer-valued, and are left out of git); the control vectors `ctrl_5003.npz` of the `sector_split` scratch folder (sha256 906bbb1598701af478a0d4b2122b2ae87fe641c3624afa83d513ef5edd57c55a, the same bytes as the `sector_split` receipt's file; written by `compute/sage/sector_split/ss_control.sage 5003 NCPU 8000 3`, rng seed 20261026 + p); `wis_cancel.py` reads `compute/receipts/2026-10-26_sector_split/data/zeros_5003.json` and `zeros_20021.json` (by the main checkout's absolute path in the agent's copy). Nothing from new-physics is copied into this repository.

## Run
- commands: as above and in `compute/sage/w_in_strip/README.md`; the order by file times: `proposal.md` 13:04:45; `wis_prep.py` 13:05:27; first nodes 13:09:54 (5003), 13:11:10 (20021), 384-bit copies 13:11:01 and 13:11:31, `wis_preccheck.py` 13:11:41; `ctrl_5003.npz` regenerated 13:12:19; `wis_check.py` 13:13:47 (5003), 13:14:50 (20021); first `wis_zeros.py` 13:14:33; `wis_confirm.py` (20021) 13:15:12; control inputs 13:15:30 and `ctrl_jobs.sh` 13:15:41 - 13:16:55; `wis_polya.py` and `wis_shell.py` 13:16:56; `wis_cancel.py` 13:17:59; `wis_zeros.py` and `wis_nodes.sage` edited 13:18:42; `wis_confirm.py` (5003, with the zero) 13:19:34; excursion nodes 13:20:33 (20021, t <= 70) and 13:21:03 (5003, t <= 52); `ext_jobs.sh` 13:21:34, wide and extended zeros 13:21:40 - 13:21:57; `wis_pari.sage` 13:22:05; `wis_mech.py` 13:23:36; 384-bit excursion nodes 13:22:14 and 13:23:52, `preccheck_ext.log` 13:24:10; `wis_confirm2.py` 13:24:24 (`confirm2.log` 13:28:37); `tables.md` 13:25:06; RESULTS.md 13:29:11.
- levels: 5003 (X = 4.115, 2X = 8.23, 4X = 16.46, window N = 46) and 20021 (X = 8.232, 2X = 16.46, 4X = 32.93, N = 185); eta row; box 0 < Re s < 2 (grid 0.01 <= Re s <= 1.99, step 0.02), 0 < t <= 40 (0.02 <= t <= 39.98, step 0.02); excursions t <= 52 (5003) and t <= 70 (20021); the wide strip -2 < Re s < 4 at t <= 40 (grid -1.99 ... 3.99 by 0.02, 300 columns); controls: the three random photon-free vectors of `sector_split` at 5003 (raw and bal), box as above. Pólya check: 0.05 <= Re nu <= 40, 0 <= Im nu <= 40 for x = 2X, 4X at both levels. Off-line zeros of Lambda_S: the 39 (5003) and 40 (20021) of `sector_split`'s `zeros_<p>.json`.
- precision: node values of g+- on rotated rays u = e^{v + i alpha} in ball arithmetic (Sage CBF/RBF) at 256 bits from the integer rows, recomputed at 384 bits (midpoints agree to the last float64 bit), rounded to complex128; E+- by float64 Gauss-Legendre (20 points per panel) in v; references in mpmath (dps 35 + ...; `wis_common.mp_refs`) and the receipt's float `EdgeMellin`; the Polya check mpmath dps 25 (spot-checked at 50); zeros by cell winding on a 0.02 grid with Newton refinement, confirmed by boundary winding at step 0.002 and by small-rectangle winding; off-line zeros confirmed in mpmath.
- versions: the logs show none; at packaging SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1 (`sage -python`); that the run used these is an assumption, not a record (the packaging rerun is byte-identical with them).
- machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; shared).
- wall time: 24 min from proposal.md to RESULTS.md on the file times; "about 30 min wall time, <= 3 processes, load 5 - 8" by the agent's count.
- repo commit at packaging: de50f30 (branch exp/shell-lattice, itself cut from main 2470a33afe701cfdd5617d5ffcea6edd7e28d52e; the commit that adds this folder follows it on exp/w-in-strip). The run itself used no code of this repository except the front_law helpers (`fl_common.py`, `fz_common.py`), byte-identical to this repository's.
- log: `log.txt` (the agent's saved logs concatenated unchanged with headers; the logs it does not contain are in `data/`).
- **Repairs and departures (the agent's text and the file times):** (1) the two scripts edited at 13:18:42 (above); (2) the excursions (t <= 52, 70), the wide strip, the mpmath confirmations and the two-term model are post-registration, added after P1 failed at 5003 and labelled so in the report; (3) the proposal's P5 is at 5003 only, the agent also tabulated 20021; (4) the proposal's pass line for the line test, 1e-8, is met by 1e-13.

## What was NOT done
- Other levels (167, 1013, 10007, 50021, 100019): out of the registered scope. At 50021 g- is e^{-4X} = 1e-23 below its terms, which 256-bit nodes would handle; it was not run.
- No third-shell fit for the off-line E- zeros (about 2.0 x 4X at 5003, 1.7 x 4X at 20021). The two-term E+ model was checked at the two measured off-line E+ zeros only, not scanned.
- No lattice derivation of c14 +- c41 in the agent's run (that is the `shell_lattice` receipt); the packaging cross-check against its closed forms is in RESULTS.md ("Packaging notes").
- Controls only at 5003: no W is cached at 20021 (as in `sector_split`). A control with a fake target, to separate "window" from "target subtraction", was not designed.
- Sage's ball radii are not rigorous bounds at large rotation angles; correctness rests on the 256/384-bit agreement and the mpmath checks.
- No Lean was written or run (only read: `F_sub_L_eq`, `StripLevel.fricke`, the three Gate-A stubs). Whether Mathlib at 0df444a has Bessel K, relevant to Lean candidate (a), was not checked.
- Not rerun at packaging: `wis_prep.py`, `ss_control.sage`, `wis_preccheck.py`, `wis_tables.py`.

## Files
All files kept in git are under 2 MB (the largest, `data/shell_20021.json`, is 205 KB). **Nothing in this receipt is a `.npz`.** **Left out of git** (scratch, regenerable: the driver with `W_SAVE_NODES=1` writes the `nodes_eta_*` ones): the inputs `inp_eta_5003.npz` (183 KB), `inp_eta_20021.npz` (825 KB), `inp_ctrl<k><raw|bal>_5003.npz` (194 KB each), `ctrl_5003.npz` (771 KB), and the node arrays `nodes_eta_5003.npz` (3.5 MB), `nodes_eta_20021.npz` (2.9 MB), `nodes_eta_5003_t52.npz` (6.5 MB), `nodes_eta_20021_t70.npz` (9.2 MB), their `_p384` copies (same sizes, same shapes) and `nodes_ctrl<k><raw|bal>_5003.npz` (6.5 MB each); the agent's `*.sage.py` and `dbg.sage.py`; `ctrl_jobs.out` and `ext_jobs.out` (empty). sha256 of the left-out files (the agent's; the regenerated node arrays and `inp_ctrl*` are byte-identical to them):
```
  906bbb1598701af478a0d4b2122b2ae87fe641c3624afa83d513ef5edd57c55a  ctrl_5003.npz
  236c17858d393c5a593aca30f726c97171792e6343832291182f7a9f9cd67a2a  inp_ctrl0bal_5003.npz
  7e21a92ea0e82b0336dcb84dc3b3c6fb3db12c8214d31a50aa2dc2c39806bb0e  inp_ctrl0raw_5003.npz
  8e6037392c5de61206af7767d565161a3f97589e5ef430d84a1f6e8b4ac176dd  inp_ctrl1bal_5003.npz
  d0e7dbcb881317d0a6da11b6fd913fe2e8db5c6d73bd737d7543ad2f82e1c665  inp_ctrl1raw_5003.npz
  e36e58341c6e611a61deb62c7edeb58c913c8baa9a6293cbf90b138abeb05f2a  inp_ctrl2bal_5003.npz
  e388210a30eb5ea0882af8eeb4436c329af0fe9c88a32f8a60752be518329d9b  inp_ctrl2raw_5003.npz
  7cd2ae04b0ff91a860623c33edcc87026a7f3028e8525fee21853747e6f94a78  inp_eta_20021.npz
  9ba051fc6b94b722c220aae9bb0aa118bf485ffd22ef0d1c483bf6a54e627840  inp_eta_5003.npz
  f49d5543e8c66f1ad47e86358a4bd1bc31eb2364007cf035708765e8217853df  nodes_ctrl0bal_5003.npz
  24de4148f376a867d7bf356fde25ca71328069659964826bd1fda5f94a9b7870  nodes_ctrl0raw_5003.npz
  2ac858b32feb7922f04f8578f0247179f6c4f949fd39b71e1ceb69bf8f5e1ce4  nodes_ctrl1bal_5003.npz
  83f02280f4c9142811fb90f5f96471860e007bc3e3cc47e9f0b49ebf19d397cc  nodes_ctrl1raw_5003.npz
  6f072cb75c641a24652a1154cc2099100e53af9f3c6183f171a90bf719684999  nodes_ctrl2bal_5003.npz
  5a8ac3c0d4fddd272e1b1b0b6d5d3f3f3fa1356a800d1cb0aa74804328e832dc  nodes_ctrl2raw_5003.npz
  e666ca7b5c4bcba521dd168e0a08aef67f4dfc80d4a75e4a2340d48c75d49d1e  nodes_eta_20021.npz
  72ce2f2152bf86551fb6ec125c711e8c3d88d2c584c769e9c02a83ceb4250bb9  nodes_eta_20021_p384.npz
  9f284410f521eec426065848204eae381f1a274228f57fa0ea65d0d4018568bd  nodes_eta_20021_t70.npz
  e3622761114edc73f99bc42f1b8cb3dcd9896dd6138fb2554b0dbdd398ee3cc3  nodes_eta_20021_t70_p384.npz
  74b6ec6ea0995ce919e1ff84d17565dce7a68fef292fec07482b3fd3ea90646d  nodes_eta_5003.npz
  827bc321dfd0b4ea9942b91292d258ee65d0dd98b40379af2510d8e80422a736  nodes_eta_5003_p384.npz
  54db0783e30bd331fc6f9009db8ed710f17a82461e4a6798efb1bc34862f9afc  nodes_eta_5003_t52.npz
  c3aad783fa1087ada48379789bdcf6356642b3bdd05f58bb1c638736dab6edcc  nodes_eta_5003_t52_p384.npz
```
Written at packaging (not the agent's): `data/rerun_driver_<tag>/` (the driver's log and rule json for 5003, 20021, 5003_t52, 20021_t70), `data/cross_sigma_delta.log`, the code `compute/sage/w_in_strip.sage`, `compute/sage/w_in_strip/cross_sigma_delta.py`, `compute/sage/w_in_strip/README.md`.

In git, folder files and data/ (sha256, taken at packaging; RUN.md itself is not listed):
```
  b3107554d21910fde16464e07139c3447796ccad1085a136c9aaa88a20f93f0f  RESULTS.md
  6b7688f490336be40976251e4f57c13121ece8fd784590b4121bf07a3c5d0531  data/cancel_20021.json
  5e4934ac6df9899ffb710b1bd1b65ee10b6320150091107812825acf8f4c9371  data/cancel_20021.log
  8ecc72025e7f116734ee2545d8e6489b7fba9f4e9bd7475df22ba96db497c143  data/cancel_5003.json
  c4dd28ba70a3f955e54685d79e1ba6276a102b24f76481376a064f6d5ada3d1d  data/cancel_5003.log
  10a646c24229cf096e7f257f6ff99b2749726f7c47dcca13b2b42fd0df21aa77  data/check_20021.json
  80391be5c06b1be30bcd48a981572f356ce45dc5ddc2b0a79399393f7531a866  data/check_20021.log
  5bde23c38711345d8304819859cb004f6175d8b5d5310bfb637b20ed1f36da45  data/check_5003.json
  af39155ce48848dce19f7e013afe9f1d226e8e6e8655d4d831d3f42a9356b5d0  data/check_5003.log
  a52648f43ac58e86f256a119cb2f13d16c432cbd5ed835f9e2ceb38eda86155f  data/confirm2.log
  c63d67fcdba9959d2741026921feb57f10205f0f6b0bf589f6d9f3e907a7021e  data/confirm_eta_20021.json
  a519a4144ac68ef5551b20c2037b94f5281b182609a9f241a0b0b741edf026d1  data/confirm_eta_20021.log
  e81267ed35af3ee2cd21642540bfed10ac06e2c1d5821abb189de8ac68ae5efd  data/confirm_eta_5003.json
  8f0699b7b6af144445acfc0f88931573a60f0b24869ad08936de74c99c5b3f01  data/confirm_eta_5003.log
  45a833e5ac3e9cdc3f395df8507fd4296af2cdc37a8c9209050e60a3b65573a6  data/cross_sigma_delta.log
  61d043719aec213ad1274703136180e85f1409ea2d14c271b4f3a1abeca91d8d  data/ctrl_5003.json
  b2fee885e751644d07d3f0d25e8d7c87e586b325f3103d337884605f21791f1d  data/ctrl_5003.log
  c346a17167d85944cd3b2e920502257336cddf7c5533dab2214192091467a3e1  data/mech.json
  35ab036153d5493b04c811c5910d27a9c41f8ca44da50bb5dca0bdd2e0812558  data/mech.log
  cd3aa8329f070ccffad3eb1941746cd63643564beb0ab7ffef993cf3aac9f236  data/nodes_ctrl0bal_5003.log
  5bd10e3370622198727718955c89251880b4f1b8633e647c34b8c3455beffba6  data/nodes_ctrl0raw_5003.log
  900ae94d09691bbf08e4f18908cf1240fa453272c21ec531a2c11112c7d82f36  data/nodes_ctrl1bal_5003.log
  bd57c4a99b5d04bb4eb021f901ffac197da9e70b52d958511e6827c5c2b9c047  data/nodes_ctrl1raw_5003.log
  67474a186c9c93a1ab7842570db109f38e9139c946b108dd1af5ae607e496c54  data/nodes_ctrl2bal_5003.log
  788183e9ec154292fd631f706fea416156eabafe4fdf35aad57bf36cab253377  data/nodes_ctrl2raw_5003.log
  ddbeea3c8dde7ac74202f353eced9f8dc7883d536cc70b305abe36ae8065385c  data/nodes_eta_20021.log
  e9a670c4cbb82c597a089923387d5bfb079189806349af683351284cc81e6e5d  data/nodes_eta_20021_p384.log
  3004ea288d8f4933891d7c2757dd8366a5b4191afa2a2b015730721c632924cd  data/nodes_eta_20021_t70.log
  5b7e22470c40ec0994637144a5fbbeea7b40a0a95ba5d11cc3ab3c9be36c36eb  data/nodes_eta_20021_t70_p384.log
  86c07d0e9e63ff8fa949f5bccae36a0492f013c337fb38f69aafbbbed5bcf84e  data/nodes_eta_5003.log
  c0e3a5e0bfc27dd2a8e09a8becd9f6ad6c318e08474c8d3cb5334936492c4d2a  data/nodes_eta_5003_p384.log
  d1e4cd1a68c81285d0f3847ba7c0a7f7443e741e7828bafdb606679915685fde  data/nodes_eta_5003_t52.log
  a16e09df99f49cb9db89b23c1f5fbe93cdeb590c6f00a70d8fe3964b2a605bed  data/nodes_eta_5003_t52_p384.log
  63c5e04a3af6f9cc0e558c19d8122166a6c4eb4959c947f2149da9cc16a6b4f1  data/pari_check.log
  1d38465a9692af8d1c3793a5ba2e098932b50bff411c094075b4a71d5e625b4b  data/polya.json
  19efcbf80b49cb2a9e8f69d1493fbebfacf730013cdd58ec636f50d39e251734  data/polya.log
  bb9ee6e9295e0a3c7a4a6e79174eb0ee6d648b44f8a244d9df54f9a21f746b40  data/preccheck.log
  7cc1a060ccf1ad35d5ff18232d84952976a52c3e1388ed86c6ab300540aff70e  data/preccheck_ext.log
  6793a38d75b71207c48aff2e064342d99dcc6d50d7373a44009a300fa11e1cb1  data/rerun_driver_20021/wis_driver_20021.log
  4bf37b1f5d65ac8fe9800e4a2963c50b5437d9986321a063caf38ce82c37171e  data/rerun_driver_20021/wis_rule_20021.json
  d389d8f29d567ebe78d367d15f1c4d4b34311f3377db36025c09d8de0fc7240b  data/rerun_driver_20021_t70/wis_driver_20021.log
  a00bac8b80cd17f27227634102dc3a005dfb1fa83c190e9fa4b85b919367cca7  data/rerun_driver_20021_t70/wis_rule_20021.json
  4c4ba96cc7d99caf3c7462598e8ac95e24e6607bdf827cb497b0656b75a5363b  data/rerun_driver_5003/wis_driver_5003.log
  ef8753f2d2687b99e63935cd27a945dafa508da304f7142578385e927e15f9c0  data/rerun_driver_5003/wis_rule_5003.json
  1f1a41521ea72a20fd962d4b45bec16d1ee529720e3da200eefc94836522acad  data/rerun_driver_5003_t52/wis_driver_5003.log
  512a4b315e4fa405db7a7a4478dc0346b51a915a4c7933612d06bf9b69ce8013  data/rerun_driver_5003_t52/wis_rule_5003.json
  0284a7ad797ebde83b65936cf5eacd6a56cd95ff65369a63765b20ecda4ee25d  data/shell_20021.json
  35417bba57f82f48dcc8a17cbec4c90bce8d5d76b0aaf93f8eed2f438dfc0672  data/shell_20021.log
  c4098eebf36c668737e3d638ad5129c0379ba8bf47ebbe92dba778536be71002  data/shell_5003.json
  82612cb153281613e883e710fa361f7d6815bd124893eeac45dda2632d8532ef  data/shell_5003.log
  b7c160d22ee940e394d6ce675135f7309a016470c3ada8da6f914a9e4b5deb12  data/zeros_ctrl0bal_5003.json
  9ba29e3819df513d24f46e1e17e0d098d1c628355cfa17f3b366706f96765b8a  data/zeros_ctrl0bal_5003.log
  6a2723a139a8e00c7b2f0c58c064f2965ad83b84a436ecc1590dfe427d7a8bf7  data/zeros_ctrl0raw_5003.json
  5dda3370950f28af324a42def1d21a8f2422256e57b1fe8bfaab0667147955cc  data/zeros_ctrl0raw_5003.log
  931ccbfd91f572f980bccbbd90150b0d5edc1edb864169d42e9af03df2268852  data/zeros_ctrl1bal_5003.json
  ad86e1aad692d5e87f81fd09b3c33de370ba79d90a7bca2a6f2c5cd243cdd767  data/zeros_ctrl1bal_5003.log
  b52218e0cef412376b1de728ee438ad60347ee70c278b9e4dc5615c6c982cb4b  data/zeros_ctrl1raw_5003.json
  6996abe083a0bd89ed926de69d0428db1a4b991818a39405005a31a8f52e2684  data/zeros_ctrl1raw_5003.log
  d458160d6e44c0313df937d32f3f4bb25f7cbeaf48a8fdc81559e4a011efcd11  data/zeros_ctrl2bal_5003.json
  799dd90e7a10b775b9eb9729de75d63be7174823df1bdc39988d77e0d9cd2899  data/zeros_ctrl2bal_5003.log
  1b45280d41e1f230d746104eb83e4f890c4b6bcb0645c2339b90227d259f97a1  data/zeros_ctrl2raw_5003.json
  5697cc0fd0ea59de006c7ed58b653ee251d92b774e2130c41f537d8d34196f10  data/zeros_ctrl2raw_5003.log
  2380e6de8d1661262bf74927d01d2e739649992b07c122bb2d7288d0685c502c  data/zeros_eta_20021.json
  e62fe6952734d4799364362822bdc07ff523cf837ebe6a9b0a82b1db88ac340c  data/zeros_eta_20021.log
  b5976eb355c65d85f8ce25095816c0929e1489c45ed1fa833c6a9ddfa5c9c3f3  data/zeros_eta_20021_t70.json
  dd476f8e7ac33c593cae0018a46c335dcec8154deb8e06981de491f11dd6a480  data/zeros_eta_20021_t70.log
  87682199b66543fdfc4def3ef7f08b3bd9d8adc5e0cc93ea0f864484950d1aec  data/zeros_eta_20021_wide.json
  4d0062e80312ba21f8b0430b7a402c4b2ec2ea343ae6422e4cf844bd99d011ef  data/zeros_eta_20021_wide.log
  c51e18ea339ff54812f12008c5f3bfb575aa96c4e93f96670f6844974787765c  data/zeros_eta_5003.json
  3da1d6515ece5fbbb29f03edf2842a827e30058fb72c2895706e83c6f3f7a721  data/zeros_eta_5003.log
  49c1eb3985df47e31fcfb7180e5967049b89be3f3873943d399df1504a6aaa45  data/zeros_eta_5003_t52.json
  eccc71ea649bc5efe1e80f78c1db6343036846273030b44c641449430ccefb19  data/zeros_eta_5003_t52.log
  24fbe200efdf5760438e5d4b339d93c7290b7ce50113e9a9a3be5de66bd578a8  data/zeros_eta_5003_wide.json
  ec99005a7a57c313909a7de5264351056cd524fe5c6671d8b9146f3dc374e246  data/zeros_eta_5003_wide.log
  4921f4fe1ea5477df4cd5eb9aad7af44eb16d0f531c51ce431f0eb62cc82862f  log.txt
  5788fa0b9088ce5ff5b7eaed37e15b8a7d496517fab7fade182038c04d80831f  proposal.md
  2f4f26d6cc1c7cc1b1b3ab65c086d4bd5e7581c10e4ec77738def4d329db43f9  tables.md
```

The agent's scripts (copied unchanged into `compute/sage/w_in_strip/`, byte-identical to the scratch copies) and the code written at packaging:
```
  ab9ddf7f9ad5d30e19bdaa976774599d9851f814be5378de4c0ea0f531e0e645  compute/sage/w_in_strip/README.md
  e70d41c8d49583dc7ab4314dc4338ce63a92c6415fb3ff42aec8009d7134ce17  compute/sage/w_in_strip/cross_sigma_delta.py
  7a84388d3d7739bf0194cb31a0a1a9433e4c715b9c86f4d3fb816e4defcc869b  compute/sage/w_in_strip/ctrl_jobs.sh
  21df8929fb813004a1b54e53f3f4c0aec390260f3c2e2299e77c6fb6a3a98b6b  compute/sage/w_in_strip/ext_jobs.sh
  2c620476c4a16b8225e55e23ce5ce09be76993022771abefca77c82949b12fd2  compute/sage/w_in_strip/wis_cancel.py
  ccfc70fd1aef54b3be3d587014ea88e316a53d1e57a0f5f93cd61388e289eb0e  compute/sage/w_in_strip/wis_check.py
  b8a438e0c7188b717d7611bc0a4c8562696bfceb3e358d7835a0ab12ef0c0dc9  compute/sage/w_in_strip/wis_common.py
  467f45f109b4314eda7eee6e9439918ed65834ebb22b0a57b77832bc0ace1dda  compute/sage/w_in_strip/wis_confirm.py
  ff40d0af7fbe315080d77ad236c0e67d89e56ae2c7065c7ce13200d6dc295462  compute/sage/w_in_strip/wis_confirm2.py
  b8a53448c6b6d22f96a02673b947bdbc9c084d9e2443406cee5c125455f04838  compute/sage/w_in_strip/wis_mech.py
  c59312c2b5269900f1a835b2b412cdb28a57fe12355536475d3205a87ef67f54  compute/sage/w_in_strip/wis_nodes.sage
  1cb6a04b20bd9060eb373eac4f78d32653b7c3f2903c0dbf50e985410522d68b  compute/sage/w_in_strip/wis_pari.sage
  b55f7e61180e534d11b88f504fa6477e158b426c982cf2fd67c031edffe403d0  compute/sage/w_in_strip/wis_polya.py
  61d8a6a751088b2d40d6ec00793acb18163625ea7aa221198970cf53fe54ff26  compute/sage/w_in_strip/wis_preccheck.py
  21946b825345d715206fa55b710224368658748963ec2f89016541915b5a830d  compute/sage/w_in_strip/wis_prep.py
  3ecd5abcbb84f6480fe661b57341f039cebb848ed5ce2091fd4b30e18eaa7720  compute/sage/w_in_strip/wis_prep_ctrl.py
  a9a581651d6da6acd6c7ad98f3e68e4278b734dd9fd4dd8db2962be9505c7ef4  compute/sage/w_in_strip/wis_shell.py
  5be74ece8f965a6cb0fa807248942baa6fd7cfea7df69f671006e2ebd4047de0  compute/sage/w_in_strip/wis_tables.py
  f2491d6bc478303257b872bb6848b6c99730856b9456fb3cbefbbbdf88e8bc3d  compute/sage/w_in_strip/wis_zeros.py
  e68ade3bf20df8fadde0faca672059292ee8022955d3a06ace62f4ae07bb4645  compute/sage/w_in_strip.sage   (the driver; new at packaging)
```
