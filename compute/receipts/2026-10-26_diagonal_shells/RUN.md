# diagonal_shells -- 2026-10-26

## Proposal
- QUESTION: Tom, 2026-10-26: 'is 5 at where they swap?', then 'run it'. The edge g = theta_S - 6 theta_eta = u^-1 sum_{j,m} c_jm e^{-X(ju + m/u)}, X = 2 pi sqrt(p)/108, is swapped by iota: u -> 1/u, (j,m) <-> (m,j); the iota-fixed shells are the diagonal j = m. Is the diagonal empty beyond (1,1) (shell_lattice found c_44 = c_99 = 0 and did not explain them)? Which c_jm vanish exactly and why; where does 5 sit (never a shell index; 25 only in (1,25)/(25,1); is c_{1,25} nonzero); the pattern of exact zeros for jm <= 100.
- HYPOTHESIS: Orchestrator, 2026-10-26, before the run (conversation, copied into proposal.md): c_jj = 0 for every j > 1, so the iota-fixed part of the edge is the single leading shell (1,1) and everything else is swapped pairs. Agent's priors (proposal.md): the conjecture is expected to FAIL (shell_lattice's T4 at 5003 lists c_77, c_13,13, c_19,19, c_25,25 nonzero); derived before the run (M1): (S) c_{l^2 j, m} = c_{j, l^2 m} and (G) c_{l^2 j, l^2 m} = sigma_{l^2}(c_jm) for a prime l inert in Q(omega), l not dividing 108p, so c_25,25 = sigma_25(c_11) = 4 sqrt(p/108) cos(25 pi b/27) is never 0 and c_{1,25} = c_{25,1} = sigma_5(c_11) != 0; candidate zero rule read off T4 at 5003 only, to be fixed on 167, 1013, 5003 and frozen before the other levels are read.
- REFUTES: Agent (proposal.md): P1 c_jj exact for every diagonal value j <= 100 of a primitive disc -108 form at all levels (PASS if c_jj = 0 for all j > 1 at every level; FAIL if any c_jj != 0, with a closed form where one is found). P2 a derivation of the vanishing from the formula: which factor kills the zeros, stated as an identity and checked exactly (PASS if checked at all levels; otherwise open). P3 the full table of exact zeros, jm <= 100 and the j, m <= 100 square, a rule conjectured from 167, 1013, 5003 and tested on the other levels (PASS if the frozen rule predicts the zero set exactly at every other level). P4 5 is never a shell index; (1,25)/(25,1) present or absent; identities S and G exact at every level. P5 one nonzero c_jm beyond (1,1), (1,4), (4,1), namely c_17 and c_71, against a fit-free reading of the measured edge at the shell's own saddle (PASS if the reading equals the lattice reading to the float floor). This driver (exact part): any item of the rule below failing at p.
- NODES: RH_CMStrip_F_sub_L_eq, RH_Mellin_inv_eq

The full proposal, written before any computation (`proposal.md` written 2026-10-26 13:24:55; the first computation, the copy of `sl_build.sage` at 13:25:06 and `run_levels.sh` at 13:25:25, followed), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/diagonal_shells.sage`. The NODES line is new at packaging (`proposal.md` lists none): `RH_CMStrip_F_sub_L_eq` is the sealed node whose three-piece form of E is the Mellin transform of the edge g that P5 reads (as in `shell_lattice`), and `RH_Mellin_inv_eq` is the Gate-A statement of iota: g(u) -> u^-2 g(1/u) that defines the swap (j,m) <-> (m,j); no Lean was written or run.
Register: `dag/plans/2026-10-26_hints_register.md` H79, H81, H82 (a line each) and H83 (new, from this run); LIVE_PROOF.md section 0.4 items 8 and 9, section 0.5.

## How this receipt came to be (read first)
- The conjecture tested is the **orchestrator's**, written in conversation and copied into `proposal.md` before the run ("The conjecture (from the brief, written before the run)"); the identities S and G (derived before computing, M1), the candidate zero rule, the pre-registered readings P1 - P5 and the verdict rules are the agent's. Tom's two messages are quoted at the top of `proposal.md`: "is 5 at where they swap?" and "run it". The run happened on 2026-10-26 (scratch files timestamped 13:24 to 13:37 EDT: proposal 13:24:55, `sl_build.sage` copied 13:25:06, `run_levels.sh` 13:25:25, the 19 builds 13:25:31 - 13:26:28, `rule_frozen.md` 13:30:06, `tables.md` 13:34:53, RESULTS.md 13:37:18: 12 min from proposal to report), executed by an agent in a scratch folder outside this repository (`.../scratchpad/exp_diagonal_shells/`), by hand, script by script; the agent's count is "about 2 min of CPU at most 2 Sage workers (load 6.5 - 7 on 15 cores)" and "wall time about 70 min, most of it reading and writing" (on the file times, 12 min from proposal to report; the builds' `time -p` user times add to 96 s). The model of this agent is not recorded in its files. The data (json), logs, proposal.md, rule_frozen.md, tables.md and the numbers of RESULTS.md are the agent's. **At packaging the exact part was rerun with a new driver (`compute/sage/diagonal_shells.sage`) at all 19 levels and the agent's scripts were rerun from the regenerated tables, and every json and log compared is byte-identical to the agent's** (below).
- **Command lines.** `run_levels.sh` records the 19 level builds (`/usr/bin/time -p sage sl_build.sage p 100`, two at a time; the `real/user/sys` lines are at the end of each `sl_build_<p>.log`). The rest are reconstructed from each script's header and the file times: `sage ds_phaseA.sage`, `sage ds_mech.sage 5003`, `sage ds_phaseB.sage`, `sage ds_mcols.sage 5003 1000`, `sage -python ds_p5.py`, `sage ds_swapratio.sage`, `sage ds_diagclosed.sage`, `sage ds_tables.sage`; given in `compute/sage/diagonal_shells/README.md`. No log records a version; at packaging SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, mpmath 1.4.1 (`sage -python`); that the run used these is an assumption, not a record (the packaging rerun is byte-identical with them).
- **The scripts are `shell_lattice`'s, unchanged.** `sl_build.sage` is byte-identical to `compute/sage/shell_lattice/sl_build.sage` (sha256 6f0dbd00...); every new script reuses its enumerator `enum2` verbatim. The new tables agree exactly with `shell_lattice`'s `sl_<p>.json` on their overlap (167 with j, m <= 100; 1013, 5003, 20021 with j, m <= their old JM): the agent's statement, not rechecked here beyond the byte-identity of the regenerated tables with the agent's.
- **Script repairs, as the agent reports them and as the file times show (labelled). The earlier logs were overwritten and are NOT kept; only the final logs exist.** (1) `ds_phaseA.sage`: the first run (`phaseA.log` born 13:27:05, `phaseA.json` born 13:27:10) crashed in the JSON dump; the serialiser `sage_to_py` was added (script 13:27:44) and the script rerun (13:27:49); nothing else changed; the output of the crashed run is not kept. (2) `ds_phaseB.sage`: the first run (`phaseB.log` born 13:30:41, i.e. after the freeze at 13:30:06) tested the mechanism with "Q_0 = Q_1 = Q_2 and Q_0 != 0", too strong because 22 zeros (the row j = 27 with 9 not dividing m) have Q_0 = 0; the test was split into "Q_0 = Q_1 = Q_2 at every zero" plus the list of zeros where the photon row also vanishes (script 13:31:11) and rerun (13:31:24); the first run did not reach the json dump (`phaseB.json` born 13:31:24) and its output is not kept. The packaged scripts are the repaired versions; the final logs in `data/` and `log.txt` are the reruns.
- **The freeze.** `rule_frozen.md` was written at 13:30:06 "after only 167, 1013, 5003 had been read, before any other level is analysed". The tables of the other 16 levels existed from 13:25:49 on (built by `run_levels.sh`), but the only scripts run before the freeze were `ds_phaseA.sage` (three levels) and `ds_mech.sage` (5003); the first analysis of the 16 is `ds_phaseB.sage` at 13:30:41. That the 16 tables were not looked at before is the agent's statement, consistent with the file times.
- **Rerun at packaging** (from the repository root, `DS_OUT` in scratch, load about 3.5 on 15 cores, 4 - 9 s per level): the driver `compute/sage/diagonal_shells.sage p 100` at **167, 1013, 5003 (as asked) and at the other 16 levels**: `sl_<p>.json` **byte-identical** to the agent's at all 19 (`cmp`; sha256 in `data/rerun_packaging.txt`), logs equal after removing the time stamps and the added rule lines, and the rule (12 items) prints `IDENTITIES (exact part) at p = <p>, JM = 100: hold` at all 19 (`data/rerun_driver_<p>/sl_build_<p>.log`, `ds_rule_<p>.json`). The rule lines: the split reproduces Sage's theta series of the 9 L_ab to n = 60; the CM part is 6 theta_eta; j is integral; c_11 = 4cos(pi b/27) exactly; the diagonal is nonzero exactly at the 14 values and zero at the 13 others, and the pre-registered conjecture is REFUTED (13 values j > 1 with c_jj != 0); c_jj = lambda(j) sigma_j(c_11) with the fitted lambda, multiplicative on 91, = 2 a_eta(l) = -2 / +4 at the primes by the cubic character of 2; the frozen zero rule on the 729 cells (194 zeros); no nonzero entry with 5 || j or 5 || m and 5 not in V; S and G on the cells (1,1), (1,4), (4,1), (4,4); c_{1,25} = c_{25,1} = sigma_5(c_11) != 0 and c_{25,25} = sigma_25(c_11) != 0; c_{1,m} != 0 and rho(1,m) the fitted rational = the product of local factors for 18 values of m. The agent's scripts `ds_phaseA`, `ds_mech` (5003), `ds_phaseB`, `ds_mcols` (5003, 1000), `ds_p5` (a copy with two paths changed, reading the two new-physics rows read-only), `ds_swapratio`, `ds_diagclosed`, `ds_tables` were run in a work folder on those tables: **every json, every log and `tables.md` byte-identical to the agent's.** Not rerun: `run_levels.sh` (the driver does its step).
- **Inputs read from outside this repository.** `ds_p5.py` only: `fl_common.py` of the front_law scratch folder (byte-identical to `compute/sage/front_law/fl_common.py`; cmp at packaging), imported by absolute path; through `fl_common.load`: `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532) and `rows_20021.npz` (sha256 d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad), read-only, not copied. The lattice part reads nothing outside the repository (it rebuilds the Brandt modules from `BrandtModule(p)`). Nothing from new-physics is copied into this repository.

## Run
- commands: as above and in `compute/sage/diagonal_shells/README.md`; the order by file times: `proposal.md` 13:24:55; `sl_build.sage` 13:25:06; `run_levels.sh` 13:25:25 (the 19 builds, `sl_167.json` 13:25:31 ... `sl_1889.json` 13:26:28); `ds_phaseA.sage` first run 13:27:05, repaired 13:27:44, final 13:27:49; `ds_mech.sage` 13:29:08 (`mech_5003.json` 13:29:17); `rule_frozen.md` 13:30:06; `ds_phaseB.sage` first run 13:30:41, repaired 13:31:11, final 13:31:24; `ds_lib.sage`, `ds_mcols.sage` 13:32:05 (`mcols_5003.log` 13:32:10); `ds_p5.py` 13:33:14 (`p5.json` 13:33:29); `ds_swapratio.sage` 13:34:00 (log 13:34:05); `ds_tables.sage` 13:34:47 (`tables.md` 13:34:53); `ds_diagclosed.sage` 13:35:15 (log 13:35:20; the closed form of the diagonal, found after the run); RESULTS.md 13:37:18.
- levels (19): 167, 1013, 5003, 20021 and the smallest prime above 1013 in each of the 15 other classes of p = 2 mod 3 mod 108: 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889; the 18 classes mod 108 are all covered (20021 is in the class of 1013). JM = 100 at every level (j, m <= 100); the square of values is V x V with V the 27 values <= 100 of the three disc -108 forms {x^2 + 27y^2, 4x^2 +- 2xy + 7y^2}. The column law beyond 100 is checked at **5003 only** (m <= 1000, j in {1, 7, 13, 19, 25} and the row j = 27); P5 (c_17, c_71 against the measured edge) at 5003 and 20021.
- precision: the lattice part and everything after it is exact (rationals, elements of Q(zeta_54); Sage `BrandtModule`, `multiply_by_conjugate`, `theta_series_vector`, n <= 60); the enumeration box is bounded by float64 square roots with the boundary fix; the comparison with the measured edge (P5) is float64 on the cached rows (`fl_common.g_edge`).
- versions: see above. machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; shared).
- wall time: 12 min from proposal.md to RESULTS.md on the file times; "about 2 min of CPU on at most 2 workers" by the agent's count.
- repo commit at packaging: 6c9b18e (branch exp/w-in-strip, itself on exp/shell-lattice de50f30 and main 2470a33; the commit that adds this folder follows it on exp/diagonal-shells). The run itself used no code of this repository except `fl_common.py` (P5), byte-identical to this repository's.
- log: `log.txt` (the agent's saved logs concatenated unchanged with headers, including the 19 `sl_build_<p>.log`); the same files are in `data/`.

## What was NOT done
- **The 2- and 3-adic zero rules are not derived.** Columns with v_2(m) >= 4 or v_3(m) >= 4 vanish, the row j = 27 is eta-zero for all m <= 1000, "both even" and "both divisible by 9": read off, with only a class-number-one heuristic (even vectors of a disc -108 form are 2 x the disc -27 order, class number 1; 9-divisible ones are 3 x the disc -12 order, class number 1) that does not say why one side is not enough. Deriving them needs the local Weil-representation computation at 2 and 3, which did not fit in the agent's hour.
- **lambda(j) in c_jj = lambda(j) sigma_j(c_11) is matched to 14 values, not derived** (rational, level-independent, = 2 a_eta(l) at the primes l = 1 mod 3; lambda(25) = 1, lambda(91) = 4, lambda(49) = 0).
- The column law was tested beyond 100 only at 5003 (j <= 27, m <= 1000); by I5 of shell_lattice it holds at every level, but that was not checked beyond 100.
- **P5 checks one swapped pair (c_17, c_71) at two levels.**
- The photon row appears only as a by-product, 3 Q_0 (the 172 + 22 split of the 194 zeros). **No D row** (the Fricke dual) was computed.
- The swap ratio was found post hoc (after P5); its rationality is checked at 19 levels for 161 of 213 pairs, the other 52 (with 9 | j or 9 | m, as listed) are irrational and level-dependent and were not analysed further.
- **No Lean was written or run.** The `decide` certificate for 5 in RESULTS.md is the agent's text, not compiled.
- The pair-sum identity Q_1 = Q_2 is checked exactly at 19 levels (it is an identity in the agent's table, not a derivation from the lattice: why Q_1 = Q_2 is not derived here).
- Not rerun at packaging: `run_levels.sh` itself.

## Files
All files kept in git are under 2 MB (the largest, `data/sl_<p>.json`, is 115 KB). **Nothing in this receipt is a `.npz`.** The agent's `*.sage.py` (preparsed copies) and the stray sage files are not kept. Written at packaging (not the agent's): `data/rerun_driver_<p>/` (19: the driver's log and rule json), `data/rerun_packaging.txt`, the code `compute/sage/diagonal_shells.sage` and `compute/sage/diagonal_shells/README.md`; `RESULTS.md` is the packager's summary with the agent's report copied unchanged after it.

In git, folder files and data/ (sha256, taken at packaging; RUN.md itself is not listed):
```
  5915343282372f54686eceefe589ec024f111ca11bd8acb341e7543f8bc356eb  RESULTS.md
  70438cee7caf2396ee3816c0298f32a951b9871bf6db42b271b913e98860c082  data/diagclosed.json
  6758b58a47dc1bc308cdec4b03ff36865be77f5765b0d8caca7a4215da89e438  data/diagclosed.log
  eed041ec494ed2d5a4145b997093056df0f9e0b3a79e1526d3fcd4ecc444a1ca  data/mcols_5003.json
  936bdf3ae432ea0d54645e4352a62183420341ed98ab07b6add01b85f15254be  data/mcols_5003.log
  4a6b35af92fc614e1cc6031daa250be01483ab8cd436b1e201cbe57caee2ae94  data/mech_5003.json
  c50ac0d0cb24b704fb6dde0bf91d017576f9faaa258cd8e696dab5e8d655a720  data/mech_5003.log
  f74fb2751b18ef7970428bc2c6e737bfa4a907cb12f6527b59bc53f60b7690ae  data/p5.json
  452953f5a7b93bc08e329bb2f816f76ade01dcb002237e3db7d5f466354effa6  data/p5.log
  1467ea050f88d94d0b31c690a4c3f364fa2722abbde6d73a00e3f54f944b6946  data/phaseA.json
  ab0f36edaaa76bdc0af5940fe8b174e493e1d89c876c26544ea35b4089716726  data/phaseA.log
  f8e99533f3ea9770fb0ebe63482667ecc1f219f9a5942a15825b70058e2e7e92  data/phaseB.json
  d2203d96cd18104c3d7d22ff25170343da00feb23d10313684fd690a2c8e1930  data/phaseB.log
  379c7959d278428bce227ce7bd60f62077c2c202e39cf0ce0f497e2214c7a823  data/rerun_driver_1013/ds_rule_1013.json
  0a32f90855132779c4c18bb1161d5005e5a105f50a615f56dd8ff2deb99a60ed  data/rerun_driver_1013/sl_build_1013.log
  4e9342c89a21de42ab19cff971602adfee7119123b6f38d2cf2ddd4c7f51fcd2  data/rerun_driver_1019/ds_rule_1019.json
  fe368bac15380c72048c6ac31b2bc21f8f0fa2d8d1b63d9e3d3f4f96493eadee  data/rerun_driver_1019/sl_build_1019.log
  cd245cb83b423e4652f2312cef6d4e1d44fa9d30d32c1852d6e9ec8814265682  data/rerun_driver_1049/ds_rule_1049.json
  4b4fba6198e026407c7b58d8e450c3ac7a387c57d775634811c132dbf0bf315e  data/rerun_driver_1049/sl_build_1049.log
  25bbeed67a58c81ed6edc56c92f2b47a438ad7f7bc3f954649a7224b4619214c  data/rerun_driver_1061/ds_rule_1061.json
  fc9482925f718d2b09e8a49266e549081757a4a525ea085f13af7b6de1c2837f  data/rerun_driver_1061/sl_build_1061.log
  e8dd3075a46737a3505b6cb4492f63050096f4854ac10ac99a611456705b57b9  data/rerun_driver_1091/ds_rule_1091.json
  1ce18dffc61025afd49c3906fed432fa78e218f8be8a7285fdcf09b7f02f82c5  data/rerun_driver_1091/sl_build_1091.log
  aeb077b88d0f67b3624ff091ef9576465a11c6fb294d0d6b8a11c259d16c13d5  data/rerun_driver_1097/ds_rule_1097.json
  a66028b363da87aa6c12519a8205bf14b10714b6ef14c0185d22e39a46190df9  data/rerun_driver_1097/sl_build_1097.log
  101c212fb1ba069df70f23b24356ed9732929463cbe7abb2a356cd64ddcec505  data/rerun_driver_1103/ds_rule_1103.json
  f79bfead8114b46eccf73df3a22af1e0880fd429ffd44222611571cf684a05da  data/rerun_driver_1103/sl_build_1103.log
  a56eb19ff1e1c053870d4b08044d5f7a312fc933c0c3bb62652347094f507e72  data/rerun_driver_1109/ds_rule_1109.json
  d422457110ef0ffa86d1935078de4ebe41e9b4d745738c4cf750fa92e5e02f58  data/rerun_driver_1109/sl_build_1109.log
  1c2470d847d132ad00055c1c0e668158a92cb79a924050e2b0eb20417ccd1dea  data/rerun_driver_1151/ds_rule_1151.json
  400bd110005f860e8034e48e4a1731fa747ae9d8e942a943a1ed76a6700d6037  data/rerun_driver_1151/sl_build_1151.log
  dc0c2952e32f646aed1d316a5a006c94cd392705072b7d9e21c64f9876f78d02  data/rerun_driver_1163/ds_rule_1163.json
  843c4ba080f8ebe91bdeef79f8029bf80d1902a791665130adb68cfd6b46835b  data/rerun_driver_1163/sl_build_1163.log
  a144c85b84e25e36136c35c047de366433cfd92256f817ee20531762c5fc34fe  data/rerun_driver_1181/ds_rule_1181.json
  bdb7bed5d52d368671179de6aaef4175f07ce8ebd316a484285f66bf8e16abce  data/rerun_driver_1181/sl_build_1181.log
  efb4aab535c5746237be0dd5138bba8ecb2dfe6701704ec9cff3c2bf8055d9fd  data/rerun_driver_1187/ds_rule_1187.json
  1e49544cfd874f934611ed31789256c3384c28633b28655e0929b958da612128  data/rerun_driver_1187/sl_build_1187.log
  5410b24138994f599784c45edc042e0541cd12c6368c735e0ea94102acc2b8d2  data/rerun_driver_1193/ds_rule_1193.json
  8b9de983fda02aa0d51ae0c132396cbcadb2f0a1b3fbfa587a55ce50f8a1d338  data/rerun_driver_1193/sl_build_1193.log
  38d2bad5574b7d0d3ab28ff28bcf69d31a5c9729187988519423aae96390f398  data/rerun_driver_1283/ds_rule_1283.json
  03946540895c658d7911d9e5e6a1c25c272765f428020a24d457fe9ae1a34aeb  data/rerun_driver_1283/sl_build_1283.log
  d06f40bf4b3324ebc6bcdfb1eda21144342d84884d1b79f8e2cc5aa6a1fe6ebf  data/rerun_driver_1361/ds_rule_1361.json
  26a80ef0ed24487850dd2f2650124559eea9c21daa528b1cb403a14e2bc4d211  data/rerun_driver_1361/sl_build_1361.log
  0e5c2b8847302626ed5072908255a3d3ffefb22a15a8c8943b03e01a3f72d31a  data/rerun_driver_167/ds_rule_167.json
  d67678014889c38fb914ff4c70ddb18d9bef4d2146bae2e7cf51881a5ad57b78  data/rerun_driver_167/sl_build_167.log
  5f941ee3570bca242799ed538284bbb2edca505f66c7138c55672a645d1eb08c  data/rerun_driver_1889/ds_rule_1889.json
  c7c7c8bd95138b61387b41329c954b318878c99faa51650a120fa3bc26444db3  data/rerun_driver_1889/sl_build_1889.log
  9c34b64769aa012bbf41b63b7a36efa1b578e9ef214edb3164ab4a82d205d13a  data/rerun_driver_20021/ds_rule_20021.json
  d90eeea2b52f12390cd2dd5a3f4a75a535f6ae6bf320942f24987182de58af7b  data/rerun_driver_20021/sl_build_20021.log
  86c2786eb33f11197b7f71c0408839221075bc5eacbfca02a3055579014ac9c2  data/rerun_driver_5003/ds_rule_5003.json
  ec012be1e9c623391cbd6b0a6180edd06b5c688ccdb8cb25cd5a223d73b450b0  data/rerun_driver_5003/sl_build_5003.log
  81fc68043ea1e34a805e1dbfd58147d096597f6a6042414f66aff5b9da0dfda6  data/rerun_packaging.txt
  0281cad610917c02ccd1c3177c85738ed8a21a88c97440f57d9861676db61d0e  data/sl_1013.json
  c89f2d24e5202bdc71e33225fac6728b42629bbf44fcaa7480808c8a0920a8c3  data/sl_1019.json
  3fc595325490a973bf52c458ee9fc5c1e11f04220052417faa182503c04b0d16  data/sl_1049.json
  9dbc6d4436fa2ad5ca3f472e39f901f4cba8b18401991f5a0a0147fb12d10f6e  data/sl_1061.json
  a638d1b0d53b06105f54f229089748cb572f453e38d8e69e3c374648e5cb9214  data/sl_1091.json
  891b917444332406316860af9a8512afda6a80e39e14bd511ab354741f7e2c8a  data/sl_1097.json
  2e601a64915fabbf935dcdf24d9d3057a3e964c66a74359197734d08ae4c42ba  data/sl_1103.json
  bc2272ea29d8352653e102344a409c51feaa35436256e5400e5696f588ab0e95  data/sl_1109.json
  3397481af8b5247149284388d0673d7bab1d25042fe7864400781437352452a8  data/sl_1151.json
  74030a12ef9345aaac50106e81fc61ccdf37a99ab323478498ca5578cfa0cdd5  data/sl_1163.json
  a44cd2d160cc726c55bbcbc1537330f0dbf02096561334c7de60f64e5b2eba1c  data/sl_1181.json
  e61577f47ff297e7a18755fe9c969a5f2569959270b96f8ee4e38f71d1ad4b40  data/sl_1187.json
  7c0f856a4faa4a7c7229c68741d99b66105addd21aa6cb929d265fa38d2daba2  data/sl_1193.json
  4653e00cc80c36768a64e25316c86101ae6900d583de476824707acd2f6beb1f  data/sl_1283.json
  7a772c4ca42d97fa2b17f1b2b6c387982998c747bb171bad02b00f1f6580ce22  data/sl_1361.json
  7708fccd8893c64c82e4e450f6d3d213d958c8f3593be1bc26886889a1897a52  data/sl_167.json
  feb85edd4765056311cf17143b55a9e476f69dcc50caf1a91c010c14e5c43b71  data/sl_1889.json
  2f7d800a34c5c4bd870b25e75c47ad37072ce6fc333e289178c637ca8528e88b  data/sl_20021.json
  accc47b4999a494418b9985c0f6f7dfef693d1c841956e246c739ab4a4afb57c  data/sl_5003.json
  d243fd2acc31aba5b32a5123d39cbf5bc84952cc9286166a17897a18b2392f88  data/sl_build_1013.log
  8168950c7cf22713f196bdeb1f54405c21b967cd5b61dba096c19569623ba4b4  data/sl_build_1019.log
  32b87d33aa9c0f5b49d06820936feba6e55ee66dc2edd69063dc7c8201dfc86c  data/sl_build_1049.log
  fc3359e4bed985b86817db68a87f7f0bfafdb1b2867f15aae63d9560a42d7414  data/sl_build_1061.log
  b6aefc2d10347381afffb1101a8be5085a3390472e033bd4ea51271cf29128ec  data/sl_build_1091.log
  dd20a88b738e9af6209e7b376d3ec8a33ec4ac223f6b81cd5178153ccd932053  data/sl_build_1097.log
  d2e233e45c4a4fbdf1f24db1bf0ca9e00b848e5c70d09d6259175d81f32b2e36  data/sl_build_1103.log
  75f25dbbdd7d23d27c207d06752164e1d9dc361f41bfa9950bcb603d467d4ea8  data/sl_build_1109.log
  7ed6c27e1d5eabda601bba1dd33368586eb718a9985dc52d7cd7ed1f466fbcac  data/sl_build_1151.log
  ac155084f598eac29129c5d100b8d0acb66d23bc84cccc647d4ab334b9f66a11  data/sl_build_1163.log
  3133eb10b9f7fcf75c08141dded871f12c7d531e9466ac808faff2c5afe1676a  data/sl_build_1181.log
  f217679718f6c0ca19fc892b6b3bf80ccd176285affc6af8397acb8f06754c9e  data/sl_build_1187.log
  b4b09f666327afecb1f0e85bc918acda76debde4f95e04f7dfa0f962f8788842  data/sl_build_1193.log
  eb404e9cebea6f7addd94ec4cbccdbb3f2d34bd90d8a6b16ab111a2656d73845  data/sl_build_1283.log
  b69a7004a316b8261701d08f5a34d153fbb54db75445b855d395fbae3795dbba  data/sl_build_1361.log
  1a35999a72b321e6160a85a436913994184148c016b3b47672aa076896a4b693  data/sl_build_167.log
  8189bb2495833052c8088c477ddc595204cf356fd954ae71250b5047c02c3c5f  data/sl_build_1889.log
  c17c1ca137195417554f9949687808e0ec0522829374b1c124f33ca41555e2af  data/sl_build_20021.log
  865360e66300b77c8934019b3943c1953a971537e2706ee04b413e0f5e43adb9  data/sl_build_5003.log
  b0e416bdc10eb3d6623fa630a9052b8d9e82f0daf44cdeb93faf624acb1316f8  data/swapratio.json
  0e490251a6fd17ef7bbfb0782c723edcedeb272b526dc472d191d6e758338dbb  data/swapratio.log
  e2e10c38ce0ba6ef0b67784926c16b21cd8fd4c6f9e6cbf21ea245f05d3a2e0b  log.txt
  0196dc411dbd250fabed887143148602303785621ec02104c3decd30bab9ed52  proposal.md
  ec09e95f1eb7d1a16a9fe4657a97f1e4b7713f461e042f2ae1a8664340ff1e47  rule_frozen.md
  7f163de05c19033b3a5b97d53d0521282fcb949098c862b370b50d66e08c8773  tables.md
```

The agent's scripts (copied unchanged into `compute/sage/diagonal_shells/`, byte-identical to the scratch copies; `sl_build.sage` is also byte-identical to `compute/sage/shell_lattice/sl_build.sage`) and the code written at packaging:
```
  6a94e081c8a81f060dd2dc5505e7cfcb9b9a7d55d1c85e670d1194a8d629c8ad  compute/sage/diagonal_shells/README.md
  5edb806dc5ae8d78484a8522a246934ad4debbcb91453fb45ec3c6326a5f1844  compute/sage/diagonal_shells/ds_diagclosed.sage
  e1c8d5fb5d0fd952cd9986c85b45a638e30eed45bf34910f9d96f2d73e044236  compute/sage/diagonal_shells/ds_lib.sage
  3a18e401304ab729612c5d907ed59955ec06f12fb3aaaf838241d660fd201a30  compute/sage/diagonal_shells/ds_mcols.sage
  a4e9579a80c9c7dc4f5fe0b6118cce9a73d0a5b0c4224ccb766c780221987a62  compute/sage/diagonal_shells/ds_mech.sage
  c06a2323685273e67cb4d4e87ee3821aecfa2e622a1a5c7a7949434ec95bc608  compute/sage/diagonal_shells/ds_p5.py
  72970939fa3d9a785fb908d8b8ccb2bda7c0471e3effa3bc882f9aeaebf0c08e  compute/sage/diagonal_shells/ds_phaseA.sage
  e1ddb5f63014580ad8dd6ea8a208d59ab56ac919afc47ffab2d7e6b97c89e9ba  compute/sage/diagonal_shells/ds_phaseB.sage
  e300ab4afb6925ca5b187e404d409fab2438eed04cac51522a2e454623f4464a  compute/sage/diagonal_shells/ds_swapratio.sage
  6847f3bb7bc03ff11a14c297b3b040498648c0e0c2356b00910d96bc4add8c07  compute/sage/diagonal_shells/ds_tables.sage
  8172767a1210bc466fb1d2d26d51c907c95d6a450c06e4ce27110d6e1db30ca8  compute/sage/diagonal_shells/run_levels.sh
  6f0dbd008b265d2ef8be081e5959c8bd3c8e0a0a8bc91fa7114041603f2bed2b  compute/sage/diagonal_shells/sl_build.sage
  c96140e55ba76b9fa6a14ffa568a065210f99c0714e71fb631994cfbfdb22e13  compute/sage/diagonal_shells.sage   (the driver; new at packaging)
```
