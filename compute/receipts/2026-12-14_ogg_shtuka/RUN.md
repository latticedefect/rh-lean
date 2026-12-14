# ogg_shtuka — 2026-12-14

Tom: "if we know what the leech lattice is and the monster group is that our rossetta stone", then "Ogg to the shtuka".

**The shtuka at its own prime.** The record's supersingular genus `RH.GluedGenus.ssGenus p K N …` is the genus on which
the shtuka is the gluing at `p`. Its own operator at `p` is Frobenius on the supersingular places
(`heckeAt_ssGenus_self`: `heckeAt (ssGenus …) p = (ssFrobMatrixC …)ᵀ`). At level 1 that is the flip `j ↦ j^p` on the
supersingular `j`-invariants. `RH.MonsterFlip` has the flip at 23, 41 (trivial), 83 and 167 (not trivial).

**Ogg.** Ogg (1975) proved that `X₀(p)⁺` has genus 0 exactly for `p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59,
71}`. These are the primes dividing the order of the Monster (`RH.Lattice.monsterPrimes` in the record), and a prime is in
the list exactly when every supersingular `j` lies in `𝔽_p`. In the shtuka's language: its Frobenius at its own prime is
trivial exactly at the Monster primes. Otherwise its flip-odd sector has dimension `genus X₀(p)⁺`. Through the
Brandt/Jacquet–Langlands dictionary that sector is the newforms of level `p` with `w_p = +1`: root number `−1`, a forced
zero of `L(f, s)` at the centre.

Earlier runs of the idea (searched `compute/INDEX.md` for flip, Ogg, supersingular, Monster, and `LIVE_PROOF.md`):
- `2026-10-31_ricci_flip`: shed vertices are flip-fixed;
- `2026-10-31_flip_pendants`: pendants are CM points of class number 1, all fixed;
- the Lean `RH.MonsterFlip` (Nov 7): the flip and its odd sector at 23, 41, 83, 167, and the fixed counts 4, 6, 11. Its
  docstring states `genus X₀(p)⁺ = (n − f)/2` as classical, "not proved here".

None counted the flip at every prime or tied it to the Monster list.

## Proposal (written before the run)
- QUESTION:
  - For every prime `p ≤ 9999`, with `n` the number of supersingular `j` mod `p` (roots of Sage's
    `supersingular_j_polynomial`, which leaves out 0 and 1728, with 0 and 1728 added when supersingular) and `f`
    the number of those in `𝔽_p`:
    - (1) Is `n = f` exactly at the 15 primes of `monsterPrimes`?
    - (2) Is `n = genus X₀(p) + 1`?
    - (3) For `p ≥ 5`, is `(n − f)/2 = genus X₀(p)⁺`, with the genus from Riemann–Hurwitz
      `g⁺ = (g + 1)/2 − ν/4` and `ν` the fixed points of `w_p`? Here `ν = h(−4p)`, plus `h(−p)` when `p ≡ 3 mod 4`, from
      reduced binary forms.
  - For `p ≤ 600`:
    - (4) Is the Brandt matrix at the ramified prime (`BrandtModule(p).hecke_matrix(p)`) an involution with trace `f`?
    - (5) Is `dim S₂(Γ₀(p))^{w_p = +1}` (modular symbols, sign 1) equal to `(n − f)/2`?
  - For `p ≤ 9999`:
    - (6) Does every elliptic curve of prime conductor `p` with root number `−1` (Cremona database) sit at a prime with
      `n > f`?
    - (7) Is their number of isogeny classes at most `(n − f)/2`?
  - (8) Does the product `2^46·3^20·5^9·7^6·11^2·13^3·17·19·23·29·31·41·47·59·71` equal the Monster's published order
    `808017424794512875886459904961710757005754368000000000`, with prime support `monsterPrimes`?
- HYPOTHESIS: yes to all eight.
- REFUTES:
  - any prime with `n = f` outside the list or `n > f` inside it (Ogg's theorem, as computed here, would fail: a stop);
  - any mismatch in (2)–(5), which would break the dictionary between the shtuka's flip and the Fricke sector;
  - any root-number-`−1` curve at a prime with `n = f`.
- NODES: (none)

## Run
- command: `sage compute/sage/ogg_shtuka/ogg_shtuka.sage > compute/receipts/2026-12-14_ogg_shtuka/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `f2225651c29cebdd704a94af946a1159a0fec270`
- wall time 626 s; peak resident memory 7.3 GB
- parameters: (1)–(3) primes `p ≤ 9999` (1229); (4)–(5) `p ≤ 600`; (6)–(7) Cremona optimal curves of prime conductor
  `≤ 9999`
- log: `log.txt`
- Run 1 was stopped by me during part (1). Its `n` was the degree of `supersingular_j_polynomial`, which leaves out
  `j = 0` and `1728` (Sage's documentation). That is fewer than the proposal's "number of supersingular `j`", so (2) and
  (4) would have compared different counts. The script now adds 0 and 1728 when they are supersingular, and the proposal's
  wording says so. Run 2 is the log kept. The proposal's questions and predictions did not change.
