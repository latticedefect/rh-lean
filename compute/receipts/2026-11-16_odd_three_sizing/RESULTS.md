# odd_three_sizing — results (2026-11-16)

VERDICT: positive

Controls: C1_level_two PASS, C2_Wk PASS, C3_truth PASS, C4_below_truth PASS, C5_tail PASS

## The odd sector's least value (`μ_odd`) and the method's first positive cutoff

| x | μ_odd (J = 400, 500, 600) | recorded (door_ground_states, J) | first K with β > 0 | first K with β′ > 0 | β(200) | β′(200) |
|---|---|---|---|---|---|---|
| 2.0 | 7.311121e-02, 7.310930e-02, 7.310812e-02 | (0.07310389532598251, 80) | 3 | 3 | 7.2920e-02 | 7.2920e-02 |
| 2.25 | 1.234360e-02, 1.234320e-02, 1.234297e-02 | (0.012344816185551707, 64) | 5 | 4 | 1.2279e-02 | 1.2279e-02 |
| 2.5 | 1.689848e-03, 1.689758e-03, 1.689703e-03 | (0.0016903104105761163, 64) | 6 | 6 | 1.6754e-03 | 1.6764e-03 |
| 2.75 | 1.382567e-04, 1.382445e-04, 1.382373e-04 | (0.00013832523954135766, 64) | 8 | 8 | 1.3659e-04 | 1.3659e-04 |
| 3.0 | 1.492064e-05, 1.491877e-05, 1.491763e-05 | (1.4927509671947355e-05, 80) | 9 | 9 | 1.4644e-05 | 1.4644e-05 |

## β(K) and β′(K) at x = 3

| K | δ_t (at k) | λ′ | β | δ_o | δ_e | λ″ | β′ |
|---|---|---|---|---|---|---|---|
| 2 | -0.321293 (3) | 0.000000 | -6.4259e-01 | -0.321293 | 0.122736 | 0.000000 | -1.9856e-01 |
| 3 | -0.321293 (3) | 0.000000 | -6.4259e-01 | -0.321293 | 0.122736 | 0.000000 | -1.9856e-01 |
| 4 | 0.122736 (6) | 0.221272 | -1.9707e-01 | 0.442882 | 0.122736 | 0.381345 | -1.9707e-01 |
| 5 | 0.122736 (6) | 0.165705 | -8.5938e-02 | 0.442882 | 0.122736 | 0.319944 | -7.4269e-02 |
| 6 | 0.122736 (6) | 0.158220 | -7.0968e-02 | 0.442882 | 0.122736 | 0.317504 | -6.9389e-02 |
| 7 | 0.442882 (9) | 0.442932 | -1.0016e-04 | 0.442882 | 0.482581 | 0.462762 | -6.0080e-05 |
| 8 | 0.442882 (9) | 0.442931 | -9.8275e-05 | 0.442882 | 0.482581 | 0.462761 | -5.8951e-05 |
| 10 | 0.482581 (10) | 0.482578 | +6.3470e-06 | 0.493467 | 0.482581 | 0.488021 | +6.3684e-06 |
| 12 | 0.493467 (13) | 0.493464 | +6.8724e-06 | 0.493467 | 0.524677 | 0.509068 | +7.3907e-06 |
| 15 | 0.524677 (16) | 0.524673 | +7.5668e-06 | 0.588493 | 0.524677 | 0.556581 | +7.6365e-06 |
| 20 | 0.696220 (22) | 0.696214 | +1.0220e-05 | 0.844693 | 0.696220 | 0.770451 | +1.0302e-05 |
| 25 | 0.844693 (25) | 0.844687 | +1.1688e-05 | 0.844693 | 0.933804 | 0.889243 | +1.2165e-05 |
| 30 | 0.910226 (35) | 0.910220 | +1.2160e-05 | 0.910226 | 0.933804 | 0.922009 | +1.2272e-05 |
| 40 | 1.014449 (41) | 1.014442 | +1.2885e-05 | 1.014449 | 1.122683 | 1.068559 | +1.3222e-05 |
| 50 | 1.122683 (54) | 1.122676 | +1.3410e-05 | 1.141066 | 1.122683 | 1.131868 | +1.3411e-05 |
| 60 | 1.212930 (60) | 1.212923 | +1.3741e-05 | 1.269557 | 1.212930 | 1.241237 | +1.3742e-05 |
| 80 | 1.382190 (92) | 1.382183 | +1.4133e-05 | 1.402368 | 1.382190 | 1.392272 | +1.4134e-05 |
| 100 | 1.473692 (111) | 1.473685 | +1.4303e-05 | 1.473692 | 1.497571 | 1.485624 | +1.4324e-05 |
| 120 | 1.551101 (130) | 1.551094 | +1.4422e-05 | 1.577503 | 1.551101 | 1.564295 | +1.4422e-05 |
| 150 | 1.651583 (152) | 1.651575 | +1.4535e-05 | 1.694879 | 1.651583 | 1.673223 | +1.4535e-05 |
| 200 | 1.782174 (206) | 1.782166 | +1.4644e-05 | 1.787793 | 1.782174 | 1.784976 | +1.4644e-05 |

## Sizes at the first positive cutoff

| K | low modes | parity tails | margin (δ − λ) | K_tail | digits |
|---|---|---|---|---|---|
| 9 | 8 | True | 3.132e-06 | 15 | 6 |
| 14 | 13 | True | 3.817e-06 | 17 | 6 |
| 19 | 18 | True | 5.074e-06 | 20 | 6 |

## Control values

```
{
 "C1": {
  "beta6": 0.056806702918184904,
  "beta7": 0.05981278398550516,
  "cert_delta": {
   "1": -0.2264531,
   "2": 0.1938731,
   "3": 0.3733531,
   "4": 0.5290098,
   "5": 0.6336135,
   "6": 0.7294719
  },
  "cert_dt": 0.8032272,
  "d_1_6": [
   -0.22118757445415865,
   0.19930057128321807,
   0.3783344854672921,
   0.5340805445151695,
   0.638576973083515,
   0.7344772436937712
  ],
  "inf_d_ge7": 0.8081856155847383
 },
 "C2": {
  "2.0": 8.881784197001252e-16,
  "2.25": 8.881784197001252e-16,
  "2.5": 1.7763568394002505e-15,
  "2.75": 8.881784197001252e-16,
  "3.0": 8.881784197001252e-16
 },
 "C3": {
  "x2": {
   "400": 0.0731112121811593,
   "500": 0.0731093047029741,
   "600": 0.07310812005116239
  },
  "x3": {
   "400": 1.4920642618728847e-05,
   "500": 1.4918765418725804e-05,
   "600": 1.491763175812962e-05
  },
  "frame_dev": {
   "2.0": 3.219646771412954e-15,
   "2.25": 3.219646771412954e-15,
   "2.5": 3.219646771412954e-15,
   "2.75": 3.219646771412954e-15,
   "3.0": 3.219646771412954e-15
  }
 },
 "C5": {
  "2.0": 5.593145602498742,
  "2.25": 5.024546708051272,
  "2.5": 4.963470856366125,
  "2.75": 4.913993001950227,
  "3.0": 4.872736156658742
 }
}
```

Wall time 435 s.

## Reading (by hand, after the run)

* **The level-2 method reaches level 3 with 8 low modes.** At `x = 3`, `β(9) = 5.0·10⁻⁶ > 0` and `β′(9) = 6.3·10⁻⁶` (one tail
  constant from `k = 9`; parity tails), against `μ_odd = 1.4918·10⁻⁵`; at `K = 8`, `β = −9.8·10⁻⁵`. The jump is the mode `k = 9`:
  with the prime 2, `d_9 = 0.4429` is the smallest `d_k` above `k = 6` and sets the tail constant until it becomes a low mode.
  With exact `d_k`, level 2's six low modes keep 82% of its margin (its certificate's rational data 67%); at level 3 eight low
  modes keep 34% (42% with parity tails), 13 keep 51%, 199 keep 98%.
* **Sizes for a Lean certificate of the level-2 kind at `K = 9`:** an `LDLᵀ` of size 8 (level 2: 6) at the two ends of `1/π`; the
  margin `δ − λ″ = 3.1·10⁻⁶` (level 2's certificate: `0.0244`), so the rational data need about 6–7 decimal digits (`d_k` from `Cin(πk)`, `log 2`,
  `log 3`, `π` and `cos(πk log 2/log 3)`); the tail `d_k ≥ δ` from the amplitude of the prime term alone from `k = 15` on, so the
  modes 9–14 each need their own cosine bound.
* **What it gives if proved:** `OddBound 3` with a positive constant, hence `RH.LevinsonStep.OddPos 3` through the level-3 version of
  `weilS_odd_two_eq` (the stationary form of an odd window with the prime 2's term; not in Lean), hence the sealed door
  `riemannHypothesis_of_oddPos_three_of_cross`: the Levinson route's open input moves from `Cross (log n) (log (n + 1))`, `n ≥ 2`, to
  `n ≥ 3`. It does not touch the cross inequalities themselves.
* The intermediate levels show the first positive cutoff growing with the level: `K = 3, 4–5, 6, 8, 9` at `x = 2, 2.25, 2.5, 2.75, 3`.

## Correction to the reading (2026-11-16, after the run, while starting the Lean certificate)
The third bullet above lists the rational data as coming from `Cin(πk)`, `log 2`, `log 3`, `π` and the cosines, as at level 2. That
is not enough: the level-2 lower bound on the Lévy weight (`levyW ≥ 1/y + ½ − y/24 − y²/16`) drops terms of order `10⁻²` at
`y = log 3` (by hand from the Taylor series), three orders above the margin. With `levyW = 2Σ e^{−(2m+½)y}` and the kernel's series,
`c_L + W_k/2 + p_k = ½k(πk/L) + (−1)^k [e^{L/2}/(2(¼ + ω²)) + Σ_{m ≥ 1} e^{−(2m+½)L}(2m+½)/((2m+½)² + ω²)]` exactly (by hand), so
the certificate needs the archimedean kernel `k` at `πk/log 3` to about `10⁻⁷`: its differences from `k(45)` are in the sealed
`ArchEnclosure` (`plans_2026-11-02/arch_enclosure/`, width `2.5·10⁻¹³`), and its absolute value needs `γ` and `log π` to about
`10⁻⁷`, not in the record. The verdict and the numbers of this run are unchanged.
Its last sentence is wrong (corrected the same day, Tom: "you messed something up or operating under a false assumption"): the
record has the absolute value. The sealed level-3 kernel certificate (`Vendor/Nov08/Lvl3FarFloor.lean`, from
`plans_2026-11-08/level_three/kernel_block/KernelBlock/FarFloor.lean`) bounds `γ ≤ 0.57721566490154045251` (Euler–Maclaurin at
`n = 1024`) and `log π`, `log 3`, `π`, `log 2` to 20 digits, and takes `k(70)` from below by `k(0)`'s closed form, an exact rational
head of the kernel's series and the sealed `tail_enclosure`; the same route gives `k(τ)` from below at every `τ ≤ 70`.
