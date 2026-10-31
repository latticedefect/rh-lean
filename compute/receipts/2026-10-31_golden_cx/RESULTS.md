VERDICT: NEG. c_x → 0: a pure-dilation (golden) ladder cannot carry positivity. At x = e the photon-free W_x is resolved
(λ_min 0.096 → 0.029 against the Gram as N = 6 → 20), but the stretched form at x^φ has near-null directions it does not see:
c_x = 5.5e−8, 3.1e−10, 3.1e−10, 1.5e−10, 1.1e−10, 8.6e−11. At x = e² the photon-free W_x is itself at the float floor
(1.3e−12 at N = 6, ≤ 1e−15 from N = 8), so c_x is not defined there (the registered NEG clause).

# golden_cx — RESULTS

| x | N | λ_min(W_x \| photon-free, G) | λ_min(W_{x^φ}(h(·/φ)), G) | c_x |
|---|---|---|---|---|
| e | 6 | 9.64e−2 | 2.93e−8 | 5.54e−8 |
| e | 8 | 6.87e−2 | 1.69e−10 | 3.15e−10 |
| e | 10 | 5.44e−2 | 1.68e−10 | 3.12e−10 |
| e | 12 | 4.44e−2 | 7.94e−11 | 1.47e−10 |
| e | 16 | 3.47e−2 | 6.01e−11 | 1.12e−10 |
| e | 20 | 2.95e−2 | 4.60e−11 | 8.57e−11 |
| e² | 6 | 1.27e−12 | 5.66e−16 | 1.19e−14 |
| e² | 8–20 | ≤ 6e−15 (to −5.6e−15) | ≤ 5e−16 (to −1.2e−12) | undefined (float floor) |

## Reading
- At x = e (level below the first zero's resolution) W_x is strictly positive on photon-free windows; its golden image at
  x^φ = e^φ ≈ 5.04 already has a near-null direction (the window at level 5.04 begins to resolve γ₁, the `ground_state`
  phenomenon), and that direction is the stretch of a window on which W_x is not small. So no constant c_x > 0 works, and
  the ratio decreases with N.
- At x = e² both forms are at the float floor: positivity there is the knife-edge of `edge_scan`, and a ratio of two
  float-floor forms carries no information.
- Consequence for the Lean: `golden_step_of_comb` (monotonicity) is false, and the weaker comparison with a constant is
  false too; the golden step needs an input other than dilation (Tom's plan, second bullet).
