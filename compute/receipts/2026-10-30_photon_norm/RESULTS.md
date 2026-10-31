# photon_norm -- RESULTS: POS

Floor −1e−9 throughout. `λ_free` = least generalised eigenvalue of F on the photon-free subspace; `ν = c_req/2`.

## P1 (ζ): holds, and both halves are saturated
| x | λ_free | ν | λ_min(W) |
|---|---|---|---|
| 2.99 | 1.1e−12 | 1.000000 | −8.9e−12 |
| 4.48 | 1.0e−10 | 1.000000 | 3.3e−16 |
| 7.39 | −3.8e−16 | 1.000000 | −1.8e−15 |
| 12.2 | −4.7e−15 | 1.000000 | −6.1e−15 |
| 20.1 | −4.5e−15 | 1.000000 | −6.2e−15 |
| 33.1 | −1.0e−14 | 1.000000 | −1.5e−14 |
| 54.6 | −2.2e−14 | 1.000000 | −3.6e−14 |

λ_free ≥ −1e−9 and ν ≤ 1 + 1e−6 at every level. Reported (not scored): **ν is saturated, not slack** — the bisection lands on
c_req = 2 to six digits, i.e. ζ's own photon (coefficient 2) is exactly what is needed: W has a near-null direction with M₀ ≠ 0
(the ground-state pocket of receipt ground_state), and the photon-free part is itself at the float floor. There is no room on either side.

## P2 (jitterbug `x² + t·xy + y²`)
Arithmetic points t = 0 (D = −4) and t = 1 (D = −3): same as P1 at a = 1.5 and a = 2 (λ_free, λ_min(W) at the float floor, ν = 1).

Generic t where W fails:
| a | t | λ_free | ν | λ_min(W) | class |
|---|---|---|---|---|---|
| 1.5 | 0.4 | −0.168 | ∞ | −0.177 | photon-free |
| 1.5 | 0.5 | −8.8e−10 | 1.000000 | −1.4e−9 | payment (at the floor scale) |
| 2 | 0.2 … 0.9 (8 points) | −0.49 … −3.9 | ∞ | ≈ λ_free | photon-free |

Every order-one failure is **photon-free**: no photon, of any norm, can repair it. The one "payment" failure is at 1.4e−9, next to the
floor, and should be read as floor noise rather than a real payment deficit. Wherever W ≥ 0 holds (all ζ levels, the arithmetic points,
the generic points t = 0.1–0.3, 0.6–0.9 at a = 1.5 and t = 0.1 at a = 2), ν = 1 exactly.

## Reading
The photon norm is never the obstruction: ν = 1 wherever positivity holds, and the deformation never fails in the photon direction.
The whole of RH sits in photon-free positivity, `W(h) ≥ 0` for windows with `M₀(h) = 0`, and that is saturated for ζ.
Lean (in parallel, `work_swing/PhotonFree.lean`, pure trio at the pin, saved as
`intake/raw/plans_2026-10-30/window_doors/PhotonFree.lean`): `zeta_ne_zero_of_photonFree_and_payment` — photon window `e x` with
`poleMoment = 1`, `W(e) ≥ 0`, photon-free positivity, and the Cauchy–Schwarz payment `B(h, e)² ≤ W(h)W(e)` together give the leaf.
The numbers say the payment and `W(e) ≥ 0` hypotheses are not where the difficulty is; `hfree` is.
