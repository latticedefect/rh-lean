# h88_modular (H88′) — proposal (registered 2026-10-30, before any data of the level-(167) icosian order exists)

Tom (pasted, 2026-10-30): "Weil positivity holds exactly when the Weil distribution is ⟨ξ, e^{iwK}ξ⟩ for some unitary flow
(Hilbert–Pólya again). What's new is where to look: a von Neumann algebra on the two sheets, with W as its modular
conjugation and the scaling flow as its modular group. The finite object: the level-(167) Eichler order over ℚ(√5),
𝕀 ∩ π𝕀π⁻¹ (bit 11, registered on exp/icosian-167). The test, H88′: does that order's Brandt module carry a Tomita
structure, with J = W and Δ from its metric, whose modular correlator reproduces the level's window form?" — "take shots".

## Data (from exp/icosian-167 when its run lands)
Classes `I_1 … I_n` of `O = 𝕀 ∩ π𝕀π⁻¹`, unit-group orders `e_i = |O_i^×/ℤ[φ]^×|`, Brandt matrices `B(𝔭)`, the Eichler metric
`G = diag(1/e_i)`, and `W` = the Atkin–Lehner involution at (167) (classes `I ↦ Iπ`, computed here if the build does not save it).

## Registered pre-analysis (written before the data; to be confirmed or refuted)
(a) With the Hecke algebra (commutative, G-self-adjoint) and a cyclic vector, Tomita's `S: aξ ↦ a*ξ` is the identity, so
`Δ = 1`, `J = id`: no modular flow. A non-trivial `Δ` needs a non-commutative algebra on the two sheets.
(b) The full matrix algebra `M_n` with the state `ω_ρ`, `ρ ∝ diag(1/e_i)` (the Eichler mass measure): `Δ^{it} x = ρ^{it} x ρ^{−it}`,
frequencies `log(e_j/e_i)` — logs of ratios of unit-group orders, so only {2, 3, 5}-smooth ratios. A window form at level
`x` needs the frequencies `log n`, `n ≤ x`. Prediction: this naive structure cannot reproduce the window form beyond
`x < 7`.

## Tests (when the data land)
T1: compute `W`; check `W² = 1`, `GW` symmetric, `W` commuting with every `B(𝔭)`, `𝔭 ∤ 167`.
T2: the naive modular structure of (b): list its frequencies; compare its correlator `F(t) = ω_ρ(σ_t(W)·W)` (and with the
photon vector) with the level's prime-side kernel `Σ_{N𝔞 ≤ x} Λ(𝔞) N𝔞^{−1/2} cos(t log N𝔞)` read off the Brandt traces.
T3 (the real test): search for a G-self-adjoint `K` with `WKW = −K` (so `J = W` implements `JΔJ = Δ^{−1}`, `Δ = e^{−K}`) whose
spectral measure in the photon-orthogonal vector reproduces the level's window form on windows `|w| ≤ a`
(least squares on the form's matrix in the band pencil's even-Legendre basis, `a ∈ {0.5, 1}`), and report the residual.
## Registered predictions
P1: T1 holds (W is an Eichler-self-adjoint involution commuting with the Hecke operators) — a construction check.
P2: T2 NEG (the naive structure's frequencies are {2,3,5}-smooth; no reproduction beyond x < 7).
P3 (POS/NEG for H88′): a K as in T3 reproduces the level's window form to relative residual < 1e−3 on both supports (POS);
NEG if the best residual exceeds 1e−1; MIXED otherwise. Cap 2 hours after the data land; verdict in RESULTS.md; §8 if NEG.

## Refinement (registered 2026-10-30, still before any data; Tom: "that is perfect it should only give 2,3,5")
Reading: the unit groups `O_i^×/ℤ[φ]^×` lie in the binary icosahedral group (order 120 = 2³·3·5), so the naive modular flow's
frequencies are exactly the E8 / McKay primes (E8 = T_{2,3,5}; the (2,3,5) triangle group). Split hypothesis H88″:
the modular flow (Δ from the Eichler metric, J = W) carries the archimedean part and the local factors at 2, 3, 5; the Hecke
operators B(𝔭) carry every other prime; the level's window form is reproduced by their combination.
T4: write the level's window form matrix `Q` (even-Legendre basis, supports `a ∈ {0.5, 1}`) as
`Q = Q_mod + Q_Hecke`, where `Q_mod` is the naive modular correlator's form (frequencies `log(e_j/e_i)` with the
Eichler-weight state, plus the archimedean kernel) and `Q_Hecke = −2 Σ_{𝔭 ∤ 30·167, N𝔭^k ≤ x} (log N𝔭) N𝔭^{−k/2} c_𝔭,k(w)` with
`c_𝔭,k` read from the photon-orthogonal traces of `B(𝔭^k)`. Prediction P4: the residual `Q − Q_mod − Q_Hecke` is below `1e−3`
(relative, Frobenius) on both supports iff the 2,3,5 part of the window form's prime side equals the modular correlator's
(POS); NEG if the 2,3,5 part does not match the modular frequencies (residual > 1e−1 after the Hecke part is removed).

## Amendments (registered 2026-10-30, before any data; review notes pasted by Tom, accepted verbatim in substance)
A1 (mechanism): `e_i = |O_i^×/ℤ[φ]^×|` divides `|A₅| = 60` (the icosian units modulo ±1), so the frequencies `log(e_j/e_i)` are
{2,3,5}-smooth. The McKay/E8 = T_{2,3,5} remark above is a reading, not the mechanism (the "order 120" phrasing above is the
binary group; modulo ±1 it is A₅, order 60).
A2 (pre-check for P4, decided before any fit): over ℚ(√5), 2 and 3 are inert (norms 4, 9) and 5 is ramified (norm 5), so the
{2,3,5} part of the prime side has frequencies `log N𝔭^k` with `N𝔭 ∈ {4, 5, 9}` only. The naive flow gives `log(e_j/e_i)`
(e.g. log 2, log 3, log(3/2), log(5/3)) wherever those e-ratios occur. Procedure: list the `e_i` from the build; if any ratio
`e_j/e_i` with non-zero weight in the correlator lies outside the multiplicative group ⟨4, 5, 9⟩, P4 is NEG with no fit
(and P2 likely fails already below x = 7).
A3 (scope of P4): `Q_Hecke` is the prime side read from the Brandt traces, so P4 tests the modular half only. The Brandt
`B(𝔭)` have eigenvalues `a(𝔭)`, not `log N𝔭`: the Hecke algebra does not carry `log N𝔞` as frequencies. The C*-dynamical
system that does is the Bost–Connes system over ℚ(√5) (Ha–Paugam; Connes–Marcolli), `σ_t(μ_𝔞) = N𝔞^{it} μ_𝔞`, partition
function `ζ_{ℚ(√5)} = ζ·L(χ₅)` — recorded as the candidate for "the scaling flow as modular group" (not tested here).
A4 (class for K in T3, fixed now): `K` ranges over the real algebra generated by the `B(𝔭)` (𝔭 ∤ 167, N𝔭 ≤ 49), `W`, and the
diagonal Eichler-weight matrix `E = diag(e_i)`, G-self-adjoint with `WKW = −K`; the fit is over the coefficients of words of
length ≤ 3 in these generators. Unconstrained `K` is excluded: any even positive-definite window form is realised by some
unitary flow (Naimark/Bochner), so P3 without a class would only restate `positive_chase`'s positive-definiteness finding.
