# Ihara = Kazakov–Migdal, in Lean

Tom 2026-11-11: "that bridge object is totally in our repo and we have it gauged", "Ihara = KM in Lean".

Source: Matsuura–Ohta, *Kazakov–Migdal model on the graph and Ihara zeta function* (arXiv:2204.06424, JHEP 2022;
`literature/refs.bib` `matsuuraohta2022kmihara`), read from the paper: §2.4 (the extended Ihara zeta function and its
Ihara theorem (2.11)) and §3.2 (the graph KM model, the Gaussian integral (3.8), the tuning (3.9), the result (3.12)).
The thesis states the identity in `intake/raw/thesis_other/experiments/sage/ch10_lagrangian/02_ihara_zeta_partition_function.sage`
(Sage, Bass determinant and walk counts at `B₂(167)`).

## What the file proves

`IharaKM.lean` imports only Mathlib. Compiled at the pin with `lake env lean` (`IharaKM.out`: no errors, no warnings,
16 axiom lines `[propext, Classical.choice, Quot.sound]`). Namespace `RH.IharaKM`.

A finite graph (`Graph`: `s t : E → V`, loops and multiple edges allowed), an invertible `K × K` matrix `X e` on each
edge, directed edges `(κ × E) ⊕ (κ × E)` (forward and reversed copies, `κ` the block index):

| statement | what it says | Matsuura–Ohta |
|---|---|---|
| `W_ff`, `W_fb`, `W_bf`, `W_bb` | the entries of `W`: the block of a directed edge `a` to `b` is the transport of `a` (`X e` forward, `(X e)⁻¹` reversed) when `a` ends where `b` starts and `b` is not the reverse of `a`, else `0` | (2.9) |
| `A_apply` | `A(v, v') = Σ_{e : v → v'} X e + Σ_{e : v' → v} (X e)⁻¹` | (2.12) |
| `D_eq` | `D` is the diagonal matrix of degrees (`deg v` = edges leaving plus edges arriving) | §2.3 |
| `J_mul_J`, `J_mul_En`, `det_one_sub_smul_J` | the reversal `J` with its transport: `J² = 1`, `J · En = St`, `det(1 − uJ) = (1 − u²)^{K n_E}` | the `J_X` of the proof |
| **`extended_ihara`** | `(1 − u²)^{K n_V} det(1 − u W) = (1 − u²)^{K n_E} det(1 − u A + u² (D − 1))` for `u² ≠ 1` | **(2.11)** |
| `ihara_bass` | the case `K = 1`, `X = 1`: Ihara's theorem | (2.7) |
| `extended_ihara_regular` | on a `(q+1)`-regular graph the operator is `1 − u A + q u²` | — |
| `kmMass_sub` | at the tuning `m_v² = 1 + (deg v − 1) q²` the gKM operator `M − q A` is `1 − q A + q² (D − 1)` | (3.9) |
| **`gKM_det_eq_ihara`** | `(1 − q²)^{K n_E} det(M − q A_X) = (1 − q²)^{K n_V} det(1 − q W_X)` | (3.8) → (3.12) |
| `gKM_det_mul_zeta` | `det(M − q A_X) · ζ_G(q; X) = (1 − q²)^{K n_V} / (1 − q²)^{K n_E}`, with `ζ_G(q; X) = det(1 − q W_X)⁻¹` | (2.8), (3.12) |
| `linkAd_isUnit`, **`gKM_unitary`** | for `U e ∈ U(N)` and links `U e ⊗ U e†` (`K = N²`): the same identity | (3.8), (3.12) |

The proof is Matsuura–Ohta's, rearranged for block matrices: with the start matrix `St`, the end matrix with transports
`En` and the reversal `J`, `W = En Stᵀ − J`, `A = Stᵀ En`, `D = Stᵀ St`; `(1 + uJ)(1 − uJ) = (1 − u²)` turns
`det(1 − u W) det(1 − u J)` into `det((1 − u²) − (u En)(Stᵀ (1 − u J)))`, and Weinstein–Aronszajn
(`det_smul_one_sub_mul_comm`, from Mathlib's `det_one_sub_mul_comm`) moves it to the vertices, where `J En = St` gives
`Stᵀ (1 − u J) En = A − u D`. `det(1 − u J)` is a Schur complement (`det_fromBlocks_one₁₁`).

## What it does not do

- The two integrals: the Gaussian integral over the Hermitian scalars `Φ_v` (giving `det(M − q A_U)^{−1/2}`, their
  (3.8)) and the Haar integral over the links (their §4). The theorems are the identity of the integrands.
- The cycle expansion `ζ_G(q; X) = exp Σ_k (1/k) Σ_{C reduced, |C| = k} Tr P_C(X)` (their (2.10), Wilson loops along
  reduced cycles): proved since, in its logarithmic-derivative form, in `../../plans_2026-11-15/wilson_cycles/`
  (`trace_W_pow`: `Tr(W^k)` is the sum of the Wilson loops over closed reduced paths of length `k`; `cycle_expansion`). The
  exponential form is not stated.
- No Brandt graph is built as a `Graph` here; the link to the Brandt side is `extended_ihara_regular` (for `K = 1`,
  `X = 1` the eigen-factors `1 − λ u + q u²` are `RH.WilsonPencil.pencil` at `q = 2` and the local Ihara factors of
  `RH.EsTower.ihara_root_on_circle`).

Not frozen, not in `dag/nodes.yaml`; filed in `dag/backlog.tsv`.
