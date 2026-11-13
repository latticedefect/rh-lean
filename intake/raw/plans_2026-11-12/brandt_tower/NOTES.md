# Inhabitants of `RH.BrandtTower` from the sealed level certificates, and the dictionary's mass gap on them

Task (coordinator, from `dag/STATE.md` §4, row "Yang–Mills positivity"): the route has `RH.YMDictionary.finite_massGap`
on every `RH.BrandtTower p` (`../../plans_2026-11-11/ym_dictionary/`) and the door `RH.YMPositivity.rh_of_brandt_realisations`
(`../../plans_2026-11-11/ym_positivity/`), and no `RH.BrandtTower` instance existed. This folder builds inhabitants and
applies `finite_massGap` to them.

## What `RH.BrandtTower p` asks (sealed, `Definitions/Def_RH_BrandtTower_Tower.lean`)

`H`, `T : ℕ → Matrix (Fin H) (Fin H) ℂ` for **every** `n`, weights `> 0`; `T 1 = 1`, real entries, `T (mn) = T m T n`
for coprime `m, n`, the Hecke recursion at every prime `ℓ ∤ p`, Eichler self-adjointness, the photon law `T n 𝟙 = σ₁(n) 𝟙`
for `n` prime to `p`, **Ramanujan at every prime `ℓ ∤ p` on the photon-orthogonal space**, `p` prime, and `T p` an
involution commuting with all `T n`, with `T (p m) = T p T m` and `T p 𝟙 = 𝟙`. No field ties `T` to quaternion ideal
classes: the structure does not distinguish a Brandt module from any other family with these laws.

## What the sealed certificates supply (`Definitions/Def_RH_Tower_FillM8.lean`)

At each of the 58 primes `11 ≤ q ≤ 293`: `B₂(q)` (integer), masses, the involution `fr`, the checks `Good q`, and an
`LDLᵀ` certificate of `s·M(8 − B₂²) + m mᵀ ≥ 0` (`RamCert.Good`). Only the Hecke operator at `2`. Nothing at odd primes.

## The construction (`CertTower.lean`, namespace `RH.CertTower`)

For a certificate `c` with `c.Good q`, `r.Good c`, `q` prime, `q ≠ 2`: `RH.CertTower.tower hq hq2 hg r hr : RH.BrandtTower q`
with `H = n`, weights `1/mᵢ`, and

    T k = F^{v_q(k)} · U_{v_2(k)}(B₂) · (σ₁(r)·P + σ₀(r)√r·Q),   r = the part of k prime to 2q,

`F` the permutation matrix of `fr`, `U` the Hecke polynomials in `B₂` (`U 0 = 1`, `U 1 = B₂`, `U(k+2) = B₂U(k+1) − 2U(k)`),
`P` the mass-orthogonal projection on the photon, `Q = 1 − P`; mapped to `ℂ`. Every field is proved:

- Ramanujan at `ℓ = 2` from the `LDLᵀ` certificate as a quadratic-form bound (`ram_two_real`: on real photon-orthogonal
  `x`, `|Σ mᵢ xᵢ(B₂x)ᵢ| ≤ 2√2 Σ mᵢxᵢ²`, via `Σ mᵢ(B₂x)ᵢ² ≤ 8 Σ mᵢxᵢ²` and `0 ≤ Σ mᵢ((B₂x)ᵢ ± 2√2 xᵢ)²`), carried to complex
  vectors by real and imaginary parts (`eip_toC`, `cusp_re_im`); from the sealed `qform_ldl_nonneg`, `map_ldl`, `map_qN`.
- At primes `ℓ ∤ 2q`, `T ℓ = (ℓ+1)P + 2√ℓ Q` (`tower_T_standin`): **a stand-in, not Brandt data**. Its cusp eigenvalue
  `2√ℓ` meets the Ramanujan bound with equality; the local recursion `λ(ℓ^k) = (k+1)ℓ^{k/2}` (Satake parameters
  `(√ℓ, √ℓ)`) is what makes `σ₀(r)√r` multiplicative and Hecke-recursive.

What is certificate data in the tower: `tower_T_two` (`T 2 = B₂(q)`), `tower_T_two_pow` (`T 2ᵏ = U_k(B₂)`),
`tower_T_level` (`T q = F`), `tower_weight`, `tower_H`, and `tower_T_photon` (`T k 𝟙 = σ₁(k')𝟙`, `k'` the part prime to
`q`, every `k ≠ 0`). What is not: `T ℓ` on the cusp space for `ℓ ∤ 2q` (`tower_T_standin`).

**Level 13** (`c13`: dimension 1, `B₂ = [3]`): `tower13_T` proves `T k = σ₁(k')·1` for every `k`, and
`tower13_cusp_zero` that the photon-orthogonal space is zero, so the stand-in never acts. (That this is the Brandt
module of the one-class level 13, `S₂(Γ₀(13)) = 0`, is the theory; it is not checked in Lean, which has no Brandt
matrices from quaternion orders here.)

## The mass gap (`CertTowerGap.lean`)

`JaffeWittenGap B ℓ` names `finite_massGap`'s five-part conclusion. Applied to the towers:

| statement | what it says |
|---|---|
| `tower_massGap` | `JaffeWittenGap (tower …) ℓ` at every prime `ℓ ∤ q` (at odd `ℓ` it is about the stand-in: its cusp eigenvalue of `H_ℓ` is `(√ℓ − 1)²`, the bottom of the band) |
| `tower_ham_two` | `ham (tower …) 2 = 3·1 − B₂(q)` |
| **`cert_massGap_two`** | for every certified level, with `H₂ = 3·1 − B₂(q)` and `⟨u,v⟩ = Σ mᵢ ūᵢ vᵢ`: `H₂` self-adjoint, `≥ 0`, kernel the photon line, `(√2−1)² > 0`, every eigenvalue `0` or real in `[(√2−1)², (√2+1)²]`; the statement names only the certificate (no stand-in) |
| `levelBundle_prime`, `levelBundle_cert_massGap_two`, `levelBundle_tower` | from a sealed `LevelBundle q` |
| **`levelPrimes_cert_massGap_two`**, **`levelPrimes_towers`** | at each of the 58 sealed levels (through `RH.FillM8.tower_levels`): a certificate of dimension `ssCount q` with the certified gap; its tower with `T 2 = B₂` and `JaffeWittenGap … 2` |
| `tower11`, `c11_B`, `tower11_T_two`, `tower11_cusp_eigen`, **`tower11_massGap`** | level 11: `T 2 = [[0,3],[2,1]]`, `H₂(3,−2) = 5(3,−2)`, `JaffeWittenGap tower11 2`, and `(√2−1)² ≤ 5 ≤ (√2+1)²` from its spectral clause (`−2 = a₂` of the level-11 newform is the theory, not Lean) |
| `tower13_massGap` | `JaffeWittenGap tower13 2`; empty, the cusp space being zero |
| `tower167`, `tower167_massGap` | level 167 (dimension 15): `JaffeWittenGap tower167 2` |

## Axiom lines

`CertTower.out` (11 lines) and `CertTowerGap.out` (16 lines): every line `[propext, Classical.choice, Quot.sound]`;
no errors, no warnings. Printed: `ram_two_real`, `eip_toC`, `tower`, `tower_T_two`, `tower_T_two_pow`, `tower_T_level`,
`tower_T_photon`, `tower_T_standin`, `tower13`, `tower13_T`, `tower13_cusp_zero`; `tower_massGap`, `tower_ham_two`,
`cert_massGap_two`, `levelBundle_prime`, `levelBundle_cert_massGap_two`, `levelBundle_tower`,
`levelPrimes_cert_massGap_two`, `levelPrimes_towers`, `tower11`, `c11_B`, `tower11_T_two`, `tower11_cusp_eigen`,
`tower11_massGap`, `tower13_massGap`, `tower167`, `tower167_massGap`.

## What is missing

1. **Brandt matrices at odd primes.** `BrandtTower` needs `T ℓ` at every prime; the repository certifies only `B₂(q)`.
   A tower all of whose operators are Brandt matrices needs `B_ℓ(q)` for every prime `ℓ ∤ 2q` with multiplicativity,
   the recursion, and commutation with `B₂(q)` and `fr`. Not in the DAG. (`plans_2026-11-07/fold_rungs/Euler23.lean`
   has theta-series coefficients of level 23 up to `n = 100`, not matrices.)
2. **Ramanujan at every prime.** The field quantifies over all primes `ℓ ∤ p`; a certificate covers one prime. The
   general bound is the theory the field's own docstring cites (Deligne 1974; at weight 2, Eichler–Shimura with Weil).
   Even with all `B_ℓ(q)`, a finite list of certificates cannot fill the field.
3. Hence, except at level 13, every inhabitant here is certificate data at `2` and `q` and a stand-in elsewhere. What
   `finite_massGap` says at `ℓ = 2` is about the certified `B₂(q)` (`cert_massGap_two`); at odd `ℓ` it is about the
   stand-in.
4. **For the door `rh_of_brandt_realisations`** (not applied here): it takes a sequence of towers and maps of the windows
   into them. The sealed levels give 58 towers, of dimension at most `ssCount 293 = 25`. A remark, not a Lean proof:
   a pointwise limit of Gram kernels of rank at most `N` has rank at most `N` (the `(N+1)`-minors are continuous and
   vanish), so a sequence drawn from these levels can realise only a Weil kernel of rank at most 25 at each level `x`.
   Unless the Weil kernel has rank at most 25 at every level above `7/2`, the door needs towers of unbounded
   dimension: certificates at infinitely many levels, or a general construction of `B₂(q)` with its Ramanujan bound.
   `tower` takes any certificate, so each new certified level is a new inhabitant with no further proof.

## Running

From the repository root, one Lean process at a time:

    sh intake/raw/plans_2026-11-12/brandt_tower/build.sh        # CertTower + FiniteMassGap → .lake/intake_build_btower/
    sh intake/raw/plans_2026-11-12/brandt_tower/test.sh CertTowerGap

`build.sh` compiles `../../plans_2026-11-11/ym_dictionary/FiniteMassGap.lean` unmodified as module `FiniteMassGap`.
Not frozen.
