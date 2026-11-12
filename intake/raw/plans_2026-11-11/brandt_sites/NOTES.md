# Brandt sites and Brandt ferromagnets on the Lee–Yang doors

Tom 2026-11-11: "B₂(167) Ihara graph" was stopped; then "go for it" on the Brandt sites door, item 2 of the build order
in `dag/plans/2026-11-10_wire_routes.md` ("a door file to write: the Ramanujan-bounded sites and the Brandt ferromagnets
… as members of the Lee–Yang families; their convergence to `Ξ`").

## What it applies (read in Lean before writing)

- Sealed `RH.FillM8.BrandtCert` (`Definitions/Def_RH_Tower_FillM8.lean`): integer data of a level (`B₂(q)`, masses,
  Fricke involution) with the decidable checks `Good q` (dimension, mass formula, nonnegative entries, row sums 3, mass
  self-adjointness, Fricke) and a Ramanujan `LDLᵀ` certificate `RamCert` with `Good`. Sealed instances at all 58 primes
  `11 ≤ q ≤ 293`: `RH.FillM8.goodN` / `good23`, `good47`, … (`cN.Good N`), `RH.FillM8.ramN` (`rN.Good cN`),
  `RH.FillM8.bN` (`LevelBundle N`).
- Sealed `RH.FillM8.BrandtCert.ramanujan_sq`: a photon-orthogonal real eigenvalue `λ` of a certified `B₂` has `λ² ≤ 8`.
- Sealed `RH.ConnectLeeYang.rh_of_siteProd_approximants` (`c² ≤ 4` sites) and `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal`
  (`J ≥ 0`, symmetric); their Vitali forms from `../vitali_leeyang/VitaliLeeYang.lean`, compiled as a module by
  `build.sh` into `.lake/intake_build/` (gitignored).
- Checked against the no-go: `plans_2026-11-10/coupled_nogo/CoupledNoGo.lean` proves only that unnormalised
  prime-fugacity stages `primonZ` in `s` never converge to `ξ` on `Re s > ½`. The doors here have free constants `C k`,
  free scales `σ k` and converge to `Ξ` in `t`; that bound does not reach them.

## What the file proves

`BrandtSites.lean`, compiled by `test.sh` after `build.sh` (`BrandtSites.out`: no errors, no warnings, 9 axiom lines
`[propext, Classical.choice, Quot.sound]`). Namespace `RH.BrandtSites`.

| statement | what it says |
|---|---|
| `site_sq_le_four` | `λ² ≤ 8 ⇒ (λ/√2)² ≤ 4` |
| `brandtCert_site_sq_le_four` | on a certified level, a photon-orthogonal eigenvalue `λ` of `B₂` gives a site `λ/√2` with `(λ/√2)² ≤ 4` |
| `site167_sq_le_four` | the same at the concrete level 167 (`good167`, `ram167`): the door's certified inputs exist |
| **`rh_of_brandtCert_sites`** | certified levels `c k`, photon-orthogonal eigenpairs `(λ k i, v k i)`, `i ∈ F k`: if `C k · ∏ (1 − (λ k i/√2) z + z²)` at `z = e^{iσ_k t}` converges locally uniformly to `Ξ`, RH |
| **`rh_of_brandtCert_sites_vitali`** | the same with the convergence replaced by `hbd` (bounds on a tail near every point) and `hseg` (convergence on one real segment) |
| `certJ`, `certJ_nonneg`, `certJ_symm` | the Brandt ferromagnet `(B + Bᵀ)/6` of a certified level is nonnegative and symmetric |
| **`rh_of_brandtCert_ferromagnets`**, **`_vitali`** | if the centred diagonal Ising approximants of these ferromagnets converge to `Ξ` (or satisfy `hbd`, `hseg`), RH |

So on this route the free half (Ramanujan, ferromagnetic couplings) is discharged by the sealed certificates; the
open input is the convergence alone, in the Vitali split.

## What the open input asks (a derivation, not in Lean)

`1 − c e^{iu} + e^{2iu} = e^{iu}(2 cos u − c)`, so the site product at `z = e^{iσt}` is `e^{iσ|F|t} ∏ (2 cos σt − λ_i/√2)`.
With `λ_i = 2√2 cos θ_i` (`θ_i` the Satake angle), its zeros are `t = (±θ_i + 2πm)/σ`. Convergence to `Ξ` therefore asks
the Satake angles of the chosen Brandt eigenvalues, divided by `σ_k`, to approach the zeros `γ_j` of `ζ`. The receipt
`compute/receipts/2026-11-10_leeyang_tied_scale` built this product with `c_j = 2 cos(σγ_j)` from the zeros themselves
(exact for `M ≤ 6`); here the `c` must come from Brandt spectra. Whether any choice of certified levels and eigenvalues
does that is the attack point; nothing here tests it.

## Not done

No convergence is shown or tested. `certJ c167` is not compared with the sealed `RH.Ruelle.Brandt167.J167` (same
formula, possibly a different ordering of the vertices). The level-23 Ramanujan bounds at the primes `q ≤ 100`
(`plans_2026-11-07/fold_rungs/Euler23.lean`, sites across Hecke primes rather than across eigenvalues) are not used.
Not frozen; filed in `dag/backlog.tsv`.

## The Satake-angle reading (2026-11-12)

Tom: "think about this we have the satake angle", "yes record it". A reading built from the sealed statements named and one
measurement. The density point is an argument from a theorem (Serre's equidistribution of Hecke eigenvalues), not a Lean
proof.

- **What the door's zeros are.** `siteProd F c z = ∏ (1 − c_i z + z²)` with `c_i = λ_i/√2 = 2 cos θ_i`, `θ_i` the Satake angle
  of the eigenvalue `λ_i` at the Hecke prime 2 (real by the sealed Ramanujan bound). With `z = e^{iσt}` each factor vanishes
  at `t = (±θ_i + 2πk)/σ`.
- **A whole module at one prime cannot converge to `Ξ`.** Over all forms of a Brandt module the angles at one prime
  equidistribute as the level grows (Plancherel / Sato–Tate). `compute/receipts/2026-11-12_born_exact` measured it at
  levels 101 … 3001: its periodised frequencies are exactly these zeros with `σ = log 2`, and their weight grows with the
  dimension and is flat per dimension. So the product over every form has zeros spread evenly in `t`, with density growing
  with the dimension, while `Ξ`'s zeros have density `(1/2π) log(t/2π)`. The door's open input is therefore a choice of
  `F_k` (and `σ_k`) made without the zeros; a choice that uses them is the tied-scale construction
  (`compute/receipts/2026-11-10_leeyang_tied_scale`).
- **A cusp form has no frequency; the photon does.** `θ_f(p)/log p` changes with `p`. The photon's angle is `i·½ log p` at
  every prime (`θ/log p = i/2`), which is why it carries `ζ` exactly: `RH.CascadeBridge.photon_carries_zeta`,
  `RH.BornPhoton.bornWitnessExact_photon`. A definite (Brandt) module has no other Eisenstein data, so it sees `ζ` only at
  its pole.
- **Across primes.** Sites across the primes `p ≤ x` for one form give the zeros of that form's `L(f, s)` (GRH for `f`),
  not `ζ`'s. The across-primes data is in intake but not used by any door: `plans_2026-11-07/fold_rungs/Euler23.lean`,
  Ramanujan at the primes `q ≤ 100` for level 23. `ζ` enters the cusp side only through `L`-functions over all primes: the
  Rankin–Selberg factor `Σ |λ_f(n)|² n^{−s} = ζ(s) L(Sym² f, s)/ζ(2s)`, and the trace formula's photon and class-number
  (`L(1, χ_D)`) terms. These give `ζ` as a factor, or equidistribution with explicit errors, not `ζ`'s zeros at cusp angles.
- **Where `ζ`'s zeros are Satake data.** In the continuous spectrum of the modular surface. `E(·, s)` has angle
  `−i(s − ½) log p` (the photon is `s = 1`); `ζ`'s zeros are the scattering resonances `s = ρ/2` (sealed
  `RH.Paths.Scattering.isPole_phi_iff`: a pole of `φ` in `0 < Re s < ½` exactly where `ζ(2s) = 0`;
  `rh_iff_resonances_quarter`). Formally the angle there is `(γ/2 + i/4) log p` for `ρ = ½ + iγ`, so RH says every
  resonance has imaginary Satake part `¼ log p`, half the photon's `½ log p`. This is a restatement of the sealed door, not
  progress; it is on the Kerr route (`KerrComplexTime` uses `rh_iff_resonances_quarter`).
