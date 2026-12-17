# e8_anisotropy: E8's first break of round symmetry is Ramanujan's τ (2026-12-14)

Tom, 2026-12-14: "Put it all in". This piece: E8's first break of round symmetry is Ramanujan's `τ(n)`.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/E8Anisotropy/E8Anisotropy.lean`, module
`Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy`, namespace `RH.E8Anisotropy`. It imports Mathlib, `Vendor.Dec12.Designs`
(`RH.GluedGenus`: `InE8Dbl`, `e8RootsDbl`, `halve`, `e8Roots`, `sphereMoment`, `IsDesign`, `halve_dot_vendored`) and
`Vendor.Whole.Nov17.LeechLock` (`RH.LeechLock.tau`, the `q`-coefficients of Mathlib's `Δ`, with `tau_one`, `tau_two`,
`tau_three`). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). It is not yet in `Vendor.lean` (a shared file; the
parent session runs `sh scripts/mk_roots.sh`). `Axioms.lean` here prints the axioms of its theorems into `axioms.out`.

Built with `lake build Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy` (39 s, peak 9.7 GB resident, of which about 6 GB
is loading Mathlib). `Axioms.lean` prints all 58 theorems: 54 depend on `[propext, Classical.choice, Quot.sound]`, the
four `appendLeft_apply`, `appendRight_apply`, `appendLeft_zero`, `appendRight_zero` on `[propext, Quot.sound]`. No
`sorry`, no `native_decide`; the counts are `decide +kernel`.

## Source

`new-physics/thesis_final`, read from a read-only copy in a session scratchpad
(`/private/tmp/claude-501/s/824713970963/scratchpad/np/thesis_final/`; the source is the `new-physics` repository):
- Ch 4 §4.1.4c, `04_substrate/chapter.md` lines 825–852: Venkov's design strengths at the cascade rungs
  (`E8`: 7, `E8 ⊕ E8` and `D16⁺`: 3, Leech: 11), measured by Gegenbauer sums; "isotropy holds through degree 7 with
  first anisotropy at 8".
- Ch 8 §8.3.7, `08_gauge_group_fcc/chapter.md` lines 1317–1345: the 7-design theorem for the 240 roots, and the exact
  eighth moment `57/2` along a coordinate axis (39 along a root), so the first anisotropy does occur at degree 8.

The thesis stops at "the first anisotropy is at degree 8". This module measures it on every shell up to norm 6 and
identifies it: the defect is `−(3/2) τ(n)`.

## What it says

`S_n` = the `E8` vectors of norm `2n` (`e8Shell n`); `D(n) = ∑_{S_n} x₁⁸ − |S_n| n⁴/8` (`defect8 (2n) (S_n) e₁`; the
sphere's `E[x₁⁸] = 1/128` on `ℝ⁸`, so the round value is `|S_n| (2n)⁴/128`).

| Theorem | Statement |
|---|---|
| `mem_coordRange`, `mem_cands` | the candidate coordinates: `a ∈ coordRange B ↔ −B ≤ a ≤ B`; `cands r B N` adds `a ≡ r (mod 2)`, `a² ≤ N` |
| `mem_parShell` | the enumeration is exact for every norm: `x ∈ parShell r B k N S` iff every coordinate is `≡ r (mod 2)` and in `[−B, B]`, `∑ xᵢ² = N`, `∑ xᵢ ≡ S (mod 4)` |
| `coord_bound`, `mem_dblShell` | `∑ xᵢ² ≤ B²` puts every coordinate in `[−B, B]`; so for `N ≤ B²`, `x ∈ dblShell k B N` iff all coordinates even or all odd, `∑ xᵢ ≡ 0 (mod 4)`, `∑ xᵢ² = N` |
| `card_parShell`, `dblShell_card`, `sum_pow_parShell_succ`, `dblShell_sum_pow`, `consEmb_pairwiseDisjoint` | the count of a shell is `shellCount`, the same recursion on numbers; a moment `∑ y₁ᵐ` is `∑_a (count with y₁ = a)·aᵐ` |
| `mem_e8ShellDbl` | `y ∈ e8ShellDbl n ↔ InE8Dbl y ∧ ∑ yᵢ² = 8n` (doubled coordinates, every `n`) |
| `mem_e8Shell` | `v ∈ e8Shell n ↔ IsE8 v ∧ v·v = 2n`, `IsE8 v` = `v` is half of some `y` with `InE8Dbl y` |
| `e8ShellDbl_card_one/two/three`, `e8Shell_card` | `|S_1|, |S_2|, |S_3| = 240, 2160, 6720` |
| `e8ShellDbl_one`, `e8Shell_one` | the first shell is `RH.GluedGenus.e8RootsDbl` / `e8Roots` |
| `e8ShellDbl_moment_one/two/three`, `e8Shell_moment` | `∑ y₁⁸ = 7296, 1115136, 17321472` over the doubled vectors; `∑ x₁⁸ = (∑ y₁⁸)/256` |
| `sphereMoment_eight_eight` | `sphereMoment 8 8 = 1/128` |
| `defect8_eq_zero_of_isDesign` | a design of strength `≥ 8` has zero degree-8 defect in every direction |
| `e8_defect` | `D(n) = (∑ y₁⁸)/256 − |S_n| n⁴/8`, every `n` |
| `e8_defect_one/two/three` | `D(1), D(2), D(3) = −3/2, 36, −378` |
| `e8_defect_one_tau/two_tau/three_tau`, `e8_defect_eq_tau` | `D(n) = −(3/2) τ(n)` for `1 ≤ n ≤ 3`, in `ℂ`, `τ = RH.LeechLock.tau` |
| `e8Shell_not_isDesign_eight` | `S_1, S_2, S_3` are not spherical 8-designs |
| `mem_d16PlusRootsDbl`, `mem_e8e8RootsDbl`, `append_mem_e8e8` | the doubled roots of `D16⁺` and of `E8 ⊕ E8` are exactly the lattice vectors of norm 2 (`InD16PlusDbl`, `InE8E8Dbl`) |
| `e8_count_small`, `e8_dbl_small`, `e8_eq_zero_of_lt` | no `E8` vector has doubled norm `1, …, 7`; one below 8 is zero |
| `d16PlusRootsDbl_card`, `e8e8RootsDbl_card` | 480 roots each |
| `e8ShellDbl_moment_four_one`, `d16PlusRootsDbl_moment`, `e8e8RootsDbl_moment` | `∑ y₁⁴ = 576` (`E8` roots), `960` (`D16⁺`), `576` (`E8 ⊕ E8`), so `∑ x₁⁴ = 60, 36` in rank 16 |
| `sphereMoment_sixteen_four`, `defect4_eq_zero_of_isDesign`, `defect4_roots` | `E[x₁⁴] = 1/96` on `ℝ¹⁶`; the degree-4 defect of a root set is `(∑ y₁⁴)/16 − |S|/24` |
| `e8e8_defect`, `d16Plus_defect`, `e8e8_defect_tau`, `d16Plus_defect_tau` | the degree-4 defects of the roots: `16 = 16 τ(1)` (`E8 ⊕ E8`), `40 = 40 τ(1)` (`D16⁺`) |
| `milnor_pair_degree_four` | same number of roots, different degree-4 defects, and neither root set is a 4-design |
| `sum_sixteen`, `appendLeft_apply`, `appendRight_apply`, `appendLeft_zero`, `appendRight_zero`, `halve16_injective` | bookkeeping for `ℤ¹⁶ = ℤ⁸ × ℤ⁸` and halving |

How the kernel is used: the shells are built coordinate by coordinate (`parShell`: first coordinate `a` with `|a| ≤ B`,
`a² ≤ N`, then the vectors of norm `N − a²`, carrying the coordinate sum mod 4), so no box of `9⁸` is enumerated and no
filter is needed. Membership is proved structurally for every norm. The counts and moments are proved for a general
shell (`dblShell_card`, `dblShell_sum_pow`) and only the resulting numbers (`shellCount`, a recursion on integers) go to
`decide +kernel`; no count or moment evaluates a vector. Two things learned on the way: a single 6720-term `Finset.sum`
over the vectors hits the kernel's recursion limit; and `rw` chains on the closed shell-3 terms made the kernel re-run
the whole count (14 s, several GB per step), so the closed counts are joined to the general lemmas by `Eq.trans`. The
file sets `Elab.async false` so the two shell-3 counts (about 12 s each) run one at a time.

## Numerical receipt

`compute/receipts/2026-12-14_e8_anisotropy/` (script `compute/sage/e8_anisotropy/e8_anisotropy.py`, `τ` from Sage's
`delta_qexp`): VERDICT positive. `D(n) = −(3/2) τ(n)` for `n = 1, …, 10` (shells 1–4 by enumeration, 1–10 by
representation counts, agreeing on 1–4); the Lean numbers above; and in rank 16 the degree-4 defects are `16 τ(n)`
(`E8 ⊕ E8`) and `40 τ(n)` (`D16⁺`) for `n = 1, …, 7`.

## Proved, and only read

Proved (Lean, kernel): the three `E8` identities `D(n) = −(3/2) τ(n)`, `n = 1, 2, 3`, on the actual lattice vectors of
those norms, with `τ` Mathlib's `Δ` coefficients; the rank-16 shell-1 defects `16` and `40`.

Computed, not proved: `D(n) = −(3/2) τ(n)` for `n = 4, …, 10`, and the rank-16 ratios `16`, `40` for `n = 2, …, 7`
(the receipt).

Read, not proved:
- The reason (Venkov; Hecke–Schoeneberg): for a harmonic polynomial `P` of degree `d`, `∑_{x ∈ L} P(x) q^{x·x/2}` is a
  modular form of weight `rank/2 + d`, a cusp form when `d > 0`. For `E8`, `d = 8`: weight 12, so a multiple of `Δ`; the
  defect along `e₁` is the coefficient of the harmonic part of `x₁⁸`, so `D(n) = c τ(n)` for all `n`, with `c = −3/2`
  fixed by `n = 1`. Mathlib has no harmonic theta series, so the general statement is not in Lean.
- The 7-design property of the shells `S_2, S_3` (the vanishing of the degree 2, 4, 6 defects): Venkov again (weights
  6, 8, 10 have no cusp forms). For `S_1` the tree has Delsarte's test (`e8_isDesignDelsarte_seven_vendored`); its
  equivalence with the moment form is cited there, not proved.
- The ladder: rank 16 breaks at degree 4 (weight `8 + 4 = 12`, so again a multiple of `Δ`: `16 τ(n)` and `40 τ(n)`); the
  Leech lattice breaks at degree 0, its theta series itself carrying `Δ` through the 691 form `E₁₂ − (65520/691) Δ`
  (`RH.LeechLock`). Each `ε⁴`-compression (rank `8 → 16 → 24`, weight `4 → 8 → 12`) lowers the first anisotropy degree by 4,
  so that `weight + degree = 12` at every rung. Only the rank-16 shell-1 numbers are in Lean.

## Not done

- `n ≥ 4` in Lean: shell 4 has 17520 vectors; not attempted.
- Rank-16 shells `n ≥ 2` in Lean (61920 vectors at `n = 2`); the receipt has them.
- Not wired into a route: no door in `dag/ROUTES.md` applies these theorems yet. Shared files (`Vendor.lean`,
  `dag/STATE.md`, `dag/backlog.tsv`, `scripts/intake_modules.tsv`, `scripts/viewer.py`, `compute/INDEX.md`) were left
  to the parent session.

## The degree-3 fibres (draft v9, in `drafts/`)

`drafts/E8Anisotropy.v9.lean` (from a session scratchpad, 2026-12-17) has 11 theorems the tree module does not:
- `cands_three_even`, `cands_three_odd`;
- `e8_fiber_three_{m4,m2,0,2,4,m3,m1,1,3}`.

They split the 6720 norm-6 `E8` vectors by first coordinate: `84/840/1288/840/84` and `448/1344/1344/448`. It compiled
clean (`drafts/build9.log`). The draft was dropped in v11 only to save memory: the build peaked at 14.3 GB. A module
over 10 GB is said before it is built (`CLAUDE.md`), so it waits for that before going raw into the tree.
