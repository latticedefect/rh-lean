# alpo_digest: the digest of the outside proof against the record's doors (2026-11-22)

Tom: "this is a digest of alpogee proof how close was I on the path". The digest is `paper/riemann_hypothesis.pdf` (55 pages,
"Dirichlet L-functions and the critical line"); the write-up is `paper/digest_vs_path_2026-11-22.md`. No Lean here.

`scratch/`:
- `digest_map.md`: the digest's route as codes A1 … I1 and the grades S W M N E O T given to the graders.
- `doors.json`: every door of `dag/ROUTES.md` §2 with its hypothesis lines (`assemble.py --doors`).
- `door_dates.json`: the first commit of each door's `Theorems/` module (`assemble.py --dates`).
- `doors_vs_digest.tsv`: one row per hypothesis line of every door (2,658 rows), with code, grade and a note, written by four
  Opus agents from the Lean definitions; their reading, not Lean facts.
- `assemble.py`, `assemble.out`: the checks and counts of the write-up's §6, the scan for false one-variable hypotheses, and
  its appendix.

Also here (2026-11-22, Tom: "not even from the lean not jsut the route paths"):
- `tower_search_rhlean.md`: every Lean file of this repository (`.lake/` and `plans_2026-11-21/alpo_topshape/` excluded,
  `yangmills_ym` left out as gauge theory) searched for a tower in the digest's sense; 39 candidates, none.
- `tower_search_newphysics.md`: the same for `new-physics` (read only; third-party copies excluded); 25 candidates, none.
Both written by Opus agents from the Lean definitions; summarised in the write-up's §7.

Door for the comparison above: none (a comparison, no Lean statement). The Lean on the digest is the next section.

## The digest read again: its analytic quantity against deep RH, its fields on the ladder (`DigestLinks.lean`; Tom: "read: paper/riemann_hypothesis.pdf")

All 55 pages read again, for the math that touches the deep RH chain (`hecke_touch/`) and the dimension ladder
(`RH.GreenLadder`). `DigestLinks.lean` (namespace `RH.DigestLinks`) is built by `build_digestlinks.sh`, about 20 s. It compiles
`hecke_touch/TwistedPsi.lean` and `GreenLadder.lean` to the oleans `RH_TwistedPsi` and `RH_GreenLadder`, then elaborates
against the outside tree (`.lake/alpo_topshape_scratch`) and `RH_ExplicitPull`. `DigestLinks.out`: no errors, no `sorry`, all
17 printed theorems on `[propext, Classical.choice, Quot.sound]`.

**The digest's quantity is downstream of deep RH, and GRH's strength.**
- `psi0_eq`: the outside tree's `PI.psi0` is the deep RH chain's `ψ₀`, by `rfl`.
- `G_eq_tail`: the digest's (3.8), `G_χ(y) = −y ∫_y^∞ ψ₀(χ, u)/u² du` for primitive `χ`, `y ≥ 1`. The outside tree proves it
  (`QH.g_integral`).
- `norm_G_le`: a bound `‖ψ₀(u)‖/u² ≤ w(u)` past `y` gives `‖G_χ(y)‖ ≤ y ∫_y^∞ w`.
- `tail_log`, `tail_log2`: `∫_y^∞ log u · u^{−3/2} = 2y^{−1/2}(log y + 2)` and
  `∫_y^∞ log² u · u^{−3/2} = 2y^{−1/2}(log² y + 4 log y + 8)`.
- `G_littleO_of_deepRH`: deep RH for `χ` (`PsiLittleO`) gives `G_χ(y) = o(√y log y)`.
- `G_bigO_of_grh`: GRH for `χ` gives `G_χ(y) = O(√y log² y)`, through `psi_grh_bound`.
- `G_rpow_of_grh`: so GRH gives `‖G_χ(y)‖ ≤ y^{1/2+ε}` for every `ε > 0` at all large `y`. That is the digest's output (1.3),
  two-sided and at every `y`. With its Theorem 2.2 (`landau_window`) the output is exactly GRH's strength.
- `G_sqrt_of_grh`: GRH for `χ` gives `‖G_χ(y)‖ ≤ K √y` for every `y ≥ 1`, with `K = 6K₁`. By parts in (3.8) against
  `Ψ₁(u) = ∫₁^u ψ₀`, with `RH.TwistedPsi.integral_cpow_mul_psi0` at `r = −2` and `RH.PsiOne.psiOne_bound`
  (`‖Ψ₁(u)‖ ≤ K₁ u^{3/2}`). The two boundary terms are each at most `K₁ y^{−1/2}`, the integral at most `4K₁ y^{−1/2}`.
- `G_littleO_of_grh`: so GRH alone gives `G_χ(y) = o(√y log y)`, the conclusion of `G_littleO_of_deepRH`. The digest's
  quantity carries no information about deep RH.
- `budget_blind`: `√x log² x ≤ x^{1/2+ε}` for every `ε > 0` eventually, yet `√x log² x/(√x log x) → ∞`. An output of the
  digest's form, "for every `ε`, `≤ x^{1/2+Cε}`", is met by a function one `log x` above deep RH's scale.

Quick test `scratch/g_zeros.py` (`g_zeros.out`, run with `sage -python`), for ζ, primes to `10⁷`, the first 300 zeros. The
digest's (2.3) puts residue `−1/(ρ(ρ − 1))` at each zero and `log 2π` at `s = 0`. So on the line
`G₁(y) = log 2π + √y Σ_ρ y^{iγ}/|ρ|²` up to `O(y^{−2})`.
- The zero sum matches `G₁` from the primes to within the 300-zero truncation: at `y = 10⁷`, `27.864` against `27.811`.
- `|G₁(y) − log 2π|/√y` stays at most `0.0156` for `y ≤ 10⁷`. Under RH it is at most `Σ 1/|ρ|² = 2 + γ − log 4π = 0.0462`.
- Deep RH's `ψ₀` carries the same zeros with weights `1/|ρ|` (`ExplicitPull.norm_zsum_grh`), a sum that does not converge
  absolutely. `G` is one integration order up: weights `1/|ρ|²`, absolutely convergent, bounded by `0.0462 √y` whatever the
  zeros' ordinates do.
- So GRH alone gives `G = O(√y)`, sharper than `G_bigO_of_grh`: `G_sqrt_of_grh`, by parts against `Ψ₁` (no explicit formula
  for `G` needed). The numbers here put the constant for ζ near `0.0462`.

Reading (not in Lean). With `u = y e^t`, `G(y)/√y = −∫_0^∞ P(log y + t) e^{−t/2} dt` for the pixel `P(v) = ψ₀(e^v) e^{−v/2}`.
The digest averages the pixel forward in log-time with the fixed kernel `e^{−t/2}`. `RH.StoppedHole` needs the flow time
taken to 0 uniformly. The digest never shrinks its kernel. Its thresholds also go through Siegel's theorem (its §3, "its possible
ineffectivity affects the threshold for `Y`"), so `ε` cannot be sent to 0 with `x`.

**Where the digest's square root comes from.**
- `tower_half`: `x/m + m ≥ 2√x`, equality exactly at `m = √x`. In the digest's Proposition 10.2 the size bound over
  `r_T m b` has the terms `a_E/(mb) ≤ 2x/m` (source slope per tower step) and `2(n/r_T) m x^ε ≤ 4m x^{9ε/8}` (the tower's
  multiplicity). They balance at tower length `m ≈ x^{1/2}`.
- `tower_exponent_half`: for a tower of length `x^a`, `max(x^{1−a}, x^a) ≥ x^{1/2}` with equality exactly at `a = ½`.

**The digest's finite fields on the ladder** (`RH.GreenLadder`'s photon on the ladder of a prime `g`).
- `momentum_card_units`: the momentum `g^d − 1` at `d` touches is `|𝔽_{g^d}ˣ| = |GL₁(𝔽_{g^d})|`. It is the modulus of the
  digest's Frobenius-orbit congruence (its Lemma 6.4) on an orbit of length `d`.
- `energy_card_rootsOfUnity`: the energy `g^d + 1` is the number of `(g^d + 1)`-th roots of unity in `𝔽_{g^{2d}}`, the norm-one
  torus `U₁(𝔽_{g^d})`. The digest's towers are on unitary groups, and at a prime inert in its CM field the local `U₁` is this
  torus.
- `energy_mul_momentum_card`: `E · P = |𝔽_{g^{2d}}ˣ|`, the norm sequence `U₁ → 𝔽_{q²}ˣ → 𝔽_qˣ` in orders. With `flip_odd`, the
  flip `g ↦ −g` that swaps `E` and `P` on odd rungs is Ennola's swap of `GL₁` and `U₁`.
- `jet_capacity`: the digest's local jet capacity `Σ_{i odd} p^{−i} = p/(p² − 1)` (its (6.4), (6.7)) is `p` over the momentum
  at two touches, `|𝔽_{p²}ˣ|`.

What this says about deep RH: the digest proves GRH at GRH's own strength. Its quantity sees the zeros one integration order
up (GRH already puts it at `√y`, `G_sqrt_of_grh`), its losses are powers `x^{Cε}`, and its thresholds are ineffective. None
of the three reaches the `log x` precision of `ψ₀` that deep RH asks for. Not done: the change of variables putting `G` in
`RH.StoppedHole`'s pixel form; the digest's §§5–9 constructions, which are GRH machinery.
