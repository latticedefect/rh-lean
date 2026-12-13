# Von Koch's door, in the `ψ` and `lcm` forms (2026-12-12)

Tom: "build the von koch and see where it goes", after the Poincaré-sphere paper's reading (`../poincare_em/NOTES.md`), whose
p.22 box is von Koch's criterion through `log lcm(1, …, N) = ψ(N)`.

## Files

- `VonKoch.lean` (namespace `RH.VonKoch`), compiled by `build.sh` into `.lake/von_koch_scratch/` (module `VonKoch`, 11 s).
  The lake build of this checkout is absent, so `build.sh` first compiles the 36 record modules in the import closure of
  `Theorems/Thm_RH_OneSided_riemannHypothesis_of_oneSided_sharp.lean` (listed by `closure.py`) into the same folder,
  about 6 min cold. The `Theorems/` files are compiled from copies with `import Architect` and the `blueprint` attribute
  removed, since Architect is not built here.
- `VonKoch.out`: no errors, no warnings, no `sorry`.
- `Axioms.lean` → `Axioms.out`: all 7 printed theorems are on `[propext, Classical.choice, Quot.sound]`.
- `scratch/psi_ratio.py` → `psi_ratio.out`: quick test (not a receipt), `sage -python`, 2 s.

## What is proved

| Lean | statement |
|---|---|
| `LcmBound` | `∃ C X₀, ∀ N ≥ X₀, |log lcm(1, …, N) − N| ≤ C √N (log N)²` (Mathlib's `Nat.lcmUpto`) |
| `PsiBound` | `∃ C X₀, ∀ x ≥ X₀, |ψ(x) − x| ≤ C √x (log x)²` (Mathlib's `Chebyshev.psi`) |
| `lcmBound_iff_psiBound` | the two forms are the same (`ψ(N) = log lcm(1..N)`, `ψ(x) = ψ(⌊x⌋)`, `|x − ⌊x⌋| < 1`) |
| `err0_eq` | the record's sharp error `RH.OneSided.err0 x = Σ_{n ≤ x}(Λ(n) − 1)` is `ψ(x) − ⌊x⌋` |
| `err0_le_of_psiBound` | `PsiBound` gives `err0 x ≤ C' x^(½ + ε)` for all large `x`, for every `ε > 0` |
| **`riemannHypothesis_of_psiBound`** | `PsiBound → RiemannHypothesis` |
| **`riemannHypothesis_of_lcmBound`** | `LcmBound → RiemannHypothesis` (the paper's form) |
| **`riemannHypothesis_of_psi_sub_le`** | if for every `ε > 0`, `ψ(x) − x ≤ C x^(½ + ε)` for all large `x`, then RH |
| **`riemannHypothesis_of_sub_psi_le`** | if for every `ε > 0`, `x − ψ(x) ≤ C x^(½ + ε)` for all large `x`, then RH |

## Where it goes

**Downstream: onto the one-sided readers route.** All four doors apply one sealed door,
`RH.OneSided.riemannHypothesis_of_oneSided_sharp` (`Vendor/Nov15/RieszReader.lean`, Landau's one-sided theorem for the
prime sum). It needs one sign `σ` and, for every `ε > 0`, `σ · err0 x ≤ C x^(½ + ε)` for all large `x`.
- `σ = 1` gives the `ψ`, `lcm` and upper doors.
- `σ = −1` gives the lower door.

So the analytic half of von Koch was already in the record when the paper was read. My reading's "a von Koch door is the one
piece not in the record" was wrong about the substance, and is corrected in `../poincare_em/NOTES.md` §2. What is new here
is the statement in Mathlib's `ψ` and `lcm` and the wiring.

**Its input is no new attack point.** Von Koch's two-sided `√x log² x` bound is strictly stronger than the sharp door's input.
The one-sided doors here are that input restated in Mathlib's `ψ`, and either side alone suffices:
- `ψ(x) − x ≤ C x^(½+ε)`, or
- `x − ψ(x) ≤ C x^(½+ε)`.

The record's attack point on this route stays the sharp one-sided bound (`dag/STATE.md` §4, "One-sided readers"). Nothing
in the record proves any bound on `ψ(x) − x` past the trivial `|errP t| ≤ t² + 1` (`RH.OneSided.abs_errP_le`). Searched:
every theorem in `Theorems/` and `intake/raw/plans_2026-11-*` mentioning `psi`, `errP`, `err0` or Chebyshev.

**Upstream: the converse is one lemma away, but needs the outside tree.**
- `RH.ExplicitPull.psi_grh_bound` (`plans_2026-11-22/hecke_touch/ExplicitPull.lean`, on standard axioms per
  `ExplicitPull.out`) proves the bound for every primitive `χ` mod `q` with GRH for `χ` and every `u ≥ 2`:
  `|ψ₀(χ, u)| ≤ C (√u (q² log²(3q) + log²(qu)) + log²(qu²) + log(qu) + q² log²(3q))`. It comes from the outside tree's
  explicit formula (`GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`, `ExplicitFormulaRight.recip_bound`).
- `ψ₀(χ, u)` is `Σ_{n ≤ u} Λ(n)χ(n)`, less `u` for the principal character. `hecke_touch/NOTES.md:825` says `ζ` is in that
  chain as the principal character mod 1.
- At `q = 1` this would be `|ψ(u) − u| ≤ C' √u log² u` under RH, i.e. `RiemannHypothesis → PsiBound`, and with this folder,
  `RiemannHypothesis ↔ PsiBound ↔ LcmBound`.
- What is missing:
  - `psi0 (1 : DirichletCharacter ℂ 1) u = ψ(u) − u`, from the outside definition;
  - `GRHChi` at the character mod 1 from `RiemannHypothesis` (Mathlib's `LFunction_modOne_eq`; a zero with `0 < Re < 1` is
    nontrivial);
  - primitivity of the character mod 1;
  - the arithmetic `q = 1`.
- **Not done.** The outside tree is not in this checkout: `.lake/alpo` (the archive), `plans_2026-11-21/alpo_topshape/src/`
  (the gitignored copy, checkable against `MANIFEST.sha256`) and `.lake/alpo_topshape_scratch/` (its oleans) are all absent,
  so `ExplicitPull` cannot be compiled now.
- `hecke_touch/NOTES.md:1388` says no Lean proof of von Koch's pointwise bound from RH is in the record. If the `q = 1`
  reading holds, `psi_grh_bound` is that proof up to the four steps above. Not checked against the outside definition here.

## Quick test (`scratch/psi_ratio.out`)

Exact `ψ` from a sieve to `10⁷`, the sup over each `[N, N+1)` taken at its two ends:
- `max |ψ(x) − x| / (√x log² x)` is 1.056, at `x = 3`. On `[10⁶, 10⁷]` it is 0.0033, under Schoenfeld's RH constant
  `1/8π = 0.040`.
- `max (ψ(x) − x)/√x = 0.710` (at `x = 24137`).
- `max (x − ψ(x))/√x = 1.125` (at `x = 4`).

Consistent with the bound; it says nothing about the asymptotic.
