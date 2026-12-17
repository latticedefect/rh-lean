# shell_door — the twist mod 5040 lives at 2, 3, 5, 7 (2026-12-14)

Tom: "what abou the overlapping fields shells 2,3, 5", then "Yes, build it".

**The Lean.** In the tree at `Vendor/Whole/Dec14/ShellDoor/ShellDoor.lean`: `RH.ShellDoor`, 20 theorems.
- 16 are on `[propext, Classical.choice, Quot.sound]`.
- The four `ZMod 5040` computations (`shellIdem_sq`, `shellIdem_dvd`, `shellPart_onShell`, `prod_shellParts`) use only
  `[propext, Quot.sound]`.
- Files: `Axioms.lean`, `axioms.out`.

**What it answers.** grh-compact's fields all contain `ζ₅₀₄₀`, so they see `ρ_Δ` only up to a Dirichlet twist mod 5040.
In Lean that is `RH.RhoDelta.tear` (`../../plans_2026-12-13/rho_delta/NOTES.md`). Overlapping such fields does not
remove the twist, since their intersection still contains `ℚ(ζ₅₀₄₀)`. The four shell primes do remove it. They are the
primes dividing `5040 = 16·9·5·7`, where `ℚ(ζ₅₀₄₀)` ramifies. A Frobenius element does not see them, but inertia does.

## The theorems

**The Dirichlet half (complete).**
- The `p`-shell is the set of units `u ≡ 1` modulo the cofactor `m_p` (315, 560, 1008, 720).
- The orthogonal idempotents of `ℤ/5040` are `945, 2800, 2016, 4320`.
- Each unit is the product of its four shell parts `1 + e_p(u − 1)` (`shellPart`, `prod_shellParts`).
- So a Dirichlet character mod 5040 that is trivial on the four shells is trivial (`eq_one_of_trivialOnShell`).

**`Gal(ℚ̄/ℚ)`, in the record's own language** (`Field.absoluteGaloisGroup ℚ`, the algebraic integers `Zbar`, as
`IsFrobeniusAt` uses them):
- `cyc`: the action on the 5040th roots of unity (Mathlib's `modularCyclotomicCharacter`).
- `galChar χ = χ ∘ cyc`.
- `IsInertiaAt σ p`: `σ x ≡ x` modulo a prime of `Zbar` over `p`.
- `UnramifiedAt ρ p`: `ρ` is trivial on inertia at `p`.

**Inertia lands in the shell (proved).**
- `fix_of_mod`: an endomorphism that is the identity modulo a prime fixes the roots of unity of order invertible
  there. This is Mathlib's `IsArithFrobAt.apply_of_pow_eq_one` argument at exponent 1.
- `inertia_fixes`: inertia at `p` fixes the roots of unity of order prime to `p`.
- `cyc_onShell_of_inertia`: inertia at `p ∈ {2, 3, 5, 7}` acts by a unit of the `p`-shell.

**The doors.**
- `unramified_twist_iff`: for `ρ` unramified at `p` (and `ShellInertia p`), the twist `ρ ⊗ χ` is unramified at `p`
  exactly when `χ` is trivial on the `p`-shell.
- `twist_eq_of_shells`: if `ρ` and `ρ ⊗ χ` are both unramified at 2, 3, 5, 7, then `χ = 1` and `ρ ⊗ χ = ρ`.
- `tear_ramified_at_three`: the tear's twist `ρ ⊗ χ₋₃` is not unramified at 3 when `ρ` is.
  - The unit used is `u₀ = 2801`, which is `≡ 1 (mod 560)` and `≡ 2 (mod 3)`; its inverse is 1121.
  - Inertia acting by `u₀` sends `ζ₃` to `ζ₃²`, hence `√-3` to `−√-3`.

## What stays a hypothesis

1. **`ShellInertia p`** (for `p = 2, 3, 5, 7`): every unit of the `p`-shell is `cyc σ` for some inertia element `σ` at
   `p`.
   - It is classical: `p` is totally ramified in `ℚ(ζ_{p^k})` and unramified in `ℚ(ζ_{m_p})`, and inertia in
     `Gal(ℚ̄/ℚ)` maps onto inertia in the finite layer.
   - The inclusion the other way is proved (`cyc_onShell_of_inertia`).
   - The surjection needs ramification theory of cyclotomic fields and the lift of inertia from a finite Galois layer to
     `Gal(ℚ̄/ℚ)`. Neither is in the record.
2. **Existence.** The door is uniqueness. It says at most one twist of `ρ` by a character mod 5040 is unramified at the
   four shell primes. It does not give a representation of `Gal(ℚ̄/ℚ)` that extends grh-compact's representation over
   `E` and is unramified there.
   - Given Deligne's `ρ_Δ`, that extension exists. Without it, the existence is a local input at 2, 3, 5, 7: the inertia
     of an extension must act by scalars there.

## On the proof path

The node `RH.RhoDelta.Mend` asks for the trace `τ(p)` at every prime `p ≢ 1 (mod 5040)`, infinitely many conditions.
Among the twists that grh-compact's fields cannot tell apart, `twist_eq_of_shells` pins the right one by a local
condition at four primes. So `Mend` becomes:
- (existence) an extension of the representation over `E` that is unramified at 2, 3, 5, 7;
- `ShellInertia` at the four primes.

No door yet takes `RH.ShellDoor` into `fabric_rank16`. That needs the existence input stated in the record's terms: the
representations agreeing with a given `ρ` over `ℚ(ζ₅₀₄₀)` are the twists `ρ ⊗ galChar χ`, which is Schur's lemma for an
absolutely irreducible `ρ`. So `dag/backlog.tsv` says `no route`.

## Check (2026-12-17)

`Check.lean`, run with `lake env lean`, output in `check.out`. It reads off the Lean what was reported on 2026-12-17
from other sessions' commits:
- `RH.ShellInertia.shellInertia_two`, `_three`, `_five`, `_seven` prove `ShellInertia` outright, on standard axioms.
- `RH.FamilyNodes.twists_of_agree5040` says: two continuous representations with equal traces on `ker cyc`, the first
  with `ρ(ker cyc)` spanning all matrices, differ by a conjugation and a twist `galChar χ`, `χ` mod 5040.
  `conj_of_agree5040_shells` adds: if both are unramified at 2, 3, 5, 7, they are conjugate. Both are on standard
  axioms.
- `RH.DedekindLine.alpoge_erh : Alpoge.ExtendedRiemannHypothesis.Statement`, on standard axioms.

Non-vacuity: `sign_three_ramified` applies the door with `ρ` the trivial 1-dimensional representation. It proves that
the sign character of `ℚ(√-3)` is ramified at 3, which needs an inertia element at 3 that moves `√-3`. It is on standard
axioms, so `IsInertiaAt` and `UnramifiedAt` are not empty definitions.

Not checked in Lean: the claim in `../../plans_2026-12-15/family_nodes/NOTES.md` that `UnitaryTransfer` is
mis-normalized. It is on paper there; the record has no hermitian genus to test it on.

