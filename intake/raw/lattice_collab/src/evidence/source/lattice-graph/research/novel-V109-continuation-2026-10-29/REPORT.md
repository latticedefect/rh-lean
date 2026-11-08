# V109 — continuation of the interrupted two-lead calculation

Date: 2026-10-29. This resumes V108 and ledger item (70). Both proposed
tests now have definite answers, with their scope stated below. The original
V108 source and outputs are preserved.

## What was recovered and corrected

The interrupted `emergent_energy.py` had actually finished and saved its JSON.
Its category counts were numerical, and its eight-class histogram was invalid:
it rounded **every** point to a half-lattice point, including the points it
had already classified as generic. Also, fitting a centered log vector to
three independent unit-log vectors always succeeds; a tiny fit residual
does not establish special arithmetic structure.

There is a second distinction: the log-modulus torus is the **primal** torus
H/Λ. The character lock of V101 is in its **dual** H*/Λ*. Their 2-torsion
groups pair canonically, but they are not canonically the same group.

## Lead 1: energy is not confined to half-periods

Use K=Q(i,√2,√3), F=Q(√2,√3), and ordinary field conjugation c_K. Define

    z=w c_K(w),
    η(w)_j=log σ_j(z)−(1/4)log N_F/Q(z).

For the full unit basis

    u₁=1+√2,  u₂=(√2+√6)/2,  u₃=1−ζ₂₄,

put b_i=u_i c_K(u_i). Thus b₁=3+2√2, b₂=2+√3, and
b₃=2−(√2+√6)/2. PARI independently certifies the field and the basis:
`bnfcertify=1`, and the change-of-unit-basis determinant is −1.

**Exact half-torsion test.** If η(w)=Σc_i log σ(b_i), then 2c=m∈Z³ iff

    z²=r b₁^m₁ b₂^m₂ b₃^m₃,     r=√N_K/Q(w)∈Q_{>0}.

An equality of the four centered logarithms makes the corresponding
algebraic quotient constant under all embeddings, hence rational. Taking
norms determines r. This proves the criterion in both directions.

All 78,336 ordered pairs in the five cached domains were classified using
exact rational identities or exact obstructions. Numerical logs only propose
candidate exponents. No unresolved cases remain.

| Input norms | Ordered pairs | Zero torus class | Order exactly 2 | Outside 2-torsion |
|---|---:|---:|---:|---:|
| 2,3 | 4,608 | 2,032 | 608 | 1,968 |
| 2,5 | 9,216 | 2,496 | 480 | 6,240 |
| 3,5 | 18,432 | 3,104 | 720 | 14,608 |
| 3,3 | 9,216 | 2,992 | 1,760 | 4,464 |
| 5,5 | 36,864 | 3,888 | 592 | 32,384 |

These are counts in the cached input sets, whose energy-free extraction was
independently checked. They do not newly prove completeness of the original
shell enumeration. Zero torus class means energy removable by a field unit;
it need not mean η(w)=0. Nor does “outside 2-torsion” alone mean infinite order.

**Infinite-order counterexample, proved on paper with exact certificates.**
The energy-free octavians

    x=(√2+i√6)/2,    y=√3−i√2

have norms 2 and 5. Their octonion product is

    w=√3−√6/2+i(−1+3√2/2),    w c_K(w)=10−6√2.

For g(√2)=−√2, g(√3)=√3,

    z/g(z)=(43−30√2)/7,    Tr_F/Q(z/g(z))=172/7.

This ratio is not integral. If some nη(w) belonged to Λ, its nth power
would be a unit, forcing the ratio itself to be integral. Contradiction.
Thus generated energy can have infinite order, even in this small prime pair.

The two scalar size measurements obey the ordinary AM–GM inequality:

    N_K/Q(w) ≤ N_oct(w)^4,

with equality exactly when all four place moduli agree. In this witness
N_oct(w)=10 but N_K/Q(w)=784<10000. “Energy” here names imbalance among
the embeddings; no physical energy claim is being made.

## An exact selection rule: only four half-periods are arithmetically accessible

**Proved on paper; not just the finite observation.** For every w∈K×,
if 2η(w)∈Λ, its parity label satisfies

    m₃ ≡ 0 (mod 2).

To see this, b₁ and b₂ are squares in F. Let g flip √2 and fix √3.
The relative norm to Q(√3) gives

    N_F/Q(√3)(b₃)=2−√3.

Take this relative norm in z²=r∏b_i^m_i. The left side and all factors
except (2−√3)^m₃ are squares in Q(√3). But 2−√3 is not a square there.
Indeed, a square (a+b√3)² with a,b∈Q would require a²+3b²=2 and
2ab=−1, hence a²=1/2 or 3/2; neither is a rational square. Therefore
m₃ is even. The argument also covers negative exponents.

The attainable subgroup of primal 2-torsion is consequently contained in

    {(0,0,0), (1,0,0), (0,1,0), (1,1,0)}.

The exact (3,5) certificates realize all four, so this bound is sharp,
including among products of energy-free prime lifts. Under the canonical
primal/dual pairing, a label m pairs with a lock label b as (−1)^(b·m).
This is a relation between the two groups, not an identification of them.
It supplies an arithmetic restriction on the half-torsion subset; it does
not make general generated energy torsion.

For field multiplication, energy-free elements stay energy-free **in K**:
(xy)c_K(xy)=(xc_K(x))(yc_K(y)). The chosen octavian lattice O=𝔭₃⁻¹ is
a fractional ideal, not a field subring. Field products need not stay in O.
By contrast, octonion products stay in O but can lose energy-freeness.

## Lead 2: the associator fails descent to the proposed prime classes

Let L=(x⋆y)⋆z, R=x⋆(y⋆z), and A=L⋆R⁻¹, where the inverse uses
**octonion** conjugation. The multiplicative associator is prior art
([Sangwine, 2015](https://arxiv.org/abs/1509.07718)); composition and
polarization yield

    N(A)=1,
    Re(A)=1−N(L−R)/(2N(x)N(y)N(z)).

Fix y=1+i√2 and z=1+2i. The two norm-2 lifts

    x=√2,    x'=(2√3+i√6)/3

are both energy-free and have **the same residue modulo 2O**. The other
lifts have norms 3 and 5 and are unchanged. Nevertheless,

    Re A(x,y,z)=1,    Re A(x',y,z)=−1/15.

The difference (x'−x)/2 has integral octavian basis coordinates
(0,−2,2,11,−1,−45,−28,−26), which certifies the shared class. Hence the
associator, its trace, and trace-preserving conjugacy data do not descend
to the proposed triple of V107 null-point classes, even for energy-free
inputs. Even the sign of the trace is lift-dependent in this example.

This refutes this direct construction. It does not refute every possible
three-prime invariant, or a Rédei-type symbol with additional hypotheses.

## Validation, artifacts, and next question

- `energy_audit.py`, `energy_audit.json`, `energy_audit.txt`: exact finite-domain
  classification, 115 distinct positive identities, explicit obstructions,
  input hash, and the infinite-order witness.
- `energy_unit_basis.gp`, `energy_unit_basis.txt`: certified PARI unit basis.
- `associator_exact.py`, `associator_results.json`, `ASSOCIATOR.md`: exact
  rational checks, lattice membership, null-point identity, and prior art.
- `REFEREE.md`: independent review, including checks using the original V103
  multiplication table rather than only the author's implementation.
- `ContinuationCertificates.lean`, `certificate_bundle.lean`, `lean_check.log`:
  eight Lean certificates of the concrete multiplication, norm, residue,
  and relative-norm identities, compiled with Lean 4.28.0 and the project's
  pinned Mathlib. Zero errors, warnings, or `sorry`; audited axioms are subsets
  of `[propext, Classical.choice, Quot.sound]`.

The Lean bundle concatenates the **unchanged** existing
`Generations/Octavians24.lean` with the new certificate file. It checks the
witness arithmetic against that table. The torus arguments, universal
selection-rule deduction, and exhaustive-count program are not claimed to
be fully formalized by those eight certificates.

Reproduce from this directory:

```sh
python3 energy_audit.py
python3 associator_exact.py
gp -q -f energy_unit_basis.gp
docker run --rm --platform linux/arm64 -v "$PWD":/work:ro \
  --entrypoint sh motu-lean-audit:lean4.28.0-arm64 \
  -c 'cd /opt/lean-audit/snapshot/source && lake env lean /work/certificate_bundle.lean'
```

No process is left running. No corpus input or old experimental result was
modified. Both originally proposed tests have been resolved at this scope.
The concrete surviving question is whether the restricted arithmetic
half-torsion subgroup has a useful lift-independent pairing or transport law.
Any such proposal must first specify its equivalence relation and prove
invariance; the associator counterexample is a required test. Nothing here
establishes the desert gate or a new constraint on ζ's zeros.
