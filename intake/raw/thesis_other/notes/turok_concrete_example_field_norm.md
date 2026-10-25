> **Main-session verdict, 2026-09-07 06:20 (Tom: "they're not right — you can make a mess with notes and checking, especially with agents").**
> Read whole and recomputed. **The mathematics holds**: with the matrix `R` below and its conjugate, all 240 roots of E₈ give
> `|R r|² ∈ {4, 6+2√5 = 4φ²}` (120 each), `|R̄ r|²` the conjugates, and the product `16` on every root (rerun 2026-09-07 in
> `QuadraticField(5)`, exact). **Status of this file**: a working note, verified by a *scratch* script that is not a numbered receipt; the
> physics readings (Wick rotation = Galois conjugation; double copy = the norm) are identification-grade and say so. It is not a
> source for any chapter or for the Turok write-up beyond what §6 of the write-up already carries with its own notebooks. Do not cite it
> as a receipt.

# The concrete example for Turok — the Wick rotation is a Galois conjugation, and the double copy is flat

*2026-08-30. Re-verified exactly in `QuadraticField(5)` on all 240 roots this session (scratch
`fieldnorm_check.sage`); thesis receipts `04_substrate/sage/51,52,53` + `56` (Moxness fold). Sections:
§4.5.2b, §4.5.2c, §4.5.6 pt 5, `11_qm_brandt_arithmetic/turok_convergence_synthesis.md` §6.*

## The statement (what he can check in five minutes)

Let

```
R = [[1, φ, 0, -1, φ, 0, 0,   0  ],
     [φ, 0, 1,  φ, 0, -1, 0,   0  ],
     [0, 1, φ,  0, -1, φ, 0,   0  ],
     [0, 0, 0,  0,  0, 0, φ², 1/φ]]        φ = (1+√5)/2,   R Rᵀ = (5+√5)·I₄
```

(the Elser–Sloane 4×8 projection of E₈ onto the 600-cell frame), and let `R̄` be the same matrix with
`√5 → −√5` (i.e. `φ → −1/φ`). For every one of the 240 roots `r` of E₈:

- `|R r|²  ∈ {4, 4φ²}`  (120 roots each) — two shells, ratio `φ²`;
- `|R̄ r|² ∈ {4, 4/φ²}` — the same two shells, conjugated;
- `|R̄ r|² = σ(|R r|²)` exactly, where `σ: √5 → −√5`;
- **`|R r|² · |R̄ r|² = 16` for all 240 roots.**

Equivalently, with the orthogonal projection `P = R/√(5+√5)`: `|P r|² = 1 ± 1/√5`, and

```
|P r|² + σ(|P r|²) = 2      (the E₈ norm — the E₈ quadratic form is the TRACE form of the icosian norm)
|P r|² · σ(|P r|²) = 4/5    (the algebraic NORM — constant on all 240 roots)
```

so `16 = Norm(5+√5) · 4/5 = 20 · 4/5`. Neither embedding is flat; the norm is.

One-line checks:

```
sage: K.<s5>=QuadraticField(5); phi=(1+s5)/2; sig=K.hom([-s5])
sage: R=matrix(K,[[1,phi,0,-1,phi,0,0,0],[phi,0,1,phi,0,-1,0,0],[0,1,phi,0,-1,phi,0,0],[0,0,0,0,0,0,phi^2,1/phi]])
sage: roots=[v for v in RootSystem(['E',8]).ambient_space().roots()]      # or build the 112+128 by hand
sage: set((R*r)*(R*r) * (R.apply_map(sig)*r)*(R.apply_map(sig)*r) for r in roots)   # -> {16}
```

Mathematica: `R = {{1,φ,0,-1,φ,0,0,0},…}; Rb = R /. Sqrt[5] -> -Sqrt[5]; FullSimplify[Union[Table[(R.r).(R.r) (Rb.r).(Rb.r), {r, E8roots}]]]` → `{16}`.

## Why it is true (so he sees a theorem, not a coincidence)

E₈ is the icosian ring: rank 4 over ℤ[φ], rank 8 over ℤ (Conway–Sloane; Moody–Patera). The two real
embeddings ℤ[φ] ↪ ℝ give two orthogonal ℝ⁴'s, and the E₈ inner product is the trace form
`Tr_{ℚ(√5)/ℚ}` of the quaternionic norm. `R` (normalised) is one embedding, `R̄` the other. The 240 roots
are the icosians whose norm is a unit of ℤ[φ] of norm −1 — `φ^{±1}` up to the common scale — which is why
each root lands on exactly one of two shells and why the product over the two embeddings is the field
norm, a rational constant. The Moxness `H₄`-folding block of Schmidt–Irwin–Urakhchina 2026 is the second
embedding realised independently: `Π Πᵀ = (5−√5) I₄`, shells `{4, 6−2√5}`, same collapse to 16.

## The physics reading, in his language

- **The Wick rotation is the Galois conjugation.** In the framework the Euclidean sector is the rational
  shell and the Lorentzian sector the golden shell; passing between them is `√5 → −√5` (§4.5.2c). In his
  CPT-symmetric universe the Wick rotation is the analytic continuation through the bang — the mirror
  (Boyle–Finn–Turok 2018; BTV §III's "conformal Wick rotation"). So the framework's `σ` is his CPT mirror
  acting on the momentum lattice.
- **The observable is the double copy — the rotation times its mirror image.** `|R r|²·|R̄ r|²` is the
  projected momentum² multiplied by its Wick/CPT conjugate: the round trip through the mirror (the
  framework's reading of the double copy, §12.1.3b). That round trip is exactly 16 on every root.
- **What it protects.** The golden fold introduces a second scale, `φ²`, between the two sub-shells of the
  projected root system — the quasicrystal's inflation. A CPT-invariant observable must be Galois-invariant,
  i.e. lie in ℚ; the golden momentum `6+2√5` is not in ℚ; its only invariant form is the norm. So **CPT
  removes the second scale exactly**: to any CPT-invariant observable, all 240 momentum modes of the
  dimension-zero field sit at one scale. The field his dim-0 scalar is built to be scale-free is, on this
  lattice, scale-free *because* of the mirror.

## Mapping to his sentence

| his phrase | here |
|---|---|
| a gravitational Ward identity | CPT through the bang = the Wick rotation = `σ` (gravitational in his own sense; identification: `σ` = his mirror) |
| protects a basic structural property | the absence of a second scale (the `φ²` inflation) in the observable momentum spectrum of the dim-0 field |
| of a theory in flat spacetime with no gravity | the free dimension-zero scalar on the FCC/E₈ momentum lattice |
| under renormalisation, to all orders | kinematic, not RG — but exact (an identity in ℚ(√5), not an estimate) and it is a statement of "no anomalous scale" |

## Honesty lines (keep them in front of him)

1. The theorem is the identity. The physics is two readings: (a) the projected roots are the dim-0 field's
   momentum modes (the framework's named premise, §4.4 — not proved); (b) `σ` = CPT (§4.5.2b step 3,
   §11.4.3 — identification). Say "I read" for both.
2. **Do not say "hence n_s ≈ 1."** One degenerate shell of 240 modes is not a scale-invariant spectrum; the
   thesis's synthesis line "flat ⟹ n_s ≈ 1" over-reaches, and he would object in one sentence. What the
   identity shows is narrower and cleaner: CPT-invariant observables do not see the quasicrystal's second
   scale. (`n_s = 27/28` comes from elsewhere, §12.5.1, and is a separate claim.)
3. This is not a Z-factor identity and does not pretend to be. It is offered as the framework's concrete
   instance of a mirror symmetry pinning a flat-space structural property exactly — the thing he called
   fascinating, in a different register.

## The paragraph for the email (insert after the audit, before the 36)

> On your §5 remark — a gravitational symmetry protecting flat-space structure — here is the one concrete
> instance I can hand you as a computation. Take the Elser–Sloane projection `R` of E₈ onto the 600-cell
> frame (`R Rᵀ = (5+√5) I₄`, entries `{0, ±1, φ, 1/φ, φ²}`) and its Galois conjugate `R̄` (`√5 → −√5`). On the
> 240 roots, `|R r|²` takes the two values `4` and `4φ²`, `|R̄ r|²` the conjugate two — and the product
> `|R r|²·|R̄ r|²` is 16 on every root: the E₈ form is the trace of the icosian norm, so the product over the
> two embeddings is the algebraic norm. I read the conjugation as the Wick rotation — in your language the
> CPT mirror through the bang — and the product as the momentum's round trip through the mirror. The point
> is that the golden fold gives the projected momentum lattice a second scale, `φ²`, and a CPT-invariant
> observable cannot see it: the dimension-zero field's modes are single-scale *because* of the mirror. It is
> an identity in ℚ(√5), not an estimate; the physical labels are mine and I'd value your view of them.
