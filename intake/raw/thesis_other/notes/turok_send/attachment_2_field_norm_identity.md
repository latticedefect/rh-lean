# The field-norm identity on E₈ — the Elser–Sloane projection times its Galois conjugate

Let

```
R = [[1, φ, 0, -1, φ, 0, 0,   0  ],
     [φ, 0, 1,  φ, 0, -1, 0,   0  ],
     [0, 1, φ,  0, -1, φ, 0,   0  ],
     [0, 0, 0,  0,  0, 0, φ², 1/φ]]        φ = (1+√5)/2,     R Rᵀ = (5+√5)·I₄
```

be the Elser–Sloane projection of E₈ onto the 600-cell frame (entries `{0, ±1, φ, 1/φ, φ²}`, the units of
ℤ[φ]), and let `R̄` be the same matrix with `√5 → −√5` (`φ → −1/φ`). For every one of the 240 roots `r` of E₈:

- `|R r|²  ∈ {4, 4φ²}`  — 120 roots each; two shells, ratio `φ²`;
- `|R̄ r|² ∈ {4, 4/φ²}` — the conjugate shells; `|R̄ r|² = σ(|R r|²)` exactly, `σ: √5 → −√5`;
- **`|R r|² · |R̄ r|² = 16` on all 240 roots.**

With the orthogonal projection `P = R/√(5+√5)`: every root has `|P r|² = 1 ± 1/√5`, and

```
|P r|² + σ(|P r|²) = 2      (the E₈ norm: the E₈ form is the trace form of the icosian norm)
|P r|² · σ(|P r|²) = 4/5    (the algebraic norm, constant),     16 = Norm(5+√5)·4/5 = 20·4/5.
```

Neither embedding is single-scale; their product is.

**Why.** E₈ is the icosian ring — rank 4 over ℤ[φ], rank 8 over ℤ (Conway–Sloane; Moody–Patera). The two
real embeddings of ℤ[φ] give the two orthogonal ℝ⁴'s and the E₈ inner product is the trace form
`Tr_{ℚ(√5)/ℚ}` of the quaternionic norm; `R` (normalised) is one embedding and `R̄` the other. The roots are
the icosians of unit-times-`φ^{±1}` norm, which is why each lands on exactly one of two shells and why the
product over the embeddings is a rational constant. The Moxness `H₄`-folding block of
Schmidt–Irwin–Urakhchina (2026) is the second embedding realised independently (`Π Πᵀ = (5−√5)I₄`, shells
`{4, 6−2√5}`) and gives the same collapse to 16.

**Check** (`attachment_2_field_norm_check.sage`, exact in `QuadraticField(5)`; output attached), or in
Mathematica: `Rb = R /. Sqrt[5] -> -Sqrt[5]; Union[FullSimplify[Table[(R.r).(R.r) (Rb.r).(Rb.r), {r, E8roots}]]]` → `{16}`.

**The reading I attach to it.** I take the conjugation `σ` to be the Wick rotation — the rational shell
Euclidean, the golden shell Lorentzian, `√5 → −√5` passing between them — which in your language is the CPT
mirror through the bang. The product `|R r|²·|R̄ r|²` is then the projected momentum's round trip through
the mirror. The golden fold gives the momentum lattice of a dimension-zero field a second scale, `φ²`,
between its two sub-shells; a mirror-invariant observable must be Galois-invariant, hence rational, and
`6 + 2√5` is not — its only invariant form is the norm. So a mirror-invariant observable cannot see the second
scale: on this lattice the dimension-zero field's 240 modes are single-scale *because* of the mirror. The
identity is exact; the two physical labels — that the projected roots are the field's momentum modes, and
that `σ` is the mirror — are mine.
