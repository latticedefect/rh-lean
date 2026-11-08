# V125 independent discovery review

2026-10-30. Reviewer: `/root/v125_review`, fresh nonauthor. **PASS as exact external evidence and a scoped external algebraic argument.** No finite computation or E8 identification in this report is promoted to a Lean theorem. The accompanying proof review covers the separately frozen universal pairing on its integral-real-part domain.

I inspected `STRUCTURE.md`, the complete `structure.py` and `trace_screen.cpp`, their saved logs/data, the imported exact arithmetic in V124 `prepare.py`/`parity_screen.cpp`, and the actual Lean coordinate definitions. The field polynomial in `prepare.fn` matches the established `fieldNormPoly`, and `prepare.star` reads the original `Octavians24.lean` multiplication table. I independently replayed the retained data without running or modifying the author script and without repeating the 29,030,400-path scan. V124 input certificate SHA-256 is `5139fc8e0bdd315eb678a2de3889e2c19d3e8e4af3c488f7938cd40fc8f4252b`, matching the embedded input hash.

Root added one documentation-only clarification during review: `Re` is the octavian scalar coordinate 0 of the ⋆ product, distinct from a complex-embedding real part. Removing exactly that paragraph reproduces the originally inspected STRUCTURE.md hash `35ace572c422a9fe6f3caea404ee3abb86c07bfdd9c862ce53d989e406cfabba`; the final reviewed hash is in the table below. The clarification matches the code and requires no computation or proof-source change. This explains the input-document hash drift.

## Prescribed mate and complete matrices

For every one of the 288 saved positive records I recomputed the integer p=`star(x12,z12)[0]/144`, the stored mate `p*x12−conj(z12)`, and conjugate x. Each equals the prescribed opposite-sign record. All 288 target indices are distinct and exhaust the saved negative records. The reverse formula returns z. I independently reconstructed each of the 576 full 8×8 endpoint matrices from all eight coordinate basis inputs with arbitrary-precision integer arithmetic, checking source matrix = mate matrix = both original V124 certified classes. This checks the complete maps, not fingerprints or a sampled profile.

The independently checked trace distribution is 0:360, −2:72, +2:72, −4:36, +4:36. The formula selects one unique mate for each record; it does not assert that each transformation has only one negative representative (the certified matrix classes have two of each sign). The sandwich/Moufang algebra was already present at paper scope in V112 `operators/OPERATORS.md`; its use as this explicit matching rule is the new structural content.

## Frame and E8 statement

I independently checked `X W Xᵀ = 288 I`, `C = X W B/144`, `det C = 1`, and all eight columns' stated E8 membership. Thus the 16 saved norm-two vectors are eight signed orthogonal axes; the frame coordinates have `v=Σ c_j x_j/2` and `N(v)=Σ c_j²/2`. All 288 saved positive records are exactly the Cartesian product of their 16 x-values and 18 z-values, while their negative mates use 48 z-values. Every assertion here is explicitly about the retained certificate.

The identification of the whole frame-coordinate lattice with standard E8 has an adequate external algebraic argument: the checked columns give inclusion; standard E8 is `D8 ∪ ((1/2,…,1/2)+D8)`, where D8 is the even-sum integer sublattice of index two in Z8. E8 therefore has covolume one. The checked determinant gives the same covolume for C Z8, so inclusion has index one. This reasoning is not a Lean formalization and does not supply a source-path classification. It uses the displayed E8 parity convention, including the even sum for half-integral coordinates.

## Rejected shortcuts

The `trace_screen.cpp` exact test uses the low 52 bits of the degree-eight field polynomial. For raw output `z12⋆(x12⋆b12)`, the normalized value is `9Q(raw)/(12^24*6^4)`; its denominator has 2-valuation 52. Unsigned 64-bit wraparound preserves the exact low-bit residue. Matrix intermediates are bounded small integers; the imported polynomial's unsigned modular arithmetic is intentional. Both orders and every cached factor pair are included, with no fingerprint-bucket filtering. The saved log gives 114688 odd-trace passing paths; the CSV has exactly that many distinct `(order,i2,i3)` records. I independently checked six saved paths, three per order, against all eight original basis inputs using arbitrary-precision integers. The triples `(order,i2,i3)` were `(0,48,11)`, `(0,2092,80)`, `(0,2097,6676)`, `(1,832,3)`, `(1,334,3)`, `(1,1825,6716)`; their traces are −3,1,−3,−1,−3,−3. Every basis value passes the 2-adic predicate. These exact counterexamples suffice to reject that shortcut; I reused the saved full count rather than rerunning it.

For the norm-six input-one screen, the recursive search enumerates `k=2c`, `Σk_j²=48`, one common parity and sum divisible by four. I independently obtained 60480 possible k-vectors by a separate memoized recurrence on `(coordinates remaining, square sum remaining, common parity, sum mod 4)`: 31808 even-coordinate and 28672 odd-coordinate vectors. I then checked every one of the 672 stored passing vectors, including all 368 stored odd-trace cases: uniqueness, membership in the original lattice via exact `B⁻¹v`, stored norm 864, and the exact value `Q(v)/(144*12^8)`. The 368 exceptions agree with the supplied lists and flags. The saved author's complete enumeration provides the complementary counts; the review did not repeat that full polynomial search. One explicit counterexample is stored vector `(6,−6,−6,0,6,−12,6,6)`, representing a physical norm-six vector with real part 1/2, odd trace 1, and `9Q(w)/6^4=4`.

These reject integrality at input one and 2-adic basis integrality as sufficient real-part tests. They neither refute the stronger complete coprime6 collision hypothesis nor establish that every generated norm-six vector comes from a matching source pair. The remaining target retains both primes 2 and 3 and the entire actual profile.

## Fusion and proof boundary

I inspected `Generations/Lock24.lean:103,125` and saved named standard-axiom lines 636,639 of `scratch/full_build.log`. `fusion_real` and `fusion` already prove the supplied ordinary-field identities. They are unchanged prior evidence, not new V125 theorems. Their product is distinct from ⋆; the discovery supplies no implication from fusion to integral `Re(x⋆z)`.

Still open: matching a coprime6 return profile forces integer real part in both orders (or an equivalent complete classification), complete signed-path finite-sum reindexing, and the literal calibration normalization. The fixed-reader calibration target, all-source completeness, and all three RH obligations remain open. The 576 records and frame cannot be substituted for canonical-shell completeness.

## Reviewed SHA-256 evidence

| Artifact | SHA-256 |
| --- | --- |
| `discovery/STRUCTURE.md` | `748f728b6deff5741e514be020032663b2decce054387cf374d283698becd15a` |
| `discovery/structure.py` | `2690537a8efb2a1a2213e9082c93a624482c3d17fe40cab9f1536f83d71a2c3a` |
| `discovery/structure.json` | `f0d9e97195cca6050dc65e5ec1fa702b7f5d552172a2fbfbf047828f8119ec01` |
| `discovery/structure.log` | `3496806c50f8cfbb36f2bca14384d929f1ebd010feed154464a7933dffd124fb` |
| `discovery/trace_screen.cpp` | `c336cff6ef426228ac07e2498607c9996240b8f1e1b218a4ce8133d1c6edac61` |
| `discovery/trace_screen.log` | `f8ebc05b3326e90dba2786b9522aed80b5738b2094281d19bc981107f4dce2cc` |
| `discovery/odd-trace-survivors.csv` | `5e34fae8ada72eb15b3801181dd18c38b04bb2b4a6a2143cea42c1c6604d1198` |

Referenced V124 exact-arithmetic/input hashes:

| Artifact under V124 `discovery/counts/` | SHA-256 |
| --- | --- |
| `prepare.py` | `245d7ea36e0d20eaeca177bc223b1585f35c172f16ea9b9d9b698942f0d5b39c` |
| `parity_screen.cpp` | `4b6de3ecfc9eb624871c06463a02466aab1b21b1681ee84f18e7183b00159573` |
| `filter.cpp` | `e910874c7a80412b4cfc4e4ed828959f58eb37a8ba78f911b904d784989f8e73` |
| `filter-input.txt` | `2be051854e58c97dd5570ccfe6ad0bbc6194f234fdb02c9d92f8c8936a69e151` |
| `basis12.txt` | `40148412a76d90c4056178b960a62ea74b6a70728260a203e2016b8371a2a881` |

No correction to the frozen discovery artifacts is required at the stated scope. Review execution completed successfully; no review process remains live.
