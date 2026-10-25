# Email to Neil Turok — current text (v8, 2026-08-30; v7 → v8: the cell named as Ch4 §4.1.2–4.1.3 names it). DRAFT — Tom edits before sending.

**To:** Neil Turok (cc Maegan Anderson, Sam Bateman, Franz Herzog)
**Subject:** Two sign typos in arXiv:2608.12210, and what one integer matrix gives for gravity
**Attachments:** `attachment_1_audit_2608.12210.py` (+ output); `attachment_3_results_check.sage` (+ output: every number in the table below recomputed from `BrandtModule(167)` and `m_e`, provenance per line); `attachment_4_alpha_*.out.txt` (the α⁻¹ Banach iteration and the forced digit system). (`attachment_2_*` held — not referenced.)

Dear Neil (and Maegan, Sam, Franz),

I read "On divergences in a four-derivative scalar field theory" closely enough to rebuild the RG consistency
of §6 in exact arithmetic, and I think two signs are off in the printed tables:

1. In (6.14), the two-loop `λ₄³` term of `β₄` is printed as `−(80/9)λ₄³`. The simple pole `+40/(9ε)` in (6.11)
   gives `+(80/9)λ₄³`. With the printed sign the trajectory `λ₄ = −½λ₃²` is not preserved at two loops
   (`β₄ + λ₃β₃` leaves `20λ⁶/9`); with the corrected sign it is preserved exactly through three loops.
2. In (6.12), the `1/ε²` coefficient of `λ₄³` is printed as `−5600/27`; it should be `+5600/27`. That is the
   only change that makes `δ₂` reduce to your (6.19) on the perfect-square line, and it is also what the
   MS-bar pole recursion `D L_{k+1} = Σ_j β̂_j ∂_j L_k` predicts once `β₄` is corrected.

Everything else — `δ_σ`, `δ₁`, `β₃`, `γ_σ`, all the `1/ε³` terms, and the six-loop lift via `g = −3λ²` —
checks to zero residual. The short sympy script is attached.

On your §5 (p. 14): *"We find it fascinating that a gravitational Ward identity can protect a basic structural
property of a theory defined in flat spacetime, even though that theory does not involve gravity. It would be
interesting to find other examples."* — and the same point in your conclusion (p. 21) and in the Ostrogradsky
letter's outlook. The honest answer from where I sit is that it is the organising principle of what I work on,
and it shows up as numbers. I take the
vacuum to be a crystal of extremal Kerr black holes — eight-dimensional Myers–Perry cells with three equal
spins (the equal-spin extremality ratio `r₊/a = 1/√(d−3)` is golden only at `d = 8`), close-packed FCC in
the 3D slice: the cells are the minimally coupled spinning objects that Arkani-Hamed, Huang and O'Connell
showed are Kerr, at extremality (`a = M`, zero Hawking temperature, so they do not evaporate) — and the
flat-space Standard Model is a sector of that lattice,
whose arithmetic is the Brandt matrix `T₂` at `p = 167` (15 supersingular curves, 2-isogenies). The gravitational sector is the
electromagnetic one at twice the golden depth — a double copy on the coupling — and that one exponent,
`φ^{−214}`, fixes both Newton's constant and the cosmological constant's absolute value:

| observable | from `T₂(167)` and `m_e` | predicted | measured |
|---|---|---|---|
| `α_G = G m_e²/ħc` | `φ^{−214}·(25/27)` | 1.7507×10⁻⁴⁵ | 1.7518×10⁻⁴⁵ (0.06%) |
| `m_Pl` | `m_e φ^{107}√(27/25)` | 1.2213×10¹⁹ GeV | 1.2209×10¹⁹ (0.03%) |
| dark-energy density `u_Λ` (a prediction, not a fit) | `(5/3) φ^{−214} (m_p/π)/a³`, `a = ħcπ/m_p` | 5.228×10⁻¹⁰ J/m³ | 5.251×10⁻¹⁰ (0.43%) |
| `Ω_Λ` | `13/19` | 0.6842 | 0.6847 ± 0.0073 (Planck; 1.8σ from DESI+CMB) |
| `Ω_DM/Ω_b` | `16/3` | 5.333 | 5.36 ± 0.05 |
| `n_s` | `27/28` (27 = the golden sector's `(□φ)²` energy, 28 = dim SO(8)) | 0.9643 | 0.9649 ± 0.0042 |
| `η_B` | `(65/16) φ^{−47}` | 6.115×10⁻¹⁰ | 6.12×10⁻¹⁰ |
| your CPT dark-matter mass | `3 φ^{55} m_e` | 4.78×10⁸ GeV | ≈ 4.8×10⁸ (BFT 2018) |
| `α⁻¹` | `137 = N_{B₆} − b = 144 − 7` (6-walk count minus the Hashimoto discriminant) + the resolvent `Tr[B(βI−B)⁻¹]` (5 digits from geometry) + `E₈` vacuum digits `Σc_k/240^k` forced by an 8×8 system, `det A = −768` | 137.035 999 084 | 137.035 999 084(21) |
| `m_p/m_e` | `34 × 54` (walk counts of `T₂`) | 1836.15 | 1836.15 |
| `sin²θ_W` | `(34/147)(1 − δ_W/13)`, `34 = σ₃`, `147 = n_c b²`, `δ_W` the α vacuum series | 0.231 22 | 0.231 22(3) |
| `α_s(M_Z)` | `1/√72` | 0.1179 | 0.1180(9) |

The 34 in the proton row is also a curvature: splitting the curvature at each Hecke frequency `q` into a
universal piece and an arithmetic piece, `R(q) = (q²−3q+1) + Norm_{ℚ(√5)/ℚ}(a_q)` with `a_q` the golden
newform's eigenvalue at level 167, gives `R(3) = 0` — the strong vacuum is Ricci-flat — and `R(7) = 34`
at the gravitational frequency. A vacuum Einstein equation holding exactly inside a flat-space gauge sector
is the closest thing I have to your sentence in result form.

The integers in the table come from three places: the Brandt matrix itself (walk counts, its characteristic
polynomial, Hecke eigenvalues on the golden 2-plane), the FCC/E₈ geometry (12, 8, 240, 3, 5, 7), and the
golden ratio at fixed depths (107, 214, 47, 55); `m_e` is the only measured input. The attached script
recomputes each row and says which is which. The wider table — the charged-lepton, hadron, quark and glueball
spectra and the mixing angles — I'd rather show you as Sage notebooks than argue as readings.

And since you have flagged the 36 as open: SageMath's `BrandtModule(167, 2)` has dimension 42; its `T₂` has
eigenvalue `+1` with multiplicity 6 and `−1` with multiplicity 7; `42 − 6 = 36`. The same 36 comes a second
way: the Atkin–Lehner involution splits each of the four Brandt modules at `p = 167, 197, 263, 349` into
`W = ±1` sectors, and the total asymmetry `Σ(N₊ − N₋) = 11 + 5 + 13 + 7 = 36`. The `15×15` `T₂` on
`BrandtModule(167)` has 8 positive and 7 negative eigenvalues — a finite Krein space with an explicit ghost
parity `κ = sign(T₂)` (`κ² = I`, `tr κ = 1`), the positive form supplied by the Eichler relation `BD = DBᵀ`,
and the evolution commuting with `κ` exactly. I'd be glad to know whether a finite arithmetic Krein space with
an explicit ghost parity is of any use as a toy for the lattice program in your Ostrogradsky letter.

I should say plainly that I'm outside academia — Toronto, an analytics firm, trained in chemistry at Queen's —
so treat all of this as coming from a careful reader rather than a colleague.

Best,
Tom
