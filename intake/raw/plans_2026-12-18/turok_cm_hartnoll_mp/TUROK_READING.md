# Turok's papers on the sheet swap, read against the Lean (2026-12-18)

Tom, 2026-12-18: "heck/frobius should be the sheet swap turok look at his papers".

**Source.** The text copies of the papers in `latticedefect/new-physics` (private), `thesis_final/Refs/`, fetched through
the GitHub API. Nothing is copied here.

- **Read in full:** `notes/Two-Sheeted Universe, Analyticity and the Arrow of Time.md` (Boyle–Turok, arXiv:2109.06204v1,
  547 lines).
- **Read, minus its displayed equations:** `papers/boyle2018.md` (Boyle–Finn–Turok, "CPT-Symmetric Universe",
  arXiv:1803.08928). The text copy omits eqs. (1)–(9) as pictures ("picture intentionally omitted").
- **Scanned for sheet, swap, reflection, involution, modular, elliptic, torus:**
  - `papers/btv2025.clean.md` / `boyle2025.md` (Boyle–Turok–Vaibhav, the gravitational fixed point);
  - `papers/tzanavaris2026.md` (the free boundary);
  - `papers/boyle2026.clean.md` (Boyle–Mygdalas, the Lorentzian quasicrystal).

  None has a sheet swap; Boyle–Mygdalas has reflection groups and the `(9+1)D` torus of `II₉,₁`. Not read equation by
  equation.

**The Lean.** `Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean`, `RH.SheetSwap`, 21 theorems, standard axioms.

## Every equation of the two-sheeted paper

| Eq. | What it says | In the Lean |
|---|---|---|
| (1) | FRW line element `ds² = a²(η)(−dη² + γᵢⱼdxⁱdxʲ)` | not used |
| (2) | Friedmann `ȧ²/a⁴ = ρ/3 − κ/a²` | not used (enters through (3)) |
| (3) | `ȧ² = (r − 3κa² + λa⁴)/3` for `ρ = r/a⁴ + λ` | **`turning λ κ r A = λA² − 3κA + r`** (`A = a²`, the turning points `ȧ = 0`). `turning_vieta`: the sum is `3κ/λ` and the product `r/λ`. `turning_kerr`: the turning polynomial at `2ρ` is `4λ` times the Kerr horizon function of `M = 3κ/(4λ)`, `a = √(r/λ)/2` |
| (4) | the duality `a = 1/b`: (3) with `a → b` and `r ↔ λ` | **`duality`**: `turning λ κ r A = A²·turning r κ λ (1/A)`. It inverts the turning points, so the ratio `m` goes to `1/m` |
| (5) | `a(η) = α sn(βη, m)` | the curve of `sn` is `RH.CMCorners.snCurve` |
| (6) | `(1 + m)²/m = (3κ)²/(λr)`, `m` "either root" | **`turokX_ratio`, `turok_eq6`**: the ratio `A₁/A₂` of the two turning points satisfies (6), and so does its swap `A₂/A₁`. **`turok_hecke`**: `m` and `1/m` are the two roots of `X² − (x − 2)X + 1`, the Hecke quadratic at `q = 1`. **`turokX_inv`**: the swap fixes `x` |
| (7) | `α = √(r(1 + m)/(3κ))`, `β = √(κ/(1 + m))` | not used |
| — | close-to-flat `(3κ)² < 4λr` (complex `m`) against far-from-flat (real `m`); the Einstein static case | **`close_to_flat_iff`**: close-to-flat is the over-extremal hole (no real horizon). **`einstein_static_iff`**: `(3κ)² = 4λr` is the extremal hole (a perfect square). **`far_from_flat_iff`**: far-from-flat is the sub-extremal hole with two real horizons |
| — | periods `ω = 4K`, `ω′ = 2iK′`; the zeros and poles of `sn` | used through Turok's `x` only |
| — | the table of `η∗` | not used |
| — | the two-sheeted universe: the isometry exchanging adjacent points of the two sheets, `a → −a` | **`sheet_quotient_isogenous`, `curves_isogenous`**: the sheet swap is the half period of `sn`. The quotient of the time torus (`snCurve m`) by it is Legendre's curve, and the two satisfy `Φ₂(j, j′) = 0` for every `m ≠ 0, 1`: they are 2-isogenous, an edge of the Hecke correspondence `T₂`. **`corner_isogenies`**: `Φ₂(1728, 1728) = 0`, `Φ₂(0, 0) ≠ 0`, `Φ₂(0, 54000) = 0` |
| (8) | `t(η) = (α/β)m^{−1/2} ln[...]`, `t` defined modulo `Δt = 2πi√(3/λ)` | not used (the record's thermal circle is `RH.KerrComplexTime`) |
| (9) | `T_dS = H/2π` | not used |
| (10)–(11) | the conformally coupled scalar and its Weyl rescaling | not used |
| (12)–(13) | `ϕ̃` periodic in `2η∗`, and even or odd under the reflections through the bang and the dS boundary | the even/odd split is the one `odd_iff_golden` proves for the Frobenius swap on the Brandt cells (below); the join to `ϕ̃` is an identification |
| (14)–(17) | the mode equations near the bang (parabolic cylinder) and near dS (Bessel) | not used |
| (18) | the boundary conditions at the bang, `ϕ̃(0) = ±ϕ̃(0)`, `ϕ̃′(0) = ∓ϕ̃′(0)` | not used |
| — | the tetrad: `ẽ` even (Neumann), `e = a ẽ` odd (Dirichlet) | the odd sector is the golden plane (`odd_iff_golden`); thesis Ch 4 (ii) reads `15 = 2 ⊕ 13` as `a` and `ẽ`. Identification |

The CPT paper (1803.08928), from the surviving text:
- `a(−τ) = −a(τ)` (from its eq. (1)) and the universe/anti-universe pair are the same reflection.
- Its Bogoliubov rotation `(cos λ(k), i sin λ(k))` and the `SO(2)` family of CPT-invariant vacua are not used.

## The answer to "Hecke/Frobenius should be the sheet swap"

The swap appears in three places, each proved:

1. **On Turok's modulus.**
   - His "either root" `m ↔ 1/m` is the swap of the Frobenius pair of `X² − (x − 2)X + 1` (`q = 1`, trace `x − 2`), and
     `m` is the ratio of his two Friedmann turning points.
   - His duality (4) performs the same swap.
   - The trichotomy of his family is the black-hole trichotomy of `RH.HeckeHoles`, with the turning points twice the
     horizons:
     - close-to-flat is over-extremal, i.e. tempered;
     - the Einstein static universe is extremal (the cusp, `x = 4`, `j = ∞`);
     - far-from-flat is sub-extremal, the recollapsing and bouncing universes as the two horizons.
2. **On his time torus.**
   - The sheet swap `a → −a` is translation by a half period, a 2-torsion point.
   - The quotient of the time torus by it is 2-isogenous to the torus (`Φ₂ = 0`, every `m`). That is the elementary step
     of the Hecke operator `T₂`, the sum over 2-isogenies.
   - At the corners, `Φ₂(1728, 1728) = 0` is the `T₂` self-loop of the `j = 1728` cell (Brandt cell 0, one loop), and
     `Φ₂(0, 0) ≠ 0` is why the `j = 0` cell has none (cell 11).
3. **On the level-167 Brandt graph** (the supersingular reduction of `T₂`, the record's shtuka Frobenius).
   - `frob_commutes_mat`: the Frobenius swap `frob167` commutes with `B = T₂`.
   - `frob_fixes_cm`: it fixes every CM cell.
   - `frob_involution`: it is an involution.
   - `odd_iff_golden`: its odd part is exactly the golden plane `span(g₁, g₂)`. This is the sector Turok's odd scale
     factor is identified with in Ch 4 (ii).

**What is proved, what is cited, what is identified.**
- **Proved:** everything in the table rows marked in bold.
- **Proved afterwards** (`RH.SupersingularJ`, Tom: "Build it"):
  - `B = brandt167` is the Hecke operator `T₂` on the supersingular `j`-invariants mod 167: `Φ₂(jᵢ, Y)` splits over
    `𝔽₁₆₇²` with `jₖ` of multiplicity `Bᵢₖ`.
  - `frob167` is `j ↦ j¹⁶⁷` on them.

  Both were the tree's data until then.
- **Cited:** that the sheet swap is the half period of `sn` (`RH.CMCorners`' notes).
- **Identified, not proved:** that Turok's two sheets are the two Frobenius-swapped cells, and that his odd scale factor
  is the golden plane.

## Not done (resume points)

- Done: the supersingular `j`-invariants mod 167 (`RH.SupersingularJ`). Still open there: that these fifteen are
  *all* the supersingular `j`'s (cited: Deuring, `h = 15` in `RH.CMCorners.class_number_167`). Also open: that the
  matching of cells to `j`'s is unique up to Frobenius (found by search, not in Lean).
- The CPT paper's displayed equations: the text copy has none. The PDF (arXiv:1803.08928) has not been read.
- Boyle–Finn–Turok 1803.08930 (the companion), Turok–Boyle's thermodynamic and dimension-zero-scalar papers, and
  Bateman–Turok: not in `thesis_final/Refs`, not read here.
- The other four papers: scanned only.
