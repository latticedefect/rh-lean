import Mathlib



namespace Generations

/-!
# The octavians of twenty-four (2026-10-29 (64))

Owner: "Go! This is the object." (the integral form of the arithmetic octonions of `ℚ(ζ₂₄)`).

Coordinates: `√d`, `d = 1, 2, 3, 6, −1, −2, −3, −6` (`√−d = i√|d|`). `fieldZ` is the field product of `ℚ(ζ₂₄)`
(`√a·√b = (a,b)_∞ m √(ab')`), `starZ` the arithmetic octonion product (`√a ⋆ √b = F(a,b) m √(ab')`, `F` the sign rule of
`SignRule.lean`), `normZ u = Σ |d| u_d² = Tr(u ū)/8` the octonion norm (the trace form of the field), `bilZ` its
polarization. All statements are on integer vectors (elements scaled by a common denominator).
* `starZ_norm`, `starZ_alternative`, `starZ_one`: the √d-basis product is a composition algebra with norm
  `⟨1,2,3,6,1,2,3,6⟩` (the rational Cayley octonions `(−2, −3, −6)`).
* `zeta_mul`, `zeta_pow8`: `zetaB k = 4ζ^k`, `ζ = (√2 + √6 + √−6 − √−2)/4 = e^{iπ/12}` (`cos_pi_div_twelve`), and
  `ζ⁸ = ζ⁴ − 1` (`Φ₂₄`).
* `zeta_order`: **`ℤ[ζ₂₄]` is closed under the octonion product**: the cyclotomic integers are an order of the
  arithmetic octonions (the same lattice is a commutative ring under `fieldZ` and an octonion ring under `starZ`).
* `oct_order`, `oct_ideal`, `oct_contains_zeta`, `oct_contains_theta`: the lattice `ℤ[ζ₂₄] + ℤ[ζ₂₄]·θ`,
  `θ = (√6 + √−3)/3 = (√2 + i)/√3`, is closed under `⋆` and under multiplication by `ζ` (a fractional ideal: it is
  `𝔭₃⁻¹` for the prime `𝔭₃ | 1 + √−2` above 3).
* `oct_gram`, `oct_even`, `oct_unimodular`, `oct_det`: its norm lattice is even, unimodular, positive definite of rank 8,
  hence `E₈` [prior art, one line: the classification of even unimodular lattices of rank 8]. So `𝔭₃⁻¹` is a maximal
  order: **the octavians, as a fractional ideal of the 24th cyclotomic integers**.
* `theta_norm`, `theta_sq`, `pi_norm`: `N(θ) = 1`, `|σ_j θ| = 1` at every place, and `θ² = −π̄/π` with `π = 1 + √−2`
  (`ππ̄ = 3`): `θ` is the half-angle of the prime 3 in `ℚ(√−2)` (`arg θ² = arccos(1/3)`, an irrational turn).
[NUM-exact, `vision-V103-octavians/`: `ℤ[ζ₂₄]` lies in exactly 8 `E₈` lattices, 4 of them `⋆`-orders, two of these the
ideals `𝔭₃⁻¹ = ℤ[ζ] + ℤ[ζ]θ`, `𝔭̄₃⁻¹ = ℤ[ζ] + ℤ[ζ]θ̄`, swapped by `g₅`; each has 240 units = `μ₂₄ × 10` orbits; by
the ideal they generate: 24 `(1)` (roots of unity), 24 `𝔭̄₃/𝔭₃` (`μ₂₄θ`), 144 `𝔭₃⁻¹`, 48 `𝔭₂/𝔭₃`; the shells are
`240σ₃(n)` (`n ≤ 5`):
the octonion depth law `p³ + 1` (`depth_octonion`) is the trace-form count of `𝔭₃⁻¹`. The opposite orientation of the
Cayley form does not make `ℤ[ζ₂₄]` an order.]
-/

def starZ (u v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]

def fieldZ (u v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(1) * u 0 * v 0 + (2) * u 1 * v 1 + (3) * u 2 * v 2 + (6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (-1) * u 5 * v 4 + (-3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (2) * u 3 * v 1 + (-1) * u 4 * v 6 + (-2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (-1) * u 4 * v 7 + (-1) * u 5 * v 6 + (-1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (3) * u 2 * v 6 + (6) * u 3 * v 7 + (1) * u 4 * v 0 + (2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (1) * u 1 * v 4 + (3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (2) * u 1 * v 7 + (1) * u 2 * v 4 + (2) * u 3 * v 5 + (1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (1) * u 4 * v 3 + (1) * u 5 * v 2 + (1) * u 6 * v 1 + (1) * u 7 * v 0]

def zetaB : Fin 8 → Fin 8 → ℤ := ![![4, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, -1, 0, 1], ![0, 0, 2, 0, 2, 0, 0, 0], ![0, 2, 0, 0, 0, 2, 0, 0], ![2, 0, 0, 0, 0, 0, 2, 0], ![0, -1, 0, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 4, 0, 0, 0], ![0, 1, 0, -1, 0, 1, 0, 1]]

def octB : Fin 8 → Fin 8 → ℤ := ![![6, 0, 0, 0, 0, 0, 6, 0], ![0, 3, 0, 3, 0, -3, 0, 3], ![0, 0, 2, -8, 6, 0, -8, -8], ![0, 0, 0, 2, 0, 24, 32, 6], ![0, 0, 0, 0, 12, 0, 0, 0], ![0, 0, 0, 0, 0, 6, 0, -6], ![0, 0, 0, 0, 0, 0, 12, 0], ![0, 0, 0, 0, 0, 0, 0, 12]]

def zetaC : Fin 8 → Fin 8 → Fin 8 → ℤ := ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, -1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 1], ![0, 0, -1, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, -1], ![-1, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, -1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0]]]

def octC : Fin 8 → Fin 8 → Fin 8 → ℤ := ![![![-1, 0, 0, 0, 0, 0, 1, 0], ![0, 2, 0, -3, 0, 12, 8, 7], ![2, -4, -1, 0, 1, 0, -2, 0], ![-8, 3, 0, 2, 0, -5, 0, -4], ![0, 0, -3, -12, 2, 48, 30, 28], ![0, -3, 0, 6, 0, -25, -16, -15], ![-3, 0, 0, 0, 0, 0, 2, 0], ![0, 6, 0, -9, 0, 39, 24, 23]], ![![0, -1, 0, 3, 0, -12, -8, -7], ![-2, 0, 0, 0, 0, 0, 1, 0], ![4, 2, 0, -5, 0, 20, 12, 12], ![0, -8, -7, -12, 4, 48, 26, 28], ![0, -1, 0, 0, 0, -1, 0, 0], ![2, 0, 0, 0, 1, 0, -1, 0], ![0, -3, 0, 6, 0, -24, -16, -14], ![-3, 0, -3, -12, 0, 48, 31, 28]], ![![2, 4, 2, 0, -1, 0, 0, 0], ![4, -2, 0, 5, 0, -20, -16, -12], ![-14, 0, 0, 0, 0, 0, 7, 0], ![16, 13, 24, 70, -12, -284, -176, -164], ![-1, 0, 4, 20, -2, -80, -50, -48], ![-4, 3, 4, 8, -4, -30, -16, -17], ![4, 8, 3, 0, -2, 0, 0, 0], ![8, -8, 0, 15, 4, -65, -44, -38]], ![![-8, -3, 0, -1, 0, 5, 8, 4], ![0, 8, 7, 12, -4, -48, -26, -28], ![16, -13, -24, -70, 12, 284, 160, 164], ![-62, 0, 0, 0, 0, 0, 31, 0], ![0, 8, -16, -79, 8, 320, 200, 187], ![-1, -16, -15, -28, 8, 104, 65, 60], ![-16, -6, 0, -3, 0, 10, 16, 8], ![-6, 32, 24, 48, -13, -176, -109, -104]], ![![0, 0, 3, 12, -1, -48, -30, -28], ![0, 1, 0, 0, 0, 1, 0, 0], ![-1, 0, -4, -20, 2, 80, 51, 48], ![0, -8, 16, 79, -8, -320, -200, -187], ![-2, 0, 0, 0, 0, 0, 1, 0], ![0, -2, 0, 0, 0, -1, 0, 0], ![0, 0, 6, 24, -3, -96, -60, -56], ![0, 0, 0, 6, 0, -24, -16, -15]], ![![0, 3, 0, -6, 0, 26, 16, 15], ![2, 0, 0, 0, -1, 0, -1, 0], ![-4, -3, -4, -8, 4, 30, 20, 17], ![-1, 16, 15, 28, -8, -104, -64, -60], ![0, 2, 0, 0, 0, 1, 0, 0], ![-4, 0, 0, 0, 0, 0, 2, 0], ![0, 6, 0, -12, 0, 51, 32, 30], ![6, 0, 6, 24, -3, -96, -63, -56]], ![![-3, 0, 0, 0, 0, 0, 2, 0], ![0, 3, 0, -6, 0, 24, 16, 14], ![4, -8, -3, 0, 2, 0, -4, 0], ![-16, 6, 0, 3, 0, -10, 0, -8], ![0, 0, -6, -24, 3, 96, 60, 56], ![0, -6, 0, 12, 0, -51, -32, -30], ![-6, 0, 0, 0, 0, 0, 3, 0], ![0, 12, 0, -18, 0, 78, 48, 45]], ![![0, -6, 0, 9, 0, -39, -24, -22], ![-3, 0, 3, 12, 0, -48, -28, -28], ![8, 8, 0, -15, -4, 65, 36, 38], ![-6, -32, -24, -48, 13, 176, 115, 104], ![0, 0, 0, -6, 0, 24, 16, 15], ![6, 0, -6, -24, 3, 96, 57, 56], ![0, -12, 0, 18, 0, -78, -48, -45], ![-12, 0, 0, 0, 0, 0, 6, 0]]]

def octE : Fin 8 → Fin 8 → ℤ := ![![0, -1, 0, 3, 0, -12, -8, -7], ![0, 0, 3, 12, -1, -48, -30, -28], ![0, 3, -4, -22, 0, 89, 56, 52], ![1, -8, -4, 0, 4, 0, -2, 0], ![0, 1, 0, -3, 0, 13, 8, 8], ![2, 0, -3, -12, 1, 48, 29, 28], ![0, -3, 0, 6, 0, -24, -16, -14], ![-3, 0, 3, 12, 0, -48, -28, -28]]

def octA : Fin 8 → Fin 8 → ℤ := ![![2, 0, 0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 3, 12, -1, -48, -30, -28], ![0, 2, 0, -3, 0, 14, 8, 8], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 3, 0, -12, -8, -7], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, -3, 0, 13, 8, 8]]

def octT : Fin 8 → ℤ := ![0, 0, 0, 2, 0, -8, -5, -5]

def octG : Fin 8 → Fin 8 → ℤ := ![![2, 0, -2, 8, 0, 0, 3, 0], ![0, 2, -4, 0, 0, -2, 0, 3], ![-2, -4, 14, -16, 1, 4, -4, -8], ![8, 0, -16, 62, 0, 1, 16, 6], ![0, 0, 1, 0, 2, 0, 0, 0], ![0, -2, 4, 1, 0, 4, 0, -6], ![3, 0, -4, 16, 0, 0, 6, 0], ![0, 3, -8, 6, 0, -6, 0, 12]]

def octH : Fin 8 → Fin 8 → ℤ := ![![2, 0, 0, 0, 0, 0, -1, 0], ![0, 4, 0, -6, 0, 26, 16, 15], ![0, 0, 6, 24, -3, -96, -60, -56], ![0, -6, 24, 108, -12, -435, -272, -254], ![0, 0, -3, -12, 2, 48, 30, 28], ![0, 26, -96, -435, 48, 1754, 1096, 1024], ![-1, 16, -60, -272, 30, 1096, 686, 640], ![0, 15, -56, -254, 28, 1024, 640, 598]]


def normZ (u : Fin 8 → ℤ) : ℤ :=
  u 0 ^ 2 + 2 * u 1 ^ 2 + 3 * u 2 ^ 2 + 6 * u 3 ^ 2 + u 4 ^ 2 + 2 * u 5 ^ 2 + 3 * u 6 ^ 2 + 6 * u 7 ^ 2

def bilZ (u v : Fin 8 → ℤ) : ℤ :=
  2 * (u 0 * v 0 + 2 * u 1 * v 1 + 3 * u 2 * v 2 + 6 * u 3 * v 3 + u 4 * v 4 + 2 * u 5 * v 5 + 3 * u 6 * v 6 +
    6 * u 7 * v 7)

def sum8 (f : Fin 8 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem starZ_norm (u v : Fin 8 → ℤ) : normZ (starZ u v) = normZ u * normZ v := by
  simp only [normZ, starZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem starZ_alternative (u v : Fin 8 → ℤ) : starZ (starZ u u) v = starZ u (starZ u v) := by
  funext k
  fin_cases k <;> simp only [starZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem starZ_one (v : Fin 8 → ℤ) : starZ ![1, 0, 0, 0, 0, 0, 0, 0] v = v := by
  funext k; fin_cases k <;> simp [starZ]

/-- `zetaB k = 4 ζ^k`: each is `ζ` times the previous (field product), and `ζ⁸ = ζ⁴ − 1`. -/
theorem zeta_mul : ∀ k : Fin 7, fieldZ (zetaB 1) (zetaB k.castSucc) = fun t => 4 * zetaB k.succ t := by decide

theorem zeta_pow8 : fieldZ (zetaB 1) (zetaB 7) = fun t => 4 * (zetaB 4 t - zetaB 0 t) := by decide

/-- `ℤ[ζ₂₄]` is an order of the arithmetic octonions. -/
theorem zeta_order : ∀ i j t : Fin 8,
    starZ (zetaB i) (zetaB j) t = 4 * sum8 (fun k => zetaC i j k * zetaB k t) := by decide

/-- The octavian lattice `ℤ[ζ₂₄] + ℤ[ζ₂₄]θ` (basis `octB / 12`) is closed under the octonion product. -/
theorem oct_order : ∀ i j t : Fin 8,
    starZ (octB i) (octB j) t = 12 * sum8 (fun k => octC i j k * octB k t) := by decide

/-- It is closed under multiplication by `ζ`: a fractional ideal of `ℤ[ζ₂₄]`. -/
theorem oct_ideal : ∀ i t : Fin 8, fieldZ (zetaB 1) (octB i) t = 4 * sum8 (fun l => octE i l * octB l t) := by decide

/-- It contains `ℤ[ζ₂₄]`. -/
theorem oct_contains_zeta : ∀ k t : Fin 8, 3 * zetaB k t = sum8 (fun l => octA k l * octB l t) := by decide

/-- `12 θ = 4√6 + 4√−3`. -/
def thetaB : Fin 8 → ℤ := ![0, 0, 0, 4, 0, 0, 4, 0]

theorem oct_contains_theta : ∀ t : Fin 8, thetaB t = sum8 (fun l => octT l * octB l t) := by decide

theorem oct_gram : ∀ i j : Fin 8, bilZ (octB i) (octB j) = 144 * octG i j := by decide

theorem oct_even : ∀ i : Fin 8, octG i i % 2 = 0 := by decide

theorem oct_unimodular : ∀ i j : Fin 8, sum8 (fun k => octG i k * octH k j) = if i = j then 1 else 0 := by decide

theorem oct_det : (Matrix.of octG).det = 1 ∨ (Matrix.of octG).det = -1 := by
  have hm : Matrix.of octG * Matrix.of octH = 1 := by
    ext i j
    have := oct_unimodular i j
    simp only [sum8] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_eight, Matrix.one_apply]
    rw [this]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact Int.eq_one_or_neg_one_of_mul_eq_one hd

theorem normZ_pos (u : Fin 8 → ℤ) (hu : u ≠ 0) : 0 < normZ u := by
  have h : ∃ k, u k ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨k, hk⟩ := h
  have hk2 : 0 < u k ^ 2 := by positivity
  simp only [normZ]
  fin_cases k <;> simp at hk2 <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
    sq_nonneg (u 4), sq_nonneg (u 5), sq_nonneg (u 6), sq_nonneg (u 7)]

/-- `N(θ) = 1`: `normZ (12θ) = 144`. -/
theorem theta_norm : normZ thetaB = 144 := by decide

def piB : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, 0, 0]
def piBarB : Fin 8 → ℤ := ![1, 0, 0, 0, 0, -1, 0, 0]

/-- `π π̄ = 3` for `π = 1 + √−2`. -/
theorem pi_norm : fieldZ piB piBarB = ![3, 0, 0, 0, 0, 0, 0, 0] := by decide

/-- `θ² = −π̄²/3 = −π̄/π`: `(12θ)² = −48 π̄²`. -/
theorem theta_sq : fieldZ thetaB thetaB = fun t => -48 * fieldZ piBarB piBarB t := by decide

end Generations


namespace DesertSubdimension

/-- The fourth-power quarter-radius obtained from a partition into two pairs. -/
noncomputable def quarter (a b c d : ℝ) : ℝ := (a + b) * (c + d) / 4

/-- The eighth-power eighth-radius is below the eighth-power quarter-radius. -/
theorem quarter_lower (a b c d : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : a*b*c*d ≤ (quarter a b c d)^2 := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : c*d ≤ ((c+d)/2)^2 := by nlinarith [sq_nonneg (c-d)]
  have h := mul_le_mul h1 h2 (mul_nonneg hc hd) (sq_nonneg ((a+b)/2))
  unfold quarter
  nlinarith [h]

/-- The fourth-power quarter-radius is below the fourth-power half-radius. -/
theorem quarter_upper (a b c d : ℝ) :
    quarter a b c d ≤ ((a+b+c+d)/4)^2 := by
  unfold quarter
  nlinarith [sq_nonneg ((a+b)-(c+d))]

/-- The exact top-branch defect is one squared Walsh component. -/
theorem quarter_defect (a b c d : ℝ) :
    ((a+b+c+d)/4)^2 - quarter a b c d = ((a+b-c-d)/4)^2 := by
  unfold quarter
  ring

/-- Arithmetic variance certificate when 2b,3c,6d are integral. -/
theorem energy_integer_identity (b c d : ℚ) :
    6*(2*b^2+3*c^2+6*d^2) = 3*(2*b)^2+2*(3*c)^2+(6*d)^2 := by ring

/-- No nonzero integer energy lies strictly between 0 and 1. -/
theorem energy_integer_gap (a b c : ℤ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    1 ≤ 3*a^2+2*b^2+c^2 := by
  rcases h with h | h | h
  · have hp : 0 < a^2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg b, sq_nonneg c]
  · have hp : 0 < b^2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg a, sq_nonneg c]
  · have hp : 0 < c^2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg a, sq_nonneg b]

/-- A single nonzero quarter-branch defect bounds the actual Mellin-radius gap.
Use e >= 1/6 to obtain delta >= 1/(24*n^2). -/
theorem radius_log_gap (n e N : ℝ) (hn : 0 < n) (hN : 0 < N)
    (he : e < n^2) (hbound : N ≤ (n^2-e)^2) :
    e/(4*n^2) ≤ Real.log n/2 - Real.log N/8 := by
  have hn2 : 0 < n^2 := sq_pos_of_pos hn
  have hp : 0 < n^2-e := sub_pos.mpr he
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hn2)
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hn2), Real.log_pow] at hlog
  have hratio : (n^2-e)/n^2-1 = -e/n^2 := by field_simp; ring
  rw [hratio] at hlog
  have hnorm := Real.log_le_log hN hbound
  rw [Real.log_pow] at hnorm
  norm_num at hnorm hlog
  simp only [neg_div] at hlog
  have heq : e/(4*n^2) = (e/n^2)/4 := by ring
  rw [heq]
  linarith

/-- The sharpness family's field norm; its gap is asymptotic to 2/n^2. -/
theorem sharp_family (k : ℤ) :
    (k^2 + 2 + (k-1)^2 + 2) = 2*k^2-2*k+5 ∧
    (2*k - 2*(k-1)) = 2 := by constructor <;> ring

#print axioms quarter_lower
#print axioms quarter_upper
#print axioms quarter_defect
#print axioms energy_integer_identity
#print axioms energy_integer_gap
#print axioms radius_log_gap
#print axioms sharp_family

end DesertSubdimension


namespace DesertRootJunction

/-- The field norm in Q(sqrt 2, sqrt 3), taken in two quadratic steps. -/
def quarticNorm (n b c d : ℚ) : ℚ :=
  (n^2 + 2*b^2 - 3*c^2 - 6*d^2)^2 - 2*(2*n*b - 6*c*d)^2

/-- All three quarter-level norms forget precisely this signed cubic term. -/
theorem junction_identity (n b c d : ℚ) :
    quarticNorm n b c d =
      n^4 - 2*n^2*(2*b^2 + 3*c^2 + 6*d^2) +
      (2*b^2 + 3*c^2 + 6*d^2)^2 -
      4*(6*b^2*c^2 + 12*b^2*d^2 + 18*c^2*d^2) + 48*n*b*c*d := by
  unfold quarticNorm
  ring

theorem orientation_flip (n b c d : ℚ) :
    quarticNorm n b c d - quarticNorm n (-b) c d = 96*n*b*c*d := by
  unfold quarticNorm
  ring

/-- The two sheets differ by a multiple of 24n when 36bcd is integral. -/
theorem scaled_norm_jump (n b c d : ℚ) :
    9 * (quarticNorm n b c d - quarticNorm n (-b) c d) =
      24*n*(36*b*c*d) := by
  unfold quarticNorm
  ring

theorem paired_witness :
    quarticNorm 3 (1/2) (1/3) (-1/2) = 241/9 ∧
    quarticNorm 3 (-1/2) (1/3) (-1/2) = 457/9 ∧
    (3:ℚ)^2 - 2*(1/2)^2 = 17/2 ∧
    (3:ℚ)^2 - 3*(1/3)^2 = 26/3 ∧
    (3:ℚ)^2 - 6*(-1/2)^2 = 15/2 := by
  norm_num [quarticNorm]

#print axioms junction_identity
#print axioms orientation_flip
#print axioms scaled_norm_jump
#print axioms paired_witness

end DesertRootJunction


/-! Concrete certificates using the existing Generations/Octavians24.lean
table. Vectors carrying the suffix 12 are multiplied by 12. -/
namespace Generations.V110

def fieldConj (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0, u 1, u 2, u 3, -u 4, -u 5, -u 6, -u 7]

def octConj (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0, -u 1, -u 2, -u 3, -u 4, -u 5, -u 6, -u 7]

def wMinus12 : Fin 8 → ℤ := ![6, -6, 8, 2, 0, 0, 2, 4]
def wPlus12 : Fin 8 → ℤ := ![0, -3, 10, -1, -6, 3, -4, -1]
def coordsMinus : Fin 8 → ℤ := ![1, -2, 4, 20, -2, -81, -51, -47]
def coordsPlus : Fin 8 → ℤ := ![0, -1, 5, 21, -3, -84, -53, -49]

theorem paired_membership : ∀ i : Fin 8,
    wMinus12 i = sum8 (fun j => coordsMinus j * octB j i) ∧
    wPlus12 i = sum8 (fun j => coordsPlus j * octB j i) := by decide

theorem paired_field_values :
    normZ wMinus12 = 432 ∧ normZ wPlus12 = 432 ∧
    fieldZ wMinus12 (fieldConj wMinus12) = ![432, 72, 48, -72, 0, 0, 0, 0] ∧
    fieldZ wPlus12 (fieldConj wPlus12) = ![432, -72, 48, -72, 0, 0, 0, 0] := by decide

-- x is 3 times the actual norm-2 input; y,z are unscaled.
def tripleX3 : Fin 8 → ℤ := ![0, 0, 2, 0, 0, 0, 0, 1]
def tripleY : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, 0, 0]
def tripleZ : Fin 8 → ℤ := ![1, 0, 0, 0, 2, 0, 0, 0]
def left3 := starZ (starZ tripleX3 tripleY) tripleZ
def right3 := starZ tripleX3 (starZ tripleY tripleZ)

theorem reassociation_moduli :
    normZ left3 = 270 ∧ normZ right3 = 270 ∧
    fieldZ left3 (fieldConj left3) = ![270, 0, 0, 0, 0, 0, 0, 0] ∧
    fieldZ right3 (fieldConj right3) = ![270, 144, 0, 0, 0, 0, 0, 0] := by decide

theorem reassociation_norm_arithmetic :
    ((30:ℤ)^2 - 2*16^2)^2 = 2^4*97^2 ∧ Nat.Prime 97 ∧
    Nat.Prime 241 ∧ Nat.Prime 457 := by norm_num

-- A norm-23 lift has no zero-energy one-step channel; the inverse return
-- still reaches scalar 23 and its ordinary half-radius prime clock.
def x23 : Fin 8 → ℤ := ![2, 1, 0, 0, 3, 2, 0, 0]
theorem sector23_return :
    normZ x23 = 23 ∧
    fieldZ x23 (fieldConj x23) = ![23, 16, 0, 0, 0, 0, 0, 0] ∧
    starZ (octConj x23) x23 = ![23, 0, 0, 0, 0, 0, 0, 0] := by decide

#print axioms paired_membership
#print axioms paired_field_values
#print axioms reassociation_moduli
#print axioms reassociation_norm_arithmetic
#print axioms sector23_return

end Generations.V110


/- Algebra of the integer coupling kernel at angular degree 32.
The identification with octavian shell operators uses the paper proof in
clock-transport/ANGULAR.md; it is not assumed to be formalized here. -/
namespace DesertAngularKernel

def coupling (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

theorem alternating (u v : ℤ × ℤ) : coupling u v = -coupling v u := by
  simp only [coupling]
  ring

theorem plucker (u v w z : ℤ × ℤ) :
    coupling u v * coupling w z - coupling u w * coupling v z +
      coupling u z * coupling v w = 0 := by
  simp only [coupling]
  ring

theorem anchors_two_three (u v : ℤ × ℤ) :
    coupling u v = coupling (1, 0) u * coupling (672, 1) v -
      coupling (1, 0) v * coupling (672, 1) u := by
  simp only [coupling]
  ring

theorem prime_table :
    coupling (1, 0) (672, 1) = 1 ∧
    coupling (1, 0) (9111680, 2484) = 2484 ∧
    coupling (672, 1) (9111680, 2484) = -7442432 ∧
    coupling (9111680, 2484) (1295217216, 852426) = 4549713371136 := by
  norm_num [coupling]

end DesertAngularKernel

#print axioms DesertAngularKernel.alternating
#print axioms DesertAngularKernel.plucker
#print axioms DesertAngularKernel.anchors_two_three
#print axioms DesertAngularKernel.prime_table
