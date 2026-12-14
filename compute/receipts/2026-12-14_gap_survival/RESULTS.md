# gap_survival — results (2026-12-14)

VERDICT: positive

Every check of the Lean statements holds on the real spectra (69 checks, 0 failures; no stop).

| quantity | value |
|---|---|
| spectrum of `B₂(167)` | vacuum 3 once; cusp from −2.5489 to 2.6393 |
| spectrum of `B₃(167)` | vacuum 4 once; cusp from −3.1060 to 3.3646 |
| `q = 2`: floor `1 − sech η₂ = (√2 − 1)²/3` | 0.0571910; min normalised cusp gap at 167: 0.120224 |
| `q = 3`: floor `1 − sech η₃ = (√3 − 1)²/4` | 0.133975; min normalised cusp gap at 167: 0.158853 |
| Ramanujan at `q = 3` | max \|λ\| on the cusp 3.364587 ≤ 2√3 = 3.464102 |
| certificate `N3 = L3 diag(D3) L3ᵀ` | exact over ℚ; 14 positive pivots, the last 0 |
| `α⁻¹`, muon, tau: `s` | 7.098257, 7.691804, 11.763723 (all > 1); `η_x = (2s − 1)η₂` to 1e−30 |
| cusp factors `1 − λ/x` against `1 − cos θ/cosh η_x` | equal to 1e−30; min factor ≥ `1 − sech η_x` at all three |
| Ward factor `1 − 3/x` against `1 − cosh η₂/cosh η_x` | equal to 1e−30; 0 at the photon |
| energies of `L = 3I − B₂(167)` | one zero; gap 0.3606733 ≥ (√2 − 1)² = 0.1715729 |
| `1 − ρ_t(vacuum)`, t = 5, 10, 20, 50 | 0.18202, 0.029066, 7.44e−4, 1.47e−8 (bound `14e^{−dt}`: 5.94, 2.52, 0.453, 2.63e−3) |
| doubling defect `p(t)`, same t | 0.37235, 0.058250, 1.49e−3, 2.95e−8; equal to `−log Tr ρ_t²` to 1e−30 |
| `Tr p_k(B₂)`, k = 0..6 | 15, 4, 20, 18, 38, 60, 144 |
| split of 144 | vacuum `p₆(3) = 127`, cusp 17 = golden pair (`1/φ`, `−φ`) 4 + orbit b 13 |
| Ihara–Bass `Tr A_k(B₂)`, k = 0..6 | 15, 4, 5, 14, 18, 42, 106 (`Tr A₆ = 144 − 38`) |
| §5 cross-check: fixed point, `δ = 0` | 137.0318670267255…, in `[137.0315, 137.0322]`; `f'(β*) = −0.000252194`; `K` on `[135, ∞)` = 0.00134481 ≤ 5/1936 = 0.00258264; `η_{β*}` = 4.573533 |

Read: the gap at 167 is about twice the Ramanujan floor at both `q` (0.120 against 0.057, 0.159 against 0.134). The three
lepton points sit at `s = 7.10, 7.69, 11.76` in the tree coordinate (the thesis's muon and tau values), deep in the
α domain, where every cusp factor is within 0.002 of 1. The concentration bound with `d = (√2 − 1)²` is loose by a factor
of 33 to 2·10⁵ at t = 5 to 50, because the true gap is 0.361; it is a bound, not an estimate. The name `nb6` in the tree is
the range-6 Hecke harmonic (`T_{2⁶}`), not the Ihara–Bass non-backtracking trace, which is 106.
