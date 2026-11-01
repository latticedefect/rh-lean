# remainder_split — proposal (before any computation; 2026-10-31)

Tom, 2026-10-31: "the remaind of 137 is the resonance of the quasicrystal resonancing involuting and the wave", "go but
try it in lean if you can". The thesis (ch. 6 §6.1.3) writes α⁻¹ = 137 + δ + [Z₁₆₇(β) − H], H = 15, with
Z₁₆₇(β) − H = Tr[B(βI − B)⁻¹] = Σ_λ λ/(β − λ) over the 15 eigenvalues of B = B₂(167), β = α⁻¹.
Question: how does this remainder split over the involution B(167) (W = +1 sector: 13 modes incl. the Eisenstein 3;
W = −1 sector: the golden pair, roots of x² + x − 1)?
Exact: the golden pair's share is (2 − β)/(β² + β − 1) (Lean lemma, intake/raw/plans_2026-10-31/ricci/RemainderSplit.lean).
Computed: both shares at β = CODATA 2022 α⁻¹ = 137.035999177, the thesis's value 0.031865984680638504 as a cross-check,
δ = α⁻¹ − 137 − (Z − H), and the sector split of each eigenvalue (B(167) eigenvalue on its eigenvector).
No prediction (a decomposition); the receipt records the numbers. Sage 10.9, `BrandtModule(167)`.
