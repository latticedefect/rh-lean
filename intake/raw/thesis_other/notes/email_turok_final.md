# Email to Neil Turok — FINAL v3

**BEFORE SENDING: verify spelling of Snieckus/Crudden. Verify BrandtModule(167, 2) gives dim 42 in Sage (confirmed 2026-06-26).**

**Subject:** Your black mirrors and a CPT decomposition on the supersingular isogeny graph at level 167

Hi Neil,

I saw your London talk — it was great. I think we met briefly at Queen's (I studied under Snieckus and Crudden). 


I've been studying the Brandt matrix B₂(167) — the 2-isogeny adjacency on the 15 supersingular elliptic curves in characteristic 167. Its Atkin-Lehner involution W satisfies W² = I and commutes with the Hecke operator T₂, so the 15-dimensional Brandt module decomposes into W = +1 (13 modes) and W = −1 (2 modes). The W = −1 sector is exactly the golden eigenvalue pair {1/φ, −φ} — roots of T² + T − 1, the orbit-a factor of the characteristic polynomial.

This looks like your black mirror construction done arithmetically. In your paper with Tzanavaris and Boyle, the horizon connects the exterior to its own CPT image — two copies glued at the boundary, no interior. On the Brandt module, W does the same thing: the 13 time-symmetric modes are the "exterior" (they don't distinguish forward from backward), and the 2 time-antisymmetric golden modes are the "mirror surface" where the CPT identification happens. The arrow of time lives in those 2 modes — the only part of the spectrum that flips under W.

Three things fall out of this decomposition that connect to your other work:

**1. Your BTV fixed point.** The oriented Brandt module at level 167 is 42-dimensional. Its W-orientation eigenvalues split (6, 7). The 240 E₈ roots partition into 15 blocks of 16 (one SO(10) half-spinor per supersingular curve — verified as independent sets on the actual root system). Combining the Ricci flow surgery 15 = 12 + 3 with the 16 roots per curve: the 3 shed vertices × 16 = 48 = your n₁/₂, and 42 − 6 = 36 = your n₀'. The ratios 4 and 3 are the Pythagorean legs from the extremal Kerr BPT orbit radii {1, 2, 4, 9}M.

**2. Your free boundary condition.** Your June 2026 paper shows the free boundary condition excludes Kasner/BKL but admits conformally regular spacetimes. The Brandt operator's spectrum has a Ramanujan mass gap Δ = (√q − 1)² > 0 at every Hecke frequency (Deligne 1974). This gap is what prevents the BKL chaos from collapsing — the primon gas condenses before reaching the singularity. The black mirror (no interior, two glued exteriors) is the spectral statement that the W = +1 sector is self-contained.

**3. A curvature decomposition I haven't seen anywhere.** Evaluate T² + T − 1 at T = q − 2 for each Hecke frequency, and add the Q(√5)-norm of the golden eigenform's Hecke eigenvalue at that prime:

| q | force | geometry + arithmetic | = sum |
|---|---|---|---|
| 2 | EM | −1 + (−1) | −2 |
| 3 | strong | +1 + (−1) | **0** |
| 5 | weak | 11 + 1 | 12 |
| 7 | gravity | 29 + 5 | 34 |

The strong vacuum has zero total curvature — the universal geometric piece (the orbit-a polynomial, level-independent) and the level-specific arithmetic piece (the Hecke norm at 167) exactly cancel at q = 3, by Galois conjugation of the golden eigenform. Does this connect to anything on the spectral geometry side of your work?

I should be upfront: I live in Toronto and run an analytics firm. I'm not in academia anymore. 

I stumbled into this years ago exploring lepton mass ratios, found a golden-ratio exponent relationship that looked like crystal structure, and followed it into group theory and modular forms. 

I've gotten that's intersting feedback from a former solid state colleauge.. but realize how crazy/cranky it makes me look. 

You're the first person in physics I've reached out to about this. 

Best,
Tom
