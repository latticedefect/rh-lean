# Chapter 4 jitterbug parameter correction (2026-09-25)

Focused independent check of the duplicated projection claims in the current manuscript §4.3.3c and §4.5.2c. No manuscript edits.

## Source and exact calculation

`04_substrate/sage/28_jitterbug_through_golden_fold.sage` lines 20 and 66–69 define the number-field generator by `x²−x−1` and then set `phi_golden=phi_a+1`. Under the source's own positive numerical embedding, `phi_a` is φ=(1+√5)/2, not 1/φ, so `phi_golden=φ²`. Its first-three-coordinate projection matrix (lines 35–40) has Gram matrix with diagonal φ+2 and every off-diagonal φ. Thus every labeled vertex with two nonzero entries ±1,±t has squared projected norm

`N_±(t)=(φ+2)(1+t²)±2φt`, six of each for t>0.

Exact check: `sage thesis_final/04_substrate/review_checks_2026-09-25/sol_jitterbug_parameter_exact.sage > thesis_final/04_substrate/review_checks_2026-09-25/sol_jitterbug_parameter_exact.log` exited 0. Source SHA-256 `d45a4b08c495815158305e1b9a24da3c7273672aa39851d510976702c24177eb`; checking script SHA-256 `fb89457561e4a6bb909826aa62337c5c8f3a170929c70641edc41d4a9961b7c2`; output SHA-256 `5a79dd87e5c2c23ca8250c89cb26e5f15d72a991302fd9ab5c58871efcc698d6`.

| t | raw labels / distinct points | squared projected norms | geometry |
|---|---:|---|---|
| 0 | 12 / 6 | 12 × (φ+2) | octahedral collapse |
| 1 | 12 / 12 | 6 × 4; 6 × 4φ² | cuboctahedral 6+6 shell contact |
| true φ | 12 / 12 | 6 × 3φ²; 6 × 7φ² | regular icosahedron |
| receipt's `phi_golden`=φ² | 12 / 12 | 6 × (7+8φ); 6 × (11+16φ) | nonregular later deformation |

At t=φ the 66 unordered point pairs have distance-squared counts 30×4, 30×4φ², and 6×(4φ+8), the three-distance signature of the regular icosahedron with 30 shortest edges. At t=φ² there are five distances and only six shortest pairs, so that value does not describe the regular icosahedron. Since `3φ² < 4φ² < 7φ²`, the true icosahedral projection has six vertices **between** the two root-shell radii and six beyond the outer radius. The old pair `(7+8φ,11+16φ)` is correct only for the misparameterized t=φ².

The cuboctahedron alone has *simultaneous equality* with both specified radii within this one-parameter family: if `N_−=4` and `N_+=4φ²`, subtraction gives `4φt=4φ`, hence t=1. This narrower exact statement survives. The claim that every vertex moves to a single sector upon shearing to the icosahedron does not. Continuous off-root jitterbug points need not themselves be elements of either discrete 240-root shell.

## Replacement-ready wording for both duplicated sections

“For the selected first-three-coordinate embedding, the twelve labeled vertices have projected squared norms `N_±(t)=(φ+2)(1+t²)±2φt`, six of each. At the cuboctahedral state t=1 these are 4 and 4φ², so that state exactly contacts both root-shell radii. At the regular icosahedral state t=φ they are 3φ² and 7φ²: six projected vertices lie strictly between the two radii and six beyond the outer one. The previously printed values 7+8φ and 11+16φ belong to t=φ², which is not the regular icosahedron. The octahedral t=0 limit gives φ+2 for each of twelve labels, paired into six distinct points. The shell-contact calculation is exact for this selected embedding; identifying these off-root continuous configurations with physical sectors is a separate proposal.”

The source receipt should be corrected independently before being cited as a check of t=φ. Its later physical summary and numeric shell labels inherit the wrong parameter; the current check does not certify those interpretations.
