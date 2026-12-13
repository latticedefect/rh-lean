# glued_genus_chirality — 2026-12-13

## Proposal
- QUESTION: The golden chirality on the icosian side (intake/raw/plans_2026-12-12/glued_genus, Chirality.lean): with sigma the conjugation sqrt5 -> -sqrt5 of K = Q(sqrt5), applied to coefficients, (a) does sigma preserve the 120 unit icosians and the icosian ring J; (b) which rational functionals f(a + b phi) = alpha a + beta b make sigma(J) an even unimodular lattice with 240 roots, in particular the one that does it for J; (c) does gluing three copies of sigma(J) by sigma(h), for the three twists h that give Leech on J, give Leech; (d) in the golden-twist Hilbert theta difference D over Q(sqrt5) (plain twist 1+i minus golden twist), are the normalized values at the two primes above 11 equal, and at the two above 19, and does the conjugate model give D(sigma I) at every ideal I?
- HYPOTHESIS: (a) sigma does not preserve the 120 unit icosians, and sigma(J) != J as a Z-lattice; (b) sigma(J) is E8 for the same family of forms (f o sigma^-1), and for the form alpha = 1, beta = 0 of J; (c) yes, sigma(h) on sigma(J) gives Leech (sigma is an isometry for the transported form); (d) a(p11) = a(p11') = 252, a(p19) = a(p19') = -220, and D_sigma(I) = D(sigma(I)).
- REFUTES: sigma(J) not E8 for any form of the family; no Leech from sigma(h); a(p) != a(p') at 11 or 19.
- NODES: (none)

## Run
- command: `sage compute/sage/glued_genus_chirality/glued_genus_chirality.sage.py`
- sage: 10.9
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 1fd3db8e434916ef1df234ec1b8b9280198addcc (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"TMAX": "24", "alpha_range": ["1", "2", "1/2"], "beta_range": ["0", "1", "-1", "2", "-2", "1/2", "-1/2"]}`
- wall time: 69.6 s
- log: log.txt
