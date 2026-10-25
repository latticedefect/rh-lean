# Section 4 finite-arithmetic review

Scope: full §4 of `notes/Turok Correspondance/8_letter_to_send.md` (lines 268–307), checked against every named notebook and saved receipt, then against the full relevant thesis passages. No calculation was rerun.

## Actionable wording

1. **Replace “Its orientation eigenmodes split six and seven.”** The 42-dimensional object is the auxiliary-level-2 Brandt module `BrandtModule(167,2)`. Only its 13-dimensional \(T_2\)-eigenspace at eigenvalues \(\pm1\) is called the orientation part in the thesis; its multiplicities are 6 at \(+1\) and 7 at \(-1\). The other 29 dimensions are one Eisenstein plus two 14-dimensional cuspidal copies. Sources: `05_brandt_hamiltonian/chapter.md:2934`–`2967`; `notes/Turok Correspondance/notebooks/12_orientation_module_and_class_numbers.sage:9`–`18`; receipt `notebooks/_out/12_orientation_module_and_class_numbers.out.txt:1`.

   **Recommended sentence:** “The auxiliary-level-2 Brandt module at 167 has dimension 42. In its \(T_2\) spectrum, the 13-dimensional \(\lambda=\pm1\) orientation subspace splits with multiplicities 6 and 7. Hence \(\dim M-\dim\ker(T_2-I)=42-6=36\). Calling the six \(+1\) modes ‘interface’ modes, and the complementary 36 modes Fradkin–Tseytlin scalars, is an interpretation.”

2. **Keep \(42-6=36\), but not as geometric subtraction.** The equality is an exact dimension computation. The identifications \(6=Z_B\), “interface orientation,” and “the other 36 are internal/non-interface modes” are interpretive; no receipt constructs an interface operator or proves that the full 36-dimensional complement carries only orientation data. The thesis marks the \(6+7\) split as computation and its interface/frustration reading as identification (`05_brandt_hamiltonian/chapter.md:2957`–`2967`); the stronger “internal to each cell” wording occurs in `12_cosmology_gravity/chapter.md:633`–`652`.

3. **Name the operator and space in the four-level table.** The pairs \((13,2),(11,6),(18,5),(18,11)\) are not \(T_2\) orientation multiplicities. They are the \(+1/-1\) eigenspace dimensions of

   \[
   U_p=\texttt{BrandtModule}(p).\texttt{hecke\_matrix}(p)
   \]

   on the ordinary \(H(p)\)-dimensional Brandt modules, whose dimensions are \(15,17,23,29\). Sources: `05_brandt_hamiltonian/chapter.md:2996`–`3026`; `12_cosmology_gravity/chapter.md:506`–`517`. “Even/odd” is ambiguous because Sage’s Fricke convention differs by a sign on cusp forms (`05_brandt_hamiltonian/chapter.md:3020`–`3026`).

   **Recommended headings:** “\(\dim U_p^{+}\)” and “\(\dim U_p^{-}\),” plus: “The dimensions are computed; time-symmetric/time-antisymmetric or bosonic/fermionic labels are interpretations and convention-dependent.”

4. **The two sums are correct but come from different arithmetic.** The involution traces are \(11,5,13,7\), giving

   \[
   \sum_p(\dim U_p^+-\dim U_p^-)=36.
   \]

   The imaginary-quadratic field class numbers are \(11,10,13,14\), summing to 48. Sources: `notebooks/_out/12_orientation_module_and_class_numbers.out.txt:1`–`9`; `04_substrate/chapter.md:2864`–`2876`. Equating the sums with BTV’s \(n'_0=36\) and \(n_{1/2}=48\) is interpretation, not a theorem connecting the spaces.

5. **Make the root count conditional.** The exact facts are \(240=15\times16\), existence of a greedy partition into fifteen independent 16-root blocks, and a three-vertex shed set \(\{0,11,12\}\). No receipt constructs a canonical bijection from those root blocks to the fifteen Brandt vertices. Receipt 19 creates blocks using only root order and adjacency (`04_substrate/sage/19_e8_partition_direct.sage:193`–`258`); its labels are unrelated to Brandt vertex labels. Receipt 20 finds the induced inter-block matrix uniform and explicitly says it does **not** carry \(B_2(167)\)’s non-uniform structure (`04_substrate/sage/_out/20_e8_partition_vs_brandt.txt:35`–`39`). It also builds `BrandtModule(2,167)` and obtains a 14-dimensional matrix (`04_substrate/sage/20_e8_partition_vs_brandt.sage:132`–`142`; output lines 18–23), so it cannot establish the claimed 15-vertex correspondence.

   **Recommended sentence:** “The factorisation \(240=15\times16\) permits an assignment of one 16-root block to each Brandt vertex; under that proposed assignment, the three shed vertices would account for \(3\times16=48\) roots. A canonical vertex-to-root-block map has not been constructed.”

6. **Specify the provenance of \(15,20,38,144\).** These are the even-order Bass–Hashimoto non-backtracking trace coefficients

   \[
   N_{B_0},N_{B_2},N_{B_4},N_{B_6}=(15,20,38,144),
   \]

   where \(N_{B_0}=\operatorname{tr}I=H(167)=15\) is a dimension/zero-length convention, not a positive-length walk count. The positive-order values use \(p_0=I,\ p_1=B,\ p_k=Bp_{k-1}-2p_{k-2}\); the saved length-1-through-6 vector is \((4,20,18,38,60,144)\). Sources: `appendices/E_walk_tables/appendix.md:10`–`39`; `10_sm_lagrangian/chapter.md:281`–`302`; `notebooks/_out/39_their_unkeyed_questions.out.txt:25`–`30`; `notebooks/44_the_remaining_questions.sage:24`–`30`.

   **Recommended sentence:** “The finite coefficients \(N_{B_0},N_{B_2},N_{B_4},N_{B_6}=15,20,38,144\) are traces of the Bass–Hashimoto non-backtracking polynomials of \(B_2(167)\), with \(N_{B_0}=15\) denoting the module dimension. Their identification with continuum Seeley–de Witt coefficients remains open.” This agrees with `10_sm_lagrangian/chapter.md:445`–`455`; do not inherit the stronger “ARE” language at lines 266–303.

7. **Keep \(27/28\) proposal-grade.** The numerator is computed:

   \[
   \sum_{\lambda\in\text{golden sector}}(3-\lambda)^2=27=|\det B_2(167)|=3^3,
   \]

   from the shifted golden polynomial \(x^2-7x+11\) (`11_qm_brandt_arithmetic/chapter.md:2013`–`2030`). The denominator identity \(28=\sigma_1b=4\times7=\dim\mathrm{SO}(8)\) is exact. The step \(n_s:=27/28\) is not derived from a perturbation equation or continuum limit; the thesis marks the dim-0-scalar reading as identification (`12_cosmology_gravity/chapter.md:1779`–`1795`). The letter’s “numerical proposal” wording is therefore correct.

   If higher orders are mentioned, say: “No higher-order correction to \(n_s\) has been derived.” Notebook 44’s claim that no higher order exists (`notebooks/44_the_remaining_questions.sage:56`–`61`) is explicitly corrected by notebook 45 (`notebooks/45_anomaly_jitterbug_and_the_higher_orders.sage:77`–`93`). Notebook 46 tests an assumed transcription of the \(\alpha\) resolvent and states that no tilt digit array exists (`notebooks/46_tilt_higher_orders_attempt.sage:8`–`13`, `48`–`51`); it is exploratory, not a derivation.

## Status ledger

| Claim | Status | Audit result |
|---|---|---|
| BTV null ray \((1:4:0:3)\), scaled \((12,48,0,36)\), and \(\widetilde G_*=\pi/3\) | computation from quoted coefficients | Verified by notebook 01 and `notebooks/_out/01_btv_nullspace_from_papers.out.txt:1`–`19`. |
| `BrandtModule(167,2)` has dimension 42 | computation | Verified. It carries orientation data; its \(\pm1\) orientation subspace has dimension 13. |
| \(T_2\) orientation multiplicities \(6,7\) | computation | Verified on the 13-dimensional \(\lambda=\pm1\) subspace. |
| \(42-6=36\) | arithmetic/computation | Verified; complement/interface meaning is interpretation. |
| Four-level \(U_p\) counts and sum 36 | computation | Verified; these are ordinary Brandt-module involution eigenspaces. |
| Field class numbers \(11,10,13,14\) and sum 48 | computation | Verified; identifying the sum with fermions is interpretation. |
| \(3\times16=48\) | arithmetic conditional on assignment | Exact multiplication; graph-vertex/root-block correspondence unresolved. |
| \(15,20,38,144\) | finite computation | Verified as \(N_{B_{0,2,4,6}}\); continuum identification open. |
| \(27\) and \(28\) identities | finite computation | Verified separately. |
| \(n_s=27/28\) | interpretation/numerical proposal | Not dynamically derived; current letter status appropriate. |

## Named-notebook relevance

- Direct support: 01 (BTV nullspace), 12 (42-dimensional module, \(\pm1\) multiplicities, field class numbers), 20 (root decompositions only), 39 (walk counts), 44 (direct comparison), 45 (corrections), 46 (exploratory tilt transcription).
- Tangential support: 14 supplies \(240/15=16\) and related finite-geometry identities but no vertex-to-root map (`notebooks/14_connes_finite_geometry_identities.sage:17`–`19`).
- Not sources for §4’s audited counts: 27 (lepton exponents), 28 (FCC \(C_3\) neighbours), 29 (hadron backbones/mixing), 30 (Connes mass sum rule). Their own scope statements are `notebooks/27_lepton_tower_exponents_koide_remainders.sage:2`–`6`, `notebooks/28_fcc_neighbours_under_c3.sage:2`–`6`, `notebooks/29_hadron_backbones_and_mixing_fractions.sage:2`–`7`, and `notebooks/30_connes_mass_relation_at_pole_masses.sage:2`–`5`. If the support list is claim-by-claim, remove 27–30 from §4.
