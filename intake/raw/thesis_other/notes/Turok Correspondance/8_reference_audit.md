# Reference cleanup audit — 8 September 2026

Scope: Appendix C of `8_letter_to_send.md`, plus six targeted citation-link replacements in the body. No scientific equations, numerical values, notebooks, original drafts or shared thesis bibliography were changed.

## Sources and conventions

- Recovered the complete grouped list from `4_writeup_for_turok.md` §12, rather than parsing the redraft’s broken bullets.
- Reused existing `bibliography/refs.bib` keys where the source matched. Additional labels are local Markdown citation tags, not unregistered Pandoc citations. They will need BibTeX entries at LaTeX conversion.
- Main Turok/Boyle paper titles and publication details come from the fifteen local `1_their_work` source digests. Preprint versus publication dates are retained, not silently upgraded.
- Retained incomplete legacy entries with †. This is a reference-formatting and identification audit, not a claim to have reverified every paper’s contents.

## Corrections and qualifications

- Added Myers–Perry, central to §§1 and 8 but missing from the inherited list.
- Split grouped papers into separate entries (including the two CPT-universe papers, Shimura, Bass/Hashimoto, BCJ, Volkov, and the spectral-action references).
- Disambiguated Boyle–Turok 2021a (two-sheeted universe) from 2021b (dimension-zero scalar cancellation) in the source paragraphs.
- Corrected the letter’s Mummery–Silk title and linked [Black hole supercolliders](https://arxiv.org/abs/2506.01437). The shared `mummery2025` BibTeX title differs and was deliberately not edited.
- Identified the authorless JHEP 03 (2022) 074 citation as [Gabriel Menezes](https://arxiv.org/abs/2112.00978).
- Identified the Cheung–Shen action paper from [arXiv:1612.00868](https://arxiv.org/abs/1612.00868) and Holdom from [arXiv:2408.04089](https://arxiv.org/abs/2408.04089).
- Popławski’s inherited journal/year pair was inconsistent with the existing records; listed the three separately identified thesis sources instead.
- The source “Dubois-Violette–Todorov 2016” cannot safely be replaced by `duboisviolette2016`, which is a single-author paper. Kept the unresolved joint citation distinct.
- The source “Chester–Marrani–Rios 2023” cannot safely be replaced by `marrani2020`, which identifies a different paper. Kept it unresolved.
- Witten 2026 resolves to the existing entanglement-wedge paper. The original separate phrase “area as a function” does not identify an additional paper and still needs clarification if intended as a second citation.
- Dechant and Tosatti citation keys retain their historical year suffixes; displayed publication dates follow the existing bibliography.
- Added an observational-input group without changing the chosen experimental baselines or claiming these are the newest measurements.
- Added the missing Deuring, Gross–Zagier, Gross–Kohnen–Zagier, Kohnen–Zagier, Kolyvagin–Logachev and Borcherds references for the constructions already discussed. Added the explicit CODATA-2018 report and the existing Planck reference. These additions identify sources, not new derivations.

## Entry provenance

| Citation tag | Existing BibTeX key | Source | Identification incomplete |
|:--|:--|:--|:--|
| `boylefinnturok2018` | `boylefinnturok2018` | notes/Turok Correspondance/1_their_work/01_1803.08928_CPT_symmetric_universe_2018_READ.md |  |
| `boylefinnturok2022` | `` | notes/Turok Correspondance/1_their_work/02_1803.08930_big_bang_CPT_neutrino_DM_2022_READ.md |  |
| `boyleturok2021a` | `` | notes/Turok Correspondance/1_their_work/03_2109.06204_two_sheeted_universe_arrow_of_time_2021_READ.md |  |
| `boyleturok2021b` | `` | notes/Turok Correspondance/1_their_work/04_2110.06258_dimension_zero_scalars_36_2021_READ.md |  |
| `boyleteuscherturok2022` | `` | notes/Turok Correspondance/1_their_work/05_2208.10396_big_bang_as_mirror_strong_CP_2022_READ.md |  |
| `turokboyle2024` | `` | notes/Turok Correspondance/1_their_work/06_2201.07279_gravitational_entropy_flatness_2022_READ.md |  |
| `boyleturok2024` | `` | notes/Turok Correspondance/1_their_work/07_2210.01142_thermodynamic_solution_puzzles_2022_READ.md |  |
| `turokboyle2023` | `` | notes/Turok Correspondance/1_their_work/08_2302.00344_minimal_explanation_primordial_perturbations_2023_READ.md |  |
| `btv2025` | `btv2025` | notes/Turok Correspondance/1_their_work/09_2509.09346_fixed_points_classical_gravity_BTV_2025_READ.md |  |
| `blackmirrors2024` | `` | notes/Turok Correspondance/1_their_work/10_2412.09558_black_mirrors_2024_READ.md |  |
| `tzanavarisboyleturok2026` | `tzanavarisboyleturok2026` | notes/Turok Correspondance/1_their_work/11_2606.18128_free_boundary_problem_GR_2026_READ.md |  |
| `batemanturok2026` | `` | notes/Turok Correspondance/1_their_work/12_2607.00096_hidden_ghost_parity_2026_READ.md |  |
| `anderson2026` | `` | notes/Turok Correspondance/1_their_work/13_2608.12210_four_derivative_scalar_RG_2026_READ.md |  |
| `boyle2026` | `boyle2026` | notes/Turok Correspondance/1_their_work/14_2601.07769_spacetime_quasicrystals_boyle_mygdalas_2026_READ.md |  |
| `boyledeng2025` | `` | notes/Turok Correspondance/1_their_work/15_2511.11548_CPT_symmetric_kahler_dirac_boyle_deng_2025_READ.md |  |
| `holdom2024` | `` | Primary arXiv metadata: 2408.04089 |  |
| `myersperry1986` | `myersperry1986` | bibliography/refs.bib; explicitly used in §§1 and 8 |  |
| `ahh2017` | `ahh2017` | bibliography/refs.bib; matched to original §12 |  |
| `aho2020` | `aho2020` | bibliography/refs.bib; matched to original §12 |  |
| `gov2018` | `gov2018` | bibliography/refs.bib; matched to original §12 |  |
| `kmoc2018` | `kmoc2018` | bibliography/refs.bib; matched to original §12 |  |
| `mow2014` | `mow2014` | bibliography/refs.bib; matched to original §12 |  |
| `newmanjanis1965` | `newmanjanis1965` | bibliography/refs.bib; matched to original §12 |  |
| `emparanreall2008` | `emparanreall2008` | bibliography/refs.bib; matched to original §12 |  |
| `gibbons2005` | `gibbons2005` | bibliography/refs.bib; matched to original §12 |  |
| `ferrarakalloshstrominger1995` | `ferrarakalloshstrominger1995` | bibliography/refs.bib; matched to original §12 |  |
| `moore1998` | `moore1998` | bibliography/refs.bib; matched to original §12 |  |
| `borsten2012` | `borsten2012` | bibliography/refs.bib; matched to original §12 |  |
| `pacheco2023` | `pacheco2023` | bibliography/refs.bib; matched to original §12 |  |
| `mummery2025` | `mummery2025` | Primary arXiv metadata; see correction ledger |  |
| `coldea2010` | `coldea2010` | bibliography/refs.bib; matched to original §12 |  |
| `deuring1941` | `deuring1941` | bibliography/refs.bib; explicitly used in §§1, 5 and 8 |  |
| `brandt1943` | `brandt1943` | bibliography/refs.bib; matched to original §12 |  |
| `eichler1955` | `eichler1955` | bibliography/refs.bib; matched to original §12 |  |
| `pizer1980` | `pizer1980` | bibliography/refs.bib; matched to original §12 |  |
| `pizer1990` | `` | 4_writeup_for_turok.md §12 | yes |
| `yang2009` | `yang2009` | bibliography/refs.bib; matched to original §12 |  |
| `jacquetlanglands1970` | `jacquetlanglands1970` | bibliography/refs.bib; matched to original §12 |  |
| `shimura1958` | `shimura1958` | bibliography/refs.bib; matched to original §12 |  |
| `shimura1971` | `shimura1971` | bibliography/refs.bib; matched to original §12 |  |
| `deligne1974` | `deligne1974` | bibliography/refs.bib; matched to original §12 |  |
| `bass1992` | `bass1992` | bibliography/refs.bib; matched to original §12 |  |
| `hashimoto1989` | `hashimoto1989` | bibliography/refs.bib; matched to original §12 |  |
| `hartnoll2025` | `hartnoll2025` | bibliography/refs.bib; matched to original §12 |  |
| `dchy2507` | `dchy2507` | bibliography/refs.bib; matched to original §12 |  |
| `blacker2026` | `blacker2026` | bibliography/refs.bib; matched to original §12 |  |
| `matsuuraohta2022` | `matsuuraohta2022` | bibliography/refs.bib; matched to original §12 |  |
| `julia1990` | `julia1990` | bibliography/refs.bib; matched to original §12 |  |
| `ogg1975` | `ogg1975` | Original source identification; see correction ledger |  |
| `conwaynorton1979` | `conwaynorton1979` | bibliography/refs.bib; matched to original §12 |  |
| `flm1988` | `` | Original source identification; see correction ledger |  |
| `bkl1970` | `bkl1970` | bibliography/refs.bib; matched to original §12 |  |
| `damourhenneaux2003` | `damourhenneaux2003` | bibliography/refs.bib; matched to original §12 |  |
| `damour2002` | `damour2002` | bibliography/refs.bib; matched to original §12 |  |
| `spector1990` | `spector1990` | bibliography/refs.bib; matched to original §12 |  |
| `chamseddineconnes1996` | `chamseddineconnes1996` | bibliography/refs.bib; matched to original §12 |  |
| `chamseddineconnesmarcolli2007` | `chamseddineconnesmarcolli2007` | bibliography/refs.bib; matched to original §12 |  |
| `witten2007` | `witten2007` | bibliography/refs.bib; matched to original §12 |  |
| `brownhenneaux1986` | `brownhenneaux1986` | bibliography/refs.bib; matched to original §12 |  |
| `maloney2007` | `maloney2007` | bibliography/refs.bib; matched to original §12 |  |
| `witten2026` | `witten2026` | bibliography/refs.bib; matched to original §12 |  |
| `bekenstein1973` | `bekenstein1973` | bibliography/refs.bib; matched to original §12 |  |
| `hawking1975` | `hawking1975` | bibliography/refs.bib; matched to original §12 |  |
| `sugiyama2019` | `sugiyama2019` | bibliography/refs.bib; matched to original §12 |  |
| `schwinger1948` | `` | 4_writeup_for_turok.md §12 |  |
| `petermann1957` | `` | 4_writeup_for_turok.md §12 |  |
| `sommerfield1957` | `` | 4_writeup_for_turok.md §12 | yes |
| `laportaremiddi1996` | `` | 4_writeup_for_turok.md §12 |  |
| `laporta2017` | `` | 4_writeup_for_turok.md §12 |  |
| `aoyama2012` | `` | 4_writeup_for_turok.md §12 |  |
| `volkov2019` | `` | Original source identification; see correction ledger |  |
| `volkov2024` | `` | Original source identification; see correction ledger |  |
| `kharel2008` | `kharel2008` | bibliography/refs.bib; matched to original §12 |  |
| `hassett2000` | `hassett2000` | bibliography/refs.bib; matched to original §12 |  |
| `schimmrigk2025` | `schimmrigk2025` | bibliography/refs.bib; matched to original §12 |  |
| `blochvanhove2015` | `` | Original source identification; see correction ledger |  |
| `bonisch2022` | `` | 4_writeup_for_turok.md §12 | yes |
| `bcj2008` | `` | Original source identification; see correction ledger |  |
| `bcj2010` | `bcj2010` | bibliography/refs.bib; matched to original §12 |  |
| `klt1986` | `` | 4_writeup_for_turok.md §12 |  |
| `johanssonnohle2017` | `` | 4_writeup_for_turok.md §12 |  |
| `johanssonmogullteng2018` | `` | 4_writeup_for_turok.md §12 |  |
| `menezes2022` | `` | Primary arXiv metadata; see correction ledger |  |
| `anastasiou2014` | `` | 4_writeup_for_turok.md §12 |  |
| `anastasiou2018` | `` | 4_writeup_for_turok.md §12 |  |
| `borsten2020` | `` | 4_writeup_for_turok.md §12 |  |
| `chy2014` | `` | 4_writeup_for_turok.md §12 | yes |
| `cheungshen2017` | `` | Primary arXiv metadata; see correction ledger |  |
| `kazakovmigdal1993` | `` | 4_writeup_for_turok.md §12 | yes |
| `nicolis2009` | `` | 4_writeup_for_turok.md §12 |  |
| `perelman2002` | `` | 4_writeup_for_turok.md §12 |  |
| `friedan1985` | `` | 4_writeup_for_turok.md §12 |  |
| `liyau1986` | `` | 4_writeup_for_turok.md §12 |  |
| `bauer2015` | `` | 4_writeup_for_turok.md §12 |  |
| `munch2017` | `` | Original source identification; see correction ledger | yes |
| `ollivier2009` | `` | 4_writeup_for_turok.md §12 |  |
| `tosatti2014` | `tosatti2014` | bibliography/refs.bib; matched to original §12 |  |
| `poplawski2010` | `poplawski2010` | bibliography/refs.bib; matched to original §12 |  |
| `poplawski2010b` | `poplawski2010b` | bibliography/refs.bib; matched to original §12 |  |
| `poplawski2011` | `poplawski2011` | bibliography/refs.bib; matched to original §12 |  |
| `viazovska2016` | `viazovska2016` | bibliography/refs.bib; matched to original §12 |  |
| `bannai1981` | `bannai1981` | bibliography/refs.bib; matched to original §12 |  |
| `conwaysloane1999` | `conwaysloane1999` | bibliography/refs.bib; matched to original §12 |  |
| `wybourne` | `wybourne` | Original source identification; see correction ledger | yes |
| `bartonsudbery2003` | `` | 4_writeup_for_turok.md §12 |  |
| `freudenthal1954` | `` | Original source identification; see correction ledger | yes |
| `tits1966` | `` | Original source identification; see correction ledger | yes |
| `springerveldkamp2000` | `` | Original source identification; see correction ledger |  |
| `baez2002` | `` | Original source identification; see correction ledger |  |
| `mckay1980` | `` | 4_writeup_for_turok.md §12 | yes |
| `hurwitz1898` | `` | 4_writeup_for_turok.md §12 | yes |
| `cartan1914` | `` | 4_writeup_for_turok.md §12 | yes |
| `farnsworthboyle2015` | `farnsworthboyle2015` | bibliography/refs.bib; matched to original §12 |  |
| `boyle2020` | `boyle2020` | bibliography/refs.bib; matched to original §12 |  |
| `furey2018` | `furey2018` | bibliography/refs.bib; matched to original §12 |  |
| `vogan2007` | `vogan2007` | bibliography/refs.bib; matched to original §12 |  |
| `elser1987` | `elser1987` | bibliography/refs.bib; matched to original §12 |  |
| `coxeter1973` | `coxeter1973` | bibliography/refs.bib; matched to original §12 |  |
| `baakegaehler` | `` | 4_writeup_for_turok.md §12 | yes |
| `dechant2016` | `dechant2016` | bibliography/refs.bib; matched to original §12 |  |
| `schmidt2026` | `schmidt2026` | bibliography/refs.bib; matched to original §12 |  |
| `lehmer1933` | `` | 4_writeup_for_turok.md §12 | yes |
| `coxetersalem` | `` | Original source identification; see correction ledger | yes |
| `bognar1974` | `` | 4_writeup_for_turok.md §12 |  |
| `azizoviokhvidov1989` | `` | 4_writeup_for_turok.md §12 |  |
| `paisuhlenbeck1950` | `` | 4_writeup_for_turok.md §12 |  |
| `stelle1977` | `` | 4_writeup_for_turok.md §12 |  |
| `duboisviolettetodorov2016` | `` | Original source identification; see correction ledger | yes |
| `chester2023` | `` | 4_writeup_for_turok.md §12 | yes |
| `feruglio2017` | `` | 4_writeup_for_turok.md §12 | yes |
| `cosmohedron2026` | `` | Original source identification; see correction ledger |  |
| `grosszagier1986` | `` | Gross’s publication list, item 24; named in §9 |  |
| `grosskohnenzagier1987` | `` | Gross’s publication list, item 31; named in §9 |  |
| `kohnenzagier1981` | `` | Author-hosted paper; original height and modular-form comparison |  |
| `kolyvaginlogachev1989` | `` | MathNet journal record; named in §9 |  |
| `borcherds1996` | `borcherds1996` | Existing bibliography key and held source; named in §9; journal fields not reverified |  |
| `codata2018` | `` | APS publisher record; calibration source in §§8 and 10 |  |
| `parker2018cs` | `parker2018cs` | bibliography/refs.bib; experimental inputs, not a current-data update |  |
| `morel2020rb` | `morel2020rb` | bibliography/refs.bib; experimental inputs, not a current-data update |  |
| `fan2023electron` | `fan2023electron` | bibliography/refs.bib; experimental inputs, not a current-data update |  |
| `fermilab2023muon` | `fermilab2023muon` | bibliography/refs.bib; experimental inputs, not a current-data update |  |
| `pdg2022` | `pdg2022` | bibliography/refs.bib; experimental inputs, not a current-data update |  |
| `planck2018` | `planck2018` | bibliography/refs.bib; experimental inputs, not a current-data update |  |
| `bicepkeck2021` | `` | arXiv:2110.00483, already cited in §10 |  |

## Validation

- 144 unique citation tags.
- Every internal `#ref-…` link resolves to one unique anchor.
- Every arXiv identifier in the original reference list remains represented.
- Original drafts and the shared bibliography are untouched.
- No empty bullets or inherited mid-entry paragraph breaks remain.

