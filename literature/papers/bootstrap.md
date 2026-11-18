# bootstrap — "The spinless modular bootstrap at large central charge"

Stamp `hexagon:2611.00174v1`; author line "Claude (Anthropic)", November 2026; 131 pages. `bootstrap.pdf` (untracked).
No entry in `refs.bib`.

## The text: read this, do not extract again

`bootstrap.txt` = `pdftotext -layout bootstrap.pdf`, written 2026-11-18: 9082 lines, 131 pages, one form feed per page.

* One page: `awk -v RS='\f' 'NR==46' literature/papers/bootstrap.txt` (page 46).
* A statement: `grep -n "Theorem 3 (Concentration" literature/papers/bootstrap.txt`.
* What the extraction loses: superscripts and subscripts are flattened (`c1/3` is `c^{1/3}`, `x∗1` is `x₁*`, and on
  p. 46 `Cglob = 25` is `2^5 = 32`); display formulas are broken over several lines; figures are stray labels. For any
  formula that matters, check the PDF page.

## Earlier reads

* 2026-11-16, `intake/raw/plans_2026-11-16/modular_bootstrap/`: `paper/` holds page notes for all 131 pages (mathematics
  copied, prose paraphrased, written by Opus agents; that session itself read pp. 1–18, 26–36, 50–55, 67–68, 82–85);
  `NOTES.md` (§1 what the paper proves, §5 what is converted to Lean and what is not); `Paper.lean` (the paper's own
  statements, no door); the applications sealed whole as `Vendor/Whole/Nov16/Bootstrap.lean`, `StepThree.lean`,
  `Winding.lean`.
* 2026-11-18: pp. 1–82 read in full from the extracted text by the session (all of the main text and appendix A).
  Appendices D–H read by two Opus agents; what they re-derived and what they flagged is in
  `intake/raw/plans_2026-11-16/modular_bootstrap/paper/appendix_checks_2026-11-18.md`.
  Appendices B, C, I and the references were not re-read that day (the page notes of 11-16 are what exists).

## Where it is cited

`dag/STATE.md` §4, rows "Level certificates", "Null window (route 1)", "Kerr / scattering" (`RH.Bootstrap.*`).
