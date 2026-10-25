# Editorial record: narrative redraft

The complete pre-redraft text is preserved in `8_letter_before_narrative_redraft.md`. The working version is `8_letter_to_send.md`. This revision changes the narrative, order and presentation; it is not an independent validation of the thesis or its notebooks.

## Reading order

The note now starts with the recipients' protected-square, ghost-parity and field-count questions. The bang introduces Hartnoll and the boundary comparison. Boyle's quasicrystals and the rotating-cell hypothesis then explain the background. Chemical potentials and Heegner heights follow as an attempted connection to the mass mechanism, rather than as prerequisites for understanding why the note was sent.

The introduction retains the long-weekend thesis sweep, its imperfect status, the limited Nima connection and Latham's early influence. The historical fine-structure comparison explicitly remains 2018 CODATA.

## Preservation and navigation

- All eleven main sections are newly drafted, with shorter paragraphs, transitions and local questions.
- The complete 38-question catalogue is retained by question number, rewritten and grouped in Appendix A.
- Appendix B maps the new sections to the original sections and notebook groups. The original §2d retains all nineteen detailed arithmetic links; original §11 retains the complete notebook inventory.
- Appendix C retains the supplied bibliography, separates entries for readability and removes obsolete section references. It is not a newly verified or complete BibTeX database; incomplete supplied citations still need bibliographic completion before formal publication.
- Tables, alternate interpretations, failed tests and detailed calculations not repeated in the shorter narrative remain in the complete pre-redraft record. The shorter note should be accompanied by that record or the notebook package if all supporting detail is needed.

## Technical distinctions made explicit

These are substantive clarifications to review, not merely punctuation changes:

- The reversible metric convention is stated explicitly, and the gap of the generator is distinguished from the gap of its square.
- Sheet parity, metric-sign parity and Galois conjugation remain separate operations.
- The row-normalised generator is distinguished from the unnormalised adjacency matrix after surgery.
- The entropy formula is labelled reverse relative entropy; the later recomputed-curvature rate is distinguished from the earlier rate.
- A modular elliptic fixed point is not described as a fixed geodesic trajectory. The spatial-shape and time-torus moduli remain distinct.
- Numerical central derivatives are evidence for the analytic-rank hypothesis, not an independent proof of it. The BSD normalisation and generator interpretation remain conditional.
- Vanishing coefficients indexed by CM discriminants are not described as pointwise zeros of the modular form at cosmological points.
- The local determinant/index identity is not identified with a global Euler product. Signed spectral contributions are not silently treated as positive occupation numbers.
- The pointwise era-map Jacobian is distinguished from the integrated cylinder measure.
- Matching triality representation counts and failure of a first-order condition do not by themselves construct an algebraic identification or a Pati–Salam model.
- The CODATA target year, measured mass anchors, chosen digit constraints and dated observational comparisons remain visible.

No thesis chapter, notebook or saved numerical output was changed or rerun for this revision. Scientific claims retain their theorem/computation/interpretation/open distinctions. The full record remains available for checking every compressed argument against its original context.

## Section-by-section review checkpoint

This checkpoint records the later review, separately from the initial redraft described above.

- Work only from `thesis_final`; keep the deliverable in Markdown. Do not run the historical LaTeX pipeline unless requested.
- The parent coordinates and integrates. Delegate focused source checks and calculations to Sol agents; do not consume the main context with broad paper reading. Preserve findings in the local receipts and review notes.
- Before redrafting each section, compare its complete source section in `8_letter_before_narrative_redraft.md` with the current version. Preserve the reasoning, motivations, alternatives and quantitative comparisons; do not replace explanatory steps with conclusions and cautionary labels. Source checking qualifies the argument rather than substituting for it. Material moved elsewhere must be recorded explicitly, not silently omitted.
- Sections 1–3 were reread in full for narrative continuity. Section 1 introduces the recipients' protection question; §2 specifies the finite operator, state space and independent symmetries; §3 tests geometric protection and the interaction/double-copy correspondence.
- Section 2 is reviewed: retain the weighted conventions, independent sheet/ghost/Galois labels, explicit observable example and distinction between finite algebra and physical measurement. Receipts 165–167 and `notebooks/section2_thesis_source_check.md` hold the evidence.
- Section 3 is revised and checked by both Sol agents. Retain the distinction between total-weight flow and row-enforced zero mode, credit the existing hopping derivative, and distinguish a same-place square from a Galois norm. Receipt 168 establishes higher terms in the literal finite exponential substitution, not an interacting action or a general no-go theorem. See `notebooks/section3_thesis_source_check.md`.
- Section 4: two Sol checks cover arithmetic and field-theory conventions. After the user flagged lost explanation, the parent read the complete original §3 and the agents audited explanatory losses in original §§3 and 6b. The revision restores the anomaly-term hierarchy, full auxiliary-module decomposition, tower totals, representation meaning of sixteen, golden-square/tilt calculation, dated numerical comparison, conditional resolvent test and raw-cut spectral persistence. See the two `section4_sol_*_review.md` receipts and `section4_explanation_restoration.md`. No thesis chapter is edited.
- Sections 1–3 explanatory restoration is integrated. Three Sol agents compared the relevant original sections, prepared separate drafts and recorded restoration maps; the parent reviewed the drafts and corrected regressions before applying them. Section 1 restores the physical proposal and purpose of the two tests; §2 restores the weighted-space reasoning, other Hecke frequencies, observable motivation and finite spine; §3 restores geometric selection, the interaction/loop comparison and the double-copy argument. Existing finite/scientific corrections remain explicit. See `notebooks/section1_restoration_review.md`, `section2_restoration_review.md` and `section3_restoration_review.md` for original-to-current mappings and material still deferred.
- Integration checks confirm only §§1–3 changed during that restoration: the front matter and §§4–11, including appendices, match their prior content hashes. Display-math delimiters, notebook links and heading levels pass structural checks. These are editorial checks, not a new proof of the proposed physical correspondence.
- After that, the next section is §5, not the next thesis chapter. Start by comparing the full original elliptic-cosmology/bang discussion with current §5 before altering its exposition. Original §6b material deferred to §7 and other unresolved restoration items remain listed in `notebooks/section4_explanation_restoration.md`.

## Historical LaTeX preparation

The working Markdown uses dollar-delimited inline mathematics and display equations, short manual section headings, five narrow tables, and a grouped reference list. The existing Pandoc pipeline produces an editable `.tex` file and a PDF under `build/_build/`. Paragraph spacing, table spacing and table font size have been adjusted for the shorter narrative.
