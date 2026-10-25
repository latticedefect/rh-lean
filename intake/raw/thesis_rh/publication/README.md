# Publication package — staged (nothing uploaded, nothing sent)

*Assembled 2026-07-02. Everything here is ready for Tom's review; no external action
has been taken.*

## Contents

- `ANNOUNCEMENT.md` / `ANNOUNCEMENT.html` — the results announcement (R1–R10, the
  one-statement finish, priority note). **This is the Zenodo upload candidate.**
- `RH_Vacuum_Stability_Confluence_B2_167.html` — the full paper v2, self-contained HTML
  (MathJax; open in any browser, print-to-PDF for a paper copy — xelatex is not
  installed on this machine, so no direct PDF was generated).
- `MANIFEST.md` — receipts manifest: 23 scripts → claims → JSON paths, every receipt
  verified present at assembly time.

## Zenodo upload steps (Tom performs; ~10 minutes)

1. zenodo.org → New upload. Files: `ANNOUNCEMENT.md`, `ANNOUNCEMENT.html`,
   `MANIFEST.md` (optionally the paper HTML).
2. Type: Publication / Preprint. Title = the announcement's title.
   Author: **Tom Blackburn**. License: CC-BY-4.0 (or Tom's choice).
3. Description: paste the announcement's first two paragraphs.
4. Publish → DOI is minted, timestamp sealed. Record the DOI in the ledger.

## The Murty email

Draft at `../../notes/email_murty_draft.md` — Tom edits and sends after his full
read-through of the paper. Send order: Zenodo DOI first, then the email (so the
priority stamp precedes the first external eyeball).

## Repo state at assembly

- Branch `ch16-rh-audit-0630`; Lean chain: `lean_rh_v428` builds green,
  `#print axioms riemann_hypothesis_confluence` = standard trio + `bbm_eigenvalue_real`.
- Ledger: `../proof.md` (additive, tier-marked). Maps: `../rh_core.*`,
  `../rh_dependency_graph.*` (synced 2026-07-02).
