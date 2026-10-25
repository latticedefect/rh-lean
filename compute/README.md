# compute/ — generators and receipts

Sage scripts that produce data for `Certificates/` (Lean files checked by `decide` / `rfl`, never `native_decide`) and
numerical receipts for the blueprint and documents. Nothing here is trusted by the proof: a certificate is only what
the Lean kernel checks of it.

## Layout
- `sage/<name>.sage` — one generator per computation. Deterministic: fixed seeds, fixed precision, parameters at the top.
- `receipts/<YYYY-MM-DD>_<name>/` — one folder per run, written by the generator itself:
  - `RUN.md` — command line, Sage version, parameters, wall time, machine, git commit of this repo at the run;
  - `log.txt` — the full stdout/stderr of the run;
  - the data files the run produced (json / csv / npz under 2 MB; larger files stay out of git and are listed in
    `RUN.md` with sha256);
  - `RESULTS.md` — what was measured, in words, with the numbers in a table. Negatives are recorded like positives.
- A generator that feeds a certificate also writes `Certificates/Cert_<name>.lean` and names it in `RUN.md`.

## Rules
- A run is a receipt or it did not happen: no result is quoted in a document or blueprint without its folder here.
- Never `native_decide` in a certificate. If `decide` is too slow, the data is too big for a certificate.
- Receipts are append-only. A rerun is a new dated folder; the old one stays.
