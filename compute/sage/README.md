# compute/sage

Sage generators. Run from the repository root with the Sage on PATH (`research_tools/env.sh` in `new-physics` sets it):

    sage compute/sage/<name>.sage [args]

Each script creates its own `compute/receipts/<date>_<name>/` folder and writes `RUN.md`, `log.txt`, data and
`RESULTS.md` there. Template: `_template.sage`.
