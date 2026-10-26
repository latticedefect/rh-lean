# dhc/ -- a copy of the dh_control instrument

`common.py`, `funcs.py`, `fl_windows.py`, `jw_copy.py` here are byte-identical copies of the files of the same names in
`compute/sage/dh_control/` (checked with `cmp` at packaging, 2026-10-26; they were copied unchanged by the Opus agent from that folder, which is
dh_control's own record of the Davenport-Heilbronn / chi_-4 window instrument with the beta taper). They are kept here so that `hf_bracket.py`
runs from this folder without importing from another receipt. `hf_bracket.py` is NEW (written by the agent for this run): it builds the same
beta-taper HF window at an arbitrary L with the copied code and bisects the first sign change of the DH lowest eigenvalue. Do not edit these
files; a change belongs in `compute/sage/dh_control/`.
