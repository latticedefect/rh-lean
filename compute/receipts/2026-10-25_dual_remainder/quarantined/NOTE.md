# Void runs (kept for the record; do not use their comb_D^rem / Q_level / R_level)

`dr_forms.py` as first run binned n = N0 on top of the constant term, so it took the formal log of 2 + R instead of
1 + R (|ell_0| = log 2 = 0.693 in the logs gives it away). That is the log-derivative of a different dual, roughly R/2.
The contour-shift check (`../dr_check5.py`) showed the error: 2.9e11 against 3 for the (0,0) entry at p = 5003.
Fixed in `../dr_forms.py` (n > N0). Pieces that do not involve the dual are still valid here: A0, arch_108,
comb_eta1, Gamma, M0, Zstrip, Zfar, Zeta (so Q_eta, Gamma_corr and the strip-zero comparisons at 20021 and 50021).
