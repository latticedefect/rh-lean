"""Numerical control for the prism comparison; run with sage -python."""
from pathlib import Path
import json
import mpmath as m

m.mp.dps = 50
phi = (1 + m.sqrt(5)) / 2
height = m.mpf(377) / (2 * m.pi)

def smooth(t):
    return t / (2 * m.pi) * m.log(t / (2 * m.pi * m.e)) + m.mpf(7) / 8

def surrogate(k):
    return smooth(phi**k / (2 * m.pi * m.sqrt(5))) - phi**(k - 7) / m.sqrt(5)

z13, z14 = (m.im(m.zetazero(n)) for n in (13, 14))
assert z13 < height < z14
assert m.nzeros(height) == 13
result = {
    "T": str(height), "T_minus_60": str(height - 60), "N_T": 13,
    "zero_13": str(z13), "zero_14": str(z14),
    "smooth_count": str(smooth(height)),
    "leading_without_7over8": str(smooth(height) - m.mpf(7) / 8),
    "smooth_model_crossing": str(m.findroot(surrogate, (14, 15))),
    "scope": "Numerical mpmath checks; the smooth model is not the exact zero count.",
}
Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
