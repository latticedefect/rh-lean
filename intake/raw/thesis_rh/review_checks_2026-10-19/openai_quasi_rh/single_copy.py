"""Single copy vs double copy: boundary reached when the prime marks are charged once (c_M = 1)
instead of twice (c_M = 1/2), with OpenAI's other inputs.  Uses the row-count model of
rowcount_levers.py (matches Endpoint.balancedRowCount to 2e-4) and OpenAI's b = 1/8 geometry."""
import sys, importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("rl", sys.argv[1])
rl = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(rl)
target = -49 / 440640
PHI = (1 + 5 ** 0.5) / 2
def boundary(**kw):
    lo, hi = 0.80, 0.875          # certificate holds at hi for OpenAI's inputs
    if rl.worst_E(hi, **kw) > target: return None
    for _ in range(30):
        m = (lo + hi) / 2
        if rl.worst_E(m, **kw) <= target: hi = m
        else: lo = m
    return hi
rows = [("OpenAI (double copy)", dict()),
        ("single copy c_M = 1", dict(cM=1.0)),
        ("single copy, plain c doubled", dict(cM=1.0, c=4/9)),
        ("alpha = 4/5 only (fifth powers)", dict(alpha=0.8)),
        ("single copy + alpha = 4/5", dict(cM=1.0, alpha=0.8)),
        ("single copy + alpha = 3/4", dict(cM=1.0, alpha=0.75)),
        ("golden copy c_M = 1/phi", dict(cM=1/PHI)),
        ("alpha = phi/2", dict(alpha=PHI/2)),
        ("alpha = phi/2, c_M = 1/phi", dict(alpha=PHI/2, cM=1/PHI)),
        ("alpha = phi/2, single copy", dict(alpha=PHI/2, cM=1.0))]
for name, kw in rows:
    b = boundary(**kw)
    print(f"  {name:34s} boundary = {b:.4f}" if b else f"  {name:34s} fails at 7/8")
