import sys, importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("rl", sys.argv[1]); rl = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(rl)
PHI = (1 + 5 ** 0.5) / 2; t = -49/440640
for name, kw in [("OpenAI", {}), ("golden: alpha=phi/2, cM=1/phi", dict(alpha=PHI/2, cM=1/PHI))]:
    for s0 in (0.875, 0.8745, 0.8742, 0.8741, 0.87405, 0.874):
        E = rl.worst_E(s0, **kw)
        print(f"  {name:30s} sigma0={s0:.5f}  worst E={E:+.6f}  {'PASS' if E <= t else 'fail'}")
