import sys, importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("rl", sys.argv[1]); rl = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(rl)
t = -49/440640
def bd(**kw):
    lo, hi = 0.80, 0.875
    for _ in range(30):
        m = (lo+hi)/2
        if rl.worst_E(m, **kw) <= t: hi = m
        else: lo = m
    return hi
print("row count at its floor R = 1 - delta everywhere (alpha -> 0):  boundary = %.4f" % bd(alpha=0.0201, cM=1.0))
# where does the single-copy case bind?
s0 = 0.8739; ell,h,C0,cd = rl.geometry(s0)
worst = max(((C0+cd*d+ell*x*d-h*(1-rl.R_count(d,x,cM=1.0)), d, x) for d in rl.D for x in rl.X))
print("single copy at %.4f: worst E = %+.5f at delta = %.3f, x = %.2f" % (s0, *worst))
