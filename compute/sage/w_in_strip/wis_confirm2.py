# wis_confirm2.py -- mpmath (incomplete-Gamma closed form) values of E+- at zeros found outside the pre-registered box, against the
# values 0.05 away (a zero shows as |E(z0)| << |E(z0 + 0.05)|).   -> confirm2.log
import sys, math, time; sys.dont_write_bytecode = True
import numpy as np, fl_common as F, wis_common as W
LOG = open("confirm2.log", "w")
def say(s): print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
cases = [(20021, "+", complex(-0.013578113265851366, 31.21128696927884)), (20021, "-", complex(0.6744352226245232, 55.50484319259733)),
         (5003, "+", complex(-0.42862435935949367, 18.403554281412816)), (5003, "-", complex(0.6232946944798706, 50.70444995602697))]
for p, w, z in cases:
    d = F.load(p); k = 2 if w == "+" else 3
    v0 = W.mp_refs(d, z)[k]; v1 = W.mp_refs(d, z + 0.05)[k]; v2 = W.mp_refs(d, z + 0.05j)[k]
    say("p=%d E%s at %s: |E(z0)| = %.3e, |E(z0+0.05)| = %.3e, |E(z0+0.05i)| = %.3e, ratio %.1e" % (p, w, z, abs(v0), abs(v1), abs(v2), abs(v0) / min(abs(v1), abs(v2))))
