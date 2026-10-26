"""forms.py -- assemble Arch, Comb, Pole, Nm for a span at window length L (uses core.py)."""
import mpmath as mp
import core

class Builder:
    def __init__(self, spanname, glnodes=240):
        self.span = core.Span(spanname)
        self.ag = core.ArchGL(self.span, glnodes)

    def trig_table(self, L, nmax):
        """f_r(log n / L) for 2 <= n < e^L (n <= nmax)."""
        tab = {}
        n = 2
        while n <= nmax and mp.log(n) < L:
            tab[n] = self.span.fvec(mp.log(n) / L)
            n += 1
        return tab

    def comb(self, L, tab, v):
        """v: dict n -> Lambda(n) n^{-1/2} (already including 1/sqrt n)."""
        R3 = 3 * self.span.R
        coeff = [mp.mpf(0)] * R3
        for n, f in tab.items():
            c = v.get(n)
            if not c: continue
            for r in self.span.nzr:
                coeff[r] += c * f[r]
        return self.span.combine([2 * L * x for x in coeff])

    def arch(self, L, F):
        return self.ag.arch(L, F)

    def M0(self, L):
        return self.span.M0(L)


def msub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

def madd(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

def pole(M0):
    return [[2 * a * b for b in M0] for a in M0]

def vdict(lam):
    return {n: l / mp.sqrt(n) for n, l in lam.items()}
