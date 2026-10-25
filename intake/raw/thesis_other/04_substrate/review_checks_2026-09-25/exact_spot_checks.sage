"""Exact, bounded checks for the 2026-09-25 Chapter 4 review."""

from sage.all import *

# Kerr detector counterexamples, using the chapter's displayed formulae.
r, a, m, th = var('r a m th', domain='real')
sigma = r**2 + a**2*cos(th)**2
delta = r**2 - 2*m*r + a**2
Q1 = (r**2-a**2*cos(th)**2)*(r**2-2*m*r+a**2*cos(th)**2)/(m*sigma**(3/2))
Q2 = a**2*sin(th)**2*delta/(m**2*sigma)
assert Q2.subs({th:0, r:3, a:1, m:1}) == 0  # axis, exterior point
assert Q2.subs({th:pi/2, r:QQ(1)/2, a:1, m:1}) == 1  # extremal interior
assert Q1.subs({th:0, r:QQ(1)/2, a:QQ(1)/2, m:1}) == 0  # extra factor
print('Q2 axis exterior = 0; Q2 extremal interior = 1; Q1 extra interior zero = 0')

# Pelavas-Neary-Lake metric at A=1, m arbitrary. At equator E'=G'=0.
t, mass = var('t mass', domain='real')
s = sin(t)
E = 2*mass**2*(1+s)/s**2
G = 2*mass**2*s**2*(1+s+s**2)
assert E.subs(t=pi/2) == 4*mass**2
assert G.subs(t=pi/2) == 6*mass**2
assert G.diff(t,2).subs(t=pi/2).simplify_full() == -18*mass**2
K_equator = (-G.diff(t,2)/(2*E*G)).subs(t=pi/2).simplify_full()
assert K_equator == QQ(3)/(8*mass**2)
print('Extremal ergosurface equatorial Gaussian curvature =', K_equator)

# Primitive positive-definite binary quadratic forms, not imprimitive forms.
h167 = len(BinaryQF_reduced_representatives(-167, primitive_only=True))
h668 = len(BinaryQF_reduced_representatives(-668, primitive_only=True))
assert (h167, h668) == (11, 11)
print('h(-167), h(-668), Fricke fixed-point sum =', h167, h668, h167+h668)

# Chapter 4 itself gives the nontrivial graph involution as (4 6)(7 8).
def W(v):
    return {4:6,6:4,7:8,8:7}.get(v,v)
edge = frozenset((7,8))
assert frozenset((W(7),W(8))) == edge
print('W-orbit of edge (7,8) = {(7,8)}')

# The displayed Jacobian spectral radius is 0.9936, giving this linear rate.
rho = QQ(9936)/10000
print('1-rho =', 1-rho, '= %.2f%%' % (100*(1-rho)))
