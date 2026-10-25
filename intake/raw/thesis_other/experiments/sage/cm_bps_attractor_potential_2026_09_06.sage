"""
Exact CM/BPS attractor-potential checks for five discriminants (2026-09-06).

Tests the binary quadratic potential, its CM critical point, positive Hessian,
SL2 charge-orbit identities, entropy chemical potentials, and the condition for
a time-rescaled vector field to match the hyperbolic BPS gradient.
"""

var('x y a b c')
D = b^2 - 4*a*c
Delta = -D
V = (a*(x^2 + y^2) + b*x + c)/y
xstar = -b/(2*a)
ystar = sqrt(Delta)/(2*a)

Vx = diff(V, x)
Vy = diff(V, y)
H = matrix(SR, 2, 2, [diff(Vx, x), diff(Vx, y),
                        diff(Vy, x), diff(Vy, y)])

forms = [
    (-3,  1, 1, 1),
    (-4,  1, 0, 1),
    (-7,  1, 1, 2),
    (-8,  1, 0, 2),
    (-20, 1, 0, 5),
]

print("CM/BPS BINARY-FORM ATTRACTOR TEST")
print("V_Q=(a(x^2+y^2)+bx+c)/y; hyperbolic metric ds^2=(dx^2+dy^2)/y^2")

for expected_D, aa, bb, cc in forms:
    sub = {a: aa, b: bb, c: cc}
    DD = ZZ(D.subs(sub))
    assert DD == expected_D
    xs = xstar.subs(sub)
    ys = ystar.subs(sub)
    crit = [Vx.subs(sub).subs({x: xs, y: ys}).simplify_full(),
            Vy.subs(sub).subs({x: xs, y: ys}).simplify_full()]
    assert crit == [0, 0]
    hess = H.subs(sub).subs({x: xs, y: ys}).apply_map(lambda z: z.simplify_full())
    expected_hess = (2*aa/ys) * identity_matrix(SR, 2)
    assert hess == expected_hess
    vmin = V.subs(sub).subs({x: xs, y: ys}).simplify_full()
    assert (vmin - sqrt(-DD)).simplify_full() == 0

    # Hyperbolic negative-gradient flow has isotropic stable linearization.
    flow = vector([-y^2*Vx, -y^2*Vy])
    jac = matrix(SR, 2, 2, [diff(flow[i], z) for i in range(2) for z in (x, y)])
    jac = jac.subs(sub).subs({x: xs, y: ys})
    jac = jac.apply_map(lambda z: z.simplify_full())
    expected_jac = -sqrt(-DD) * identity_matrix(SR, 2)
    assert jac == expected_jac

    # Entropy and its charge chemical potentials.
    entropy = pi*sqrt(4*a*c-b^2)
    mu = [diff(entropy, q) for q in (a, b, c)]
    mus = [m.subs(sub).simplify_full() for m in mu]
    Sval = entropy.subs(sub).simplify_full()

    # Euler homogeneity and the three infinitesimal SL2 orbit identities.
    assert (aa*mus[0] + bb*mus[1] + cc*mus[2] - Sval).simplify_full() == 0
    assert (bb*mus[0] + 2*cc*mus[1]).simplify_full() == 0
    assert (2*aa*mus[1] + bb*mus[2]).simplify_full() == 0
    assert (2*aa*mus[0] - 2*cc*mus[2]).simplify_full() == 0

    leg = kronecker(DD, 167)
    print("D=%3d Q=(%d,%d,%d) tau=%s + %s*i Vmin=%s HessEig=%s LinEig=%s (D/167)=%2d" %
          (DD, aa, bb, cc, xs, ys, vmin, 2*aa/ys, -sqrt(-DD), leg))
    print("  S=%s; (mu_a,mu_b,mu_c)=%s" % (Sval, mus))

# Time reparametrization criterion. For an arbitrary projected vector field
# R=(Rx,Ry), R=lambda*(-grad_h V), lambda>0 iff it is parallel and descending.
var('Rx Ry lam')
grad_h = vector([y^2*Vx, y^2*Vy])
parallel_obstruction = (Rx*grad_h[1] - Ry*grad_h[0]).expand()
descent = (Vx*Rx + Vy*Ry).expand()
assert vector([-lam*grad_h[0], -lam*grad_h[1]]).dot_product(vector([Vx, Vy])).simplify_full() == \
       (-lam*y^2*(Vx^2+Vy^2)).simplify_full()

print("TIME-RESCALED MATCH CRITERION")
print("parallel obstruction =", parallel_obstruction)
print("descent for R=-lambda grad_h(V) = -lambda*y^2*(Vx^2+Vy^2) <= 0")

# Myers-Perry entropy matching is a scalar comparison, not a BPS derivation.
var('J')
Smp8 = 2*pi*J/sqrt(5)
Dmatch = -(Smp8/pi)^2
assert (Dmatch + 4*J^2/5).simplify_full() == 0
assert Dmatch.subs(J=5) == -20
print("MP d=8 scalar entropy match: D=", Dmatch, "; J=5 gives D=-20")
print("D=-20 has Kronecker(D,167)=", kronecker(-20, 167), "(ordinary CM reduction at 167)")

# Hartnoll/Satake phase slice: b=-A, a=1, c=q.
var('A q theta lambda_h')
Vh = (x^2 + y^2 - A*x + q)/y
xdot = -y^2*diff(Vh, x)
ydot = -y^2*diff(Vh, y)
radial = (x*xdot + y*ydot).expand()
assert (radial + y*(x^2+y^2-q)).expand() == 0

theta_dot = 2*sqrt(q)*cos(theta)-A
lambda_dot = -sqrt(4*q-lambda_h^2)*(lambda_h-A)
lambda_from_theta = 2*sqrt(q)*cos(theta)
chain_lambda_dot = diff(lambda_from_theta, theta)*theta_dot
assert (chain_lambda_dot + 2*sqrt(q)*sin(theta)*(lambda_from_theta-A)).simplify_full() == 0
print("HARTNOLL PHASE SLICE")
print("x*xdot+y*ydot =", radial)
print("on |tau|^2=q: theta_dot=2*sqrt(q)*cos(theta)-A")
print("lambda_dot=-sqrt(4*q-lambda^2)*(lambda-A), for 0<theta<pi")
print("EXACT SYMBOLIC CHECKS PASSED")

# Numerical basin samples for A=1, q=2. RK4 checks strict V decrease
# and convergence to (A/2,sqrt(4q-A^2)/2).
def rhs(z, AA=1.0, qq=2.0):
    xx, yy = z
    return vector(RDF, [-yy*(2*xx-AA), -yy^2+xx^2-AA*xx+qq])

def vnum(z, AA=1.0, qq=2.0):
    xx, yy = z
    return (xx^2+yy^2-AA*xx+qq)/yy

target = vector(RDF, [0.5, sqrt(7.0)/2])
for start in [vector(RDF,[0.2,0.4]), vector(RDF,[2.0,1.0]), vector(RDF,[-1.0,3.0])]:
    z = start
    vals = [vnum(z)]
    dt = 0.002
    for unused in range(10000):
        k1 = rhs(z); k2 = rhs(z+dt*k1/2); k3 = rhs(z+dt*k2/2); k4 = rhs(z+dt*k3)
        z = z + dt*(k1+2*k2+2*k3+k4)/6
        assert z[1] > 0
        vals.append(vnum(z))
    assert all(vals[i+1] <= vals[i] + 1e-12 for i in range(len(vals)-1))
    assert (z-target).norm() < 1e-10
    print("basin start=%s V0=%.12f Vend=%.12f endpoint=%s" % (start, vals[0], vals[-1], z))

# Compare the fixed-charge autonomous one-dimensional phase law with the saved
# golden Ricci trajectory. Initial decrease followed by a value above the
# initial lambda is impossible for positive time rescaling of that law.
import json
trajectory_path = "thesis_final/experiments/sage/_out/chemical_ricci_relationship.json"
with open(trajectory_path) as fh:
    ricci_data = json.load(fh)
initial_negative = -((1+sqrt(5))/2)
initial_derivative = RDF(next(r["lambda_dot"] for r in ricci_data["phase_velocities"]
                              if r["golden"] and RDF(r["lambda"]) < 0))
fine = min(ricci_data["trajectories"], key=lambda r: r["dt"])
final_negative = RDF(fine["samples"][-1]["golden_eigenvalues"][0])
assert initial_derivative < 0
assert final_negative > RDF(initial_negative)
print("RICCI GOLDEN TURNAROUND")
print("lambda_-(0)=", RDF(initial_negative), "lambda_dot_-(0)=", initial_derivative)
print("lambda_-(30)=", final_negative, "at dt=", fine["dt"])
print("NUMERICAL CHECKS PASSED (RK4 V tolerance=1e-12; Ricci trajectory has no certified ODE error bound)")
print("ALL CHECKS PASSED")
