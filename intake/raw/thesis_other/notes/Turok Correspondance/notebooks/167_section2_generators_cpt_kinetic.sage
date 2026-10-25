from sage.all import *
import numpy as np
from scipy.linalg import expm

print("167: section 2 generators, antiunitary candidate, and kinetic inverse", flush=True)
module = BrandtModule(167)
brandt = matrix(QQ, module.hecke_matrix(2))
sheet = matrix(QQ, module.hecke_matrix(167))
size = brandt.nrows()
unit = identity_matrix(QQ, size)
ones = vector(QQ, [1]*size)
weights = vector(QQ, module.monodromy_weights())
stationary = vector(QQ, [1/weight for weight in weights])
stationary /= sum(stationary)
metric = diagonal_matrix(stationary)
assert size == 15 and brandt*ones == 3*ones
assert all(entry >= 0 for entry in brandt.list())
assert metric*brandt == brandt.transpose()*metric
assert stationary*brandt == 3*stationary
scaling = diagonal_matrix(AA, [AA(entry).sqrt() for entry in stationary])
symm = scaling*brandt*scaling.inverse()
involution = scaling*sheet*scaling.inverse()
laplacian = 3*unit - brandt
square = laplacian**2
hamiltonian = 3*unit - symm
assert symm == symm.transpose()
assert involution == involution.transpose() and involution**2 == unit
assert involution*symm == symm*involution
assert hamiltonian == scaling*laplacian*scaling.inverse()
assert hamiltonian**2 == scaling*square*scaling.inverse()
print("B =\n", brandt, "\nB_167 =\n", sheet, sep="")
print("monodromy weights =", weights)
print("pi =", stationary)
print("EXACT: fixed Pi^(1/2) B Pi^(-1/2) convention; symmetry and similarity PASS", flush=True)

polynomials = PolynomialRing(QQ, 'spectral')
spectral = polynomials.gen()
characteristic = polynomials(brandt.charpoly())
roots = characteristic.roots(AA)
assert len(roots) == size and all(multiplicity == 1 for value, multiplicity in roots)
eigenvalues = sorted(value for value, multiplicity in roots)
energies = [3-value for value in eigenvalues]
assert eigenvalues[-1] == 3 and all(value != 0 for value in eigenvalues)
assert sum(value > 0 for value in eigenvalues) == 8
assert sum(value < 0 for value in eigenvalues) == 7
assert all(abs(value) < 2*AA(2).sqrt() for value in eigenvalues[:-1])
assert all(energy > 0 for energy in energies[:-1]) and energies[-1] == 0
assert laplacian.rank() == square.rank() == 14
assert polynomials(square.charpoly()).gcd(polynomials(square.charpoly()).derivative()) == 1
assert laplacian.trace() == 41 and square.trace() == 161
golden_projector = (unit-sheet)/2
assert golden_projector**2 == golden_projector and golden_projector.rank() == 2
assert (brandt**2 + brandt-unit)*golden_projector == 0
assert (laplacian*golden_projector).trace() == 7
assert (square*golden_projector).trace() == 27
assert (square-7*laplacian+11*unit)*golden_projector == 0
assert unit.list() != square.list()
assert matrix(QQ, [unit.list(), laplacian.list(), square.list()]).rank() == 3
print("charpoly B =", characteristic.factor())
print("EXACT: inertia S=(8,7,0); h,h^2=(14,0,1); golden traces h=7, h^2=27")
print("EXACT: h^2 is not affine in h on the full space; golden restriction h^2=7h-11I")
print("S, h, h^2 eigenvalues (decimal displays of exact AA roots):")
for value, energy in zip(eigenvalues, energies):
    print("  %.12f  %.12f  %.12f" % (value, energy, energy**2))
gap = min(energy for energy in energies if energy > 0)
assert gap >= 3-2*AA(2).sqrt()
print("gaps h, h^2 = %.12f, %.12f" % (gap, gap**2), flush=True)

spectral_symm = diagonal_matrix(AA, eigenvalues)
spectral_sign = diagonal_matrix(QQ, [sign(value) for value in eigenvalues])
spectral_absolute = diagonal_matrix(AA, [abs(value) for value in eigenvalues])
assert spectral_sign**2 == unit and spectral_symm*spectral_sign == spectral_absolute
assert spectral_sign.trace() == 1 and sheet.trace() == 11
assert all(value > 0 for value in spectral_absolute.diagonal())
for generator in [brandt, laplacian, square]:
    assert generator.transpose()*metric == metric*generator
    assert generator*brandt == brandt*generator
    assert generator*sheet == sheet*generator
    assert generator.transpose()*(metric*brandt) == (metric*brandt)*generator
assert sheet**2 == unit and sheet.transpose()*metric*sheet == metric
imaginary_field = QuadraticField(-1, 'imaginary')
imaginary = imaginary_field.gen()
probe = vector(imaginary_field, [index+imaginary*(index+1) for index in range(size)])
theta = lambda state: sheet*state.conjugate()
assert theta(theta(probe)) == probe
assert theta(imaginary*probe) == -imaginary*theta(probe)
for generator in [brandt, laplacian, square]:
    assert theta(generator*probe) == generator*theta(probe)
    assert theta(-imaginary*generator*probe) == imaginary*generator*theta(probe)
print("EXACT: generator adjoint/commutator identities and diagonal J functional calculus PASS")
print("EXACT: Theta=UK, Theta^2=I, antilinearity, Theta A Theta^-1=A and i -> -i PASS", flush=True)
exponent_ring = PolynomialRing(QQ, names=('time_symbol', 'mode_symbol'))
time_symbol, mode_symbol = exponent_ring.gens()
assert -time_symbol*(3-mode_symbol) == -3*time_symbol+time_symbol*mode_symbol
assert -time_symbol*(3-mode_symbol)**2 == -9*time_symbol+6*time_symbol*mode_symbol-time_symbol*mode_symbol**2
print("EXACT: commuting-exponent identities for V_h and V_(h^2) PASS")

parameter_ring = PolynomialRing(QQ, 'parameter')
parameter = parameter_ring.gen()
parameter_unit = unit.change_ring(parameter_ring)

def resolvent_numerator(operator):
    polynomial = parameter_ring(operator.charpoly())
    numerator = parameter_unit
    coefficient = parameter_ring(1)
    for degree in range(size-1, 0, -1):
        coefficient = parameter*coefficient + polynomial[degree]
        numerator = operator*numerator + coefficient*parameter_unit
    assert (parameter*parameter_unit-operator)*numerator == polynomial*parameter_unit
    return polynomial, numerator

square_det, square_numerator = resolvent_numerator(square)
shift_det, shift_numerator = resolvent_numerator(-laplacian)
assert square_det.gcd(square_det.derivative()) == 1
assert shift_det.gcd(shift_det.derivative()) == 1
assert (parameter*parameter_unit+laplacian)**2*shift_numerator**2 == shift_det**2*parameter_unit
numerator_derivative = shift_numerator.apply_map(lambda entry: entry.derivative())
assert shift_numerator**2 == shift_numerator*shift_det.derivative()-numerator_derivative*shift_det
zero_projector = matrix(QQ, size, size, lambda row, column: stationary[column])
assert zero_projector**2 == zero_projector and zero_projector.rank() == 1
assert zero_projector != zero_projector.transpose()
assert metric*zero_projector == zero_projector.transpose()*metric
assert laplacian*zero_projector == zero_projector*laplacian == 0
assert square_numerator(0)/square_det.derivative()(0) == zero_projector
assert shift_numerator(0)/shift_det.derivative()(0) == zero_projector
pseudoinverse = (laplacian+zero_projector).inverse()-zero_projector
assert laplacian*pseudoinverse == pseudoinverse*laplacian == unit-zero_projector
assert square*pseudoinverse**2 == unit-zero_projector
assert pseudoinverse*zero_projector == 0
assert metric*pseudoinverse == pseudoinverse.transpose()*metric
assert pseudoinverse*laplacian*pseudoinverse == pseudoinverse
scalar_ring = PolynomialRing(QQ, names=('pole', 'energy'))
pole, energy = scalar_ring.gens()
fractions = scalar_ring.fraction_field()
simple = fractions(1/(pole-energy**2))
double = fractions(1/(pole+energy)**2)
assert simple*(pole-energy**2) == 1
assert double*(pole+energy)**2 == 1
assert -fractions(1/(pole+energy)).derivative(pole) == double
print("EXACT: actual-matrix polynomial resolvent and squared shifted inverse identities PASS")
print("EXACT: -d_mu (h+mu I)^-1 = (h+mu I)^-2; poles simple in z versus double in mu")
print("EXACT: P0/z versus P0/mu^2; raw H group/Pi-weighted inverse, not Euclidean Moore-Penrose; (h^2)^+=(h^+)^2 in symmetrized coordinates PASS", flush=True)

numeric_symm = np.array(symm, dtype=float)
numeric_sheet = np.array(involution, dtype=float)
numeric_unit = np.eye(size)
numeric_laplacian = 3*numeric_unit-numeric_symm
numeric_square = numeric_laplacian@numeric_laplacian
numeric_values, eigenvectors = np.linalg.eigh(numeric_symm)
numeric_sign = eigenvectors@np.diag(np.sign(numeric_values))@eigenvectors.T
numeric_absolute = eigenvectors@np.diag(np.abs(numeric_values))@eigenvectors.T
max_defect = 0.0

def check_numeric(residual):
    global max_defect
    defect = float(np.max(np.abs(residual)))
    assert defect < 1e-10, defect
    max_defect = max(max_defect, defect)

for time in [-0.7, 0.0, 0.7, 1.3]:
    flip_flow = expm(-1j*time*numeric_symm)
    laplacian_flow = expm(-1j*time*numeric_laplacian)
    square_flow = expm(-1j*time*numeric_square)
    check_numeric(laplacian_flow-np.exp(-3j*time)*flip_flow.conj().T)
    check_numeric(np.abs(laplacian_flow)**2-np.abs(flip_flow)**2)
    check_numeric(square_flow-np.exp(-9j*time)*expm(6j*time*numeric_symm)@expm(-1j*time*(numeric_symm@numeric_symm)))
    numeric_golden = (numeric_unit-numeric_sheet)/2
    check_numeric((square_flow-np.exp(11j*time)*expm(-7j*time*numeric_laplacian))@numeric_golden)
    for flow in [flip_flow, laplacian_flow, square_flow]:
        for form in [numeric_unit, numeric_symm, numeric_absolute, numeric_sign]:
            check_numeric(flow.conj().T@form@flow-form)
            check_numeric(numeric_sheet@form@numeric_sheet-form)
        check_numeric(flow@numeric_sign-numeric_sign@flow)
        check_numeric(numeric_sheet@flow@numeric_sheet-flow)
        check_numeric(numeric_sheet@flow.conjugate()@numeric_sheet-flow.conj().T)
    check_numeric(expm(1j*time*numeric_square)-square_flow.conj().T)
print("NUMERICAL: independent matrix exponentials at t=-0.7,0,0.7,1.3; tolerance 1e-10")
print("Maximum absolute matrix-entry defect = %.3e" % max_defect)
print("ALL ASSERTIONS PASSED; no continuum, physical CPT, or interacting ghost theorem asserted.")
