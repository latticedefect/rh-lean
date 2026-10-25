"""Independent Chapter 7 numerical check, 2026-09-06.

Rebuild Brandt operators and constraint functionals using Sage. No project
scripts or saved numerical receipts are loaded. Chapter RHS formulas and
particle assignments are supplied hypotheses; comparisons are not inputs.
References: Framework/Brandt/MassBackbones.lean;
ClassicalRH/HeckeComposition.lean; Mathlib/LinearAlgebra/Matrix/Trace.lean.
"""
from sage.all import *
from sage.version import version as sage_version
import json
from pathlib import Path

R = RealField(180)
C = ComplexField(180)
P = PolynomialRing(QQ, 'x')
x = P.gen()
record = {'sage_version': sage_version, 'precision_bits': int(180),
          'input_me_MeV': '0.51099895069', 'checks': {}}

def check(name, condition, data=None):
    passed = bool(condition)
    record['checks'][name] = {'pass': passed, 'data': str(data)}
    print(('PASS' if passed else 'FAIL'), name, ':', data, flush=True)

M = BrandtModule(167)
B = M.hecke_matrix(2)
I = identity_matrix(QQ, B.nrows())
v = vector(QQ, [1]*B.nrows())
sigma = [(B**k).trace() for k in range(1, 7)]
check('trace powers 1..6', sigma == [4, 50, 34, 278, 284, 1844], sigma)
Qa = x*x+x-1
Qb, rem = P(B.charpoly()).quo_rem((x-3)*Qa)
check('golden factor and matter degree', rem == 0 and Qb.degree() == 12, Qb)
d = Qb.derivative()(1)
check('matter derivative', d == 54, d)
# Independent Hecke evaluation of the chapter Chebyshev recurrence.
cavity = M.hecke_matrix(2**6).trace()
check('sixth Hecke trace', cavity == 144, cavity)
bb = {'pion': sigma[3]-5, 'proton': sigma[2]*d,
      'neutron': sigma[2]*d+3, 'Z': sigma[1]+lucas_number2(8,1,-1),
      'Higgs': cavity-11}
check('five backbones', list(bb.values()) == [273,1836,1839,97,133], bb)

# Construct each row by applying its functional to x^k, rather than copying A.
cols = []
for k in range(1,9):
    f = x**k
    re_i = [1,0,-1,0][k % 4]
    im_i = [0,1,0,-1][k % 4]
    cols.append(vector(QQ, [f(1), f(-1), f.derivative()(1),
                           f.derivative()(-1), re_i, im_i,
                           int(k % 3 == 1), int(k % 3 == 2)]))
A = matrix(QQ, cols).transpose()
check('functional determinant', A.det() == -768, A.det())
rhs = {
    'alpha': [2**5,137-15,3**5,-5**4,-(12**2+1),-3*7**2,4*7,-5**3],
    'proton': [8*5,7*6,3*89,-(30**2+5),120-17,2*12*13+1,-(sigma[1]-4),2*sigma[2]],
    'neutron': [248-12*6,240-2,1836-197,-(137*5-24),3*11,-(144+7),120-17,12*5],
    'Z': [144-1,-13,2*(263-1),-8*25,-49,18*13,49,4*5],
    'Higgs': [1,7,3,-(72+1),-2,13,1,1]}
digits = {'alpha': A.solve_right(vector(QQ,rhs['alpha']))}
rhs['pion'] = [-4,digits['alpha'][7],7*3**4,72+7,15**2,72+7,sigma[3]-144,47]
for name, values in rhs.items():
    digits[name] = A.solve_right(vector(QQ,values))
    check('constraints '+name, A*digits[name] == vector(QQ,values)
          and all(c in ZZ for c in digits[name]), list(digits[name]))
def correction(name):
    base = 12 if name == 'Higgs' else 240
    return sum(digits[name][k-1]/QQ(base)**k for k in range(1,9))
me = R(record['input_me_MeV'])
masses = {}
targets = {'pion':'139.57039','proton':'938.27208816','neutron':'939.56542052',
           'Z':'91187.6','Higgs':'125250'}
for name in ['pion','proton','neutron','Z','Higgs']:
    anchor = masses['proton'] if name in ['Z','Higgs'] else me
    masses[name] = R(bb[name]+correction(name))*anchor
    ppm = (masses[name]/R(targets[name])-1)*10**6
    check('mass within 0.001 ppm '+name, abs(ppm)<R('0.001'),
          {'MeV':str(masses[name]),'signed_ppm':str(ppm)})
check('alpha-proton shared digit', digits['alpha'][6] == digits['proton'][7] == 35, 35)
check('alpha-pion parity link', digits['alpha'][7] == (A*digits['pion'])[1] == -26, -26)
check('Z-Higgs sum', sum(digits['Z'])+sum(digits['Higgs']) == cavity, cavity)

# Heavy-quark formulas: muon intermediate supplied explicitly; pion recomputed.
mu = R('105.6583755')
heavy = {'charm':12*mu+masses['pion']/19,
         'bottom':12*mu*56/17+7*masses['pion']/17**2,
         'top':12*mu*56*248/(17*6)-5*masses['pion']/11}
record['heavy_quark_input_mu_MeV'] = str(mu)
record['heavy_quark_masses_MeV'] = {k:str(z) for k,z in heavy.items()}
print('DATA heavy quarks, conditional on muon intermediate:', heavy, flush=True)

operators = {q:M.hecke_matrix(q) for q in [2,3,5,7,11]}
check('Hecke commutation', B*operators[3] == operators[3]*B, None)
check('cross-Hecke trace', (B*operators[3]).trace() == 4, (B*operators[3]).trace())
for q1,q2 in [(2,3),(3,5),(5,7),(7,11)]:
    D = (q2-q1)*I-(operators[q2]-operators[q1])
    check('uniform transition mode '+str((q1,q2)), D*v == 0, D.right_nullity())
    check('unique zero transition mode '+str((q1,q2)), D.rank() == 14, D.rank())
    if (q1,q2) in [(2,3),(3,5)]:
        eigs = D.charpoly().roots(AA)
        samples = [('up',C(0,R.pi()/6))] if q1 == 2 else [
            ('down',C(R(1)/6,R.pi()/13)),('strange',C(2*((1+R(5).sqrt())/2).log()))]
        for name,t in samples:
            z = sum(mult*(-t*C(e)).exp() for e,mult in eigs)
            val = abs(z)*me
            record['complex_time_'+name] = {'t':str(t),'mass_MeV':str(val)}
            print('DATA complex time',name, t, 'mass MeV',val,flush=True)

# Height decomposition with symbolic a,b over the exact golden number field.
K = QuadraticField(5,'s')
phi = (1+K.gen())/2
S = PolynomialRing(K,['a','b'])
a,b = S.gens()
G = matrix(S,[[a,b],[b,a+b]])
U = matrix(S,[[0,1],[1,1]])
h1 = (a+b-a*phi**(-2))/(phi**2-phi**(-2))
h2 = a-h1
check('golden self-adjoint height form', U.transpose()*G == G*U, G)
check('golden height characteristic recurrence', U**2 == U+1, U.charpoly())
for n in range(-20,21):
    w = U**n*vector(S,[1,0])
    height = w*G*w
    check('two-place height rung '+str(n), height == h1*phi**(2*n)+h2*phi**(-2*n), None)

record['counts'] = {'passed':int(sum(z['pass'] for z in record['checks'].values())),
                    'failed':int(sum(not z['pass'] for z in record['checks'].values()))}
out = Path(__file__).resolve().parent/'_out'
out.mkdir(exist_ok=True)
dest = out/'independent_ch07_check.json'
dest.write_text(json.dumps(record,indent=2))
print('TOTAL', record['counts'], '\nRECEIPT',dest,flush=True)
if record['counts']['failed']:
    raise SystemExit(1)
