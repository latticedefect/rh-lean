"""Curvature, transition probabilities, spectral phases, and variational tests; 2026-09-06."""
from sage.all import *
from sage.env import SAGE_VERSION
from pathlib import Path
from fractions import Fraction
import json
import hashlib

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
out = src.parent / '_out'
out.mkdir(exist_ok=True)
data = {'sage': SAGE_VERSION, 'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest()}
checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok})
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)
    if not ok:
        raise AssertionError(name)
def save():
    data['checks'] = checks
    data['all_checks_passed'] = all(c['passed'] for c in checks)
    (out / 'chemical_ricci_relationship.json').write_text(json.dumps(data, indent=2, default=str)+'\n')
def rows(M):
    return [[str(a) for a in row] for row in M.rows()]

BM = BrandtModule(167)
B = matrix(QQ, BM.hecke_matrix(2))
n = B.nrows()
I = identity_matrix(QQ, n)
D = diagonal_matrix(QQ, BM.monodromy_weights())
metric = D.inverse()
edges = [(i,j) for i in range(n) for j in range(i+1,n) if B[i,j] != 0]
graph = Graph([list(range(n)), edges], format='vertices_and_edges')
dist = matrix(QQ, n, n, lambda i,j: graph.distance(i,j))
directions = []
for i,j in edges:
    E = matrix(QQ,n,n)
    E[i,j] = 1
    E[j,i] = B[j,i]/B[i,j]
    directions.append(E)
check('brandt_reversible', B*D == D*B.transpose())
data['edges'] = edges
data['brandt'] = rows(B)

def transitions(W):
    deg = vector(W.base_ring(), [sum(W.row(i)) for i in range(n)])
    return diagonal_matrix([1/d for d in deg])*W, deg

def transport(W, e, exact=True, certificate=False):
    i,j = e
    P, deg = transitions(W)
    aa = [a for a in range(n) if W[i,a] > 0]
    bb = [b for b in range(n) if W[j,b] > 0]
    solver = 'PPL' if exact else 'GLPK'
    lp = MixedIntegerLinearProgram(maximization=False, solver=solver)
    f = lp.new_variable(real=True, nonnegative=True)
    lp.set_objective(sum(dist[a,b]*f[a,b] for a in aa for b in bb))
    for a in aa:
        lp.add_constraint(sum(f[a,b] for b in bb) == P[i,a])
    for b in bb:
        lp.add_constraint(sum(f[a,b] for a in aa) == P[j,b])
    lp.solve()
    val = QQ(lp.get_objective_value()) if exact else float(lp.get_objective_value())
    if not certificate:
        return 1-val/dist[i,j]
    plan = {(a,b): QQ(lp.get_values(f[a,b])) for a in aa for b in bb}
    dual = MixedIntegerLinearProgram(maximization=True, solver='PPL')
    u = dual.new_variable(real=True, nonnegative=False)
    v = dual.new_variable(real=True, nonnegative=False)
    dual.set_objective(sum(P[i,a]*u[a] for a in aa)+sum(P[j,b]*v[b] for b in bb))
    for a in aa:
        for b in bb:
            dual.add_constraint(u[a]+v[b] <= dist[a,b])
    dual.add_constraint(u[aa[0]] == 0)
    dual.solve()
    U = {a: QQ(dual.get_values(u[a])) for a in aa}
    V = {b: QQ(dual.get_values(v[b])) for b in bb}
    assert val == QQ(dual.get_objective_value())
    assert all(U[a]+V[b] <= dist[a,b] for a in aa for b in bb)
    assert all(plan[a,b] >= 0 for a in aa for b in bb)
    assert all(sum(plan[a,b] for b in bb) == P[i,a] for a in aa)
    assert all(sum(plan[a,b] for a in aa) == P[j,b] for b in bb)
    supp = [(('a',a),('b',b)) for (a,b),z in plan.items() if z > 0]
    sg = Graph([[('a',a) for a in aa]+[('b',b) for b in bb], supp], format='vertices_and_edges')
    smooth = sg.is_connected()
    return 1-val, U, V, plan, smooth

def all_curvatures(W, exact=True):
    return vector(QQ if exact else RDF, [transport(W,e,exact) for e in edges])

def tangent(W, ks):
    ring = W.base_ring()
    bar = sum(W[i,j]*k for (i,j),k in zip(edges,ks))/sum(W[i,j] for i,j in edges)
    K = matrix(ring,n,n)
    for (i,j),k in zip(edges,ks):
        K[i,j] = k
        K[j,i] = k
    Wdot = matrix(ring,n,n, lambda i,j: W[i,j]*(bar-K[i,j]))
    P,deg = transitions(W)
    local = vector(ring, [sum(P[i,j]*K[i,j] for j in range(n)) for i in range(n)])
    Pdot = matrix(ring,n,n, lambda i,j: P[i,j]*(local[i]-K[i,j]))
    dd = vector(ring,[sum(Wdot.row(i)) for i in range(n)])
    quotient = diagonal_matrix([1/d for d in deg])*Wdot-diagonal_matrix([dd[i]/deg[i] for i in range(n)])*P
    assert quotient == Pdot if ring == QQ else True
    return Wdot,Pdot,bar,local,K

ks = all_curvatures(B)
Wdot,Pdot,bar,local,K = tangent(B,ks)
P,deg = transitions(B)
check('exact_row_replicator', all(sum(Pdot.row(i)) == 0 for i in range(n)))
check('edge_normalization', sum(Wdot[i,j] for i,j in edges) == 0)
dt = QQ(1)/20
Wnext = matrix(QQ,n,n,lambda i,j:B[i,j]*(1-dt*K[i,j])/(1-dt*bar))
Pnext,_ = transitions(Wnext)
check('exact_discrete_row_reweighting', Pnext == matrix(QQ,n,n,lambda i,j:P[i,j]*(1-dt*K[i,j])/(1-dt*local[i])))
check('reweighting_preserves_reversibility', Wnext*D == D*Wnext.transpose())
pi = vector(QQ,[deg[i]/D[i,i] for i in range(n)])
pi /= sum(pi)
cbar = sum(pi[i]*local[i] for i in range(n))
pidot = vector(QQ,[pi[i]*(cbar-local[i]) for i in range(n)])
check('moving_stationary_distribution', pidot*P+pi*Pdot == pidot)
data['initial'] = {'curvatures':list(map(str,ks)), 'edge_mean':str(bar), 'row_mean':list(map(str,local)),
                   'stationary_mean':str(cbar), 'Wdot':rows(Wdot), 'Tdot':rows(3*Pdot), 'pidot':list(map(str,pidot))}

cp = B.charpoly()
x = cp.parent().gen()
g = x*x+x-1
rest = cp//g
Pg = (rest*rest.inverse_mod(g))(B)
U = I-2*Pg
Tdot = 3*Pdot
check('golden_projector', Pg*Pg == Pg and Pg.trace() == 2)
check('sheet_swap_permutation', U*U == I and all(a in [0,1] for a in U.list()) and all(sum(r)==1 for r in U.rows()))
check('ricci_tangent_preserves_golden_sector', Tdot*Pg == Pg*Tdot)
check('ricci_step_preserves_golden_sector', Pnext*Pg == Pg*Pnext)
check('golden_corner_blindness_preserved', all((Pg*vector(QQ,[int(i==v) for i in range(n)])).is_zero() for v in [0,11,12]))

phase_rows = []
for lam,mult in cp.roots(AA):
    if lam == 3:
        continue
    vv = (matrix(AA,B)-lam*identity_matrix(AA,n)).right_kernel().basis()[0]
    lamdot = (vv*matrix(AA,metric)*matrix(AA,Tdot)*vv.column())[0]/(vv*matrix(AA,metric)*vv.column())[0]
    theta_dot = -lamdot/(8-lam*lam).sqrt()
    phase_rows.append({'lambda':str(RealField(100)(lam)), 'lambda_dot':str(RealField(100)(lamdot)),
                       'theta_dot':str(RealField(100)(theta_dot)), 'golden':bool(g(lam)==0)})
data['phase_velocities'] = phase_rows
data['golden_derivatives'] = {'trace':str((Pg*Tdot).trace()),
                              'determinant':str((Pg*B).trace()*(Pg*Tdot).trace()-(Pg*B*Tdot).trace())}
print('GOLDEN '+json.dumps([r for r in phase_rows if r['golden']]),flush=True)
save()

def dT(W,E):
    P,deg = transitions(W)
    de = vector(QQ,[sum(E.row(i)) for i in range(n)])
    return 3*(diagonal_matrix([1/d for d in deg])*E-diagonal_matrix([de[i]/deg[i] for i in range(n)])*P)

free_records = []
for u0 in [QQ(1)/100, QQ(1)/10, QQ(1)/4]:
    G = ((1+2*u0*u0)*I-u0*B).inverse()
    ph = 1/(1-3*u0+2*u0*u0)
    grads = {'product':vector(QQ,[-u0*(G*dT(B,E)).trace() for E in directions]),
             'mixture_full':vector(QQ,[-u0*(G*dT(B,E)*G).trace()/G.trace() for E in directions]),
             'mixture_cusp':vector(QQ,[-u0*(G*dT(B,E)*G).trace()/(G.trace()-ph) for E in directions])}
    vals = {}
    for label,gg in grads.items():
        rank = matrix(QQ,[list(ks),list(gg),[1]*len(edges)]).rank()
        check('no_affine_gradient_match_%s_%s'%(label,u0), rank == 3)
        dotval = -u0*(G*Tdot).trace() if label == 'product' else -u0*(G*Tdot*G).trace()/(G.trace()-(ph if label=='mixture_cusp' else 0))
        vals[label] = {'gradient':list(map(str,gg)), 'affine_rank':int(rank), 'Fdot_exact':str(dotval), 'Fdot':str(RealField(100)(dotval))}
    free_records.append({'u':str(u0),'results':vals})
data['spectral_free_energies'] = free_records
save()

Wgeneric = copy(B)
for k,(i,j) in enumerate(edges):
    Wgeneric[i,j] *= 1+QQ((k+1)**2)/101
    Wgeneric[j,i] *= 1+QQ((k+1)**2)/101
certs = [transport(Wgeneric,e,certificate=True) for e in edges]
Pgeneric,_ = transitions(Wgeneric)
J = matrix(QQ,len(edges),len(edges))
for a,((i,j),cert) in enumerate(zip(edges,certs)):
    kval,uu,vv,plan,smooth = cert
    for b,E in enumerate(directions):
        dP = dT(Wgeneric,E)/3
        J[a,b] = -sum(uu[k]*dP[i,k] for k in uu)-sum(vv[k]*dP[j,k] for k in vv)
ref = len(edges)-1
curl_rows = []
for a in range(ref):
    for b in range(a+1,ref):
        if all(certs[c][4] for c in [a,b,ref]):
            left = J[a,b]-J[a,ref]-J[ref,b]+J[ref,ref]
            right = J[b,a]-J[b,ref]-J[ref,a]+J[ref,ref]
            if left != right:
                curl_rows.append((a,b,left,right))
check('certified_nonzero_simplex_curl_exists', len(curl_rows)>0)
a,b,left,right = min(curl_rows,key=lambda z:len(str(z[2]-z[3])))
curl_cert = {'reference_edge':edges[ref],'edge_a':edges[a],'edge_b':edges[b], 'd_alpha_a_db':str(left),
             'd_alpha_b_da':str(right),'curl':str(left-right),'weights':rows(Wgeneric),'jacobian':rows(J),
             'smooth_edges':[edges[c] for c in range(len(edges)) if certs[c][4]], 'transport_certificates':{}}
for c in [a,b,ref]:
    kval,uu,vv,plan,smooth = certs[c]
    curl_cert['transport_certificates'][str(edges[c])] = {'curvature':str(kval),'u':uu,'v':vv,
            'plan':{str(k):str(z) for k,z in plan.items()},'connected_positive_support':bool(smooth)}
for dd in [directions[a]-directions[ref],directions[b]-directions[ref]]:
    for sign in [-1,1]:
        Wtest = Wgeneric+sign*QQ(1)/10000*dd
        for c in [a,b,ref]:
            i,j = edges[c]
            _,uu,vv,_,_ = certs[c]
            PP,_ = transitions(Wtest)
            kval = 1-sum(uu[k]*PP[i,k] for k in uu)-sum(vv[k]*PP[j,k] for k in vv)
            check('curl_chamber_sample_%s_%s_%s'%(int(dd==directions[a]-directions[ref]),sign,c), kval==transport(Wtest,edges[c]))
data['curl_certificate'] = curl_cert
print('CURL '+json.dumps({k:curl_cert[k] for k in ['edge_a','edge_b','reference_edge','curl']}),flush=True)
save()

Wsym = (Wgeneric+U*Wgeneric*U)/2
check('curl_test_preserves_sheet_swap', Wsym*U == U*Wsym and all(E*U==U*E for E in [directions[a],directions[b],directions[ref]]))
symcerts = {c:transport(Wsym,edges[c],certificate=True) for c in [a,b,ref]}
check('symmetric_curl_chambers_smooth', all(cert[4] for cert in symcerts.values()))
def curvature_derivative(W,c,E,cert):
    i,j = edges[c]
    _,uu,vv,_,_ = cert
    dP = dT(W,E)/3
    return -sum(uu[k]*dP[i,k] for k in uu)-sum(vv[k]*dP[j,k] for k in vv)
symleft = curvature_derivative(Wsym,a,directions[b]-directions[ref],symcerts[a])-curvature_derivative(Wsym,ref,directions[b]-directions[ref],symcerts[ref])
symright = curvature_derivative(Wsym,b,directions[a]-directions[ref],symcerts[b])-curvature_derivative(Wsym,ref,directions[a]-directions[ref],symcerts[ref])
check('symmetric_simplex_curl_nonzero', symleft != symright)
data['symmetric_curl'] = {'weights':rows(Wsym),'left':str(symleft),'right':str(symright),'curl':str(symleft-symright),
    'certificates':{str(edges[c]):{'curvature':str(cc[0]),'u':cc[1],'v':cc[2],
      'plan':{str(k):str(z) for k,z in cc[3].items()},'connected_positive_support':bool(cc[4])} for c,cc in symcerts.items()}}

Vgold = matrix(QQ,n,2,lambda i,j: (int(i==4)-int(i==6)) if j==0 else (int(i==8)-int(i==7)))
def golden_block(W):
    PP,dd = transitions(W)
    aa = 3*W[4,8]/dd[4]
    bb = 3*W[8,4]/dd[8]
    cc = 3*W[7,8]/dd[8]
    return matrix(W.base_ring(),[[0,aa],[bb,-cc]])
check('golden_block_initial', B*Vgold == Vgold*golden_block(B))
check('golden_block_ricci_step', 3*Pnext*Vgold == Vgold*golden_block(Wnext))
check('golden_block_generic_symmetric', 3*transitions(Wsym)[0]*Vgold == Vgold*golden_block(Wsym))
check('golden_block_tangent', Tdot*Vgold == Vgold*matrix(QQ,[[0,QQ(2)/9],[QQ(4)/9,QQ(2)/9]]))
rg = RealIntervalField(200)
def gold_angles(W):
    M = golden_block(W)
    aa,bb,cc = rg(M[0,1]),rg(M[1,0]),-rg(M[1,1])
    disc = (cc*cc+4*aa*bb).sqrt()
    ll = [(-cc-disc)/2,(-cc+disc)/2]
    return [(l/(2*rg(2).sqrt())).arccos() for l in ll]
angle_derivatives = []
for sign in [-1,1]:
    ll = (-AA(1)+sign*AA(5).sqrt())/2
    ld = 2*(ll+3)/(9*(2*ll+1))
    td = -ld/(8-ll*ll).sqrt()
    angle_derivatives.append(rg(td))
for h in [QQ(1)/10000,QQ(1)/1000000]:
    ap = gold_angles(matrix(QQ,n,n,lambda i,j:B[i,j]*(1-h*K[i,j])/(1-h*bar)))
    am = gold_angles(matrix(QQ,n,n,lambda i,j:B[i,j]*(1+h*K[i,j])/(1+h*bar)))
    for k in range(2):
        err = abs((ap[k]-am[k])/(2*rg(h))-angle_derivatives[k])
        check('golden_phase_finite_difference_%s_%s'%(h,k), err.upper()<10*h*h)
data['golden_block'] = {'basis':rows(Vgold),'initial':rows(golden_block(B)),
       'tangent':[['0','2/9'],['4/9','2/9']], 'phase_derivative_intervals':[str(z) for z in angle_derivatives]}
for rr in free_records:
    u0 = QQ(rr['u'])
    gg = ((1+2*u0*u0)*I-u0*B).inverse()
    rr['golden_product_Fdot'] = str(-u0*(Pg*gg*Tdot).trace())
    rr['wild_product_Fdot'] = str(-u0*((I-Pg)*gg*Tdot).trace())
    check('golden_product_free_energy_decreases_%s'%u0, QQ(rr['golden_product_Fdot'])<0)
    check('full_product_free_energy_increases_%s'%u0, QQ(rr['results']['product']['Fdot_exact'])>0)
save()

variational_records = []
for label,WW in [('brandt',B),('symmetric',Wsym)]:
    kk = all_curvatures(WW)
    hh = QQ(1)/20
    old = vector(QQ,[WW[i,j] for i,j in edges])
    old /= sum(old)
    factors = vector(QQ,[1-hh*k for k in kk])
    new = vector(QQ,[old[e]*factors[e] for e in range(len(edges))])
    zz = sum(new)
    new /= zz
    check('variational_positive_%s'%label, all(z>0 for z in old) and all(z>0 for z in new))
    check('variational_exact_stationarity_%s'%label, all(new[e]/(old[e]*factors[e])==1/zz for e in range(len(edges))))
    cost = [-rg(z).log()/rg(hh) for z in factors]
    chem = [cost[e]+(rg(new[e]/old[e]).log()+1)/rg(hh) for e in range(len(edges))]
    check('variational_equal_chemical_potentials_%s'%label, max(abs(v-chem[0]).upper() for v in chem)<QQ(1)/10**50)
    def objective(xx):
        return sum(rg(xx[e])*cost[e]+rg(xx[e])*rg(xx[e]/old[e]).log()/rg(hh) for e in range(len(edges)))
    trials = [old,vector(QQ,[QQ(1)/len(edges)]*len(edges)),(old+new)/2]
    for j,trial in enumerate(trials):
        gap = objective(trial)-objective(new)
        kl = sum(rg(trial[e])*rg(trial[e]/new[e]).log() for e in range(len(edges)))/rg(hh)
        check('variational_KL_gap_%s_%s'%(label,j), gap.lower()>0 and abs(gap-kl).upper()<QQ(1)/10**50)
    variational_records.append({'state':label,'p':list(map(str,old)),'p_next':list(map(str,new)),
           'dt':str(hh),'normalizer':str(zz),'step_chemical_potential':str(chem[0])})
data['step_variational_principle'] = variational_records
f = vector(QQ,range(1,n+1))
f /= pi*f
pop = vector(QQ,[pi[i]*f[i] for i in range(n)])
popdot = pop*(P-I)
balance = vector(QQ,[sum(pi[i]*P[i,j]*(f[j]-f[i]) for j in range(n)) for i in range(n)])
check('density_entropy_log_coefficients',popdot==balance)
work = -f*pidot
check('density_entropy_geometric_work',work==pop*local-cbar)
diss = sum(rg(pi[i]*P[i,j]*(f[i]-f[j]))*(rg(f[i]).log()-rg(f[j]).log()) for i in range(n) for j in range(n))/2
lhs = sum(rg(popdot[i])*rg(f[i]).log() for i in range(n))+rg(work)
check('density_entropy_balance_interval', abs(lhs-(-diss+rg(work))).upper()<QQ(1)/10**50)
check('density_entropy_dissipation_positive',diss.lower()>0)
data['density_entropy'] = {'geometric_work_exact':str(work),'heat_dissipation':str(diss),'total_derivative':str(lhs)}
save()

trajectory_records = []
for step_size,steps in [(0.05,600),(0.025,1200)]:
    W = matrix(RDF,B)
    symmetry_error = 0.0
    first_outside = None
    samples = []
    for step_number in range(steps+1):
        PP,dd = transitions(W)
        if step_number % int(round(1/step_size)) == 0 or step_number==steps:
            pp = [dd[i]/float(D[i,i]) for i in range(n)]
            sqrtpi = diagonal_matrix(RDF,[sqrt(v) for v in pp])
            SS = sqrtpi*(3*PP)*sqrtpi.inverse()
            eig = sorted(float(z.real()) for z in SS.eigenvalues())
            lower = eig[0]
            if lower < -2*sqrt(2.0) and first_outside is None:
                first_outside = float(step_size*step_number)
            gold = sorted(float(z.real()) for z in golden_block(W).eigenvalues())
            samples.append({'step':int(step_number),'time':float(step_size*step_number),'lambda_min':lower,
                 'lambda_max':eig[-1], 'golden_eigenvalues':gold,
                 'golden_angles':[float(arccos(l/(2*sqrt(2.0)))) for l in gold] if max(abs(l) for l in gold)<2*sqrt(2.0) else None})
        symmetry_error = max(symmetry_error,float((PP*matrix(RDF,U)-matrix(RDF,U)*PP).norm()))
        if step_number == steps:
            break
        kk = all_curvatures(W,False)
        avg = sum(W[i,j]*k for (i,j),k in zip(edges,kk))/sum(W[i,j] for i,j in edges)
        for (i,j),k in zip(edges,kk):
            W[i,j] *= 1-step_size*k
            W[j,i] *= 1-step_size*k
        W /= 1-step_size*avg
    check('trajectory_sheet_swap_%s'%step_size,symmetry_error<1e-9)
    check('trajectory_photon_%s'%step_size,all(abs(z['lambda_max']-3)<1e-9 for z in samples))
    check('trajectory_leaves_tempered_band_%s'%step_size,first_outside is not None)
    trajectory_records.append({'dt':float(step_size),'steps':int(steps),'symmetry_error':symmetry_error,
          'first_sample_below_minus_2sqrt2':first_outside,'samples':samples,'final_weights':rows(W)})
    print('TRAJECTORY '+json.dumps({k:trajectory_records[-1][k] for k in ['dt','steps','symmetry_error','first_sample_below_minus_2sqrt2']}),flush=True)
    data['trajectories'] = trajectory_records
    save()
coarse,fine = trajectory_records
err = max(abs(a['lambda_min']-b['lambda_min']) for a,b in zip(coarse['samples'],fine['samples']))
gerr = max(abs(a['golden_eigenvalues'][k]-b['golden_eigenvalues'][k]) for a,b in zip(coarse['samples'],fine['samples']) for k in range(2))
check('trajectory_step_size_agreement',err<0.002 and gerr<0.003)
data['trajectory_step_size_comparison'] = {'max_lambda_min_difference':err,'max_golden_eigenvalue_difference':gerr,
       'validated_ODE_error_bound':False}
Wreceipt = matrix(QQ,n,n)
for (i,j),E in zip(edges,directions):
    Wreceipt += QQ(Fraction(str(W[i,j])))*E
for i in range(n):
    Wreceipt[i,i] = QQ(Fraction(str(W[i,i])))
Wreceipt = (Wreceipt+U*Wreceipt*U)/2
rc = {c:transport(Wreceipt,edges[c],certificate=True) for c in [a,b,ref]}
check('trajectory_nearby_curl_chambers_smooth',all(cc[4] for cc in rc.values()))
rl = curvature_derivative(Wreceipt,a,directions[b]-directions[ref],rc[a])-curvature_derivative(Wreceipt,ref,directions[b]-directions[ref],rc[ref])
rr = curvature_derivative(Wreceipt,b,directions[a]-directions[ref],rc[b])-curvature_derivative(Wreceipt,ref,directions[a]-directions[ref],rc[ref])
check('trajectory_nearby_curl_nonzero',rl!=rr)
PP,dd = transitions(Wreceipt)
Mbound = diagonal_matrix(QQ,[dd[i]/D[i,i] for i in range(n)])*(3*PP+QQ(29)/10*I)
check('band_certificate_symmetric',Mbound==Mbound.transpose())
negative_minor = next((k for k in range(1,n+1) if Mbound[:k,:k].det()<0),None)
check('exact_nearby_state_outside_tempered_band',negative_minor is not None and (QQ(29)/10)**2>8)
data['trajectory_nearby_exact_certificate'] = {'construction':'decimal rationalization, detailed balance restored, averaged under sheet swap',
     'weights':rows(Wreceipt),'curl':str(rl-rr),'curl_decimal':str(RealField(100)(rl-rr)),
     'negative_principal_minor_size':int(negative_minor),'negative_principal_minor':str(Mbound[:negative_minor,:negative_minor].det()),
     'eigenvalue_upper_bound':'-29/10','validated_ODE_error_bound':False}
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
fig,axes = plt.subplots(1,2,figsize=(11,4.2),constrained_layout=True)
for rec,style in [(coarse,'--'),(fine,'-')]:
    times = [z['time'] for z in rec['samples']]
    for k,color in [(0,'#7251a1'),(1,'#087e8b')]:
        axes[0].plot(times,[z['golden_angles'][k]/float(RealField(80).pi()) for z in rec['samples']],style,color=color,
                     label=('negative golden mode' if k==0 else 'positive golden mode') if rec is fine else None)
    axes[1].plot(times,[z['lambda_min'] for z in rec['samples']],style,color='#bb5b27',label='lowest eigenvalue' if rec is fine else None)
axes[1].axhline(-2*float(sqrt(2)),color='#555555',linestyle=':',label=r'$-2\sqrt{2}$')
axes[0].set(ylabel=r'Spectral phase $\theta/\pi$',title='Ricci evolution changes chemical phases')
axes[1].set(ylabel=r'Eigenvalue of $3P$',title='The full spectrum leaves the real-phase band')
for ax in axes:
    ax.set_xlabel(r'Algorithmic flow parameter $\rho$')
    ax.grid(alpha=float(0.18))
    ax.legend(frameon=False,fontsize=8)
fig.suptitle('Brandt level 167; curvature recomputed every step. Solid: step 0.025; dashed: 0.05.',fontsize=10)
fig.savefig(out/'chemical_ricci_relationship.png',dpi=170)
fig.savefig(out/'chemical_ricci_relationship.pdf')
plt.close(fig)
save()
print(json.dumps({'checks':len(checks),'all_checks_passed':data['all_checks_passed'],'output':str(out/'chemical_ricci_relationship.json')}),flush=True)
