"""Independent Chapter 11 / GR / Turok numerical and exact audit, 2026-09-06.

Fresh Brandt matrices; exact rational/algebraic identities; two-precision evolution;
FCC Fourier symbols; both golden projections; saved curvature data cross-checks.
Run from repository root: sage -c 'load("thesis_final/11_qm_brandt_arithmetic/sage/independent_chapter11_audit.sage")'
"""
from sage.all import *
import mpmath as mp
import json, hashlib, platform, sys, io, contextlib
from pathlib import Path
from collections import Counter
from itertools import product, combinations
from datetime import datetime, timezone

ROOT = Path.cwd()
HERE = ROOT / 'thesis_final/11_qm_brandt_arithmetic'
OUT = HERE / 'sage/_out'
OUT.mkdir(exist_ok=True)
checks, data = [], {}

def serial(x):
    if isinstance(x, dict): return {str(k): serial(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [serial(v) for v in x]
    if isinstance(x, (bool, str, int, float)) or x is None: return x
    return str(x)

def check(key, condition, evidence=None):
    row = {'id': key, 'confirmed': bool(condition), 'evidence': serial(evidence)}
    checks.append(row)
    print(json.dumps(row), flush=True)

def matrix_rows(A): return [[str(v) for v in row] for row in A.rows()]
def maxabs(A): return max(abs(v) for v in A)
def inertia(poly):
    roots = poly.roots(AA)
    return [sum(m for x,m in roots if x > 0), sum(m for x,m in roots if x < 0), sum(m for x,m in roots if x == 0)]

M = BrandtModule(167)
B = M.hecke_matrix(2).change_ring(QQ)
n = B.nrows()
Id = identity_matrix(QQ,n)
D = diagonal_matrix(QQ,list(M.monodromy_weights()))
G = D.inverse()
Dh = diagonal_matrix(AA,[AA(D[i,i]).sqrt() for i in range(n)])
S = Dh.inverse()*B.change_ring(AA)*Dh
W = M.hecke_matrix(167).change_ring(QQ)
Ws = Dh.inverse()*W.change_ring(AA)*Dh
H = 3*Id-B
P = B/3
cp = B.charpoly()
x = cp.parent().gen()
gold = x*x+x-1
wild = cp // ((x-3)*gold)
check('brandt.basic', (n,B.trace(),B.det())==(15,4,-27), [n,B.trace(),B.det(),cp.factor()])
check('brandt.ward', B*vector(QQ,[1]*n)==3*vector(QQ,[1]*n) and all(v>=0 for v in B.list()))
check('metric.exact_similarity', B*D==D*B.transpose() and S==S.transpose() and S.charpoly()==cp)
check('metric.raw_column_state', B.transpose()*G==G*B and B.transpose()*D!=D*B, {'D':D.diagonal(),'G':G.diagonal()})
check('metric.averaging_changes_operator', (((B+B.transpose())/2)**2).trace() != (B**2).trace(), {'original_trace2':(B**2).trace(),'averaged_trace2':(((B+B.transpose())/2)**2).trace()})
data['operator'] = {'matrix':matrix_rows(B),'D':list(D.diagonal()),'charpoly':str(cp),'inertia':inertia(cp),'H_inertia':inertia(H.charpoly()),'H_trace':H.trace(),'H2_trace':(H**2).trace()}
check('krein.inertia', inertia(cp)==[8,7,0],data['operator']['inertia'])
check('hamiltonian.positive', inertia(H.charpoly())==[14,0,1],data['operator']['H_inertia'])
check('atkin_lehner.exact', W*W==Id and W*B==B*W and Ws==Ws.transpose())
Wp,Wm=(Id+W)/2,(Id-W)/2
check('atkin_lehner.ranks', [Wp.rank(),Wm.rank()]==[13,2],[Wp.rank(),Wm.rank()])
restricted={}
for name,proj in [('plus',Wp),('minus',Wm)]:
    C=proj.column_space().basis_matrix().transpose()
    block=C.solve_right(B*C)
    restricted[name]={'charpoly':str(block.charpoly()),'inertia':inertia(block.charpoly())}
check('involutions.distinct', restricted['plus']['inertia']==[7,6,0] and restricted['minus']['inertia']==[1,1,0],restricted)
data['involutions']=restricted
gold_basis=gold(B).right_kernel().basis_matrix().transpose()
Hg=gold_basis.solve_right(H*gold_basis)
check('golden.trace_norm_energy', [Hg.trace(),Hg.det(),(Hg**2).trace()]==[7,11,27],[Hg.trace(),Hg.det(),(Hg**2).trace()])

ev=cp.roots(AA,multiplicities=False)
cusp=[v for v in ev if v!=3]
check('spectrum.ramanujan',len(cusp)==14 and all(v*v<8 for v in cusp))
data['spectrum']={'eigenvalues':[RealField(180)(v) for v in sorted(ev)],'actual_gap':RealField(180)(3-max(cusp)),'bound_gap':RealField(180)(3-2*AA(2).sqrt())}
circle_values=[]
for lam in cusp:
    mu=(QQbar(lam)+QQbar(lam*lam-8).sqrt())/2
    circle_values.extend([mu,mu.conjugate()])
check('spectrum.28_hashimoto_roots',len(circle_values)==28 and all(z*z.conjugate()==2 for z in circle_values))
check('spectrum.ihara_eisenstein', (x*x-3*x+2)==(x-1)*(x-2), {'adjacency_photon':3,'hashimoto_photon_roots':[1,2],'relative_cuspidal_decay':1/AA(2).sqrt()})

def mp_matrix(A,dps):
    R=RealField(int(dps*3.322)+40)
    return mp.matrix([[mp.mpf(str(R(v))) for v in row] for row in A.rows()])

numeric=[]
for digits in [70,110]:
    mp.mp.dps=digits
    Sm=mp_matrix(S,digits)
    Gm=mp_matrix(G,digits)
    Wsm=mp_matrix(Ws,digits)
    dh=mp_matrix(Dh,digits)
    ii=mp.eye(n)
    values,V=mp.eigsy(Sm)
    J=V*mp.diag([1 if v>0 else -1 for v in values])*V.T
    absS=J*Sm
    plus,minus=(ii+J)/2,(ii-J)/2
    tol=mp.mpf(10)**(-(digits-15))
    unit_err=krein_err=positive_err=weighted_err=evolution_err=born_err=mixing_err=mp.mpf(0)
    raw_euclidean=[]
    for tick in ['0.137','0.7','1.3','3.0']:
        t=mp.mpf(tick)
        U=V*mp.diag([mp.exp(-mp.j*t*v) for v in values])*V.T
        Uexp=mp.expm(-mp.j*t*Sm)
        raw=dh*U*mp.inverse(dh)
        unit_err=max(unit_err,maxabs(U.H*U-ii))
        krein_err=max(krein_err,maxabs(U.H*Sm*U-Sm))
        positive_err=max(positive_err,maxabs(U.H*absS*U-absS))
        weighted_err=max(weighted_err,maxabs(raw.H*Gm*raw-Gm))
        evolution_err=max(evolution_err,maxabs(U-Uexp))
        born_err=max(born_err,max(abs(sum(abs(U[j,i])**2 for j in range(n))-1) for i in range(n)))
        mixing_err=max(mixing_err,maxabs(plus*U*minus))
        raw_euclidean.append(maxabs(raw.H*raw-ii))
    # Actual local cell observable: tests whether the free J-splitting is preserved by every local perturbation.
    local=[]
    for i in range(n):
        E=mp.zeros(n); E[i,i]=1
        local.append(maxabs(plus*E*minus))
    vals={'decimal_precision':digits,'unitarity':str(unit_err),'krein':str(krein_err),'positive_metric':str(positive_err),'raw_weight_metric':str(weighted_err),'expm_crosscheck':str(evolution_err),'born':str(born_err),'free_mixing':str(mixing_err),'raw_euclidean_max':str(max(raw_euclidean)),'local_mixing_max':str(max(local)),'local_mixing_nonzero_count':sum(v>mp.mpf('1e-30') for v in local),'W_minus_J':str(maxabs(Wsm-J))}
    numeric.append(vals)
    check('unitary.%d_digits'%digits, max(unit_err,krein_err,positive_err,weighted_err,evolution_err,born_err,mixing_err)<tol,vals)
    check('ghost.local_perturbation_scope.%d'%digits,max(local)>mp.mpf('0.01'),{'count':vals['local_mixing_nonzero_count'],'max':vals['local_mixing_max']})
data['numeric']=numeric

legacy_file=ROOT/'fresh_derivation/90_quantum_mechanics/17_os_axioms_from_flip_unitarity.sage'
legacy_ns=dict(globals()); legacy_text=io.StringIO()
with contextlib.redirect_stdout(legacy_text):
    exec(compile(preparse(legacy_file.read_text()),str(legacy_file),'exec'),legacy_ns)
Lu, Lb=legacy_ns['U'],legacy_ns['B_sym']
legacy_off=max(abs(Lu[i,j]) for i in range(n) for j in range(n) if i!=j)
legacy_comm=max(abs(v) for v in (Lu*Lb-Lb*Lu).list())
check('legacy17.diagonal_not_exponential',legacy_off==0 and legacy_comm>QQ(1)/1000,{'off_diagonal_max':legacy_off,'commutator_with_claimed_generator':legacy_comm})
data['legacy17']={'off_diagonal_max':str(legacy_off),'commutator_with_claimed_generator':str(legacy_comm),'averaged_trace2':(((B+B.transpose())/2)**2).trace()}
(OUT/'independent_ch11_legacy_os17.txt').write_text(legacy_text.getvalue())

# A true W-superposition, in the normalized orthogonal frame.
pa=(identity_matrix(AA,n)+Ws)/2
ma=(identity_matrix(AA,n)-Ws)/2
vp=next(v for v in pa.columns() if v!=0); vp=vp/vp.norm()
vm=next(v for v in ma.columns() if v!=0); vm=vm/vm.norm()
psi=(vp+vm)/AA(2).sqrt()
check('measurement.W_preserves_sector_probabilities', (pa*psi).norm()**2==(ma*psi).norm()**2==(pa*Ws*psi).norm()**2==(ma*Ws*psi).norm()**2==QQ(1)/2)
rho=psi.column()*psi.row()
dephased=pa*rho*pa+ma*rho*ma
check('measurement.projectors_not_involution', (rho**2).trace()==1 and (dephased**2).trace()==QQ(1)/2 and (Ws*rho*Ws)!=dephased, {'pure_purity':(rho**2).trace(),'dephased_purity':(dephased**2).trace()})
check('measurement.W_linear', W.change_ring(QQbar)*(QQbar(I)*vector(QQbar,[1]+[0]*(n-1)))==QQbar(I)*(W.change_ring(QQbar)*vector(QQbar,[1]+[0]*(n-1))))
X=diagonal_matrix(AA,range(n))
check('uncertainty.finite_commutator',X*S!=S*X and (X*S-S*X).trace()==0,{'commutator_trace':(X*S-S*X).trace(),'position_eigenstate_variance':0})

# Gram positivity: valid for the symmetric operator; not for every real/stochastic matrix.
Ps=S/3
check('reflection.symmetric_even_powers',all(Ps**(2*k)==(Ps**k).transpose()*Ps**k for k in [1,2,3]))
C3=matrix(QQ,[[0,1,0],[0,0,1],[1,0,0]])
v3=vector(QQ,[1,-1,0])
check('reflection.general_claim_counterexample',all(sum(row)==1 for row in C3.rows()) and C3**2!=C3.transpose()*C3 and v3*(C3**2*v3)<0,{'P':matrix_rows(C3),'quadratic_form_P2':v3*(C3**2*v3)})

# Scalar spectral functions computed separately, with named initial conditions.
rec=[Id,B]
for k in range(2,9): rec.append(B*rec[-1]-2*rec[-2])
nb=[r.trace() for r in rec]
Q=PolynomialRing(QQ,'u'); u=Q.gen()
detpoly=(matrix(Q,B)*(-u)+identity_matrix(Q,n)*(1+2*u*u)).det()
PS=PowerSeriesRing(QQ,'u',default_prec=10)
dd=PS(detpoly)
logwalk=-(PS.gen()*dd.derivative()/dd)
logcounts=[logwalk[k] for k in range(1,9)]
comp=block_matrix(QQ,[[B,-2*Id],[Id,zero_matrix(QQ,n)]])
check('walks.recurrence',[nb[k] for k in [0,2,4,6]]==[15,20,38,144],nb)
check('walks.logdet_companion',[(comp**k).trace() for k in range(1,9)]==logcounts,logcounts)
check('walks.recurrence_not_logdet',logcounts!=nb[1:9],{'recurrence':nb[1:9],'minus_u_dlogdet':logcounts})
heat_B=[(-1)**k*(B**(2*k)).trace()/factorial(k) for k in range(5)]
heat_H=[(-1)**k*(H**(2*k)).trace()/factorial(k) for k in range(5)]
data['walks']={'recurrence':nb,'minus_u_dlogdet':logcounts,'heat_B2_taylor':heat_B,'heat_H2_taylor':heat_H,'detpoly':str(detpoly)}
check('heat.finite_coefficients_distinct',heat_B[1]!=20 and heat_H[1]!=20,{'B2':heat_B,'H2':heat_H})

# FCC vectors and complete matrix-valued symbol, retaining the fourth moment.
vecs=[]
for i,j in combinations(range(3),2):
    for si,sj in product([-1,1],repeat=2):
        v=[0]*3; v[i]=si; v[j]=sj; vecs.append(vector(QQ,v))
I3=identity_matrix(QQ,3)
frame=sum((v.column()*v.row()/2 for v in vecs),zero_matrix(QQ,3))
perps=[I3-v.column()*v.row()/2 for v in vecs]
check('fcc.tight_frame',frame==4*I3 and sum(perps,zero_matrix(QQ,3))==8*I3)
K0=sum(perps,zero_matrix(QQ,3))/12
check('fcc.vector_zero_mode_not_identity',K0==QQ(2)/3*I3, matrix_rows(K0))
PR=PolynomialRing(QQ,names=('kx','ky','kz')); kval=vector(PR,PR.gens())
Q2=sum((A.change_ring(PR)*(vector(PR,v).dot_product(kval))**2/2 for v,A in zip(vecs,perps)),zero_matrix(PR,3))/24
Q2x=matrix(QQ,3,3,[entry(1,0,0) for entry in Q2.list()])
check('fcc.vector_second_order',Q2x==diagonal_matrix(QQ,[QQ(1)/12,QQ(1)/8,QQ(1)/8]),matrix_rows(Q2x))
check('fcc.vector_longitudinal_not_killed',Q2x*vector(QQ,[1,0,0])!=0)
data['fcc']={'frame':matrix_rows(frame),'K0':matrix_rows(K0),'second_order_symbol':matrix_rows(Q2),'axis_second_order':matrix_rows(Q2x),'scalar_second_order':QQ(1)/6}
mp.mp.dps=80
disp=[]
for kmag in [mp.mpf('0.01'),mp.mpf('0.1')]:
    eps=sum(1-mp.cos(kmag*int(v[0])/mp.sqrt(2)) for v in vecs)/12
    long=sum((mp.mpf(int(v[0]))/mp.sqrt(2))**2*(1-mp.cos(kmag*int(v[0])/mp.sqrt(2))) for v in vecs)/12
    trans=sum((1-(mp.mpf(int(v[0]))/mp.sqrt(2))**2)*(1-mp.cos(kmag*int(v[0])/mp.sqrt(2))) for v in vecs)/12
    disp.append({'k':str(kmag),'scalar_ratio':str(eps/(kmag*kmag/6)),'legacy_long_ratio':str(long/(kmag*kmag/6)),'legacy_trans_ratio':str(trans/(kmag*kmag/3)),'legacy_trans_over_long':str(trans/long),'scalar_average_amplitude':str(1-eps)})
check('fcc.scalar_dispersion',abs(mp.mpf(disp[0]['scalar_ratio'])-1)<mp.mpf('0.00001'),disp)
check('fcc.legacy_vector_ratios',abs(mp.mpf(disp[0]['legacy_trans_over_long'])-1)<mp.mpf('1e-60'),disp)
check('fcc.average_not_unitary',mp.mpf(disp[1]['scalar_average_amplitude'])**2<1)
data['fcc']['dispersion']=disp
shell28=[(a,b,c) for a,b,c in product(range(-6,7),repeat=3) if a*a+b*b+c*c==28 and (a+b+c)%2==0]
check('fcc.radial_gap_and_local_neighbors',not shell28 and all(sum(v)%2==0 and v.dot_product(v)==2 for v in vecs),{'shell28_count':len(shell28),'nearest_neighbors_at_every_site':len(vecs)})
check('fcc.blocked_fraction_not_alpha',QQ(7)/144!=QQ(1)/137,{'blocked_fraction':QQ(7)/144,'alpha_backbone':QQ(1)/137,'ratio':QQ(7)*137/144})

# Reconstruct the cited conformal map over the exact quadratic field; roots from Sage's independent root system.
K=QuadraticField(5,'s'); s=K.gen(); phi=(1+s)/2; sig=K.hom([-s],K)
def rotation(g):
    return matrix(K,[[1,g,0,-1,g,0,0,0],[g,0,1,g,0,-1,0,0],[0,1,g,0,-1,g,0,0],[0,0,0,0,0,0,g*g,1/g]])
R=rotation(phi); Rb=R.apply_map(sig)
roots=[vector(QQ,list(r.to_vector())) for r in RootSystem(['E',8]).ambient_space().roots()]
check('fold.E8_roots',len(roots)==240 and len(set(tuple(r) for r in roots))==240 and all(r.dot_product(r)==2 for r in roots))
check('fold.conformal',R*R.transpose()==(5+s)*identity_matrix(K,4))
shells=Counter(); traces=Counter(); norms=Counter(); match=0
for r in roots:
    rr=vector(K,r); a=(R*rr).dot_product(R*rr); b=(Rb*rr).dot_product(Rb*rr)
    shells[str(a)]+=1; traces[str(a+b)]+=1; norms[str(a*b)]+=1
    match+=int(b==sig(a) and a*b==a.norm())
check('fold.galois_norm_240',match==240 and norms=={'16':240},{'shells':shells,'traces':traces,'norms':norms})
check('fold.invariant_not_unique',len(traces)==2 and set(traces)=={'8','12'},traces)
P4=R.transpose()*R/(5+s)
Pb=P4.apply_map(sig)
check('fold.normalized_complement',P4*P4==P4 and P4+Pb==identity_matrix(K,8) and P4*Pb==0)
normalized=[]
for r in roots:
    rk=vector(K,r); a=rk*(P4*rk); b=rk*(Pb*rk); normalized.append((a+b,a*b))
check('fold.normalized_trace_norm',all(t==2 and nm==QQ(4)/5 for t,nm in normalized),{'trace':2,'norm':QQ(4)/5})
scaling=[]
for a in [1,2,3]:
    r=vector(K,roots[0])*a; mom=(R*r).dot_product(R*r); scaling.append([a,mom.norm(),1/mom.norm(),1/mom.norm()**2])
check('fold.radial_scaling_not_flat',scaling[1][1]/scaling[0][1]==16 and scaling[1][3]/scaling[0][3]==QQ(1)/256,scaling)
data['fold']={'shells':shells,'traces':traces,'norms':norms,'normalized_trace':2,'normalized_norm':QQ(4)/5,'scaled_roots_a_norm_inverse_inverse_squared':scaling}

# Saved curvature evidence: independent statistics, schema and normalization checks.
raw=OUT/'raw_hecke'
cells=[json.loads(p.read_text()) for p in sorted(raw.glob('p*_q*.json'))]
rows=[]; normalization_fail=[]; empty_cells=[]
for cell in cells:
    p,q=int(cell['p']),int(cell['q']); A=matrix(QQ,cell['matrix']); degree=q+1
    if any(sum(row)!=degree for row in A.rows()):normalization_fail.append([p,q,sorted(set(sum(row) for row in A.rows()))])
    kap=[float(e[5]) for e in cell['edges']]
    if not kap:empty_cells.append([p,q])
    lam=sorted(cell['eigenvalues'],reverse=True)[1]
    rows.append((p,q,A.nrows(),sum(kap)/len(kap) if kap else 0.0,1-lam/degree))
def stats(rs):
    xx=[r[3] for r in rs]; yy=[r[4] for r in rs]; nn=len(rs)
    xm=sum(xx)/nn; ym=sum(yy)/nn
    rr=sum((a-xm)*(b-ym) for a,b in zip(xx,yy))/(sum((a-xm)**2 for a in xx)*sum((b-ym)**2 for b in yy))**0.5
    return {'count':nn,'pearson':rr}
groups={'all':rows,'exclude_empty':[r for r in rows if [r[0],r[1]] not in empty_cells],'exclude_q_equal_p':[r for r in rows if r[0]!=r[1]],'exclude_small_and_endpoint':[r for r in rows if r[0] not in [23,47] and r[0]!=r[1]],'p167':[r for r in rows if r[0]==167]}
statdata={key:stats(value) for key,value in groups.items()}
check('curvature.cached_correlation',statdata['all']['count']==281 and 0.89<statdata['all']['pearson']<0.92,statdata)
check('curvature.endpoint_normalization',len(normalization_fail)==8 and all(p==q for p,q,_ in normalization_fail),normalization_fail)
check('curvature.not_gap_identity',any(r[3]<0<r[4] for r in rows if r[0]==167 and r[1]==2),[r for r in rows if r[0]==167 and r[1]==2])
data['curvature']={'stats':statdata,'normalization_failures':normalization_fail,'empty_cells_assigned_zero_in_legacy_statistics':empty_cells,'vacuum_q2':[r for r in rows if r[0]==167 and r[1]==2]}
fresh=[]
gold_norm_rows=[]
for q in [2,3,5,7]:
    A=M.hecke_matrix(q).change_ring(QQ)
    gold_block=gold_basis.solve_right(A*gold_basis)
    gold_norm_rows.append([q,gold_block.det(),q*q-3*q+1,q*q-3*q+1+gold_block.det()])
    cell=next(c for c in cells if c['p']==167 and c['q']==q)
    check('curvature.fresh_matrix_q%d'%q, A==matrix(QQ,cell['matrix']))
    kap=[e[5] for e in cell['edges']]
    graph_edges=[(i,j) for i in range(n) for j in range(i+1,n) if A[i,j] or A[j,i]]
    exact_k=[]
    for edge in graph_edges:
        u0,v0=edge
        lp=MixedIntegerLinearProgram(maximization=True,solver='PPL')
        f=lp.new_variable(real=True,nonnegative=False)
        lp.set_objective(sum((A[u0,j]-A[v0,j])*f[j]/(q+1) for j in range(n)))
        lp.add_constraint(f[0]==0)
        for i,j in graph_edges:
            lp.add_constraint(f[i]-f[j]<=1);lp.add_constraint(f[j]-f[i]<=1)
        distance=lp.solve()
        values=lp.get_values(f)
        feasible=all(abs(values[i]-values[j])<=1 for i,j in graph_edges)
        exact_k.append((edge,1-distance,feasible))
    saved={(int(e[0]),int(e[1])):float(e[5]) for e in cell['edges']}
    check('curvature.exact_dual_q%d'%q,all(feas and abs(float(k)-saved[edge])<1e-10 for edge,k,feas in exact_k),{'edges':len(exact_k),'mean_exact':sum(k for _,k,_ in exact_k)/len(exact_k)})
    fresh.append({'q':q,'trace':A.trace(),'edges':len(kap),'mean_curvature':sum(kap)/len(kap),'exact_dual_mean':sum(k for _,k,_ in exact_k)/len(exact_k),'exact_curvatures':[[list(e),k] for e,k,_ in exact_k],'inertia':inertia(A.charpoly())})
data['curvature']['four_forces']=fresh
check('golden.four_force_norms',[row[1] for row in gold_norm_rows]==[-1,-1,1,5] and [row[3] for row in gold_norm_rows]==[-2,0,12,34],gold_norm_rows)
data['curvature']['golden_norm_constructed_R']=gold_norm_rows

# Boyle--Turok 2110.06258v2 equations 13, 16a, 16b, with n1=12.
anomaly=matrix(QQ,[[1,-2,2],[1,QQ(11)/2,-28],[1,3,-8]])
counts=anomaly.solve_right(vector(QQ,[-24,-744,-144]))
check('turok.anomaly_counts',list(counts)==[0,48,36],{'n0_nhalf_n0prime':list(counts),'n1':12,'residual':list(anomaly*counts-vector(QQ,[-24,-744,-144]))})

# Rational normalization and prescribed-radius identity.
uR=PolynomialRing(QQ,'g'); g=uR.gen()
check('gr.schwarzschild_by_definition',(1-g)-(1-1/(1/g))==0)
data['gravity_coupling']={'alpha_G':str(RealField(180)(phi)**(-214)*25/27),'spectral_index':str(QQ(27)/28)}

sourcepaths=[HERE/'chapter.md',HERE/'gr_derivation.md',HERE/'turok_convergence_synthesis.md',HERE/'sage/independent_chapter11_audit.sage']
sourcepaths += [HERE/'sage'/name for name in ['01_schrodinger_from_fcc_hopping.sage','02_maxwell_from_fcc_vector_hopping.sage','21_probability_spine_ward.sage','22_generalized_krein_hilbert_space.sage','23_ghost_decoupling_superselection.sage','24_spectral_action_seeley_dewitt.sage','32_ricci_scalar_is_mass_gap.sage','56_krein_involutions_verification.sage','71_fold_holography_rigorous.sage','23_raw_hecke_calculation.sage','31_vacuum_einstein_weyl_ricci.sage','113_amplitude_place_dictionary_consistency.sage']]
sourcepaths += [ROOT/'thesis_final/04_substrate/sage'/name for name in ['51_rotation_wick_flatten.sage','52_rotation_wick_verify.sage','53_dim0_galois_invariant_observable.sage']]
sourcepaths += [ROOT/'fresh_derivation/90_quantum_mechanics/17_os_axioms_from_flip_unitarity.sage']
manifest={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sourcepaths}
cachehash=hashlib.sha256()
for p in sorted(raw.glob('p*_q*.json')):cachehash.update(p.name.encode());cachehash.update(p.read_bytes())
payload={'generated_utc':datetime.now(timezone.utc).isoformat(),'sage_version':version(),'checks_confirmed':sum(r['confirmed'] for r in checks),'checks_total':len(checks),'checks':checks,'data':serial(data),'source_sha256':manifest,'raw_cache_sha256':cachehash.hexdigest(),'count_semantics':'Checks confirm identities or explicit counterexamples; this is not a count of chapter claims that pass.'}
target=OUT/'independent_chapter11_audit.json'
target.write_text(json.dumps(payload,indent=2)+'\n')
print('RESULT',payload['checks_confirmed'],payload['checks_total'],str(target),flush=True)
if not all(c['confirmed'] for c in checks):sys.exit(1)
