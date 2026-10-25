"""Independent Chapter 4 checks, 2026-09-25. Run: sage -python root_checks.py."""
from sage.all import QQ, QuadraticField, matrix, vector, identity_matrix, RealField, pi, sinh
from itertools import combinations, product
from pathlib import Path
import numpy as np
import json, hashlib

out = {}
checks = []
def check(name, condition):
    value = bool(condition)
    checks.append({'name': name, 'passed': value})
    assert value, name

# Reconstruct doubled norm-two E8 roots independently from integer coordinates.
roots = []
for i,j in combinations(range(8),2):
    for a,b in product((-2,2), repeat=2):
        v=[0]*8; v[i]=a; v[j]=b; roots.append(v)
for v in product((-1,1),repeat=8):
    if sum(x<0 for x in v)%2 == 0: roots.append(list(v))
X2=np.array(roots,dtype=np.int64)
check('240_distinct_norm_two_roots',len(set(map(tuple,roots)))==240 and np.all(np.sum(X2*X2,axis=1)==8))
check('second_moment_60I',np.array_equal(X2.T@X2,240*np.eye(8,dtype=np.int64)))
M4=np.einsum('ai,aj,ak,al->ijkl',X2,X2,X2,X2)
check('all_4096_fourth_moment_entries', all(M4[i,j,k,l] == 192*((i==j)*(k==l)+(i==k)*(j==l)+(i==l)*(j==k)) for i,j,k,l in product(range(8),repeat=4)))
A=(X2@X2.T==4).astype(np.int64)
check('root_graph_degree_56',np.all(A.sum(axis=1)==56))
check('root_field_AX_equals_28X',np.array_equal(A@X2,28*X2))
check('all_adjacent_pairs_have_27_common_neighbors',np.all((A@A)[A==1]==27))
triangles=int(np.trace(A@A@A)//6)
check('60480_unordered_plaquettes',triangles==60480)
out['root_geometry']={'roots':240,'edges':int(A.sum()//2),'unordered_plaquettes':triangles,'second_moment':'60 I8','fourth_moment':'12 times three Kronecker pairings','AX':'28X'}

K=QuadraticField(5,'s5'); s5=K.gen(); phi=(1+s5)/2
R=matrix(K,[[1,phi,0,-1,phi,0,0,0],[phi,0,1,phi,0,-1,0,0],[0,1,phi,0,-1,phi,0,0],[0,0,0,0,0,0,phi**2,1/phi]])
X=matrix(QQ,roots)/2
Y=[R*vector(K,x) for x in X.rows()]
norms=[y.dot_product(y) for y in Y]
check('R_orthogonal_equal_norm_rows',R*R.transpose()==(5+s5)*identity_matrix(K,4))
check('two_120_root_shells',norms.count(K(4))==120 and norms.count(4*phi**2)==120)
check('240_distinct_projected_points',len(set(tuple(y) for y in Y))==240)
shells=np.array([0 if n==4 else 1 for n in norms]); cross=int(sum(A[i,j] for i,j in combinations(range(240),2) if shells[i]!=shells[j]))
check('2880_undirected_cross_shell_edges',cross==2880)
check('32_intra_and_24_cross_neighbors_each',all(sum(A[i,j] for j in range(240) if shells[j]==shells[i])==32 for i in range(240)))
P=R.transpose()*R/(5+s5)
check('normalized_projection_rank_four',P.rank()==4 and P*P==P)
# A nonzero kernel vector directly disproves global distance preservation.
v=R.right_kernel().basis()[0]
check('nonzero_vector_collapses_under_R',v!=0 and R*v==0)
# Global sign-only shell rule and same-shell rational-distance claims.
sign_counter=None; distance_counter=None
for i,x in enumerate(X.rows()):
    nz=[z for z in x if z]
    if len(nz)==2 and nz[0]==nz[1] and norms[i]==4:
        sign_counter={'root':list(map(str,x)),'norm':str(norms[i])}; break
for i,j in combinations(range(240),2):
    if shells[i]==shells[j]:
        d=Y[i]-Y[j]; d2=d.dot_product(d)
        if d2 not in QQ:
            distance_counter={'root_a':list(map(str,X.row(i))),'root_b':list(map(str,X.row(j))),'dot':str(X.row(i).dot_product(X.row(j))),'shell':int(shells[i]),'distance_squared':str(d2)}; break
check('counterexample_to_global_same_sign_shell_rule',sign_counter is not None)
check('counterexample_to_same_shell_rational_distance',distance_counter is not None)
out['projection']={'injective_on_240_roots':True,'kernel_vector':list(map(str,v)),'cross_shell_edges':cross,'same_sign_counterexample':sign_counter,'same_shell_distance_counterexample':distance_counter}

# The precise three-state chain specified by edge counts 6,5,5.
T=matrix(QQ,[[0,QQ(6)/11,QQ(5)/11],[QQ(6)/11,0,QQ(5)/11],[QQ(1)/2,QQ(1)/2,0]])
stationary=vector(QQ,[QQ(11)/32,QQ(11)/32,QQ(10)/32]); L=identity_matrix(QQ,3)-T
check('color_chain_stationary',stationary*T==stationary)
check('color_chain_gap_16_over_11',sorted(L.eigenvalues())==[0,QQ(16)/11,QQ(17)/11])
RF=RealField(200); p=vector(QQ,[QQ(1)/4,QQ(1)/4,QQ(1)/2]); dp=p*(T-identity_matrix(QQ,3))
logs=[(RF(p[i])/RF(stationary[i])).log() for i in range(3)]
D=sum(RF(p[i])*logs[i] for i in range(3)); diss=-sum(RF(dp[i])*logs[i] for i in range(3)); gap=QQ(16)/11
check('KL_rate_2gap_is_false_for_stated_chain',diss<2*RF(gap)*D)
check('KL_counterexample_sign_exact_integer_certificate',64**16 * 5**3 > 55**16 * 11**3)
out['entropy_counterexample']={'convention':'continuous-time p_dot = p(T-I)','p':list(map(str,p)),'stationary':list(map(str,stationary)),'D_exact':'(1/2)*log(64/55)','minus_D_prime_exact':'(3/11)*log(11/5)','exact_sign_certificate':'64^16 * 5^3 > 55^16 * 11^3','D':D.str(digits=45),'minus_D_prime':diss.str(digits=45),'2gap_D':(2*RF(gap)*D).str(digits=45),'rate_ratio':(diss/D).str(digits=45),'claimed_rate':str(2*gap),'consequence':'The claimed uniform exponential bound fails for all sufficiently small positive t.'}

# A strictly negative but summable margin does not imply shedding.
# kappa_bar(n)=-1/(n+2)^2, delta=1: product s_n from n=0..infty = 2*pi/sinh(pi)>0.
limit=2*RF(pi)/sinh(RF(pi))
check('negative_margin_product_limit_positive',0<limit<1)
out['negative_margin_control']={'margin':'-1/(n+2)^2','delta':1,'infinite_loop_share_product':'2*pi/sinh(pi)','value':limit.str(digits=45),'scope':'Counterexample to the asserted multiplicative inference; not a constructed Brandt-flow trajectory. A divergent accumulated contraction is needed; uniform negative margin gives geometric decay.'}
# Golden sector local factors: trace alone is not a GL2 Frobenius factor.
u=QQ['u'].gen(); golden=matrix(QQ,[[0,-1],[-1,-1]])
factor=(identity_matrix(QQ,2)-u*golden+2*u**2*identity_matrix(QQ,2)).det()
check('golden_local_factor_is_quartic',factor==1+u+3*u**2+2*u**3+4*u**4)
out['golden_factor']=str(factor)
# Preserve source and baseline identity for future reruns.
chapter=Path(__file__).resolve().parents[1]/'chapter.md'
out['chapter_sha256']=hashlib.sha256(chapter.read_bytes()).hexdigest()
out['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
out['checks']=checks; out['all_pass']=all(c['passed'] for c in checks)
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
print(json.dumps(out,indent=2))
