"""Exact finite normalization/counterexample checks; not an RH verification."""
from sage.all import *
from pathlib import Path
import json
checks=[]; data={}
def ck(name,test):
 checks.append({'name':name,'passed':bool(test)});assert test,name
p=167;bm=BrandtModule(p);B=matrix(QQ,bm.hecke_matrix(2));W=matrix(QQ,bm.hecke_matrix(p));H=B.nrows()
w=list(map(QQ,bm.monodromy_weights()));D=diagonal_matrix(w);G=D.inverse();I=identity_matrix(QQ,H)
ck('eichler_BD',B*D==D*B.T)
ck('correct_metric_GB',G*B==B.T*G)
ck('DB_is_not_symmetric',D*B!=(D*B).T)
ck('ward',B*vector(QQ,[1]*H)==3*vector(QQ,[1]*H))
ck('weighted_laplacian_Gram', (G*(3*I-B)).is_positive_semidefinite())
vals=B.charpoly().roots(AA);npos=sum(m for v,m in vals if v>0);nneg=sum(m for v,m in vals if v<0)
ck('sign_inertia',(npos,nneg)==(8,7))
ck('fricke_involution',W*W==I)
ck('distinct_fricke_signature',W.trace()==11 and ((I+W)/2).rank()==13 and ((I-W)/2).rank()==2)
ck('fricke_commutes',W*B==B*W)
ck('cusp_Ramanujan',all(abs(v)<=2*AA(2).sqrt() for v,m in vals if v!=3))
phi=(AA(5).sqrt()+1)/2;lam=phi-1
ck('golden_discriminant',lam**2-8==-(7+lam))
ck('golden_norm41',(7+lam)*(7-phi)==41)
# The full local pencil is shifted Laplacian, with distinct photon factors.
u=QQ(2)/7;L=3*I-B
ck('pencil_L_identity',I-u*B+2*u*u*I==u*L+(1-u)*(1-2*u)*I)
# Script70's exact rescaled duality, including pairs where Fricke acts.
ideals=bm.right_ideals();norms=[QQ(J.norm()) for J in ideals]
def gram(i,j):
 b=ideals[i].multiply_by_conjugate(ideals[j]).basis()
 return matrix(QQ,4,4,lambda k,l:(b[k]*b[l].conjugate()).reduced_trace()/2)/(norms[i]*norms[j])
perm=[next(j for j in range(H) if W[i,j]==1) for i in range(H)]
for i,j in [(0,11),(4,3),(7,8)]:
 A=gram(i,j);target=gram(perm[i],j);dual=QQ(p)/4*A.inverse()
 ck('dual_det_%d_%d'%(i,j),dual.det()==A.det()==QQ(p*p)/16)
 ck('unscaled_dual_not_isometric_%d_%d'%(i,j),A.inverse().det()!=target.det())
 ck('scaled_dual_isometry_%d_%d'%(i,j),QuadraticForm(ZZ,2*dual).is_globally_equivalent_to(QuadraticForm(ZZ,2*target)))
# Recompute the written simplified Eichler contract, independently of JSON receipts.
def hurwitz(N):
 ans=QQ(0)
 for a in range(1,N+1):
  for b in range(-a,a+1):
   if (b*b+N)%(4*a):continue
   c=(b*b+N)//(4*a)
   if a>c or ((abs(b)==a or a==c) and b<0):continue
   ans+=QQ(1)/2 if b==0 and a==c else QQ(1)/3 if b==a and a==c else 1
 return ans
def local(p,N):return QQ(p-1)/24 if N==0 else hurwitz(N)*(1-kronecker(-N,p))/2
for p,N,target in [(5,19,QQ(65)/3),(7,37,QQ(121)/3)]:
 bad=sum(local(p,4*N-s*s) for s in range(-isqrt(4*N),isqrt(4*N)+1))
 actual=matrix(QQ,BrandtModule(p).hecke_matrix(N)).trace()
 ck('conductor_counterexample_%d_%d'%(p,N),bad==target and actual==N+1 and bad!=actual)
 data['trace_%d_%d'%(p,N)]={'simplified':str(bad),'actual':str(actual)}
# A positive idempotent need not be positive under an independently specified reflection.
P=matrix(QQ,[[1,-1],[-1,1]])/2;theta=matrix(QQ,[[0,1],[1,0]])
ck('idempotent_not_reflection_positivity',P*P==P and (theta*P)[0,0]==-QQ(1)/2)
out={'checks':checks,'data':data,'all_pass':all(c['passed'] for c in checks)}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print('%d/%d passed'%(sum(c['passed'] for c in checks),len(checks)))
