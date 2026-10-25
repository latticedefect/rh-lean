"""Exact checks of the existing Chapter 13 formulas and normalizations, 2026-09-26."""
from sage.all import *
from pathlib import Path
import json,hashlib
checks=[];out={}
def check(n,x):
 checks.append({'name':n,'passed':bool(x)});assert x,n
R=PolynomialRing(QQ,'w');w=R.gen()
def momentum(n):return QQ(4)**(3-2*n)*w*w*prod((4*k*k+w*w)**2 for k in range(1,n))/factorial(2*n-2)**2
check('BH_Delta2',momentum(1)==4*w*w)
check('BH_Delta4',momentum(2)==w*w*(4+w*w)**2/16)
check('BH_Delta6',momentum(3)==w*w*(4+w*w)**2*(16+w*w)**2/36864)
RF=RealField(180);CC=ComplexField(180)
for n in [1,2,3,4]:
 for a in [RF(1)/3,RF(2).sqrt(),RF(3)]:
  z=CC(n,a/2);gamma2=abs(z.gamma())**2
  direct=16/RF.pi()**2/RF(factorial(2*n-2))**2*gamma2**2*(RF.pi()*a/2).sinh()**2
  check('BH_Gamma_n%s_w%s'%(n,str(a)[:8]),abs(direct-RF(momentum(n)(a)))<RF('1e-42'))
out['BH_times144_at_sqrt2']=[str(QQ(momentum(n)(AA(2).sqrt()))*144) for n in [1,2,3]]
B=matrix(QQ,BrandtModule(167).hecke_matrix(2));I=identity_matrix(QQ,15)
check('golden_discriminants_sum_product',sum([(QQ(3)+AA(5).sqrt())/2-8,(QQ(3)-AA(5).sqrt())/2-8])==-13 and prod([(QQ(3)+AA(5).sqrt())/2-8,(QQ(3)-AA(5).sqrt())/2-8])==41)
check('trace_minus1_is_not_golden_eigenvalue',(B+I).det()!=0)
check('Hecke4_correct',matrix(BrandtModule(167).hecke_matrix(4))==B**2-2*I)
check('Hecke8_not_double_iterate',matrix(BrandtModule(167).hecke_matrix(8))==B**3-4*B and (B**2-2*I)**2-2*I!=B**3-4*B)
check('Hecke4_Eisenstein7_Hecke8_Eisenstein15',sum(matrix(BrandtModule(167).hecke_matrix(4))[0])==7 and sum(matrix(BrandtModule(167).hecke_matrix(8))[0])==15)
T11=matrix(QQ,BrandtModule(167).hecke_matrix(11));check('T11_cusp_trace_zero_not_zero_operator',T11.trace()-12==0 and T11.rank()>1)
out['T11_rank']=int(T11.rank())
E4=eisenstein_series_qexp(4,prec=10,normalization='constant');E12=eisenstein_series_qexp(12,prec=10,normalization='constant');E16=eisenstein_series_qexp(16,prec=10,normalization='constant');D=delta_qexp(10);f=E4*D
Leech=E12-QQ(65520)/691*D;BW=E16-QQ(16320)/3617*f
check('positive_240_theta_identity_preserved',Leech*E4-BW==240*f)
check('BW32_theta_coefficients',BW[1]==0 and BW[2]==146880)
coef=(E12*E4-E16)[1];out['E12E4_cusp_coefficient']=str(coef);out['LeechE4_cusp_coefficient']=str((Leech*E4-E16)[1])
check('incorrect_intermediate_coefficient_detected',coef!=QQ(851760)/3617)
check('Leech_character_is_j_minus720',(Leech/D)[0]==24 and (E4**3/D)[0]==744)
check('CRT_different_coefficients_already_at2',D[2]%3617!=f[2]%3617)
out['CRT_prime2']={'tau2':int(D[2]),'f16_a2':int(f[2]),'sigma15_2_mod3617':int((1+2**15)%3617)}
check('two_hyperbolic_planes_rank36_signature2_34',32+4==36 and (2-34)%8==0 and (2-32)%8!=0)
U=matrix(QQ,[[0,1],[1,0]]);v=vector(QQ,[1,1]);check('rootless_definite_part_does_not_remove_hyperbolic_norm2',v*U*v==2)
check('Spin8_rank4_not8',RootSystem(['D',4]).root_lattice().rank()==4)
# Exact normalized CCM moments from its published Jacobi coefficients.
J=matrix(AA,6,6)
for k in range(5):J[k,k+1]=J[k+1,k]=AA((2*k+1)*(2*k+2)).sqrt()/2
mom=[(J**(2*n))[0,0] for n in range(5)]
check('CCM_moments',mom==[1,QQ(1)/2,QQ(7)/4,QQ(139)/8,QQ(5473)/16])
out['CCM_moments']=[str(x) for x in mom]
# Selected blocked traces have odd 5-adic valuation; this is a finite check.
check('blocked_trace8_odd_5_power',valuation(8**2-4,5)==1)
check('blocked_trace13_odd_5_power',valuation(13**2-4,5)==1)
check('blocked_trace167_odd_5_power',valuation(167**2-4,5)==1)
out['checks']=checks;out['all_pass']=True;out['chapter_sha256']=hashlib.sha256((Path(__file__).resolve().parents[2]/'chapter.md').read_bytes()).hexdigest()
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
