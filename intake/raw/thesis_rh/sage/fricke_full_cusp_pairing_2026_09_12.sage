"""Full cusp-space Fricke pairing at two small prime levels.

All weight-two newforms, both parities, actual inverse Petersson norms.
Raw coefficient identity a_(Pn)=a_P*a_n checked exactly in PARI.
No Lean build. This supplies data for a fixed, unfitted window experiment.
"""
from sage.all import *
from pathlib import Path
import json

source=Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source=source.with_suffix('')
out=source.parent/'_out/fricke_full_cusp_pairing_2026_09_12.json'
teeth=[2,3,4,5,7,8,9,11,13,16]
gp.eval('default(realprecision,40); default(parisize,300000000);')
data=[]
for level in [23,67]:
    gp.eval('mf=mfinit([%d,2],0); E=mfeigenbasis(mf);'%level)
    records=[]
    norbits=int(gp.eval('#E'))
    print('Level',level,'orbits',norbits,flush=True)
    for orbit in range(1,norbits+1):
        gp.eval('F=E[%d]; fpol=mfparams(F)[4]; co=mfcoefs(F,%d);'%(orbit,level*max(teeth)))
        degree=int(gp.eval('poldegree(fpol)'))
        eps=int(gp.eval('lift(co[%d])'%(level+1)))
        assert eps in [-1,1]
        for n in teeth:
            assert gp.eval('co[%d]==co[%d]*co[%d]'%(level*n+1,level+1,n+1)).strip()=='1'
        gp.eval('rts=polroots(fpol); fs=mfsymbol(mf,F); PM=mfpetersson(fs);')
        for emb in range(1,degree+1):
            coeff=[float(gp.eval('real(subst(lift(co[%d]),y,rts[%d]))'%(n+1,emb))) for n in teeth]
            norm=float(gp.eval('real(if(type(PM)=="t_MAT",PM[%d,%d],PM))'%(emb,emb)))*(level+1)
            assert norm>0
            records.append(dict(orbit=orbit,embedding=emb,coefficient_field=gp.eval('fpol').strip(),
                                brandt_fricke_sign=eps,raw_coefficients=coeff,
                                petersson_unnormalized=norm,
                                harmonic_weight=1/(4*float(pi)*norm)))
        print('  orbit',orbit,'degree',degree,'Brandt sign',eps,flush=True)
    expected=int(CuspForms(level,2).dimension())
    assert len(records)==expected
    data.append(dict(level=level,cusp_dimension=expected,
                     exact_ramified_multiplicativity_checked=True,forms=records))
    out.write_text(json.dumps(dict(teeth=teeth,levels=data,
        normalization='lambda(n)=a_n/sqrt(n), omega=1/(4*pi*Petersson norm)',
        status='numerical Petersson norms; exact finite ramified coefficient checks'),
        indent=2,default=lambda z: int(z) if isinstance(z,Integer) else float(z))+'\n')
    print('  full cusp dimension verified:',expected,flush=True)
print('Saved',out,flush=True)
