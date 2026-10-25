"""Retain the eliminated H4 modes in mixed magnetic/coframe responses.

Uses the saved exact producer's numerical arrays. Complex128 results are
finite-action comparisons, not a physical anomaly or certified error bound.
"""
import hashlib
import json
from pathlib import Path
import time

import numpy as np

HERE=Path(__file__).resolve().parent


def relative(a,b):
    return float(np.linalg.norm(a-b)/max(np.linalg.norm(b),1e-100))


def inverse_source_jet(K,S,V,H,J):
    gb=-S@V@S;gh=-S@H@S
    gbh=S@V@S@H@S+S@H@S@V@S-S@J@S
    return gb,gh,gbh


def amputate(g,gb,gh,gbh):
    q=np.linalg.inv(g)
    return q@gb@q@gh@q+q@gh@q@gb@q-q@gbh@q


def main():
    started=time.monotonic()
    path=HERE/'h4_spinor_current_reduction_inputs.npz'
    prior=json.loads((HERE/'h4_spinor_current_reduction.json').read_text())
    assert hashlib.sha256(path.read_bytes()).hexdigest()==prior['numerical_archive_sha256']
    data=dict(np.load(path))
    for k,v in data.items():
        assert hashlib.sha256(v.tobytes()).hexdigest()==prior['numerical_array_sha256'][k]
    K,E,L,V=(data[k] for k in ('K','embedding','left_inverse','magnetic_12'))
    S=np.linalg.inv(K);kp=L@K@E;sp=np.linalg.inv(kp)
    SQ=S-E@sp@L
    gram=E.conj().T@E
    checks={'inverse_residual':relative(K@S,np.eye(len(K))),
            'left_inverse_residual':relative(L@E,np.eye(E.shape[1])),
            'free_reduction':relative(L@S@E,sp)}
    rows={};saved={}
    for name in ('Ricci','golden_load'):
        H,J=data[f'coframe_{name}'],data[f'mixed_F12_{name}']
        gb,gh,gbh=inverse_source_jet(K,S,V,H,J)
        full=amputate(L@S@E,L@gb@E,L@gh@E,L@gbh@E)
        direct=L@J@E
        eliminated=-L@V@SQ@H@E-L@H@SQ@V@E
        error=relative(full,direct+eliminated)
        assert error<1e-11
        # Eliminate chirality only after integrating the unselected site modes.
        ep,lp=E[:,:34],L[:34,:]
        full_chiral=amputate(lp@S@ep,lp@gb@ep,lp@gh@ep,lp@gbh@ep)
        vp,hp,jp=L@V@E,L@H@E,L@J@E
        pg_b,pg_h,pg_bh=inverse_source_jet(kp,sp,vp,hp,jp)
        naive_chiral=amputate(sp[:34,:34],pg_b[:34,:34],pg_h[:34,:34],pg_bh[:34,:34])
        rows[name]={'mixed_reduction_identity_relative_error':error,
                    'direct_mixed_kernel_norm':float(np.linalg.norm(direct)),
                    'eliminated_mode_contribution_norm':float(np.linalg.norm(eliminated)),
                    'complete_mixed_amputated_norm':float(np.linalg.norm(full)),
                    'naive_projection_relative_difference':relative(direct,full),
                    'chiral_projection_relative_difference':relative(naive_chiral,full_chiral)}
        for key,value in {'mixed_kernel':direct,'eliminated_mode_term':eliminated,
                          'mixed_effective_kernel':full,'mixed_chiral_kernel':full_chiral,
                          'naive_mixed_chiral_kernel':naive_chiral}.items():
            saved[f'{name}_{key}']=value
        print(name,rows[name],flush=True)
    assert max(checks.values())<1e-11
    out=HERE/'h4_eliminated_source_response.npz';np.savez_compressed(out,**saved)
    report={'scope':'mixed magnetic/coframe derivatives after exact block elimination, numerically evaluated on the complete H4 star',
        'formula':'Keff_bh=L K_bh E - L K_b S_Q K_h E - L K_h S_Q K_b E',
        'complement_inverse':'S_Q=K^-1-E*(L*K*E)^-1*L',
        'rows':rows,'base_checks':checks,'kernel_condition_number':float(np.linalg.cond(K)),
        'field_precision':'complex128 converted from exact Q(sqrt(5),i) inputs',
        'quantum_photon_loops_or_g2_evaluated':False,'all_checks_pass':True,
        'seconds':time.monotonic()-started,
        'input_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
        'output_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (HERE/'h4_eliminated_source_response.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
