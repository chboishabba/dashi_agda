"""W97 independent interval stress receiver on original W110/W111/W112 cut.
No W96 identity is forged; full owner and continuum admission remain separate.
"""
import argparse,json,hashlib
from pathlib import Path
import numpy as np
from check_engineered_gravity_w111_wall_join import acquire,sha,blob
import check_engineered_gravity_w97_source_stress_jet as W

PIN='775fd3d152a3822be7a86287115ab92a5f75d875d8e075cf471f547ff07bbaba'

def run(bulk,geometry,wall_join,wall,ch,ward,shear):
    assert sha(bulk)==PIN
    with np.load(bulk,allow_pickle=False) as f:d={k:f[k] for k in f.files}
    with np.load(geometry,allow_pickle=False) as f:g={k:f[k] for k in f.files}
    j=json.loads(wall_join.read_text());assert j['bulk_sha256']==str(g['bulk_sha256'])==PIN and np.array_equal(g['t'],d['t']) and not j['source_admission']
    cfg=json.loads(str(d['config']));Q=d['rotation'].T@np.diag([0.,1.,-1.])@d['rotation'];k=cfg['mode_k'];mu=float(shear()+1);assert mu==j['muS'];K=cfg['K'];nodes=cfg['nodes'];rows=[]
    from check_f8_nonzero_convolution import project
    iv=W.iv;scalar=W.scalar;arr=W.arr
    def dec(v):return np.array(v['real'])+1j*np.array(v['imag'])
    def upper(v):return max(max(abs(float(x.a)),abs(float(x.b))) for z in v.flat for x in (z.real,z.imag))
    def encloses(v):return all(x.a<=0<=x.b for z in v.flat for x in (z.real,z.imag))
    for H,sol in acquire(d,wall,ch):
        rh,rc=W.Radial(H.kh),W.Radial(H.kr);F=np.stack([x.F for x in sol.sol.interpolants]);Y=np.stack([x.y_old for x in sol.sol.interpolants])
        for i,t in enumerate(d['t']):
            r=j['rows'][i];assert float(t)==r['t'];vals=ward.assemble(H,t,k,muS=mu,Qrot=Q)
            for key,a in zip(('T','C','R'),vals):np.testing.assert_array_equal(a,dec(r[key]))
            P,Pd=W.bump_jet(float(t));tt=scalar(t)
            for side in ('left','right'):
                h,hd=W.spline_jet(d['clock'],H.h.c,t,side);b,bd=W.dense_jet(sol.sol.ts,F,Y,t,side);b=b.reshape(2,len(H.kr),3)[0]/10**8;bd=bd.reshape(2,len(H.kr),3)[0]/10**8
                def field(p):
                    r=float(np.linalg.norm(p));E=arr(project(Q,p))*scalar(ch.coefficient(np.array([r]))[0]);return E*rh.eval(h,r),E*rh.eval(hd,r),E*P,E*Pd
                T=arr(np.zeros((4,4)));D=T.copy()
                for p,q,weight in wall.triangles(k,K,K,nodes):
                    Hp,Hd,_,_=field(p);G,Gd,Pi,Pid=field(q);v,dv=W.stress(tt,Hp,Hd,G,Gd,Pi,Pid);T+=v*scalar(weight);D+=dv*scalar(weight)
                for p,q,weight in wall.triangles(k,K,2*K,nodes):
                    rr=float(np.linalg.norm(q))
                    if rr:
                        e=arr(wall.sectors(q/rr,Q));charge=rc.eval(b,rr)@e;cd=rc.eval(bd,rr)@e;_,_,Pi,Pid=field(p);wt=scalar(weight);T[1:,1:]+=Pi*(charge*wt);D[1:,1:]+=(Pi*cd+Pid*charge)*wt
                E=arr(np.zeros((4,4)));Ed=E.copy()
                if mu and 0<k<=K:
                    Hp,Hd,_,_=field(np.array([0.,0.,k]));E[1:,1:]-=Hp*scalar(mu);Ed[1:,1:]-=Hd*scalar(mu)
                kg,gg,cross=[g[key][i] for key in ('extrinsic','intrinsic_connection','matter_cross')]
                full=W.compatibility(tt,k,T+E,D+Ed,dec(r['C']),dec(r['R']),kg,gg,cross)
                ne=W.compatibility(tt,k,T,D,dec(r['C_nonelastic']),dec(r['R_nonelastic']),kg,gg,cross)
                el=W.compatibility(tt,k,E,Ed,dec(r['C_elastic']),dec(r['R_elastic']),np.zeros((4,4)),np.zeros((4,4,4)),np.zeros(4))
                # Rounded addition seam is independent of the exact interval T reconstruction.
                Cseam=W.complex_arr(dec(r['C']))-W.complex_arr(dec(r['C_nonelastic']))-W.complex_arr(dec(r['C_elastic']))
                Rseam=W.complex_arr(dec(r['R']))-W.complex_arr(dec(r['R_nonelastic']))-W.complex_arr(dec(r['R_elastic']))
                seam=(-np.diag([iv.mpf(1),tt,tt,tt])@Rseam,Cseam)
                assert all(encloses(a-b-c-s) for a,b,c,s in zip(full,ne,el,seam))
                enc=lambda p:{'ward':W.enc_complex(p[0]),'israel':W.enc_complex(p[1]),'ward_max':upper(p[0]),'israel_max':upper(p[1])}
                rows.append(dict(t=float(t),side=side,full=enc(full),nonelastic=enc(ne),elastic=enc(el),sum_rounding=enc(seam)))
                print('actual independent interval wall',i,side,'nonelastic',upper(ne[0]),upper(ne[1]),'elastic',upper(el[0]),upper(el[1]),flush=True)
    return dict(bulk_sha256=PIN,geometry_sha256=sha(geometry),wall_join_sha256=sha(wall_join),rows=rows,source_admission=False,physical_admission=False,scope='W97 finite represented stress and independent original wall geometry with fixed rounded quadrature; no W96 full owner identity or native/continuum bound')

def main():
    p=argparse.ArgumentParser();p.add_argument('--bulk',type=Path,required=True);p.add_argument('--geometry',type=Path,required=True);p.add_argument('--wall-join',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    import check_f8_original_retarded_all_sector as owner
    import check_f8_full_band_wall_controller as wall
    import check_f8_characteristic_history as ch
    import check_f8_full_band_ward_attachment as ward
    from check_f8_material_clock_controller import source_shear_bound
    assert blob(owner.__file__)=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins();assert blob(W.__file__)=='e2d779d32039b024f8f4076bbd77fbe2ef788581'
    out=run(a.bulk,a.geometry,a.wall_join,wall,ch,ward,source_shear_bound);a.output.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
