"""Regenerate exact W69 tube payloads using original pinned interval producer.
Use a 90s process timeout; atomic every-100-cell checkpoints permit resume.
"""
import argparse, hashlib, json
from pathlib import Path
from fractions import Fraction as Q
import check_engineered_gravity_w65_variation as f
import check_engineered_gravity_w63_fastflow as b
I=b.I
PIN={3:'7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5',4:'e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44'}


def enc(x):
    if isinstance(x,I):return {'i':[x.lo,x.hi]}
    if isinstance(x,Q):return {'q':str(x)}
    if isinstance(x,(list,tuple)):return [enc(y) for y in x]
    return x


def dec(x):
    if isinstance(x,dict):return I.raw(*x['i']) if 'i' in x else Q(x['q'])
    if isinstance(x,list):return [dec(y) for y in x]
    return x


def save(path,data):
    tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':')));tmp.replace(path)


def main():
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);p.add_argument('--mode',type=int,choices=(3,4),required=True);p.add_argument('--verify-existing',action='store_true');a=p.parse_args()
    for mod,want in ((b,'08b233a5321ce2832710059a7a927ade21081a14'),(f,'4aab6207754c760ae8b36055698c459544adb47e')):
        raw=Path(mod.__file__).read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==want
    mode=a.mode;root=a.root/f'mode{mode}';root.mkdir(parents=True,exist_ok=True);p=root/'partial.json';out=root/'tubes.json'
    def verify(path):
        raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==PIN[mode];data=json.loads(raw)
        assert data['mode']==mode and data['steps']==2400 and data['radius']=='0.001115' and len(data['rows'])==2400
        print('PASS exact retained W69 tubes',mode,PIN[mode],flush=True)
    if a.verify_existing:verify(out);return
    if out.exists():verify(out);return
    rows=[];resume=None
    if p.exists():
        data=json.loads(p.read_text());assert data['mode']==mode and data['steps']==2400 and data['radius']=='0.001115'
        rows=data['rows'];resume=dec(data['state']);assert len(rows)==resume[0]
    def observe(i,a,c,Y,C,w,ec):
        assert len(rows)==i;rows.append([[x.lo,x.hi] for x in [*Y,C,w,ec]])
    def checkpoint(state):
        if state[0]%100==0:save(p,dict(mode=mode,steps=2400,radius='0.001115',rows=rows,state=enc(state)))
    f.run(mode,2400,Q('.001115'),observe=observe,require_match=True,resume=resume,checkpoint=checkpoint)
    assert len(rows)==2400
    candidate=root/'candidate.json';save(candidate,dict(mode=mode,steps=2400,radius='0.001115',rows=rows));verify(candidate);candidate.replace(out)


if __name__=='__main__':main()
