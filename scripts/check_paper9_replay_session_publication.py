#!/usr/bin/env python3
"""Exercise the actual private-stage/immutable-publication boundary."""
import argparse
import hashlib
import pathlib
import subprocess
import tempfile
from check_paper9_native_replay import fixture
import paper9_gmp_proof_bundle as B

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('binary',type=pathlib.Path);a=p.parse_args()
    binary=a.binary.resolve();budget=16*1024*1024;d=10000
    r,t,x,n,bits=fixture(d)
    cert=dict(digits=str(d),cutoff=str(n),bits=str(bits),sha=hashlib.sha256(x.encode()).hexdigest())
    with tempfile.TemporaryDirectory(prefix='p9-session-seal-') as td:
        work=pathlib.Path(td);root=work/'bundles';root.mkdir()
        mode='gpu_ntt_device_forest_replay'
        def stage(tag,receipt=r,trace=t,identity=None):
            s=work/tag;s.mkdir();(s/'receipt').write_text(receipt);(s/'trace').write_bytes(trace)
            return (s,[0,16,d],mode,cert if identity is None else identity)
        keys=[]
        for tag,engine,allowance in (('python',None,None),('native-cold',binary,0),('native-warm',binary,budget)):
            items=[stage(tag+'-0'),stage(tag+'-1')]
            prepared,summary=B.prepare_many(items,engine,allowance)
            if allowance==budget:
                assert prepared[1]['replay_cache']['computed']==0 and prepared[1]['replay_cache']['reused']==n-1
                assert summary['cache_bytes']==budget
            if allowance==0: assert all(row['replay_cache']['reused']==0 for row in prepared)
            for item,row in zip(items,prepared):
                published=B.publish_prepared(item[0],root,row);keys.append(published['bundle'])
                assert B.verify(root/published['bundle'])==published['manifest']
        assert len(set(keys))==1 and len(list(root.iterdir()))==1
        before=set(root.iterdir())
        for i,(rr,tt,cc) in enumerate(((r,t[:-1],cert),(r,t+b'x',cert),(r.replace('floor '+x,'floor '+str(int(x)+1)),t,cert),(r,t,dict(cert,sha='0'*64)))):
            items=[stage(f'bad-{i}-0'),stage(f'bad-{i}-1',rr,tt,cc)]
            try:
                prepared,_=B.prepare_many(items,binary,budget)
            except (ValueError,subprocess.CalledProcessError):pass
            else:
                raise ValueError('late invalid occurrence admitted')
            assert set(root.iterdir())==before
        item=stage('mutated');prepared,_=B.prepare_many([item],binary,budget)
        (item[0]/'trace').write_bytes(t+b'x')
        try:B.publish_prepared(item[0],root,prepared[0])
        except ValueError:pass
        else:raise ValueError('changed prepared bytes admitted')
        assert set(root.iterdir())==before
        print('RETAINED_REPLAY_PUBLICATION_PASS engines=3 occurrences=6 late_refusals=4 post_prepare_refusals=1 bundle='+keys[0],flush=True)
if __name__=='__main__':main()
