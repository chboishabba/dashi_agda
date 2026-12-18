#!/usr/bin/env python3
"""Exercise both representation identities at the real bundle boundary."""
import argparse
import hashlib
import os
import pathlib
import subprocess
import tempfile
import paper9_gmp_proof_bundle as B
from check_paper9_factorized_receipt import compact
from check_paper9_native_replay import fixture

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('binary',type=pathlib.Path);a=p.parse_args()
    binary=a.binary.resolve();d=10000;r,t,x,n,bits=fixture(d);f=compact(r)
    cert=dict(digits=str(d),cutoff=str(n),bits=str(bits),sha=hashlib.sha256(x.encode()).hexdigest())
    mode='gpu_ntt_device_forest_replay';depths=[0,16,d]
    with tempfile.TemporaryDirectory(prefix='p9-factorized-bundle-') as td:
        work=pathlib.Path(td);root=work/'bundles';root.mkdir()
        def stage(tag,body,trace=t):
            s=work/tag;s.mkdir();(s/'receipt').write_text(body);(s/'trace').write_bytes(trace)
            return (s,depths,mode,cert)
        ids={}
        for label,body in [('expanded',r),('factorized',f)]:
            for j,engine in enumerate((None,binary)):
                item=stage(label+str(j),body);old=os.environ.get('PAPER9_RECEIPT_FORMAT')
                try:
                    os.environ['PAPER9_RECEIPT_FORMAT']=label
                    B.require_candidate_format(item[0]/'receipt')
                    os.environ['PAPER9_RECEIPT_FORMAT']='factorized' if label=='expanded' else 'expanded'
                    try:B.require_candidate_format(item[0]/'receipt')
                    except ValueError:pass
                    else:raise ValueError('representation downgrade accepted')
                finally:
                    if old is None:os.environ.pop('PAPER9_RECEIPT_FORMAT',None)
                    else:os.environ['PAPER9_RECEIPT_FORMAT']=old
                result=B.seal(*item[:1],root,*item[1:],native_replay=engine)
                key=result['bundle']
                assert B.verify(root/key)==B.verify(root/key,native_replay=binary)==result['manifest']
                if label in ids:assert ids[label]==key
                ids[label]=key
        assert ids['expanded']!=ids['factorized']
        first,second=(root/ids[k] for k in ('expanded','factorized'))
        assert (first/'trace').read_bytes()==(second/'trace').read_bytes()
        assert (first/'prefixes.json').read_bytes()==(second/'prefixes.json').read_bytes()
        items=[stage('mixed0',r),stage('mixed1',f)]
        prepared,summary=B.prepare_many(items,binary,16*1024*1024)
        assert prepared[0]['bundle']==ids['expanded'] and prepared[1]['bundle']==ids['factorized']
        assert prepared[1]['replay_cache']['computed']==0 and prepared[1]['replay_cache']['reused']==n-1
        for item,row in zip(items,prepared):B.publish_prepared(item[0],root,row)
        before=set(root.iterdir());assert len(before)==2
        for i,body,trace in [(0,f,t[:-1]),(1,f+'prefix 1 1 1\n',t)]:
            items=[stage(f'bad-{i}-0',r),stage(f'bad-{i}-1',body,trace)]
            try:B.prepare_many(items,binary,16*1024*1024)
            except (ValueError,subprocess.CalledProcessError):pass
            else:raise ValueError('late malformed compact receipt accepted')
            assert set(root.iterdir())==before
        print('P9_FACTORIZED_PUBLICATION_PASS formats=2 engines=2 mixed_session=2 late_refusals=2',flush=True)
if __name__=='__main__':main()
