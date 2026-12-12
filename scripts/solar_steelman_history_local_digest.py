"""Trusted-local immutable artifact digest memo.

SHA256 is computed on first encounter and after any observable file identity
change. This is NOT a cryptographic proof against a malicious local writer.
A caller requiring an adversarial audit must rehash independently.
"""
import hashlib,json
from pathlib import Path

def stamp(path):
    z=path.stat()
    return [z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns]

def digest(path,cache=None):
    path=Path(path).resolve(strict=True);before=stamp(path)
    p=None
    if cache is not None:
        cache=Path(cache);cache.mkdir(parents=True,exist_ok=True)
        p=cache/(hashlib.sha256(str(path).encode()).hexdigest()+'.json')
        if p.exists():
            z=json.loads(p.read_text())
            if z.get('path')==str(path) and z.get('stat')==before:
                h=z.get('sha256','')
                if len(h)!=64 or any(c not in '0123456789abcdef' for c in h):
                    raise ValueError('invalid local digest memo')
                return h
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    if stamp(path)!=before:raise ValueError('artifact changed during hash')
    result=h.hexdigest()
    if p is not None:
        tmp=p.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(path=str(path),stat=before,sha256=result)))
        tmp.replace(p)
    return result

def fixture():
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as tmp:
        p=Path(tmp)/'trace';cache=Path(tmp)/'cache'
        p.write_bytes(b'a');a=digest(p,cache)
        assert a==digest(p,cache)==hashlib.sha256(b'a').hexdigest()
        p.write_bytes(b'bb')
        assert digest(p,cache)!=a
    print('PASS local immutable digest memo and changed-artifact control')
if __name__=='__main__':fixture()
