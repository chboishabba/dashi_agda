#!/usr/bin/env python3
"""Local publication negative controls; requires committed native binary.
No CI, no timing claims. Mock only publication failures, never proof replay.
"""
import argparse, hashlib, json, tempfile, shutil, errno
from pathlib import Path
from unittest.mock import patch
import paper9_gmp_proof_bundle as B

def refused(action):
    try: action()
    except (OSError,ValueError,KeyError): return
    raise AssertionError("expected refusal")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary",type=Path)
    a=ap.parse_args()
    checks=0
    with tempfile.TemporaryDirectory(prefix="paper9-bundle-controls-") as td:
        root=Path(td)/"bundles";root.mkdir()
        first=B.produce(a.binary,root,[0,16,64],"adaptive")
        key=first["bundle"];folder=root/key
        original={p.name:p.read_bytes() for p in folder.iterdir()}
        assert B.verify(folder)==first["manifest"];checks+=1
        second=B.produce(a.binary,root,[0,16,64],"adaptive")
        assert second["bundle"]==key and len(list(root.iterdir()))==1;checks+=1
        for member in ("receipt","trace","prefixes.json","manifest.json"):
            p=folder/member;p.write_bytes(original[member]+b"x")
            refused(lambda:B.verify(folder));p.write_bytes(original[member]);checks+=1
        wrong=root/("0"*64);shutil.copytree(folder,wrong)
        refused(lambda:B.verify(wrong));shutil.rmtree(wrong);checks+=1
        p=folder/"trace";external=root/"external";external.write_bytes(original["trace"])
        p.unlink();p.symlink_to(external)
        refused(lambda:B.verify(folder));p.unlink();p.write_bytes(original["trace"]);external.unlink();checks+=1
        # A self-consistent manifest with tampered proof is not proof authority.
        tampered=Path(td)/"tampered";shutil.copytree(folder,tampered)
        (tampered/"trace").write_bytes(b"bad trace")
        manifest=json.loads((tampered/"manifest.json").read_bytes())
        manifest["files"]["trace"]=B.digest(tampered/"trace")
        raw=B.canonical(manifest);(tampered/"manifest.json").write_bytes(raw)
        new=Path(td)/hashlib.sha256(raw).hexdigest();tampered.rename(new)
        B.verify(new,replay=False);refused(lambda:B.verify(new));checks+=1
        # Empty destination collision must preserve its existence/content.
        shutil.rmtree(folder);folder.mkdir()
        refused(lambda:B.produce(a.binary,root,[0,16,64],"adaptive"))
        assert folder.is_dir() and not list(folder.iterdir());checks+=1
        folder.rmdir()
        with patch.object(B,"publish_noreplace",side_effect=OSError(errno.EIO,"injected before rename")):
            refused(lambda:B.produce(a.binary,root,[0,16,64],"adaptive"))
        assert not list(root.iterdir());checks+=1
        real=B.sync_dir
        def after(path):
            if path==root: raise OSError(errno.EIO,"injected parent fsync")
            real(path)
        with patch.object(B,"sync_dir",side_effect=after):
            refused(lambda:B.produce(a.binary,root,[0,16,64],"adaptive"))
        assert B.verify(folder)==first["manifest"];checks+=1
        assert {p.name:p.read_bytes() for p in folder.iterdir()}==original;checks+=1
    print(json.dumps(dict(schema="paper9-bundle-failure-controls-v1",checks=checks,kernel_checked=False)),flush=True)
if __name__=="__main__": main()
