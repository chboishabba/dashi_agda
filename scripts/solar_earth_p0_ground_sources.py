"""Acquisition/audit for original BEAR SMAP and IMAGE monthly archive.
Run locally, never overwrite raw input. Provider format inspected before
any physical parsing. No generated conductivity/field substitute.
"""
import argparse,bz2,gzip,hashlib,json,tarfile,urllib.request
from pathlib import Path

SOURCES={
 "bear_smap":"https://mt.research.ltu.se/MT/BEAR/1998/BEAR%203D.mod.json",
 "image_201712":"https://space.fmi.fi/image/www/data_download_month.php?month=201712&stations=TRO_BJN_DIK_JAN&sample_rate=10",
}
NAMES={"bear_smap":"BEAR_3D.mod.json.bz2","image_201712":"IMAGE_201712_TRO_BJN_DIK_JAN.tar"}
MAX_BYTES=512*1024*1024

def acquire(key,root):
    root.mkdir(parents=True,exist_ok=True);path=root/NAMES[key]
    if path.exists():raise FileExistsError(path)
    tmp=path.with_suffix(path.suffix+".partial")
    if tmp.exists():raise FileExistsError(tmp)
    with urllib.request.urlopen(SOURCES[key],timeout=45) as response,tmp.open("xb") as out:
        total=0
        while True:
            data=response.read(1<<20)
            if not data:break
            total+=len(data)
            if total>MAX_BYTES:raise ValueError("source size limit")
            out.write(data)
    if not total:raise ValueError("empty source")
    # Validate actual product before renaming; no fabricated model.
    info=audit(key,tmp);tmp.replace(path)
    return dict(info,file=str(path),source_url=SOURCES[key])

def describe(x,depth=0):
    if depth>=3:return type(x).__name__
    if isinstance(x,dict):return {str(k):describe(v,depth+1) for k,v in x.items()}
    if isinstance(x,list):return dict(length=len(x),first=describe(x[0],depth+1) if x else None)
    return x if isinstance(x,(str,int,float,bool)) or x is None else type(x).__name__

def audit(key,path):
    digest=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):digest.update(block)
    result=dict(source=key,sha256=digest.hexdigest(),bytes=path.stat().st_size,physical_admission=False)
    if key=="bear_smap":
        # EPOS documents missing bz2 filename suffix. Inspect magic.
        with path.open("rb") as f:magic=f.read(3)
        with (bz2.open(path,"rb") if magic==b"BZh" else path.open("rb")) as f:
            raw=f.read(MAX_BYTES+1)
        if len(raw)>MAX_BYTES:raise ValueError("decompressed source size")
        obj=json.loads(raw)
        result.update(format="JSON",compression="bzip2" if magic==b"BZh" else "none",
                      schema=describe(obj),decoded_sha256=hashlib.sha256(raw).hexdigest(),
                      conductivity_units_verified=False,physical_grid_parsed=False)
    else:
        selected=[]
        with tarfile.open(path,"r:*") as archive:
            for member in archive:
                if not member.isfile() or "20171218" not in member.name:continue
                f=archive.extractfile(member)
                if f is None:raise ValueError("missing daily member")
                if member.size>MAX_BYTES:raise ValueError("member size")
                raw=f.read();h=hashlib.sha256(raw).hexdigest()
                if raw[:2]==b"\x1f\x8b":
                    import io
                    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as gz:raw=gz.read(MAX_BYTES+1)
                if len(raw)>MAX_BYTES:raise ValueError("decoded member size")
                lines=raw.decode("ascii").splitlines()
                selected.append(dict(name=member.name,raw_sha256=h,decoded_sha256=hashlib.sha256(raw).hexdigest(),
                                     lines=len(lines),header=lines[:25]))
        if not selected:raise ValueError("no 2017-12-18 daily members; inspect provider names")
        result.update(format="TAR daily IAGA candidate",event_members=selected,
                      observed_cadence_verified=False,component_and_fill_validation=False)
    return result

def main():
    p=argparse.ArgumentParser();p.add_argument("source",choices=SOURCES);p.add_argument("--root",type=Path,required=True)
    p.add_argument("--audit-existing",type=Path);p.add_argument("--receipt",type=Path,required=True);a=p.parse_args()
    z=audit(a.source,a.audit_existing) if a.audit_existing else acquire(a.source,a.root)
    tmp=a.receipt.with_suffix(".tmp");tmp.write_text(json.dumps(z,indent=2,allow_nan=False)+"\n");tmp.replace(a.receipt)
if __name__=="__main__":main()
