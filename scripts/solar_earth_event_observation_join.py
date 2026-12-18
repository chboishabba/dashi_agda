"""Natural-event observation ingress for the existing 2017 radar replay.
No interpolation, physical flux inversion, source fitting or intervention.
Original archive bytes stay local. Common clock is NOT common boundary.
"""
import argparse,hashlib,json,math,time,os
from pathlib import Path
from datetime import datetime,timedelta,timezone
from urllib.request import urlopen
from bisect import bisect_left
from fractions import Fraction as F

UTC=timezone.utc
START=datetime(2017,12,18,3,15,tzinfo=UTC)
STOP=datetime(2017,12,18,5,30,tzinfo=UTC)
CONTEXT=(datetime(2017,12,18,2,30,tzinfo=UTC),datetime(2017,12,18,6,tzinfo=UTC))
OMNI='https://cdaweb.gsfc.nasa.gov/pub/data/omni/high_res_omni/monthly_1min/omni_min201712.asc'
IMAGE='https://space.fmi.fi/image/www/data_download.php?starttime=2017121802&length=240&format=text&sample_rate=10&stations=LYR_HOR_BJN_SOR'
RADAR_SHA='d62180251bf74884910831c522ada43d9bec084d3f9ca6323f67c575ee05708d'
# NASA HRO section 4b, unmodified 46-word 1-minute format.
WIDTH=[4]*2+[3]*4+[4]*3+[7]*2+[6,7]+[8]*8+[8]*4+[7,9,6,7,7,6]+[8]*6+[6]*7+[7,5]
FIELDS={5:('imf_spacecraft','99'),6:('plasma_spacecraft','99'),7:('imf_points','999'),8:('plasma_points','999'),9:('percent_interpolated','999'),10:('timeshift_s','999999'),11:('rms_timeshift_s','999999'),12:('rms_phase_front_normal','99.99'),13:('dbot1_s','999999'),14:('Bmag_nT','9999.99'),15:('Bx_GSE_nT','9999.99'),16:('By_GSE_nT','9999.99'),17:('Bz_GSE_nT','9999.99'),18:('By_GSM_nT','9999.99'),19:('Bz_GSM_nT','9999.99'),20:('rms_Bmag_nT','9999.99'),21:('rms_Bvector_nT','9999.99'),22:('speed_km_s','99999.9'),23:('Vx_GSE_km_s','99999.9'),24:('Vy_GSE_km_s','99999.9'),25:('Vz_GSE_km_s','99999.9'),26:('proton_density_cm3','999.99'),27:('temperature_K','9999999'),28:('pressure_nPa','99.99')}
def digest(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()
# NASA SPASE metadata lists the same HRO v1 monthly product at SPDF.
# Alternate delivery path, not independent observational evidence.
OMNI_SPDF='https://spdf.gsfc.nasa.gov/pub/data/omni/high_res_omni/monthly_1min/omni_min201712.asc'
ARCHIVES={'omni':('omni_min201712.asc',(OMNI,OMNI_SPDF)),
          'image':('image_20171218.txt',(IMAGE,))}

def acquire(root, archive=None):
    """Acquire each original archive independently. Keep completed
    bytes and selected URL provenance; no inferred identical content
    across different mirrors or revisions. Per-operation 15s timeout;
    invoke each archive under the existing external 90s stage budget.
    """
    root=Path(root);root.mkdir(parents=True,exist_ok=True)
    if archive is not None and archive not in ARCHIVES:raise ValueError('archive name')
    for key,(name,urls) in ARCHIVES.items():
        if archive is not None and archive!=key:continue
        p=root/name;meta=root/(name+'.source.json')
        parse=parse_omni if key=='omni' else parse_image
        if p.exists():
            parse(p);h=digest(p)
            if meta.exists():archive_source(root,name)
            print('archive exists',name,h,flush=True);continue
        tmp=p.with_suffix(p.suffix+'.partial')
        errors=[]
        for url in urls:
            try:
                with urlopen(url,timeout=15) as r,tmp.open('wb') as f:
                    if 'text/html' in r.headers.get('Content-Type','').lower():
                        raise ValueError('HTML instead of archive')
                    total=int(r.headers.get('Content-Length') or 0);n=0;t=time.monotonic()
                    for chunk in iter(lambda:r.read(65536),b''):
                        f.write(chunk);n+=len(chunk);rate=n/max(time.monotonic()-t,.001)
                        print(name,n,total or 'unknown',round(rate),'B/s ETA',
                              round((total-n)/rate,1) if total and n<=total else 'unknown',flush=True)
                    if total and n!=total:raise ValueError('short archive')
                if not n:raise ValueError('empty archive')
                parse(tmp);h=digest(tmp)
                mt=meta.with_suffix('.json.partial')
                mt.write_text(json.dumps(dict(product=key,url=url,sha256=h,bytes=n),
                                         indent=2)+'\n')
                os.replace(tmp,p);os.replace(mt,meta)
                print('acquired',name,h,flush=True);break
            except (OSError,ValueError) as exc:
                # Once data is published, do not overwrite it while
                # retrying a failed metadata publication.
                if p.exists():raise
                errors.append(dict(url=url,error=str(exc)))
                print('archive refused',name,url,str(exc),flush=True)
        else:raise RuntimeError('archive acquisition failed '+json.dumps(errors))

def archive_source(root,name):
    """Old locally acquired files can be parsed but not retrospectively
    assigned an acquisition URL. Byte identity is always retained."""
    p=Path(root)/name;h=digest(p);meta=p.with_name(p.name+'.source.json')
    if not meta.exists():return dict(sha256=h,url=None,scope='local provenance unknown')
    z=json.loads(meta.read_text())
    if z['sha256']!=h or z['bytes']!=p.stat().st_size:raise ValueError('archive provenance mismatch')
    return z

def parse_omni(path):
    assert len(WIDTH)==46
    out={}
    with Path(path).open() as f:
        for lineno,line in enumerate(f,1):
            if not line.strip():continue
            line=line.rstrip('\r\n')
            if len(line)!=sum(WIDTH):raise ValueError('OMNI width at '+str(lineno))
            col=[];i=0
            for w in WIDTH:col.append(line[i:i+w].strip());i+=w
            y,d,h,m=map(int,col[:4])
            if not 1<=d<=366 or not 0<=h<24 or not 0<=m<60:raise ValueError('OMNI date')
            t=datetime(y,1,1,tzinfo=UTC)+timedelta(days=d-1,hours=h,minutes=m)
            if t.year!=y:raise ValueError('OMNI year rollover')
            if not CONTEXT[0]<=t<CONTEXT[1]:continue
            if t in out:raise ValueError('duplicate OMNI minute')
            rec={}
            for k,(name,fill) in FIELDS.items():
                x=F(col[k-1]);rec[name]=None if x==F(fill) else str(x)
            out[t]=rec
    if not out:raise ValueError('no context OMNI records')
    return out
def parse_image(path):
    # The archive may be delivered as a line table or as flattened text.
    # The separator and fixed record width, not line wrapping, delimit it.
    tokens=Path(path).read_text().split()
    separators=[i for i,x in enumerate(tokens) if set(x)=={'-'}]
    if len(separators)!=1:raise ValueError('IMAGE separator')
    cut=separators[0];header=tokens[:cut];data=tokens[cut+1:]
    if header[:6]!=['YYYY','MM','DD','HH','MM','SS'] or len(header[6:])%6:raise ValueError('IMAGE header')
    fields=list(zip(header[6::2],header[7::2]))
    stations=[fields[i][0] for i in range(0,len(fields),3)]
    if not stations or len(set(stations))!=len(stations) or fields!=[(s,k) for s in stations for k in 'XYZ']:raise ValueError('IMAGE component order')
    if set(stations)!={'LYR','HOR','BJN','SOR'}:raise ValueError('IMAGE station set')
    width=6+len(fields)
    if len(data)%width:raise ValueError('IMAGE width')
    out={};seen=set()
    for i in range(0,len(data),width):
        v=data[i:i+width];t=datetime(*map(int,v[:6]),tzinfo=UTC)
        if t.second%10 or t in seen:raise ValueError('IMAGE cadence or duplicate')
        seen.add(t);vals=[F(x) for x in v[6:]]
        if not CONTEXT[0]<=t<CONTEXT[1]:continue
        out[t]={s:{k:None if x==F('99999.9') else str(x) for (ss,k),x in zip(fields,vals) if ss==s} for s in stations}
    if not out:raise ValueError('no context IMAGE records')
    return out
def grid(a,b,step):
    return [a+timedelta(seconds=i) for i in range(0,int((b-a).total_seconds()),step)]
def coverage(records,step,fields):
    times=grid(START,STOP,step)
    return dict(expected=len(times),present=sum(t in records for t in times),
                complete=sum(t in records and fields(records[t]) for t in times),
                missing=[t.isoformat() for t in times if t not in records])
def radar_intervals(path):
    import h5py,numpy as np
    if digest(path)!=RADAR_SHA:raise ValueError('original radar digest')
    with h5py.File(path) as f:a=f['Data/Table Layout'][:]
    k=(a['ut1_unix']<CONTEXT[1].timestamp())&(a['ut2_unix']>CONTEXT[0].timestamp())&(a['gfit']==0)&(a['ne']>0)&(a['dne']/a['ne']<.5)&(a['chisq']<10)&(a['ti']>50)&((a['gdalt']>=95)|(a['ne']<1e12))&(a['gdalt']>=80)&(a['gdalt']<200)
    a=a[k];assert len(a)==3087 and len(np.unique(a['recno']))==208
    out=[]
    for i in np.unique(a['recno']):
        z=a[a['recno']==i]
        assert np.all(z['ut1_unix']==z['ut1_unix'][0]) and np.all(z['ut2_unix']==z['ut2_unix'][0])
        t,u=[datetime.fromtimestamp(float(z[k][0]),UTC) for k in ('ut1_unix','ut2_unix')]
        if t<u and t<STOP and u>START:out.append((int(i),t,u,len(z)))
    return out
def overlap(a,b,t,h):
    return max(0.,(min(b,t+timedelta(seconds=h))-max(a,t)).total_seconds())
def links(a,b,records,step):
    # OMNI start-of-average bins only; no second bow-shock shift.
    # Ground timestamps are point samples, handled separately below.
    return [{'utc':t.isoformat(),'overlap_s':overlap(a,b,t,step)} for t in sorted(records) if overlap(a,b,t,step)>0]
def descriptive_history(records, start, stop, step, keys, read):
    """Descriptive synchronous historical observations only.
    Retain signed sample increments, complete-case covariance and
    lag-one sign transitions. No interpolation, extrapolation, wave
    detection, transport direction, source power or receiver policy.
    Increment signs are NOT favourable material states. Missing
    intervals may contain arbitrary behaviour; bounds are on counts
    of sampled transitions, not continuous time or future probability.
    """
    keys=tuple(keys)
    if not keys or len(set(keys))!=len(keys) or step<=0 or stop<=start:
        raise ValueError('observation chart')
    times=grid(start,stop,step)
    if len(times)<3:raise ValueError('short observation chart')
    vals=[]
    for t in times:
        v=None if t not in records else [read(records[t],k) for k in keys]
        vals.append(None if v is None or any(x is None for x in v) else tuple(F(x) for x in v))
    increments=[None if a is None or b is None else tuple(y-x for x,y in zip(a,b))
                for a,b in zip(vals,vals[1:])]
    complete=[v for v in increments if v is not None]
    n=len(complete);d=len(keys)
    mean=[sum((v[i] for v in complete),F(0))/n for i in range(d)] if n else None
    C=[[sum(((v[i]-mean[i])*(v[j]-mean[j]) for v in complete),F(0))/n
        for j in range(d)] for i in range(d)] if n else None
    # No pairwise deletion: every entry uses the same sample support.
    sign=lambda x:(x>0)-(x<0)
    N=len(increments)-1;known=0;tables=[[[0]*3 for _ in range(3)] for k in keys]
    for a,b in zip(increments,increments[1:]):
        if a is None or b is None:continue
        known+=1
        for i in range(d):tables[i][sign(a[i])+1][sign(b[i])+1]+=1
    rows=[]
    for k,T in zip(keys,tables):
        same=sum(T[i][i] for i in range(3))
        rows.append(dict(channel=k,sign_order=[-1,0,1],counts=T,
                         complete_pair_same_sign=None if known==0 else str(F(same,known)),
                         all_sample_pairs_same_sign_bounds=[str(F(same,N)),str(F(same+N-known,N))]))
    return dict(channels=list(keys),sample_count=len(times),complete_samples=sum(v is not None for v in vals),
                increment_count=n,expected_increments=len(increments),
                adjacent_complete_pairs=known,expected_adjacent_pairs=N,
                mean_increment=None if mean is None else list(map(str,mean)),
                signed_increment_covariance=None if C is None else [list(map(str,r)) for r in C],
                sign_transition_tables=rows,
                scope='complete-case increment covariance, not wave spectral coherence or power; sign persistence is not receiver availability',
                physical_admission=False)

def coarse_observation_summary(omni_path,image_path):
    """Historical descriptive scales only; no surface integration or useful-work claim.
    Products of shifted minute means are point proxies, not measured MHD flux.
    """
    import numpy as np
    o=parse_omni(omni_path);g=parse_image(image_path)
    keys=('Bmag_nT','Bx_GSE_nT','By_GSE_nT','Bz_GSE_nT','Bz_GSM_nT',
          'speed_km_s','Vx_GSE_km_s','Vy_GSE_km_s','Vz_GSE_km_s',
          'proton_density_cm3','pressure_nPa')
    def val(row,k):
        x=row.get(k);return float(F(x)) if x is not None else float('nan')
    def stats(x):
        x=x[np.isfinite(x)]
        return dict(n=len(x),min=float(x.min()),median=float(np.median(x)),
                    mean=float(x.mean()),max=float(x.max())) if len(x) else dict(n=0)
    a=np.array([[val(o.get(t,{}),k) for k in keys] for t in grid(START,STOP,60)])
    b=np.array([[val(g.get(t,{}).get(s,{}),k) for s in ('LYR','HOR','BJN','SOR')
                 for k in 'XYZ'] for t in grid(START,STOP,10)])
    B=a[:,1:4]*1e-9;V=a[:,6:9]*1e3;n=a[:,9]*1e6
    mu=4*np.pi*1e-7;mp=1.67262192369e-27
    S=np.cross(-np.cross(V,B),B)/mu
    kin=.5*mp*n*np.sum(V*V,axis=1)*(-V[:,0]);em=-S[:,0]
    return dict(status='OBSERVATION_POINT_SCALES_ONLY',duration_s=int((STOP-START).total_seconds()),
        sha256=dict(omni=digest(omni_path),image=digest(image_path)),
        omni={k:stats(a[:,i]) for i,k in enumerate(keys)},
        omni_joint_complete=int(np.isfinite(a[:,[1,2,3,6,7,8,9]]).all(axis=1).sum()),
        ground_joint_complete=int(np.isfinite(b).all(axis=1).sum()),
        ground_expected=len(b),omni_expected=len(a),
        upstream_point_proxy_W_m2=dict(proton_bulk_kinetic=stats(kin),ideal_mhd_em=stats(em)),
        scope='Observed complete-case minute-mean products, signed inward along negative GSE X; not a surface integral, calibrated mode source or continuous-time bound.',
        physical_admission=False,useful_terminal_work_J=None)

def join(root,radar):
    root=Path(root);op=root/'omni_min201712.asc';ip=root/'image_20171218.txt'
    o,g=parse_omni(op),parse_image(ip);r=radar_intervals(radar)
    rows=[]
    for k,a,b,n in r:
        a,b=max(a,START),min(b,STOP)
        rows.append(dict(record=k,radar_rows=n,overlap_start=a.isoformat(),overlap_stop=b.isoformat(),
            omni=links(a,b,o,60),image_points=[t.isoformat() for t in sorted(g) if a<=t<b]))
    return dict(status='CLOCK_OVERLAP_ONLY',sha256={'omni':digest(op),'image':digest(ip),'radar':RADAR_SHA},
        archive_sources={'omni':archive_source(root,op.name),'image':archive_source(root,ip.name)},
        omni_coverage=coverage(o,60,lambda r:all(r[k] is not None for k in ('Bx_GSE_nT','By_GSE_nT','Bz_GSE_nT','Vx_GSE_km_s','Vy_GSE_km_s','Vz_GSE_km_s','proton_density_cm3'))),
        image_coverage={s:coverage(g,10,lambda r:all(v is not None for v in r[s].values())) for s in ('LYR','HOR','BJN','SOR')},
        passive_observation_summary=descriptive_history(g,START,STOP,10,
            [(s,k) for s in ('LYR','HOR','BJN','SOR') for k in 'XYZ'],
            lambda row,key:row[key[0]][key[1]]),
        radar_links=rows,omni=[dict(utc=t.isoformat(),**v) for t,v in sorted(o.items())],
        image=[dict(utc=t.isoformat(),stations=v) for t,v in sorted(g.items())],
        source_boundary_identified=False,physical_admission=False)
def fixture():
    import tempfile
    assert len(grid(START,STOP,60))==135 and len(grid(START,STOP,10))==810
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/'omni';vals=['0']*46;vals[:4]=['2017','352','3','15'];vals[14]='9999.99';vals[22]='-400.0'
        p.write_text(''.join(v.rjust(w) for v,w in zip(vals,WIDTH))+'\n')
        o=parse_omni(p);assert o[START]['Bx_GSE_nT'] is None and o[START]['Vx_GSE_km_s']=='-400'
        assert archive_source(tmp,'omni')['url'] is None
        m=p.with_name(p.name+'.source.json')
        m.write_text(json.dumps(dict(product='omni',url=OMNI,sha256=digest(p),
                                     bytes=p.stat().st_size))+'\n')
        assert archive_source(tmp,'omni')['url']==OMNI
        m.write_text(json.dumps(dict(product='omni',url=OMNI,sha256='wrong',
                                     bytes=p.stat().st_size))+'\n')
        try:archive_source(tmp,'omni')
        except ValueError:pass
        else:raise AssertionError('mismatched provenance admitted')

        p=Path(tmp)/'image';p.write_text('YYYY MM DD HH MM SS '+' '.join(s+' '+k for s in ('LYR','HOR','BJN','SOR') for k in 'XYZ')+'\n---\n2017 12 18 03 15 00 99999.9 '+' '.join(['1']*11)+'\n')
        g=parse_image(p);assert g[START]['LYR']['X'] is None and g[START]['SOR']['Z']=='1'
        original=p.read_text();p.write_text(' '.join(original.split()));assert parse_image(p)==g
        for invalid in (original+' 1',original+' '+original.splitlines()[-1]):
            p.write_text(invalid)
            try:parse_image(p)
            except ValueError:pass
            else:raise AssertionError('malformed IMAGE record admitted')
        assert links(START+timedelta(seconds=30),START+timedelta(seconds=90),o,60)[0]['overlap_s']==30
        assert coverage(o,60,lambda r:False)['complete']==0
    tt=grid(START,START+timedelta(seconds=60),10)
    zz={t:(i,-i) for i,t in enumerate(tt) if i!=3}
    a=descriptive_history(zz,tt[0],tt[-1]+timedelta(seconds=10),10,[0,1],lambda r,k:r[k])
    assert a['increment_count']==3 and a['adjacent_complete_pairs']==1
    assert a['sign_transition_tables'][0]['all_sample_pairs_same_sign_bounds']==['1/4','1']
    assert a['signed_increment_covariance']==[['0','0'],['0','0']]
    zz={t:(i*i,-i*i) for i,t in enumerate(tt)}
    a=descriptive_history(zz,tt[0],tt[-1]+timedelta(seconds=10),10,[0,1],lambda r,k:r[k])
    assert a['signed_increment_covariance']==[['8','-8'],['-8','8']]
    assert a['sign_transition_tables'][0]['all_sample_pairs_same_sign_bounds']==['1','1']
    print('PASS archive format, signed fill, event support and overlap controls',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fixture',action='store_true');p.add_argument('--acquire',action='store_true');p.add_argument('--archive',choices=tuple(ARCHIVES));p.add_argument('--root',type=Path);p.add_argument('--radar',type=Path);p.add_argument('--output',type=Path);a=p.parse_args()
    if a.fixture:fixture()
    else:
        if a.root is None:p.error('--root required')
        if a.archive and not a.acquire:p.error('--archive requires --acquire')
        if a.acquire:acquire(a.root,a.archive)
        if a.radar is not None:
            if a.output is None:p.error('--output required')
            result=join(a.root,a.radar);tmp=a.output.with_suffix(a.output.suffix+'.partial');tmp.write_text(json.dumps(result,indent=2)+'\n');os.replace(tmp,a.output)
            print('join complete',len(result['radar_links']),digest(a.output),flush=True)
        elif not a.acquire:p.error('--radar or --acquire required')
