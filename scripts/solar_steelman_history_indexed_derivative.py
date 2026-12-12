"""Independent indexed first variation of the shared full/retarded RHS.
Exact symbolic structural comparison, not floating-point parity.
The occupied nominal orbit, phase-to-Fourier specialization and active
branch guards must still be independently established on the same model.
"""
import sympy as S

def plus(*terms):
    out={}
    for scale,row in terms:
        for j,v in row.items():
            out[j]=out.get(j,S.S.Zero)+scale*v
    return {j:S.expand(v) for j,v in out.items() if S.expand(v)!=0}

def indexed(m,a,gain=100,Wstar=100,cell=None,leaf_pair=None):
    from solar_steelman_boundary_weld import branch
    from solar_steelman_history_matrix_enclosure import construct
    from solar_steelman_history_tangent_template_exact import (
        cell_ratio_force,equal_half_stores,occupied_signed_face,rotor_anchor,reservoir)
    assert all(f() for f in (cell_ratio_force,equal_half_stores,occupied_signed_face,rotor_anchor,reservoir))
    gain,Wstar=map(S.sympify,(gain,Wstar))
    if not all(v.is_Rational and v>0 for v in (gain,Wstar)):raise ValueError('exact positive inputs')
    M,N,C=m['d']['M'],m['d']['N'],m['d']['C']
    B,H=m['B'],m['H'];T=m['d']['T'];ts,tr=T[:1,:],T[8:15,:]
    hi,lo=a['rows']
    Ls,Ks=branch(S.Integer(2),S.Integer(1),-hi['X'][:1,:1])
    Lr,Kr=branch(S.Integer(1),S.Integer(2),-lo['X'][8:15,8:15])
    n=len(a['models']); b=M.rows; z=b+N.rows; i=z+H.rows
    q,x,v=i+1,i+2,i+3;j=i+4;Q,X,V=j+7,j+14,j+21
    nc=j+28; e0,e1,h0,h1,p=[nc+k*n for k in range(5)]
    d=nc+5*n+4;phi,mom,W,heat=range(d-4,d)
    if sorted(a['order'])!=list(range(n)):raise ValueError('cell coverage')
    if any(a['parent'][l]==l or not 0<=a['parent'][l]<n for l in a['order'][1:]):raise ValueError('face incidence')
    if cell is not None and cell not in range(-1,n):raise ValueError('invalid cell partition')
    global_part=cell is None or cell==-1
    selected=set(range(n)) if cell is None else ({cell} if cell>=0 else set())
    D=[{} for _ in range(d)];R=[{} for _ in range(n)]
    def unit(k):return {k:S.S.One}
    def add(k,row,scale=1):D[k]=plus((1,D[k]),(scale,row))
    def block(row,col,F):
        for u in range(F.rows):
            add(row+u,{col+w:F[u,w] for w in range(F.cols) if F[u,w]!=0})
    # Direct first variations of full_rhs.pack, using original metric solves.
    from solar_steelman_history_matrix_enclosure import metric_inverse
    Hi=metric_inverse(H)/2
    if global_part:
        Mi,Li,Lri=metric_inverse(M),metric_inverse(Ls),metric_inverse(Lr)
        block(0,b,Mi*C.T*N);block(0,z,-Mi*B);block(0,i,Mi*ts.T);block(0,j,-Mi*tr.T)
        block(b,0,-C);block(z,0,Hi*B.T)
        block(i,0,-Li*ts);block(i,i,-Li);block(i,q,-Li*Ks);block(i,x,-Li)
        block(j,0,Lri*tr);block(j,j,-lo['load']*Lri);block(j,Q,-Lri*Kr);block(j,X,-Lri)
        for dst,src,dim,scale in ((q,i,1,1),(x,i,1,1),(x,v,1,-1),(v,x,1,1),
                                    (Q,j,7,1),(X,j,7,1),(X,V,7,-4),(V,X,7,1)):
            block(dst,src,scale*S.eye(dim))
    # Store ratio and phase beat, then material force / power variation.
    stores=[{} for _ in range(n)]
    for k,(ids,_,_) in enumerate(a['models']):
        if k not in selected:continue
        inv,sp=S.symbols(f'inv{k} slope{k}',real=True)
        beat=plus((1,unit(h1+k)),(-1,unit(h0+k)))
        ratio=plus((inv,unit(e0+k)),(inv,unit(e1+k)),(-sp,beat))
        R[k]=ratio
        f=S.symbols(f'force{k}_0:'+str(len(ids)),real=True)
        fp=S.symbols(f'forceprime{k}_0:'+str(len(ids)),real=True)
        for l,idx in enumerate(ids):
            dz=unit(z+idx);Z=S.Symbol('material'+str(idx),real=True)
            df=plus((f[l],ratio),(fp[l],beat))
            for u in range(H.rows):
                if Hi[u,idx]!=0:add(z+u,df,Hi[u,idx])
            stores[k]=plus((1,stores[k]),(-Z,df),(-f[l],dz))
        add(h1+k,unit(p+k))
        # At nominal occupied equal halves, total store rate = S'.
        split=plus((sp/2,unit(e0+k)),(-sp/2,unit(e1+k)))
        add(e0+k,split);add(e1+k,split,-1)
    # The old instantaneous exchange cancels before differentiating.
    owned=[]
    for l in a['order'][1:]:
        k=a['parent'][l];f=a['flows'][l]
        if f==0:raise ValueError('zero-flow branch')
        src,dst,F=(k,l,f) if f>0 else (l,k,-f)
        if src not in selected:continue
        owned.append(l)
        dl=plus((F+gain,R[src]),(F-gain,unit(d+dst)))
        da=plus((F+gain,unit(d+src)),(F-gain,unit(d+n+dst)))
        stores[src]=plus((1,stores[src]),(-1,dl))
        stores[dst]=plus((1,stores[dst]),(1,da))
        torque=plus((1,unit(h1+l)),(-1,unit(h0+l)),(-1,unit(h1+k)),
                    (1,unit(h0+k)),(S.Rational(1,2),unit(p+l)),(-S.Rational(1,2),unit(p+k)))
        add(p+k,torque);add(p+l,torque,-1)
    for k,row in enumerate(stores):
        add(e0+k,row,S.Rational(1,2));add(e1+k,row,S.Rational(1,2))
    if global_part:
        tau=plus((2,unit(h1)),(-2,unit(h0)),(-1,unit(phi)),(1,unit(p)),(-S.Rational(1,2),unit(mom)))
        add(p,tau,-2);add(mom,tau);add(phi,unit(mom))
        drive,phase=S.symbols('drive phase',real=True)
        ds=plus((phase,unit(phi)),(drive/(2*Wstar),unit(W)))
        add(i,ds,2*Li[0,0]);add(W,ds,-2*drive)
    # At i=s, derivative of -2 i s + i^2 w.r.t. i cancels.
    assert not D[heat]
    def mat(rows,cols,offset):
        return S.MutableSparseMatrix(len(rows),cols,{(k,j-offset):v for k,row in enumerate(rows)
            for j,v in row.items() if offset<=j<offset+cols})
    actual=(mat(D,d,0),mat(D,n,d),mat(D,n,d+n),mat(R,d,0))
    expected=construct(m,a,0,1,gain=gain,Wstar=Wstar,structural=True,
                       material_cells=selected,edge_cells=owned,include_global=global_part)
    for label,P,(E,err) in zip(('A','B1','B2','R'),actual,expected):
        if P.shape!=E.shape or err!=0:raise ValueError(('operator shape',label))
        delta=P-E
        bad=[(k,S.expand(v)) for k,v in delta.todok().items() if S.expand(v)!=0]
        if bad:raise ValueError(('indexed derivative mismatch',label,bad[:8]))
    if leaf_pair is not None:
        from solar_steelman_history_acceptance import tangent_piece
        tangent_piece(*leaf_pair,*actual[:3])
    return dict(part=cell,owned_faces=owned,leaf_tangency=leaf_pair is not None,
                status='EXACT_STRUCTURAL_INDEX_COMPARISON_ONLY',ambient=d,cells=n,
                faces=n-1,nonzero=[len(P.todok()) for P in actual],
                outstanding=['exact nominal orbit/source coefficient identity','active branch tube',
                             'authenticated phase specialization and complete trace'])

def partitioned(m,a,Q,L,cache=None,progress=None):
    n=len(a['models']);receipts=[]
    for k in range(-1,n):
        fn=lambda k=k:indexed(m,a,cell=k,leaf_pair=(Q,L))
        z=fn() if cache is None else cache('indexed-'+str(k),fn)
        if z['part']!=k or not z['leaf_tangency']:raise ValueError('missing indexed tangent piece')
        receipts.append(z)
        if progress:progress(k+2,n+1)
    faces=[j for z in receipts for j in z['owned_faces']]
    if sorted(faces)!=sorted(a['order'][1:]):raise ValueError('face coverage mismatch')
    return dict(status='EXACT_ADDITIVE_INDEX_AND_TANGENCY',parts=n+1,faces=len(faces),
                cells=n,ambient=Q.rows,leaf=Q.cols)

def fixture():
    x,y=S.symbols('x y')
    assert plus((1,{0:x,1:y}),(-1,{0:x} ))=={1:y}
    assert plus((1,{0:x}),(-1,{0:x}))=={}
    print('PASS sparse first-variation algebra; original checkpoint comparison separate')

if __name__=='__main__':
    import argparse,pickle,json
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('--metric');p.add_argument('--mediator');p.add_argument('--out')
    args=p.parse_args()
    if not args.metric and not args.mediator and not args.out:fixture()
    else:
        if not all((args.metric,args.mediator,args.out)):p.error('all checkpoint arguments required')
        with open(args.metric,'rb') as f:m=pickle.load(f)
        with open(args.mediator,'rb') as f:a=pickle.load(f)
        result=indexed(m,a)
        out=Path(args.out);tmp=out.with_suffix(out.suffix+'.tmp')
        tmp.write_text(json.dumps(result,indent=2)+'\n');tmp.replace(out)
        print(result,flush=True)
