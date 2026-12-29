"""TG172 reduced SU(2) reflected experiment, after TG145 LA1 and TG152 MV1.
Wilson, Phys Rev D 10, 2445, DOI 10.1103/PhysRevD.10.2445.
DASHI calculation. Fixed boundary links and time frames, not gauge projected.
Two adjacent plaquettes U b* and U V* with the other spatial links frozen.
U,V move on every interior slice. All dot products are half real traces.
run/block restrict endpoints to four states. stationary uses all pairs. Neither is
not the full Wilson trace, a quadrature enclosure or a continuum estimate.
"""
import itertools
import numpy as np
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    single_thread = lambda f: f
else:
    single_thread = threadpool_limits.wrap(limits=1, user_api='blas')


def nodes():
    """Uniform 600-cell vertices on the quaternion sphere."""
    phi = (1+np.sqrt(5))/2
    out = list(np.eye(4)) + list(-np.eye(4))
    out.extend(np.array(list(itertools.product([-0.5, 0.5], repeat=4))))
    for p in itertools.permutations(range(4)):
        if sum(i>j for k,i in enumerate(p) for j in p[k+1:]) % 2:
            continue
        for signs in itertools.product([-1,1], repeat=3):
            out.append((np.array([0,1,phi,1/phi])*[1,*signs]/2)[list(p)])
    z = np.array(out)
    assert len(np.unique(z,axis=0)) == 120
    np.testing.assert_allclose(z.T@z,30*np.eye(4),atol=1e-12)
    return z


def dot(a,b):
    return np.einsum('...i,...i->...',a,b)


@single_thread
def run(seed=1, pads=(1,2)):
    rng = np.random.default_rng(seed)
    def rotation():
        q,r = np.linalg.qr(rng.normal(size=(4,4)))
        q[:,0] *= np.linalg.det(q)
        return q
    x,y = nodes()@rotation(), nodes()@rotation()
    u,v = x[:,None,:], y[None,:,:]
    b = np.array([1.,2.,-1.,3.])/np.sqrt(15)
    f,h = dot(u,b), dot(u,v)
    mag = np.exp((f+h)/2)  # beta=1
    # s is the full magnetic force, including the shared link.
    s = (b+v-(f+h)[...,None]*u, u-h[...,None]*v)
    def grad(t):
        a,c = t
        return np.stack([dot(a,b),dot(a,v)+dot(c,u)],-1)
    def Hess(t,w):
        a,c = t
        d,e = w
        return np.stack([-f*dot(a,d),
                         dot(a,e)+dot(c,d)-h*(dot(a,d)+dot(c,e))],-1)
    magnetic = -grad(s)+Hess(s,s)/4
    ex,ey = np.exp(x@x.T)/len(x),np.exp(y@y.T)/len(y)
    def conv(w):
        return ex@w@ey.T
    def side(pin, pad):
        # At the neighbour, include its second magnetic half before
        # convolving into the midpoint. Keep both boundary halves.
        p,q = pin
        w = np.exp((p@b+p@q)/2 + u@p+v@q)*mag**2
        for _ in range(pad-1):
            w = conv(w)*mag**2
        norm = conv(w)
        def mean(t):
            return conv(t*w)/norm
        a,c = [np.stack([mean(t[...,i]) for i in range(4)],-1) for t in (u,v)]
        da,dc = dot(u,a),dot(v,c)
        tangent = a-da[...,None]*u,c-dc[...,None]*v
        score = tuple(i+j/2 for i,j in zip(tangent,s))
        marks = np.stack([mean(f),mean(h)],-1)
        # Conditional second moments, not Hessian at conditional means.
        aa,cc,ac = np.zeros((3,len(x),len(y)))
        for i,j in itertools.product(range(4),repeat=2):
            ui,uj,vi,vj = u[...,i],u[...,j],v[...,i],v[...,j]
            aa += ui*uj*mean(ui*uj)
            cc += vi*vj*mean(vi*vj)
            ac += (h*ui*vj-ui*uj-vi*vj)*mean(ui*vj)
        hess = np.stack([-f*(1-aa),-h*(2-aa-cc)+2*(marks[...,1]+ac)],-1)
        g = grad(tangent)
        rem = marks-np.stack([f+0*h,h],-1)-g-hess/2
        # div Hess = grad Delta + Ric grad on S^3 x S^3.
        corr = (-g*[1,4]-3*np.stack([f*(1-da),h*(2-da-dc)],-1))/2
        return norm*mag,score,marks,rem-corr
    pins = np.random.default_rng(172).normal(size=(4,2,4))
    pins /= np.linalg.norm(pins,axis=-1,keepdims=True)
    assert np.linalg.norm(np.cross(pins[0,0,1:],pins[0,1,1:])) > 0.01
    sides = [[side(pin,pad) for pin in pins] for pad in pads]
    rows,weights = [],[]
    for (B,a,X,Rx),(C,c,Y,Ry) in itertools.product(*sides):
        w = B*C
        weights.append(w.sum())
        def avg(t):
            return np.einsum('ij,ijk->k',w,t)/w.sum()
        rows.append([avg(magnetic),avg(-Hess(a,c)),avg(Rx+Ry),
                     avg((X-Y)/2),avg(X+Y-2*np.stack([f+0*h,h],-1)),
                     avg(X),avg(np.stack([f+0*h,h],-1)),avg(Y)])
    W = np.array(weights)
    response = np.array(rows)*(W/np.linalg.norm(W))[:,None,None]
    parts = response[:,:3]
    V,A = response[:,3],response[:,4]
    return summarize(parts,V,A,W,pins,b,response[:,5:])


def summarize(parts,V,A,W,pins,b,insertions):
    joint = parts@np.array([1.,-1.])
    # Tests are fixed boundary observables chosen without using A.
    # The weighted column space projects onto additive functions of the
    # two pins. Keep both orientations, even when nearly collinear.
    tests = np.array([[1,p@b,p@q,r@b,r@t]
                      for (p,q),(r,t) in itertools.product(pins,repeat=2)])
    tests *= (W/np.linalg.norm(W))[:,None]
    Q,_ = np.linalg.qr(tests,mode='reduced')
    assert np.linalg.matrix_rank(tests) == 5
    projected = Q.T@A
    return dict(weights=W,pins=pins,b=b,insertions=insertions,dual=projected.T@projected, tests=tests, G=joint.T@joint,D=V.T@V,E=A.T@A,labels=['left plaquette','right plaquette'],
                defect=np.max(abs(A-parts.sum(1))), parts=parts, V=V, A=A)


def block(seed=1, pads=(1,2)):
    """TG145 b=2. Direct insertions at offsets -2,0,2 vs three MV1 sums."""
    l,r = pads
    left,mid,right = [run(seed,(l+i,r+2-i)) for i in range(3)]
    for arc in (left,right):
        np.testing.assert_allclose(arc['weights'],mid['weights'],rtol=2e-14,atol=0)
        np.testing.assert_allclose(arc['tests'],mid['tests'],rtol=2e-14,atol=0)
    minus,zero,plus = left['insertions'][:,0],mid['insertions'][:,1],right['insertions'][:,2]
    X,Y = 2*mid['V'],minus+plus-2*zero
    def triangle(key):
        return left[key]+2*mid[key]+right[key]
    np.testing.assert_allclose(Y,triangle('A'),atol=2e-14,rtol=0)
    return summarize(triangle('parts'),X,Y,mid['weights'],mid['pins'],mid['b'],
                     np.stack([minus,zero,plus],axis=1))


@single_thread
def stationary(n=24):
    """All endpoints and interiors use one equal-weight product quadrature.

    The first 24 nodes are the Hurwitz units. For 48 include the remaining
    binary octahedral elements (two nonzero coordinates, each ±1/sqrt(2)).
    No finite cubature is assumed to integrate the Wilson exponential exactly.
    """
    z = nodes()[:24]
    if n == 48:
        extra = [row for row in itertools.product([-1.,0.,1.],repeat=4)
                 if np.count_nonzero(row) == 2]
        z = np.vstack([z,np.array(extra)/np.sqrt(2)])
    if len(z) != n:
        raise ValueError('expected 24 or 48 nodes')
    size = n*n
    b = np.array([1.,2.,-1.,3.])/np.sqrt(15)
    marks = np.stack([(z@b).repeat(n),(z@z.T).ravel()])
    half = np.exp(marks.sum(axis=0)/2)[:,None]
    electric = np.exp(z@z.T)/n

    def step(matrix):
        # Batched dense multiplication implements K = M (T tensor T) M.
        a = (half*matrix).reshape(n,n,size)
        return half*(electric@(electric@a).reshape(n,-1)).reshape(size,size)

    powers = {1:half*np.kron(electric,electric)*half.T}
    for k in range(2,8):
        powers[k] = step(powers[k-1])
    K = powers[7]
    norm = np.linalg.norm(K)
    responses = []
    for mark in marks:
        def insert(t):
            w = mark[:,None]*powers[7-t]
            for _ in range(t):
                w = step(w)
            return w.ravel()/norm
        J = insert(3)
        responses.append([J,insert(2)-insert(4),insert(1)+insert(5)-2*J])
    J,X,Y = np.array(responses).transpose(1,2,0)
    del responses
    G = None
    if n == 24:
        # Differentiate the central outgoing row before composition. Each
        # gradient includes exactly one magnetic half. Use the unnormalized
        # derivative so that the mixed term is a matrix product over z.
        U,V = np.repeat(z,n,axis=0),np.tile(z,(n,1))
        f,h = marks
        su = b+V-(f+h)[:,None]*U
        sv = U-h[:,None]*V
        d1,d2 = dot(b,su),dot(su,V)+dot(U,sv)
        t1 = -f*dot(su,su)
        t2 = 2*dot(su,sv)-h*(dot(su,su)+dot(sv,sv))
        magnetic = -d1+d2+(t1-t2)/4
        M,C = np.zeros((2,size,size))
        for t,w in [(2,1),(3,2),(4,1)]:
            M += w*(powers[t]@(magnetic[:,None]*powers[7-t]))
        uu,vv = U@U.T,V@V.T
        for i in range(4):
            du = (U[:,i][None,:]-uu*U[:,i,None]+su[:,i,None]/2)*powers[1]
            dv = (V[:,i][None,:]-vv*V[:,i,None]+sv[:,i,None]/2)*powers[1]
            # Check both ambient projections against independent geodesic
            # slopes of the literal Wilson kernel with one endpoint moved.
            for link,derivative in [(U,du),(V,dv)]:
                tangent = np.eye(4)[i]-link[:,i,None]*link
                def shifted(eps):
                    moved = link+eps*tangent
                    moved /= np.linalg.norm(moved,axis=1)[:,None]
                    a,c = (moved,V) if link is U else (U,moved)
                    return np.exp((dot(a,b)+dot(a,c))[:,None]/2+a@U.T+c@V.T)*half.T/size
                slope = (shifted(1e-5)-shifted(-1e-5))/2e-5
                np.testing.assert_allclose(derivative,slope,atol=1e-10,rtol=1e-8)
            for t,w in [(2,1),(3,2),(4,1)]:
                au,av = du@powers[t-1],dv@powers[t-1]
                cu,cv = du@powers[6-t],dv@powers[6-t]
                # -H(left-right)[a,c] on S³ x S³
                C += w*(au.T@((f-h)[:,None]*cu+cv)+av.T@(cu-h[:,None]*cv))
        M,C = M.ravel()/norm,C.ravel()/norm
        # R here absorbs quadrature error. Only block() evaluates it
        # independently using the actual conditional second moments.
        joint = np.stack([M,C,Y[:,0]-Y[:,1]-M-C])
        G = joint@joint.T
        np.testing.assert_allclose(G.sum(),np.linalg.norm(Y[:,0]-Y[:,1])**2,
                                   atol=1e-12,rtol=0)
    del powers
    D,E = X.T@X,Y.T@Y
    mismatch = np.linalg.norm(J.T@Y-D)
    np.testing.assert_allclose(J.T@Y,D,rtol=0,atol=1e-13)
    # Generate the five tests directly from the normalized endpoint matrix.
    test = np.empty((size*size,5))
    test[:,0] = (K/norm).ravel()
    for i,mark in enumerate(marks):
        test[:,1+i] = (K*mark[:,None]/norm).ravel()
        test[:,3+i] = (K*mark[None,:]/norm).ravel()
    B = test.T@test
    m = test.T@Y
    dual = m.T@np.linalg.solve(B,m)
    assert np.linalg.eigvalsh(E-dual)[0] >= -1e-13
    L = np.linalg.cholesky(D)
    def ratios(a):
        return np.linalg.eigvalsh(np.linalg.solve(L,np.linalg.solve(L,a).T))
    return dict(G=G,D=D,E=E,dual=dual,defect=mismatch,direct_ratios=ratios(E),
                dual_ratios=ratios(dual))


if __name__ == '__main__':
    out = run()
    other = run(seed=2)
    rev = run(pads=(2,1))
    for data in (out,other,rev):
        assert data['defect'] < 1e-8
        G = data['G']
        coeff = np.array([1.,-1.])
        assert abs(G.sum()-coeff@data['E']@coeff) < 1e-8
        assert 0 < G.sum() < G.trace()/200 and G[0,2] < -0.6
        assert np.linalg.eigvalsh(data['D'])[0] > 1e-6
        assert np.linalg.eigvalsh(data['E']-data['dual'])[0] > -1e-13
        tests = data['tests']
        m = tests.T@data['A']
        np.testing.assert_allclose(data['dual'],m.T@np.linalg.solve(tests.T@tests,m),atol=1e-13)
    # Generalized Rayleigh comparison only on this two-mark experiment.
    L = np.linalg.cholesky(out['D'])
    for key in ['dual','E']:
        reduced = np.linalg.solve(L,np.linalg.solve(L,out[key]).T)
        print(key,'relative to velocity',np.linalg.eigvalsh(reduced))
        assert np.linalg.eigvalsh(reduced)[0] > 0
    for key in ['G','D','E','dual']:
        np.testing.assert_allclose(other[key],out[key],atol=1e-8,rtol=0)
        print(key,out[key],np.max(abs(other[key]-out[key])))
    print('defects',out['defect'],other['defect'])
    for key,sign in [('parts',1),('V',-1),('A',1)]:
        r = rev[key].reshape(4,4,-1).swapaxes(0,1).reshape(out[key].shape)
        np.testing.assert_allclose(out[key],sign*r,atol=1e-13)
    cell = block()
    rotated = block(seed=2)
    reversed_cell = block(pads=(2,1))
    for key,sign in [('parts',1),('V',-1),('A',1)]:
        r = reversed_cell[key].reshape(4,4,-1).swapaxes(0,1).reshape(cell[key].shape)
        np.testing.assert_allclose(cell[key],sign*r,atol=1e-13)
    for data in (cell,rotated,reversed_cell):
        assert data['defect'] < 1e-8
        assert abs(data['G'].sum()-coeff@data['E']@coeff) < 1e-8
        assert 0 < data['G'].sum() < data['G'].trace()/2000
        assert np.linalg.eigvalsh(data['E']-data['dual'])[0] > -1e-13
        # Full reflected integration has J*Y = X*X by transfer powers.
        # The restricted endpoint measure breaks that identity.
        J = data['insertions'][:,1]
        mismatch = np.linalg.norm(J.T@data['A']-data['D'])
        assert mismatch > 1e-4
        print('pin restriction defect',mismatch)
    # Six frozen staples in antipodal pairs give a constant Wilson weight
    # on every quaternion, despite six nonzero individual forces.
    z = nodes()
    staples = np.vstack((np.eye(4)[:3],-np.eye(4)[:3]))
    traces = z@staples.T
    force = staples[None,:,:]-traces[:,:,None]*z[:,None,:]
    np.testing.assert_allclose(force.sum(axis=1),0,atol=1e-14)
    np.testing.assert_allclose(np.exp(traces.sum(axis=1)),1,atol=1e-14)
    assert np.min(np.linalg.norm(force,axis=(1,2))) > 1
    L = np.linalg.cholesky(cell['D'])
    for key in ['dual','E']:
        reduced = np.linalg.solve(L,np.linalg.solve(L,cell[key]).T)
        print(key,'relative to block contrast',np.linalg.eigvalsh(reduced))
    print('block signed sum, trace, defects',cell['G'].sum(),cell['G'].trace(),
          cell['defect'],rotated['defect'])
    for n in (24,48):
        print('all pins',n,stationary(n),flush=True)
