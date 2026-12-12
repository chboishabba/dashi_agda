//! Conditional moment receiver: assume one Boolean endpoint, propagate
//! exact one-hot fibres, and acquire a signed product-simplex obstruction.
//! No numerical LP, no floating point, no inference from budget exhaustion.
use super::Topology;

#[derive(Debug,Clone,PartialEq,Eq)]
pub enum End { EmptyFibre(usize), CellDual(Vec<i64>) }

#[derive(Debug,Clone,PartialEq,Eq)]
pub struct LiteralCertificate {
    pub candidate:usize,
    pub assumed:bool,
    pub singleton_trace:Vec<usize>,
    pub end:End,
}

#[derive(Debug,Default,Clone,PartialEq,Eq)]
pub struct ConditionalWork {
    pub trials:u64,
    pub incidence_slots:u64,
    pub singleton_scans:u64,
    pub forced:u64,
    pub dual_rounds:u64,
    pub dual_candidate_slots:u64,
    pub dual_row_slots:u64,
    pub replay_slots:u64,
    pub certificates:u64,
}
impl ConditionalWork {
    pub(crate) fn add(&mut self,b:&Self){
        self.trials+=b.trials;self.incidence_slots+=b.incidence_slots;
        self.singleton_scans+=b.singleton_scans;self.forced+=b.forced;
        self.dual_rounds+=b.dual_rounds;self.dual_candidate_slots+=b.dual_candidate_slots;
        self.dual_row_slots+=b.dual_row_slots;self.replay_slots+=b.replay_slots;
        self.certificates+=b.certificates;
    }
}

struct Residual<'a> { t:&'a Topology,live:Vec<bool>,u:Vec<bool> }
impl<'a> Residual<'a> {
    fn new(t:&'a Topology,live:&[bool],u:&[bool])->Option<Self>{
        if live.len()!=t.cols.len()||u.len()!=t.rows.len(){return None;}
        if live.iter().enumerate().any(|(i,&v)|v&&t.cols[i].iter().any(|&q|!u[q])){return None;}
        Some(Self{t,live:live.to_vec(),u:u.to_vec()})
    }
    fn condition(&mut self,i:usize,v:bool,w:&mut ConditionalWork)->bool{
        if !self.live.get(i).copied().unwrap_or(false){return false;}
        self.live[i]=false;
        if v{
            for q in self.t.cols[i]{
                self.u[q]=false;
                for &j in &self.t.rows[q]{
                    self.live[j]=false;w.incidence_slots+=1;
                }
            }
        }
        true
    }
    fn supports(&self,q:usize,w:&mut ConditionalWork)->(usize,usize){
        let mut count=0;let mut last=0;
        for &i in &self.t.rows[q]{
            w.singleton_scans+=1;
            if self.live[i]{count+=1;last=i;}
        }
        (count,last)
    }
    fn next(&self,w:&mut ConditionalWork)->Option<(usize,usize,usize)>{
        let mut one=None;
        for q in 0..self.u.len(){
            w.singleton_scans+=1;
            if !self.u[q]{continue;}
            let (n,i)=self.supports(q,w);
            if n==0{return Some((q,n,i));}
            if n==1&&one.is_none(){one=Some((q,n,i));}
        }
        one
    }
}

// Independent receiver computes sum of cell maxima, using i128 arithmetic
// and original incidences. A row weight on a covered fibre is not admitted.
fn cell_gap(r:&Residual<'_>,weights:&[i64],work:&mut ConditionalWork)->Option<(i128,i128)>{
    if weights.len()!=r.u.len()||weights.iter().zip(&r.u).any(|(&w,&u)|!u&&w!=0){return None;}
    let rhs:i128=weights.iter().map(|&w|w as i128).sum();
    let m2=r.t.side*r.t.side;let mut hi=0i128;
    for q in 0..m2{
        if !r.u[q]{continue;}
        let mut best=None;
        for &i in &r.t.rows[q]{
            work.replay_slots+=1;
            if !r.live[i]{continue;}
            let a=r.t.cols[i].iter().map(|&k|weights[k] as i128).sum::<i128>();
            best=Some(best.map_or(a,|v:i128|v.max(a)));
        }
        hi+=best?;
    }
    Some((rhs,hi))
}

pub(crate) fn replay(t:&Topology,live:&[bool],uncovered:&[bool],cert:&LiteralCertificate,
                     work:&mut ConditionalWork)->bool{
    let Some(mut r)=Residual::new(t,live,uncovered)else{return false;};
    if cert.singleton_trace.len()>t.side*t.side{return false;}
    if !r.condition(cert.candidate,cert.assumed,work){return false;}
    for &i in &cert.singleton_trace{
        if !r.live.get(i).copied().unwrap_or(false){return false;}
        let mut forced=false;
        for q in t.cols[i]{
            work.replay_slots+=1;
            if r.u[q]&&r.supports(q,work).0==1{forced=true;break;}
        }
        if !forced||!r.condition(i,true,work){return false;}
    }
    match &cert.end{
        End::EmptyFibre(q)=>r.u.get(*q).copied().unwrap_or(false)&&r.supports(*q,work).0==0,
        End::CellDual(w)=>cell_gap(&r,w,work).map_or(false,|(rhs,hi)|rhs>hi),
    }
}

/// Canonical Farkas normalization of the cell-simplex separator:
/// subtract each cell's maximum coefficient from its original row weight.
/// Then A_R^T w' <= 0 and w'^T b > 0. i128 avoids input i64 overflow.
/// This is an exact weld to an LP certificate, not an LP producer.
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Farkas {pub weights:Vec<i128>,pub gap:i128}

fn normalize_cell_dual(r:&Residual<'_>,weights:&[i64],work:&mut ConditionalWork)->Option<Farkas>{
    let (rhs,hi)=cell_gap(r,weights,work)?;
    if rhs<=hi{return None;}
    let mut w:Vec<i128>=weights.iter().map(|&v|v as i128).collect();
    for q in 0..r.t.side*r.t.side{
        if !r.u[q]{continue;}
        let mut best=None;
        for &i in &r.t.rows[q]{
            if !r.live[i]{continue;}
            let a=r.t.cols[i].iter().map(|&k|weights[k] as i128).sum::<i128>();
            best=Some(best.map_or(a,|b:i128|b.max(a)));
        }
        w[q]-=best?;
    }
    let gap=w.iter().sum::<i128>();
    if gap!=rhs-hi||gap<=0{return None;}
    if r.live.iter().enumerate().any(|(i,&v)|v&&r.t.cols[i].iter().map(|&q|w[q]).sum::<i128>()>0){return None;}
    Some(Farkas{weights:w,gap})
}

pub fn verify_farkas(order:usize,live:&[bool],uncovered:&[bool],c:&Farkas)->bool{
    if order>4{return false;}
    let Ok(t)=Topology::new(order)else{return false;};
    let Some(r)=Residual::new(&t,live,uncovered)else{return false;};
    if c.weights.len()!=r.u.len()||c.gap<=0||c.weights.iter().zip(&r.u).any(|(&v,&u)|!u&&v!=0){return false;}
    let Some(gap)=c.weights.iter().try_fold(0i128,|a,&b|a.checked_add(b))else{return false;};
    if gap!=c.gap{return false;}
    for (i,&v) in r.live.iter().enumerate(){
        if !v{continue;}
        let Some(a)=t.cols[i].iter().try_fold(0i128,|a,&q|a.checked_add(c.weights[q]))else{return false;};
        if a>0{return false;}
    }
    true
}

/// Verify the original conditional trace first, then return the Farkas
/// certificate for the child residual and its exact authoritative mask.
pub fn literal_farkas(order:usize,live:&[bool],uncovered:&[bool],c:&LiteralCertificate)
    ->Option<(Farkas,Vec<bool>,Vec<bool>)>{
    if order>4{return None;}
    let t=Topology::new(order).ok()?;
    let mut work=ConditionalWork::default();
    if !replay(&t,live,uncovered,c,&mut work){return None;}
    let End::CellDual(weights)=&c.end else{return None;};
    let mut r=Residual::new(&t,live,uncovered)?;
    if !r.condition(c.candidate,c.assumed,&mut work){return None;}
    for &i in &c.singleton_trace{if !r.condition(i,true,&mut work){return None;}}
    let dual=normalize_cell_dual(&r,weights,&mut work)?;
    if !verify_farkas(order,&r.live,&r.u,&dual){return None;}
    Some((dual,r.live,r.u))
}

pub fn verify_literal(order:usize,live:&[bool],uncovered:&[bool],cert:&LiteralCertificate)->bool{
    let Ok(t)=Topology::new(order)else{return false;};
    replay(&t,live,uncovered,cert,&mut ConditionalWork::default())
}

// Integer separation by repeated marginal innovations. The maximizing
// assignment has exactly one live candidate in each uncovered cell,
// but need not satisfy the other three observer families.
fn acquire_dual(r:&Residual<'_>,rounds:u64,work:&mut ConditionalWork)->Option<Vec<i64>>{
    let m2=r.t.side*r.t.side;let mut w=vec![0i64;r.u.len()];
    for _ in 0..rounds.min(4096){
        work.dual_rounds+=1;
        let mut chosen=Vec::with_capacity(m2);let mut hi=0i64;
        for q in 0..m2{
            if !r.u[q]{continue;}
            let mut best=None;
            for &i in &r.t.rows[q]{
                work.dual_candidate_slots+=1;
                if !r.live[i]{continue;}
                let a=r.t.cols[i].iter().map(|&k|w[k]).sum::<i64>();
                if best.map_or(true,|(v,_)|a>v){best=Some((a,i));}
            }
            let (a,i)=best?;
            hi+=a;chosen.push(i);
        }
        let rhs=w.iter().sum::<i64>();work.dual_row_slots+=w.len() as u64;
        if rhs>hi{return Some(w);}
        for (q,v) in w.iter_mut().enumerate(){
            work.dual_row_slots+=1;
            if r.u[q]{*v+=1;}
        }
        for i in chosen{
            for q in r.t.cols[i]{w[q]-=1;work.dual_row_slots+=1;}
        }
    }
    None
}

pub(crate) fn acquire(t:&Topology,live:&[bool],uncovered:&[bool],candidate:usize,assumed:bool,rounds:u64)
    ->(Option<LiteralCertificate>,ConditionalWork){
    let mut work=ConditionalWork{trials:1,..ConditionalWork::default()};
    let Some(mut r)=Residual::new(t,live,uncovered)else{return(None,work);};
    if !r.condition(candidate,assumed,&mut work){return(None,work);}
    let mut trace=Vec::new();
    let end=loop{
        match r.next(&mut work){
            Some((q,0,_))=>break Some(End::EmptyFibre(q)),
            Some((_,1,i))=>{
                assert!(r.condition(i,true,&mut work));
                trace.push(i);work.forced+=1;
            }
            Some(_)=>unreachable!(),
            None=>break acquire_dual(&r,rounds,&mut work).map(End::CellDual),
        }
    };
    let cert=end.map(|end|LiteralCertificate{candidate,assumed,singleton_trace:trace,end});
    if let Some(ref c)=cert{
        assert!(replay(t,live,uncovered,c,&mut work),"literal certificate mismatch");
        work.certificates+=1;
    }
    (cert,work)
}

/// Bounded single-literal acquisition. None means unresolved (including
/// unsupported sizes), not consistency. Caller supplies authoritative mask.
pub fn analyze_literal(order:usize,live:&[bool],uncovered:&[bool],candidate:usize,assumed:bool,rounds:u64)
    ->(Option<LiteralCertificate>,ConditionalWork){
    if order>4{return(None,ConditionalWork::default());}
    let Ok(t)=Topology::new(order)else{return(None,ConditionalWork::default());};
    acquire(&t,live,uncovered,candidate,assumed,rounds)
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn hard_conditional_dual_and_tamper(){
        let t=Topology::new(3).unwrap();
        let mut r=Residual::new(&t,&vec![true;729],&vec![true;324]).unwrap();
        let mut work=ConditionalWork::default();
        let clues=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300";
        for (cell,&d) in clues.iter().enumerate(){
            if d!=b'0'{assert!(r.condition(cell*9+(d-b'1') as usize,true,&mut work));}
        }
        while let Some((_,n,i))=r.next(&mut work){
            assert_eq!(n,1);assert!(r.condition(i,true,&mut work));
        }
        assert_eq!(r.live.iter().filter(|&&v|v).count(),216);
        let (out,w)=acquire(&t,&r.live,&r.u,613,true,1024);
        let cert=out.expect("certified hard literal");
        assert_eq!(cert.singleton_trace,vec![605,74,209,433,34]);
        assert_eq!(w.dual_rounds,803);
        assert!(verify_literal(3,&r.live,&r.u,&cert));
        let (dual,l,u)=literal_farkas(3,&r.live,&r.u,&cert).unwrap();
        assert_eq!(dual.gap,6);assert!(verify_farkas(3,&l,&u,&dual));
        let mut bad_dual=dual.clone();bad_dual.gap+=1;assert!(!verify_farkas(3,&l,&u,&bad_dual));
        let mut bad=cert.clone();
        if let End::CellDual(ref mut weights)=bad.end{weights.fill(0);}else{panic!("expected nontrivial dual");}
        assert!(!verify_literal(3,&r.live,&r.u,&bad));
        let mut child=Residual::new(&t,&r.live,&r.u).unwrap();
        assert!(child.condition(613,true,&mut work));
        for &i in &cert.singleton_trace{assert!(child.condition(i,true,&mut work));}
        let End::CellDual(weights)=cert.end else{panic!("expected dual");};
        assert_eq!(cell_gap(&child,&weights,&mut work),Some((0,-6)));
    }
}
