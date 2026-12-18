//! Whole-terminal exact cover: disjoint geometry, exact residual memo,
//! capped counting, and replayable proof DAG. No heuristic may assert UNSAT.
use super::{Topology, InputError, Status, validate, side_for, verify};
use std::collections::BTreeMap;
pub mod band;
pub mod transfer;
pub mod character;
pub mod regional;
pub mod quadratic;

#[derive(Debug,Clone,PartialEq,Eq)]
pub enum Node {
    Dead(usize),
    Done,
    Branch { fibre:usize, edges:Vec<(usize,usize)> },
    Split { parts:Vec<(Vec<usize>,usize)> },
    Contract { certificate:super::conditional::LiteralCertificate, child:usize },
    Band(band::BandProof),
    Transfer(band::BandProof),
    Regional(band::BandProof),
    QuadraticRegional(band::BandProof),
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Proof { pub nodes:Vec<Node>, pub root:usize }
#[derive(Debug,Default,Clone,PartialEq,Eq)]
pub struct Work {
    pub visits:u64,pub mask_slots:u64,pub fibre_slots:u64,pub incidence_slots:u64,
    pub component_slots:u64,pub memo_hits:u64,pub proof_nodes:u64,
    pub band_visits:u64,pub band_keys:u64,pub band_witnesses:u64,pub band_join_checks:u64,
    pub band_productive_keys:u64,pub band_reopen_visits:u64,pub band_reopen_signature_checks:u64,pub band_support_slots:u64,
    pub transfer_factor_slots:u64,pub transfer_layers:u64,pub transfer_transitions:u64,
    pub transfer_accepted:u64,pub transfer_merges:u64,pub transfer_peak_states:u64,pub transfer_keys:u64,pub transfer_replay_keys:u64,
    pub transfer_cache_slots:u64,pub transfer_cache_hits:u64,pub transfer_cache_misses:u64,pub transfer_cache_evictions:u64,
    pub regional_box_keys:u64,pub regional_line_checks:u64,pub regional_filter_slots:u64,pub regional_removed:u64,pub regional_passes:u64,pub regional_products:u64,
    pub regional_cache_slots:u64,pub regional_cache_hits:u64,pub regional_cache_misses:u64,pub regional_cache_evictions:u64,pub regional_inverse_slots:u64,
    pub regional_line_wakes:u64,pub regional_queue_pushes:u64,pub regional_projection_slots:u64,pub regional_projection_zeroes:u64,
    pub interface_transitions:u64,pub interface_keys:u64,pub interface_removed:u64,pub interface_decode_attempts:u64,
    pub quadratic_ops:u64,pub quadratic_rounds:u64,pub quadratic_rows:u64,pub quadratic_initial_free:u64,pub quadratic_final_free:u64,pub quadratic_lift_rank:u64,pub quadratic_linear:u64,pub quadratic_removed:u64,
    pub quadratic_pair_queries:u64,pub quadratic_pair_exclusions:u64,pub quadratic_pair_implications:u64,pub quadratic_filtered_keys:u64,
    pub conditional:super::conditional::ConditionalWork,
}
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct CertifiedReport {
    pub status:Status,pub witnesses:Vec<Vec<usize>>,pub proof:Option<Proof>,pub work:Work,
}
#[derive(Clone,Debug,PartialEq,Eq,PartialOrd,Ord)]
struct Residual { live:Vec<bool>, uncovered:Vec<bool> }
impl Residual {
    fn root(t:&Topology)->Self{
        Self{live:vec![true;t.cols.len()],uncovered:vec![true;t.rows.len()]}
    }
    fn choose(&self,t:&Topology,i:usize,w:&mut Work)->Option<Self>{
        if !self.live.get(i).copied().unwrap_or(false){return None;}
        let mut s=self.clone();w.mask_slots+=(s.live.len()+s.uncovered.len()) as u64;
        for q in t.cols[i]{
            if !s.uncovered[q]{return None;}
            s.uncovered[q]=false;
            for &j in &t.rows[q]{s.live[j]=false;w.incidence_slots+=1;}
        }
        Some(s)
    }
    fn remove(&self,i:usize,w:&mut Work)->Option<Self>{
        if !self.live.get(i).copied().unwrap_or(false){return None;}
        let mut s=self.clone();w.mask_slots+=(s.live.len()+s.uncovered.len()) as u64;
        s.live[i]=false;Some(s)
    }
    fn alternatives(&self,t:&Topology,q:usize,w:&mut Work)->Vec<usize>{
        t.rows[q].iter().copied().filter(|&i|{w.fibre_slots+=1;self.live[i]}).collect()
    }
    fn best(&self,t:&Topology,w:&mut Work)->Option<(usize,Vec<usize>)>{
        let mut best:Option<(usize,Vec<usize>)>=None;
        for (q,&u) in self.uncovered.iter().enumerate(){
            w.fibre_slots+=1;if !u{continue;}
            let a=self.alternatives(t,q,w);
            if a.is_empty(){return Some((q,a));}
            if best.as_ref().map_or(true,|(_,b)|a.len()<b.len()){best=Some((q,a));}
        }
        best
    }
    // Exact geometric split on live incidence. Covered rows are not vertices.
    fn components(&self,t:&Topology,w:&mut Work)->Vec<Vec<usize>>{
        let mut seen=vec![false;t.rows.len()];let mut parts=Vec::new();
        for q in 0..t.rows.len(){
            w.component_slots+=1;
            if !self.uncovered[q]||seen[q]{continue;}
            seen[q]=true;let mut todo=vec![q];let mut part=Vec::new();
            while let Some(k)=todo.pop(){
                part.push(k);
                for &i in &t.rows[k]{
                    w.component_slots+=1;if !self.live[i]{continue;}
                    for j in t.cols[i]{
                        w.component_slots+=1;
                        if !seen[j]{seen[j]=true;todo.push(j);}
                    }
                }
            }
            part.sort_unstable();parts.push(part);
        }
        parts
    }
    fn sub(&self,t:&Topology,part:&[usize],w:&mut Work)->Self{
        let mut u=vec![false;t.rows.len()];
        for &q in part{u[q]=true;}
        let live=self.live.iter().enumerate().map(|(i,&v)|{
            w.mask_slots+=1;v&&t.cols[i].iter().all(|&q|u[q])
        }).collect();
        Self{live,uncovered:u}
    }
}
// Capped list of distinct residual completions. It is the actual 0/1/2
// semiring: addition is disjoint branch union; multiplication glues
// independent components. Two witnesses suffice for the Multiple consumer.
type Witnesses=Vec<Vec<usize>>;
fn prepend(mut a:Witnesses,i:usize)->Witnesses{
    for v in &mut a{v.push(i);v.sort_unstable();}a
}
fn plus(a:&mut Witnesses,b:Witnesses){
    for v in b{if a.len()==2{break;}a.push(v);}
}
fn times(a:&Witnesses,b:&Witnesses)->Witnesses{
    let mut out=Vec::new();
    for x in a{for y in b{
        let mut v=x.clone();v.extend_from_slice(y);v.sort_unstable();out.push(v);
        if out.len()==2{return out;}
    }}
    out
}
struct Producer<'a>{
    t:&'a Topology,order:usize,left:u64,conditional_left:u64,band_left:u64,band_attempted:bool,
    work:Work,nodes:Vec<Node>,memo:BTreeMap<Residual,(usize,Witnesses)>,
}
impl<'a> Producer<'a>{
    fn emit(&mut self,s:Residual,node:Node,ws:Witnesses)->Option<(usize,Witnesses)>{
        if self.nodes.len()>=MAX_NODES{return None;}
        let i=self.nodes.len();self.nodes.push(node);self.work.proof_nodes+=1;
        self.memo.insert(s,(i,ws.clone()));Some((i,ws))
    }
    fn visit(&mut self,s:Residual,depth:usize)->Option<(usize,Witnesses)>{
        if depth>512||self.nodes.len()>=MAX_NODES{return None;}
        if self.left==0{return None;}self.left-=1;self.work.visits+=1;
        if let Some(v)=self.memo.get(&s){self.work.memo_hits+=1;return Some(v.clone());}
        let Some((q,choices))=s.best(self.t,&mut self.work)else{
            return self.emit(s,Node::Done,vec![vec![]]);
        };
        if choices.is_empty(){return self.emit(s,Node::Dead(q),vec![]);}
        // A singleton is cheaper than compiling the component partition.
        if choices.len()>1{
            let parts=s.components(self.t,&mut self.work);
            if parts.len()>1{
                let mut ws=vec![vec![]];let mut edges=Vec::new();
                for part in parts{
                    let sub=s.sub(self.t,&part,&mut self.work);
                    let (child,got)=self.visit(sub,depth+1)?;
                    ws=times(&ws,&got);edges.push((part,child));
                    // A zero factor determines the whole product. The
                    // receiver permits a partial partition only for zero.
                    if ws.is_empty(){break;}
                }
                return self.emit(s,Node::Split{parts:edges},ws);
            }
            // One whole-region boundary acquisition before fine branching.
            // Partial tables are discarded on budget exhaustion.
            if !self.band_attempted&&self.band_left>0&&self.order<=3{
                self.band_attempted=true;
                if let Some((proof,ws))=band::produce(self.t,&s,self.order,&mut self.band_left,&mut self.work){
                    return self.emit(s,Node::Band(proof),ws);
                }
            }
            // Retain an actual conditional certificate, not a claim that
            // the hypothesis failed to find a witness. Budget is global.
            if depth<128&&self.order<=4&&self.conditional_left>0{
                for &i in &choices{
                    if self.conditional_left==0{break;}
                    self.conditional_left-=1;
                    let (cert,w)=super::conditional::acquire(self.t,&s.live,&s.uncovered,i,true,self.conditional_left.min(1024));
                    self.conditional_left=self.conditional_left.saturating_sub(w.dual_rounds);
                    self.work.conditional.add(&w);
                    if let Some(certificate)=cert{
                        let next=s.remove(i,&mut self.work)?;
                        let (child,ws)=self.visit(next,depth+1)?;
                        return self.emit(s,Node::Contract{certificate,child},ws);
                    }
                }
            }
        }
        let mut ws=Vec::new();let mut edges=Vec::new();
        for i in choices{
            let next=s.choose(self.t,i,&mut self.work)?;
            let (child,got)=self.visit(next,depth+1)?;
            plus(&mut ws,prepend(got,i));edges.push((i,child));
            if ws.len()==2{break;}
        }
        self.emit(s,Node::Branch{fibre:q,edges},ws)
    }
}
fn clues_root(t:&Topology,clues:&[usize],w:&mut Work)->Option<(Residual,Vec<usize>)>{
    let mut s=Residual::root(t);let mut fixed=Vec::new();
    for (cell,&d) in clues.iter().enumerate(){
        if d!=0{let i=cell*t.side+d-1;s=s.choose(t,i,w)?;fixed.push(i);}
    }
    Some((s,fixed))
}
fn boards(order:usize,clues:&[usize],fixed:&[usize],ws:Witnesses)->Option<Vec<Vec<usize>>>{
    let m=side_for(order).ok()?;let mut out=Vec::new();
    for v in ws{
        let mut board=vec![0;m*m];
        for &i in fixed.iter().chain(&v){
            if i>=m*m*m||board[i/m]!=0{return None;}board[i/m]=i%m+1;
        }
        if !verify(order,clues,&board)||out.contains(&board){return None;}
        out.push(board);
    }
    Some(out)
}
fn status(ws:&[Vec<usize>])->Status{
    match ws.len(){0=>Status::Unsatisfiable,1=>Status::Unique,_=>Status::Multiple}
}

/// Exact 0/1/2 completion consumer with proof DAG and bounded expansion.
/// Engineering cap 4; recursion bounded by decreasing residual size.
/// Visit/conditional budgets are not a full machine clock.
pub fn solve_certified(order:usize,clues:&[usize],visits:u64,conditional_budget:u64)
    ->Result<CertifiedReport,InputError>{
    solve_certified_banded(order,clues,visits,conditional_budget,0)
}

/// Same terminal, with a bounded whole-board band acquisition before
/// fine branches. Band budget counts local visits and join pair checks.
pub fn solve_certified_banded(order:usize,clues:&[usize],visits:u64,
                              conditional_budget:u64,band_budget:u64)
    ->Result<CertifiedReport,InputError>{
    let m=side_for(order)?;validate(m,clues)?;
    if order>4{return Err(InputError::UnsupportedOrder);}
    let t=Topology::new(order)?;let mut w=Work::default();
    let Some((s,fixed))=clues_root(&t,clues,&mut w)else{
        // Empty DAG is reserved for direct incompatible clue input.
        return Ok(CertifiedReport{status:Status::Unsatisfiable,witnesses:vec![],
            proof:Some(Proof{nodes:vec![],root:0}),work:w});
    };
    let mut p=Producer{t:&t,order,left:visits,conditional_left:conditional_budget,band_left:band_budget,band_attempted:false,work:w,nodes:vec![],memo:BTreeMap::new()};
    let Some((root,ws))=p.visit(s,0)else{
        return Ok(CertifiedReport{status:Status::BudgetExhausted,witnesses:vec![],proof:None,work:p.work});
    };
    let witnesses=boards(order,clues,&fixed,ws).expect("producer witness");
    let proof=Proof{nodes:p.nodes,root};
    Ok(CertifiedReport{status:status(&witnesses),witnesses,proof:Some(proof),work:p.work})
}

// Independently check the inverse incidence of each original constraint.
// This is the concrete integer-address weld, separate from the forward
// candidate loop in Topology::new.
fn reverse_incidence(t:&Topology,order:usize)->bool{
    let n=t.side;let m=n*n;
    if t.cols.len()!=m*n||t.rows.len()!=4*m{return false;}
    for q in 0..4*m{
        let family=q/m;let k=q%m;let (a,d)=(k/n,k%n);
        let expected:Vec<usize>=(0..n).map(|j|match family{
            0=>k*n+j,
            1=>(a*n+j)*n+d,
            2=>(j*n+a)*n+d,
            _=>(((a/order)*order+j/order)*n+(a%order)*order+j%order)*n+d,
        }).collect();
        if t.rows[q]!=expected||expected.iter().any(|&i|!t.cols[i].contains(&q)){return false;}
    }
    t.cols.iter().all(|qs|qs.windows(2).all(|p|p[0]<p[1])&&qs[3]<4*m)
}
fn receiver_root(t:&Topology,clues:&[usize])->Option<(Residual,Vec<usize>)>{
    let mut u=vec![true;t.rows.len()];let mut fixed=Vec::new();
    for (cell,&d) in clues.iter().enumerate(){
        if d==0{continue;}
        let i=cell*t.side+d-1;
        for q in t.cols[i]{if !u[q]{return None;}u[q]=false;}
        fixed.push(i);
    }
    let live=t.cols.iter().map(|qs|qs.iter().all(|&q|u[q])).collect();
    Some((Residual{live,uncovered:u},fixed))
}
fn receiver_choices(t:&Topology,s:&Residual,q:usize,w:&mut Work)->Vec<usize>{
    s.live.iter().enumerate().filter_map(|(i,&v)|{
        w.fibre_slots+=1;(v&&t.cols[i].contains(&q)).then_some(i)
    }).collect()
}
fn receiver_select(t:&Topology,s:&Residual,i:usize,w:&mut Work)->Option<Residual>{
    if !s.live.get(i).copied().unwrap_or(false){return None;}
    let mut u=s.uncovered.clone();
    for q in t.cols[i]{if !u[q]{return None;}u[q]=false;}
    let live=s.live.iter().enumerate().map(|(i,&v)|{
        w.mask_slots+=1;v&&t.cols[i].iter().all(|&q|u[q])
    }).collect();
    Some(Residual{live,uncovered:u})
}

// The checker does not call the producer, its component finder, its branch
// chooser, its memo, or its heuristic acquisition. It checks local rules
// with the authoritative incidence. DAG sharing is admitted only at the
// exact same residual mask, and every child ID is strictly earlier.
struct Receiver<'a>{
    t:&'a Topology,p:&'a Proof,left:u64,work:Work,order:usize,
    cache:BTreeMap<usize,(Residual,Witnesses)>,
}
impl Receiver<'_>{
    fn visit(&mut self,id:usize,s:Residual,depth:usize)->Option<Witnesses>{
        if depth>512{return None;}
        if self.left==0{return None;}self.left-=1;
        if let Some((old,ws))=self.cache.get(&id){return (old==&s).then(||ws.clone());}
        let node=self.p.nodes.get(id)?.clone();
        let ws=match node{
            Node::Done=>{
                if s.uncovered.iter().any(|&v|v)||s.live.iter().any(|&v|v){return None;}
                vec![vec![]]
            },
            Node::Dead(q)=>{
                if !s.uncovered.get(q).copied().unwrap_or(false)||!receiver_choices(self.t,&s,q,&mut self.work).is_empty(){return None;}
                vec![]
            },
            Node::Branch{fibre,edges}=>{
                if !s.uncovered.get(fibre).copied().unwrap_or(false)||edges.is_empty(){return None;}
                let all=receiver_choices(self.t,&s,fibre,&mut self.work);
                let mut seen=Vec::new();let mut out=Vec::new();
                for (i,child) in edges{
                    if child>=id||!all.contains(&i)||seen.contains(&i)||out.len()==2{return None;}
                    seen.push(i);
                    let next=receiver_select(self.t,&s,i,&mut self.work)?;
                    plus(&mut out,prepend(self.visit(child,next,depth+1)?,i));
                }
                if out.len()<2&&seen.len()!=all.len(){return None;}
                out
            },
            Node::Split{parts}=>{
                if parts.is_empty(){return None;}
                let mut used=vec![false;s.uncovered.len()];let mut out=vec![vec![]];
                for (part,child) in parts{
                    if child>=id||part.is_empty()||out.is_empty()||part.len()>=s.uncovered.iter().filter(|&&v|v).count(){return None;}
                    let mut inside=vec![false;used.len()];
                    for q in part.iter().copied(){
                        if !s.uncovered.get(q).copied().unwrap_or(false)||used[q]{return None;}
                        inside[q]=true;used[q]=true;
                    }
                    // No edge crosses the proposed cut, independent of BFS.
                    for (i,&v) in s.live.iter().enumerate(){
                        if !v{continue;}
                        let hits=self.t.cols[i].iter().filter(|&&q|inside[q]).count();
                        if hits!=0&&hits!=4{return None;}
                    }
                    let sub=s.sub(self.t,&part,&mut self.work);
                    out=times(&out,&self.visit(child,sub,depth+1)?);
                }
                if !out.is_empty()&&used!=s.uncovered{return None;}
                out
            },
            Node::Band(p)=>band::replay(self.t,&s,self.order,&p,&mut self.left,&mut self.work)?,
            Node::Transfer(p)=>transfer::replay(self.t,&s,self.order,&p,&mut self.left,&mut self.work)?.0,
            Node::Regional(p)=>regional::replay(self.t,&s,self.order,&p,&mut self.left,&mut self.work)?.0,
            Node::QuadraticRegional(p)=>quadratic::replay(self.t,&s,self.order,&p,&mut self.left,&mut self.work)?.0,
            Node::Contract{certificate,child}=>{
                if child>=id||!super::conditional::replay(self.t,&s.live,&s.uncovered,&certificate,&mut self.work.conditional){return None;}
                if certificate.assumed{
                    self.visit(child,s.remove(certificate.candidate,&mut self.work)?,depth+1)?
                }else{
                    let next=receiver_select(self.t,&s,certificate.candidate,&mut self.work)?;
                    prepend(self.visit(child,next,depth+1)?,certificate.candidate)
                }
            }
        };
        self.cache.insert(id,(s,ws.clone()));Some(ws)
    }
}
/// Independent root-to-terminal replay. A rejected or budget-exhausted
/// proof is None, never a negative Sudoku conclusion.
pub fn verify_proof(order:usize,clues:&[usize],p:&Proof,visits:u64)
    ->Option<(Status,Vec<Vec<usize>>)>{
    let m=side_for(order).ok()?;validate(m,clues).ok()?;if order>4{return None;}
    let t=Topology::new(order).ok()?;if !reverse_incidence(&t,order){return None;}
    let w=Work::default();
    let Some((s,fixed))=receiver_root(&t,clues)else{
        return (p.nodes.is_empty()&&p.root==0).then_some((Status::Unsatisfiable,vec![]));
    };
    if p.nodes.is_empty()||p.nodes.len()>MAX_NODES||p.root!=p.nodes.len()-1{return None;}
    let mut r=Receiver{t:&t,p,left:visits,work:w,order,cache:BTreeMap::new()};
    let ws=r.visit(p.root,s,0)?;
    if r.cache.len()!=p.nodes.len(){return None;}
    let b=boards(order,clues,&fixed,ws)?;Some((status(&b),b))
}

// Wire v1: explicit bounded lengths, original coordinates, earlier-child
// indices, and exact signed coefficients. No serialized status is trusted.
const MAX_WIRE:usize=64*1024*1024;
const MAX_NODES:usize=32768;
fn put(out:&mut Vec<u8>,v:usize)->Option<()>{
    out.extend_from_slice(&u32::try_from(v).ok()?.to_le_bytes());Some(())
}
struct Reader<'a>{bytes:&'a[u8],pos:usize}
impl Reader<'_>{
    fn take(&mut self,n:usize)->Option<&[u8]>{
        let end=self.pos.checked_add(n)?;let x=self.bytes.get(self.pos..end)?;self.pos=end;Some(x)
    }
    fn u(&mut self)->Option<usize>{Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)}
    fn tag(&mut self)->Option<u8>{Some(self.take(1)?[0])}
    fn len(&mut self,cap:usize,min_bytes:usize)->Option<usize>{
        let n=self.u()?;
        (n<=cap&&n.checked_mul(min_bytes)?<=self.bytes.len()-self.pos).then_some(n)
    }
}
impl Proof{
    pub fn encode(&self)->Option<Vec<u8>>{
        use super::conditional::End;
        if self.nodes.len()>MAX_NODES{return None;}
        let mut out=b"DSCP\x01".to_vec();put(&mut out,self.nodes.len())?;put(&mut out,self.root)?;
        for node in &self.nodes{
            match node{
                Node::Done=>out.push(0),
                Node::Dead(q)=>{out.push(1);put(&mut out,*q)?;}
                Node::Branch{fibre,edges}=>{
                    out.push(2);put(&mut out,*fibre)?;put(&mut out,edges.len())?;
                    for &(i,c) in edges{put(&mut out,i)?;put(&mut out,c)?;}
                }
                Node::Split{parts}=>{
                    out.push(3);put(&mut out,parts.len())?;
                    for (qs,c) in parts{put(&mut out,qs.len())?;for &q in qs{put(&mut out,q)?;}put(&mut out,*c)?;}
                }
                Node::Band(p)|Node::Transfer(p)|Node::Regional(p)|Node::QuadraticRegional(p)=>{
                    out.push(match node{Node::QuadraticRegional(_)=>8,Node::Regional(_)=>7,Node::Transfer(_)=>6,_=>5});put(&mut out,p.tables.len())?;
                    for table in &p.tables{
                        put(&mut out,table.len())?;
                        for (&key,ws) in table{
                            out.extend_from_slice(&key.to_le_bytes());put(&mut out,ws.len())?;
                            for v in ws{put(&mut out,v.len())?;for &i in v{put(&mut out,i)?;}}
                        }
                    }
                }
                Node::Contract{certificate:c,child}=>{
                    out.push(4);put(&mut out,*child)?;put(&mut out,c.candidate)?;
                    out.push(u8::from(c.assumed));put(&mut out,c.singleton_trace.len())?;
                    for &i in &c.singleton_trace{put(&mut out,i)?;}
                    match &c.end{
                        End::EmptyFibre(q)=>{out.push(0);put(&mut out,*q)?;}
                        End::CellDual(w)=>{out.push(1);put(&mut out,w.len())?;for &v in w{out.extend_from_slice(&v.to_le_bytes());}}
                    }
                }
            }
            if out.len()>MAX_WIRE{return None;}
        }
        Some(out)
    }
    pub fn decode(bytes:&[u8])->Option<Self>{
        use super::conditional::{End,LiteralCertificate};
        if bytes.len()>MAX_WIRE{return None;}
        let mut r=Reader{bytes,pos:0};if r.take(5)?!=b"DSCP\x01"{return None;}
        let n=r.len(MAX_NODES,1)?;let root=r.u()?;
        let mut nodes=Vec::with_capacity(n.min(4096));
        for id in 0..n{
            let node=match r.tag()?{
                0=>Node::Done,
                1=>Node::Dead(r.u()?),
                2=>{
                    let fibre=r.u()?;let k=r.len(16,8)?;let mut edges=Vec::with_capacity(k);
                    for _ in 0..k{let i=r.u()?;let c=r.u()?;if c>=id{return None;}edges.push((i,c));}
                    Node::Branch{fibre,edges}
                }
                3=>{
                    let k=r.len(1024,8)?;let mut parts=Vec::with_capacity(k);
                    for _ in 0..k{
                        let len=r.len(1024,4)?;let mut qs=Vec::with_capacity(len);
                        for _ in 0..len{qs.push(r.u()?);}
                        let c=r.u()?;if c>=id{return None;}parts.push((qs,c));
                    }
                    Node::Split{parts}
                }
                tag @ (5|6|7|8)=>{
                    let n=r.len(3,4)?;let mut tables=Vec::with_capacity(n);
                    for _ in 0..n{
                        let k=r.len(100_000,20)?;let mut table=band::Table::new();
                        for _ in 0..k{
                            let key=u128::from_le_bytes(r.take(16)?.try_into().ok()?);
                            let m=r.len(2,4)?;if m==0{return None;}
                            let mut ws=Vec::with_capacity(m);
                            for _ in 0..m{
                                let len=r.len(27,4)?;let mut v=Vec::with_capacity(len);
                                for _ in 0..len{v.push(r.u()?);}ws.push(v);
                            }
                            if table.insert(key,ws).is_some(){return None;}
                        }
                        tables.push(table);
                    }
                    match tag{8=>Node::QuadraticRegional(band::BandProof{tables}),7=>Node::Regional(band::BandProof{tables}),6=>Node::Transfer(band::BandProof{tables}),_=>Node::Band(band::BandProof{tables})}
                }
                4=>{
                    let child=r.u()?;if child>=id{return None;}
                    let candidate=r.u()?;let assumed=match r.tag()?{0=>false,1=>true,_=>return None};
                    let len=r.len(256,4)?;let mut singleton_trace=Vec::with_capacity(len);
                    for _ in 0..len{singleton_trace.push(r.u()?);}
                    let end=match r.tag()?{
                        0=>End::EmptyFibre(r.u()?),
                        1=>{let len=r.len(1024,8)?;let mut w=Vec::with_capacity(len);
                            for _ in 0..len{w.push(i64::from_le_bytes(r.take(8)?.try_into().ok()?));}End::CellDual(w)},
                        _=>return None,
                    };
                    Node::Contract{certificate:LiteralCertificate{candidate,assumed,singleton_trace,end},child}
                }
                _=>return None,
            };
            nodes.push(node);
        }
        if r.pos!=bytes.len()||(n==0&&root!=0)||(n>0&&root!=n-1){return None;}
        Some(Self{nodes,root})
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn reverse_incidence_control(){
        for order in 1..=4{let t=Topology::new(order).unwrap();assert!(reverse_incidence(&t,order));}
        let mut t=Topology::new(3).unwrap();t.rows[0].swap(0,1);assert!(!reverse_incidence(&t,3));
    }
    #[test]
    fn terminal_replay_and_tampering(){
        for clues in [vec![0;16],vec![1;16],vec![1,2,3,4,3,4,1,2,2,1,4,3,4,3,2,0]]{
            let r=solve_certified(2,&clues,100_000,0).unwrap();
            let p=r.proof.unwrap();
            let bytes=p.encode().unwrap();
            assert_eq!(Proof::decode(&bytes),Some(p.clone()));
            assert!(Proof::decode(&bytes[..bytes.len()-1]).is_none());
            let mut trailing=bytes.clone();trailing.push(0);assert!(Proof::decode(&trailing).is_none());
            assert_eq!(verify_proof(2,&clues,&p,100_000),Some((r.status,r.witnesses)));
            if !p.nodes.is_empty(){
                let mut bad=p.clone();bad.nodes[bad.root]=Node::Done;
                if !clues.iter().all(|&x|x!=0){assert!(verify_proof(2,&clues,&bad,100_000).is_none());}
            }
        }
        assert_eq!(solve_certified(2,&vec![0;16],0,0).unwrap().status,Status::BudgetExhausted);
    }
    #[test]
    fn hard_banded_wire(){
        let clues:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&v|(v-b'0') as usize).collect();
        let r=solve_certified_banded(3,&clues,100_000,0,1_000_000).unwrap();
        assert_eq!(r.status,Status::Unique);
        let p=r.proof.unwrap();
        assert!(p.nodes.iter().any(|v|matches!(v,Node::Band(_))));
        let bytes=p.encode().unwrap();
        let copy=Proof::decode(&bytes).unwrap();
        assert_eq!(verify_proof(3,&clues,&copy,10_000_000),Some((r.status,r.witnesses)));
    }
    #[test]
    fn oracle_against_original(){
        let board=[1,2,3,4,3,4,1,2,2,1,4,3,4,3,2,1];
        for seed in 0..256usize{
            let mut clues=board;
            for (i,d) in clues.iter_mut().enumerate(){if (seed.rotate_left((i%8) as u32)^i*13)&3!=0{*d=0;}}
            if seed%5==0{clues[seed%16]=seed%4+1;}
            let old=super::super::solve(2,&clues,100_000).unwrap();
            let r=solve_certified(2,&clues,100_000,0).unwrap();
            assert_eq!(r.status,old.status);
            assert_eq!(verify_proof(2,&clues,&r.proof.unwrap(),100_000),Some((r.status,r.witnesses)));
        }
    }
}
