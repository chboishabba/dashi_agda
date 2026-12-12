//! Box-level joint row/column interface, bidirectional semijoin and
//! non-backtracking sparse coefficient contraction. Each filter deletes
//! only keys absent from an exact line complement join.
use super::*;
use super::transfer::{self,Coeff,Relation,Support,TransferReport};
use std::collections::{BTreeMap,BTreeSet};
type BoxRelation=BTreeMap<(u128,u128),Coeff>;
type Group=BTreeMap<u128,Vec<(u128,Coeff)>>;
const CAP:usize=50_000;

fn masks(t:&Topology,s:&Residual,order:usize,b:usize,reverse:bool)->(Vec<usize>,Vec<usize>){
    let n=t.side;let h=n*n;let (br,bc)=(b/order,b%order);
    let mut cells:Vec<usize>=(0..n).map(|i|(br*order+i/order)*n+bc*order+i%order)
        .filter(|&q|s.uncovered[q]).collect();
    if reverse{cells.reverse();}
    let req=(3*h+b*n..3*h+(b+1)*n).filter(|&q|s.uncovered[q]).collect();
    (cells,req)
}
// Each uncovered digit in this box has exactly one row marker and
// exactly one column marker. Their intersection is the sole candidate.
// Therefore a FULL joint box key has coefficient zero or one.
fn decode_key(t:&Topology,s:&Residual,order:usize,b:usize,row:u128,col:u128)->Option<Vec<usize>>{
    let n=t.side;let h=n*n;let (br,bc)=(b/order,b%order);
    let (cells,required)=masks(t,s,order,b,false);
    let mut used=vec![false;h];let mut ws=Vec::new();
    let (mut rr,mut cc)=(0u128,0u128);
    for q in required{
        let d=(q-3*h)%n;
        let mut rs=(br*order..(br+1)*order).filter(|&r|row&(1u128<<(r*n+d))!=0);
        let mut cs=(bc*order..(bc+1)*order).filter(|&c|col&(1u128<<(c*n+d))!=0);
        let r=rs.next()?;let c=cs.next()?;
        if rs.next().is_some()||cs.next().is_some(){return None;}
        let cell=r*n+c;let i=cell*n+d;
        if used[cell]||!s.uncovered[cell]||!s.live[i]||!t.cols[i].contains(&q){return None;}
        used[cell]=true;rr|=1u128<<(r*n+d);cc|=1u128<<(c*n+d);ws.push(i);
    }
    if rr!=row||cc!=col||ws.len()!=cells.len()||cells.iter().any(|&q|!used[q]){return None;}
    ws.sort_unstable();Some(ws)
}
/// Selected exact full box coefficient after the deterministic singleton
/// prefix. Masks use original row-digit/column-digit addresses (0..side²).
/// Some(witness) means coefficient 1; None means 0 (or inconsistent clues).
pub fn selected_box_coefficient(order:usize,clues:&[usize],b:usize,row:u128,col:u128)
    ->Result<Option<Vec<usize>>,InputError>{
    let n=side_for(order)?;validate(n,clues)?;
    if order>3||b>=order*order{return Err(InputError::UnsupportedOrder);}
    let t=Topology::new(order)?;let mut w=Work::default();
    let Some((mut s,_))=clues_root(&t,clues,&mut w)else{return Ok(None);};
    loop{
        match s.best(&t,&mut w){
            Some((_,v)) if v.is_empty()=>return Ok(None),
            Some((_,v)) if v.len()==1=>s=s.choose(&t,v[0],&mut w).expect("singleton"),
            _=>break,
        }
    }
    Ok(decode_key(&t,&s,order,b,row,col))
}
fn box_relation(t:&Topology,s:&Residual,order:usize,b:usize,reverse:bool,left:&mut u64,w:&mut Work)
    ->Option<BoxRelation>{
    let h=t.side*t.side;
    let (cells,req)=masks(t,s,order,b,false);
    // Independent incidence orientation: produce by cells, replay by
    // uncovered box-digit fibres, retiring cells rather than digits.
    let layer=if reverse{
        let mut digits=req;digits.reverse();
        transfer::region_layer(t,s,&digits,&cells,left,w)?
    }else{transfer::region_layer(t,s,&cells,&req,left,w)?};
    let mut result=BoxRelation::new();
    for (key,v) in layer{
        transfer::charge(left)?;w.regional_box_keys+=1;
        let (mut r,mut c)=(0u128,0u128);
        for q in 0..4*h{
            if !transfer::test(&key,q){continue;}
            if (h..2*h).contains(&q){r|=1u128<<(q-h);}
            else if (2*h..3*h).contains(&q){c|=1u128<<(q-2*h);}
            else{return None;}
        }
        let witness=decode_key(t,s,order,b,r,c)?;
        *left=left.checked_sub((h+witness.len()) as u64)?;
        w.regional_inverse_slots+=(h+witness.len()) as u64;
        if v.ws!=vec![witness.clone()]{return None;}
        let mut bits=[0u64;12];
        for i in witness{bits[i/64]|=1u64<<(i%64);}
        if v.support!=bits{return None;}
        if result.insert((r,c),v).is_some(){return None;}
    }
    Some(result)
}
fn target(t:&Topology,s:&Residual,order:usize,g:usize,col:bool)->u128{
    let n=t.side;let h=n*n;let offset=if col{2*h}else{h};
    (g*order*n..(g+1)*order*n).fold(0,|m,q|if s.uncovered[offset+q]{m|(1u128<<q)}else{m})
}
// Exact compatible tuples, charged complement lookup. Input sets are
// projected keys, not independent coordinate marginals.
fn tuples<F>(sets:&[BTreeSet<u128>],full:u128,left:&mut u64,w:&mut Work,mut f:F)->Option<()>
where F:FnMut(&[(usize,u128)],&mut u64,&mut Work)->Option<()>{
    if sets.iter().any(BTreeSet::is_empty){return Some(());}
    let mut ix:Vec<usize>=(0..sets.len()).collect();ix.sort_by_key(|&i|sets[i].len());
    match ix.len(){
        1=>{transfer::charge(left)?;w.regional_line_checks+=1;
            if sets[ix[0]].contains(&full){f(&[(ix[0],full)],left,w)?;}},
        2=>for &a in &sets[ix[0]]{
            transfer::charge(left)?;w.regional_line_checks+=1;
            if a&!full!=0{continue;}
            let b=full^a;
            if sets[ix[1]].contains(&b){f(&[(ix[0],a),(ix[1],b)],left,w)?;}
        },
        3=>for &a in &sets[ix[0]]{for &b in &sets[ix[1]]{
            transfer::charge(left)?;w.regional_line_checks+=1;
            if a&b!=0||(a|b)&!full!=0{continue;}
            let c=full^(a|b);
            if sets[ix[2]].contains(&c){f(&[(ix[0],a),(ix[1],b),(ix[2],c)],left,w)?;}
        }},
        _=>return None,
    }
    Some(())
}
fn project_keys(boxes:&[BoxRelation],ids:&[usize],col:bool,left:&mut u64,w:&mut Work)->Option<Vec<BTreeSet<u128>>>{
    let mut sets=Vec::new();
    for &i in ids{
        let mut keys=BTreeSet::new();
        for &(r,c) in boxes[i].keys(){
            transfer::charge(left)?;w.regional_filter_slots+=1;
            keys.insert(if col{c}else{r});
        }
        sets.push(keys);
    }
    Some(sets)
}
fn semijoin_sweep(t:&Topology,s:&Residual,order:usize,boxes:&mut [BoxRelation],left:&mut u64,w:&mut Work)->Option<()>{
    loop{
        w.regional_passes+=1;let mut changed=false;
        for col in [false,true]{
            for g in 0..order{
                let ids:Vec<usize>=(0..order).map(|j|if col{j*order+g}else{g*order+j}).collect();
                let sets=project_keys(boxes,&ids,col,left,w)?;
                let mut ok:Vec<BTreeSet<u128>>=(0..order).map(|_|BTreeSet::new()).collect();
                tuples(&sets,target(t,s,order,g,col),left,w,|keys,_,_|{
                    for &(i,k) in keys{ok[i].insert(k);}Some(())
                })?;
                for (j,&i) in ids.iter().enumerate(){
                    let before=boxes[i].len();
                    *left=left.checked_sub(before as u64)?;w.regional_filter_slots+=before as u64;
                    boxes[i].retain(|&(r,c),_|ok[j].contains(&(if col{c}else{r})));
                    let removed=before-boxes[i].len();w.regional_removed+=removed as u64;
                    changed|=removed>0;
                }
            }
        }
        if !changed{return Some(());}
    }
}
// Reverse demand on exact projected keys, not on a box-wide dirty flag.
// A line is fixed after its own exact semijoin. Only an opposite
// projection whose LAST supporting joint key disappears wakes its line.
// This is the finite native instance of the PNP cached-demand geometry.
fn decrement(m:&mut BTreeMap<u128,usize>,key:u128)->Option<bool>{
    let n=m.get_mut(&key)?;
    *n=n.checked_sub(1)?;
    if *n==0{m.remove(&key);Some(true)}else{Some(false)}
}
fn semijoin(t:&Topology,s:&Residual,order:usize,boxes:&mut [BoxRelation],left:&mut u64,w:&mut Work)->Option<()>{
    use std::collections::VecDeque;
    let mut counts:Vec<[BTreeMap<u128,usize>;2]>=(0..boxes.len())
        .map(|_|[BTreeMap::new(),BTreeMap::new()]).collect();
    for (i,box_keys) in boxes.iter().enumerate(){
        for &(r,c) in box_keys.keys(){
            *left=left.checked_sub(2)?;w.regional_projection_slots+=2;
            *counts[i][0].entry(r).or_default()+=1;
            *counts[i][1].entry(c).or_default()+=1;
        }
    }
    let mut queue:VecDeque<usize>=(0..2*order).collect();
    let mut queued=vec![true;2*order];w.regional_queue_pushes+=2*order as u64;
    while let Some(line)=queue.pop_front(){
        transfer::charge(left)?;w.regional_line_wakes+=1;queued[line]=false;
        let axis=line/order;let g=line%order;let col=axis==1;
        let ids:Vec<usize>=(0..order).map(|j|if col{j*order+g}else{g*order+j}).collect();
        let mut sets=Vec::new();
        for &i in &ids{
            let len=counts[i][axis].len() as u64;
            *left=left.checked_sub(len)?;w.regional_projection_slots+=len;
            sets.push(counts[i][axis].keys().copied().collect::<BTreeSet<_>>());
        }
        let mut ok:Vec<BTreeSet<u128>>=(0..order).map(|_|BTreeSet::new()).collect();
        tuples(&sets,target(t,s,order,g,col),left,w,|keys,left,w|{
            for &(i,k) in keys{
                transfer::charge(left)?;w.regional_projection_slots+=1;
                ok[i].insert(k);
            }Some(())
        })?;
        for (j,&i) in ids.iter().enumerate(){
            let before=boxes[i].len() as u64;
            *left=left.checked_sub(before)?;w.regional_filter_slots+=before;
            let bad:Vec<(u128,u128)>=boxes[i].keys().copied()
                .filter(|&(r,c)|!ok[j].contains(&(if col{c}else{r}))).collect();
            for key @ (r,c) in bad{
                *left=left.checked_sub(2)?;w.regional_projection_slots+=2;
                boxes[i].remove(&key)?;w.regional_removed+=1;
                let died=[decrement(&mut counts[i][0],r)?,decrement(&mut counts[i][1],c)?];
                w.regional_projection_zeroes+=died.iter().filter(|&&v|v).count() as u64;
                if died[1-axis]{
                    let other=if col{i/order}else{order+i%order};
                    if !queued[other]{
                        queued[other]=true;queue.push_back(other);w.regional_queue_pushes+=1;
                    }
                }
            }
        }
    }
    Some(())
}
fn product_add(out:&mut Relation,key:u128,ws:Witnesses,support:Support,left:&mut u64,w:&mut Work)->Option<()>{
    transfer::charge(left)?;w.regional_products+=1;
    if let Some(v)=out.get_mut(&key){plus(&mut v.ws,ws);transfer::union(&mut v.support,&support);}
    else{if out.len()>=CAP{return None;}out.insert(key,Coeff{ws,support});}
    Some(())
}
// Join horizontal line of boxes by full row-digit mask. Column masks
// occupy disjoint stacks, so concatenating them introduces no collision.
fn bands(t:&Topology,s:&Residual,order:usize,boxes:&[BoxRelation],left:&mut u64,w:&mut Work)->Option<Vec<Relation>>{
    let mut result=Vec::new();
    for b in 0..order{
        let mut groups:Vec<Group>=Vec::new();
        for c in 0..order{
            let mut g=Group::new();
            for (&(r,k),v) in &boxes[b*order+c]{
                transfer::charge(left)?;w.regional_filter_slots+=1;
                g.entry(r).or_default().push((k,v.clone()));
            }
            groups.push(g);
        }
        let sets:Vec<BTreeSet<u128>>=groups.iter().map(|g|g.keys().copied().collect()).collect();
        let mut out=Relation::new();
        tuples(&sets,target(t,s,order,b,false),left,w,|keys,left,w|{
            let lists:Vec<&Vec<(u128,Coeff)>>=keys.iter().map(|&(i,k)|&groups[i][&k]).collect();
            match lists.len(){
                1=>for (a,x) in lists[0]{product_add(&mut out,*a,x.ws.clone(),x.support,left,w)?;},
                2=>for (a,x) in lists[0]{for (b,y) in lists[1]{
                    if a&b!=0{return None;}
                    let mut u=x.support;transfer::union(&mut u,&y.support);
                    product_add(&mut out,a|b,times(&x.ws,&y.ws),u,left,w)?;
                }},
                3=>for (a,x) in lists[0]{for (b,y) in lists[1]{for (c,z) in lists[2]{
                    if a&b!=0||(a|b)&c!=0{return None;}
                    let mut u=x.support;transfer::union(&mut u,&y.support);transfer::union(&mut u,&z.support);
                    product_add(&mut out,a|b|c,times(&times(&x.ws,&y.ws),&z.ws),u,left,w)?;
                }}},
                _=>return None,
            }
            Some(())
        })?;
        result.push(out);
    }
    Some(result)
}
pub(super) fn compile(t:&Topology,s:&Residual,order:usize,reverse:bool,left:&mut u64,w:&mut Work)->Option<Vec<Relation>>{
    compile_filtered(t,s,order,reverse,left,w,|_,_,_,_|Some(true))
}
pub(super) fn compile_filtered<F>(t:&Topology,s:&Residual,order:usize,reverse:bool,left:&mut u64,w:&mut Work,mut keep:F)->Option<Vec<Relation>>
where F:FnMut(usize,&[usize],&mut u64,&mut Work)->Option<bool>{
    if !(1..=3).contains(&order){return None;}
    let mut boxes=Vec::new();
    for b in 0..order*order{
        let box_keys=box_relation(t,s,order,b,reverse,left,w)?;
        let mut filtered=BoxRelation::new();
        for (k,v) in box_keys{
            transfer::charge(left)?;
            if keep(b,v.ws.first()?,left,w)?{filtered.insert(k,v);}
        }
        boxes.push(filtered);
    }
    if reverse{semijoin_sweep(t,s,order,&mut boxes,left,w)?;}else{semijoin(t,s,order,&mut boxes,left,w)?;}
    bands(t,s,order,&boxes,left,w)
}
pub(super) fn finish(t:&Topology,s:&Residual,rs:&[Relation],left:&mut u64,w:&mut Work)
    ->Option<(band::BandProof,Witnesses,Support)>{
    let tables=transfer::tables(rs);
    let (ws,bits)=transfer::evaluate(t,s,rs,&tables,left,w)?;
    Some((band::BandProof{tables},ws,bits))
}
pub(super) fn replay(t:&Topology,s:&Residual,order:usize,p:&band::BandProof,left:&mut u64,w:&mut Work)
    ->Option<(Witnesses,Support)>{
    let rs=compile(t,s,order,true,left,w)?;
    replay_relations(t,s,order,p,&rs,left,w)
}
pub(super) fn replay_relations(t:&Topology,s:&Residual,order:usize,p:&band::BandProof,rs:&[Relation],left:&mut u64,w:&mut Work)->Option<(Witnesses,Support)>{
    if rs.len()!=p.tables.len(){return None;}
    for (b,(r,tab)) in rs.iter().zip(&p.tables).enumerate(){
        if r.len()!=tab.len(){return None;}
        let local=band::sub(t,s,order,b);
        for (&k,ws) in tab{
            transfer::charge(left)?;w.transfer_replay_keys+=1;
            if !(1..=2).contains(&ws.len())||r.get(&k)?.ws.len()!=ws.len(){return None;}
            let mut seen=Vec::new();
            for v in ws{
                if !band::local_witness(t,&local,k,v){return None;}
                let mut v=v.clone();v.sort_unstable();
                if seen.contains(&v){return None;}seen.push(v);
            }
        }
    }
    transfer::evaluate(t,s,rs,&p.tables,left,w)
}
// Exact factor key, independent of the rest of the puzzle. Local
// live IDs already encode exclusion by external clues. Cache only
// unfiltered relations: a semijoin exclusion must never survive rollback.
#[derive(PartialEq,Eq)]
struct BoxKey {cells:Vec<usize>,required:Vec<usize>,live:Vec<usize>}
struct Entry{key:BoxKey,relation:std::sync::Arc<BoxRelation>}
pub struct RegionalSession{order:usize,entries:Vec<Vec<Entry>>}
impl RegionalSession{
    pub fn new(order:usize)->Result<Self,InputError>{
        if !(1..=3).contains(&order){return Err(InputError::UnsupportedOrder);}
        Ok(Self{order,entries:(0..order*order).map(|_|Vec::new()).collect()})
    }
    pub fn solve(&mut self,clues:&[usize],budget:u64)->Result<TransferReport,InputError>{
        let order=self.order;
        transfer::solve_terminal(order,clues,budget,|t,s,left,w|{
            let mut boxes=Vec::new();
            for b in 0..order*order{
                let (cells,required)=masks(t,s,order,b,false);
                let mut live=Vec::new();
                for &q in &cells{for &i in &t.rows[q]{
                    transfer::charge(left)?;w.regional_cache_slots+=1;
                    if s.live[i]{live.push(i);}
                }}
                let key=BoxKey{cells,required,live};
                let entries=&mut self.entries[b];
                let mut hit=None;
                for (j,e) in entries.iter().enumerate(){
                    let cost=(key.cells.len()+key.required.len()+key.live.len()) as u64;
                    *left=left.checked_sub(cost)?;w.regional_cache_slots+=cost;
                    if e.key==key{hit=Some(j);break;}
                }
                let relation=if let Some(j)=hit{
                    let e=entries.remove(j);let r=e.relation.clone();entries.push(e);
                    w.regional_cache_hits+=1;r
                }else{
                    w.regional_cache_misses+=1;
                    let a=box_relation(t,s,order,b,false,left,w)?;
                    let z=box_relation(t,s,order,b,true,left,w)?;
                    if a.len()!=z.len(){return None;}
                    for (k,v) in &a{
                        transfer::charge(left)?;w.transfer_replay_keys+=1;
                        let other=z.get(k)?;
                        if v.ws.len()!=other.ws.len()||v.support!=other.support{return None;}
                    }
                    let r=std::sync::Arc::new(a);
                    if entries.len()==2{entries.remove(0);w.regional_cache_evictions+=1;}
                    entries.push(Entry{key,relation:r.clone()});r
                };
                *left=left.checked_sub(relation.len() as u64)?;
                w.regional_cache_slots+=relation.len() as u64;
                boxes.push(relation.as_ref().clone());
            }
            semijoin(t,s,order,&mut boxes,left,w)?;
            let rs=bands(t,s,order,&boxes,left,w)?;
            let (p,ws,bits)=finish(t,s,&rs,left,w)?;
            Some((Node::Regional(p),ws,bits))
        })
    }
}
// Coarse acquisition: each uncovered box digit chooses a live row
// (or column). The number of digits assigned to that line is exactly
// its uncovered cell count. This necessary projection is cheaper than
// constructing every joint key; no marginal is treated as sufficient.
fn axis_relation(t:&Topology,s:&Residual,order:usize,b:usize,col:bool,left:&mut u64,w:&mut Work)
    ->Option<BTreeSet<u128>>{
    let n=t.side;let h=n*n;let (br,bc)=(b/order,b%order);
    let (cells,required)=masks(t,s,order,b,false);
    let mut capacity=vec![0usize;order];
    for &q in &cells{capacity[if col{q%n-bc*order}else{q/n-br*order}]+=1;}
    if required.len()!=cells.len(){return Some(BTreeSet::new());}
    let start=if col{bc*order}else{br*order};
    let offset=if col{2*h}else{h};
    let mut keys=BTreeSet::from([0u128]);
    for q in required{
        let mut terms=BTreeSet::new();
        for &i in &t.rows[q]{
            transfer::charge(left)?;w.regional_filter_slots+=1;
            if s.live[i]{
                let p=t.cols[i][if col{2}else{1}]-offset;
                terms.insert(p);
            }
        }
        let mut next=BTreeSet::new();
        for &key in &keys{for &p in &terms{
            transfer::charge(left)?;w.interface_transitions+=1;
            let line=p/n;
            if line<start||line>=start+order{return None;}
            let line_mask=((1u128<<n)-1)<<(line*n);
            if (key&line_mask).count_ones() as usize>=capacity[line-start]{continue;}
            if key&(1u128<<p)!=0{return None;}
            if next.len()>=CAP&&!next.contains(&(key|(1u128<<p))){return None;}
            next.insert(key|(1u128<<p));
        }}
        keys=next;
        if keys.is_empty(){break;}
    }
    w.interface_keys+=keys.len() as u64;
    Some(keys)
}

fn interface_compile(t:&Topology,s:&Residual,order:usize,left:&mut u64,w:&mut Work)->Option<Vec<Relation>>{
    if !(1..=3).contains(&order){return None;}
    let mut axes=Vec::new();
    for b in 0..order*order{
        axes.push([axis_relation(t,s,order,b,false,left,w)?,axis_relation(t,s,order,b,true,left,w)?]);
    }
    for axis in 0..2{
        for g in 0..order{
            let ids:Vec<usize>=(0..order).map(|j|if axis==1{j*order+g}else{g*order+j}).collect();
            let mut sets=Vec::new();
            for &i in &ids{
                *left=left.checked_sub(axes[i][axis].len() as u64)?;
                w.regional_filter_slots+=axes[i][axis].len() as u64;
                sets.push(axes[i][axis].clone());
            }
            let mut ok:Vec<BTreeSet<u128>>=(0..order).map(|_|BTreeSet::new()).collect();
            tuples(&sets,target(t,s,order,g,axis==1),left,w,|keys,_,_|{
                for &(i,k) in keys{ok[i].insert(k);}Some(())
            })?;
            for (j,&i) in ids.iter().enumerate(){
                w.interface_removed+=(axes[i][axis].len()-ok[j].len()) as u64;
                axes[i][axis]=std::mem::take(&mut ok[j]);
            }
        }
    }
    let mut boxes=Vec::new();
    for (b,[rs,cs]) in axes.into_iter().enumerate(){
        let mut relation=BoxRelation::new();
        for &r in &rs{for &c in &cs{
            transfer::charge(left)?;w.interface_decode_attempts+=1;
            let cost=(t.side*t.side+t.side) as u64;
            *left=left.checked_sub(cost)?;w.regional_inverse_slots+=cost;
            if let Some(witness)=decode_key(t,s,order,b,r,c){
                if relation.len()>=CAP{return None;}
                let mut support=[0u64;12];
                for &i in &witness{support[i/64]|=1u64<<(i%64);}
                relation.insert((r,c),Coeff{ws:vec![witness],support});
                w.regional_box_keys+=1;
            }
        }}
        boxes.push(relation);
    }
    semijoin(t,s,order,&mut boxes,left,w)?;
    bands(t,s,order,&boxes,left,w)
}

/// Acquire necessary one-axis keys, contract full line compatibility,
/// decode the remaining joint keys directly, then replay independently
/// by the original digit-first regional transfer. No speculative
/// assignment traversal. Budget refusal is not a Sudoku conclusion.
pub fn solve_interface(order:usize,clues:&[usize],budget:u64)->Result<TransferReport,InputError>{
    transfer::solve_terminal(order,clues,budget,|t,s,left,w|{
        let rs=interface_compile(t,s,order,left,w)?;
        let (p,ws,bits)=finish(t,s,&rs,left,w)?;
        let (checked,other)=replay(t,s,order,&p,left,w)?;
        if checked!=ws||other!=bits{return None;}
        Some((Node::Regional(p),ws,bits))
    })
}

pub fn solve_regional(order:usize,clues:&[usize],budget:u64)->Result<TransferReport,InputError>{
    transfer::solve_terminal(order,clues,budget,|t,s,left,w|{
        let rs=compile(t,s,order,false,left,w)?;
        let (p,ws,bits)=finish(t,s,&rs,left,w)?;
        let (checked,other)=replay(t,s,order,&p,left,w)?;
        if checked!=ws||other!=bits{return None;}
        Some((Node::Regional(p),ws,bits))
    })
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn selected_box_coefficient_direct_inverse(){
        // In the empty 4x4 top-left box, select digits 1,2 on row0
        // and 3,4 on row1; digits 1,3 on col0 and 2,4 on col1.
        let r=(1u128<<0)|(1u128<<1)|(1u128<<6)|(1u128<<7);
        let c=(1u128<<0)|(1u128<<2)|(1u128<<5)|(1u128<<7);
        assert_eq!(selected_box_coefficient(2,&[0;16],0,r,c).unwrap(),Some(vec![0,5,18,23]));
        assert_eq!(selected_box_coefficient(2,&[0;16],0,r,c^1).unwrap(),None);
        // If both digits 1 and 2 are assigned to the same row and
        // column, the inverse collides at a cell.
        assert_eq!(selected_box_coefficient(2,&[0;16],0,r,r).unwrap(),None);
    }
    #[test]
    fn hard_bidirectional_box_filter(){
        let clues:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&d|(d-b'0')as usize).collect();
        let r=solve_regional(3,&clues,10_000_000).unwrap();
        assert_eq!(r.status,Status::Unique);assert_eq!(r.support.iter().filter(|&&v|v).count(),81);
        assert!(r.work.regional_removed>0);
        let p=r.proof.unwrap();let bytes=p.encode().unwrap();
        let copy=Proof::decode(&bytes).unwrap();
        assert_eq!(transfer::verify_transfer_support(3,&clues,&copy,10_000_000),Some((r.status,r.witnesses,r.support)));
    }
    #[test]
    fn box_session_reopens_original_unfiltered_factors(){
        let mut session=RegionalSession::new(2).unwrap();
        let a=[0;16];let mut b=a;b[0]=1;
        let original=session.solve(&a,1_000_000).unwrap();
        let warm=session.solve(&a,1_000_000).unwrap();
        assert_eq!(warm.work.regional_cache_hits,4);
        assert_eq!(warm.work.transfer_transitions,0);
        let changed=session.solve(&b,1_000_000).unwrap();
        assert_eq!(changed.support,solve_regional(2,&b,1_000_000).unwrap().support);
        let restored=session.solve(&a,1_000_000).unwrap();
        assert_eq!(restored.work.regional_cache_hits,4);assert_eq!(restored.support,original.support);
        assert_eq!(transfer::verify_transfer_support(2,&a,&restored.proof.unwrap(),1_000_000),Some((restored.status,restored.witnesses,restored.support)));
    }
    #[test]
    fn interface_first_matches_original_regional(){
        let hard:Vec<usize>=b"100007090030020008009600500005300900010080002600004000300000010040000007007000300".iter().map(|&d|(d-b'0')as usize).collect();
        for (order,clues) in [(2,vec![0;16]),(2,b"1003200000000000".iter().map(|&d|(d-b'0')as usize).collect()),(3,hard)]{
            let a=solve_interface(order,&clues,10_000_000).unwrap();
            let b=solve_regional(order,&clues,10_000_000).unwrap();
            assert_eq!(a.status,b.status);assert_eq!(a.support,b.support);
            let p=a.proof.unwrap();
            assert_eq!(transfer::verify_transfer_support(order,&clues,&p,10_000_000),Some((a.status,a.witnesses,a.support)));
        }
    }
    #[test]
    fn empty_four_and_collision(){
        for clues in [vec![0;16],b"1003200000000000".iter().map(|&v|(v-b'0')as usize).collect()]{
            let a=solve_regional(2,&clues,1_000_000).unwrap();
            let b=transfer::solve_transfer(2,&clues,1_000_000).unwrap();
            assert_eq!(a.status,b.status);assert_eq!(a.support,b.support);
        }
    }
}
