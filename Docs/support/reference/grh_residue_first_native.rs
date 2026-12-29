//! Standalone native reference for the original public progression predicate.
//! Johl Brown / DASHI. Not a private-key generator or security claim.
//! Build/test locally: rustc --edition=2021 --test <file> -o /tmp/grh-residue-test
//! Candidate budget counts decisions, not wall time or bit operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Query { pub modulus:u64, pub residue:u64, pub lo:u64, pub hi:u64 }
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResultPage { pub primes:Vec<u64>, pub next:Option<u64>, pub decisions:u64 }

fn prime(n:u64)->bool {
    if n<2 { return false; }
    if n%2==0 { return n==2; }
    let mut d=3u64;
    while d<=n/d {
        if n%d==0 {return false;}
        d+=2;
    }
    true
}
impl Query {
    /// Strict interval (lo, hi]. None means exhausted, never "unknown".
    pub fn first(&self)->Result<Option<u64>, &'static str> {
        if self.modulus==0 || self.lo>self.hi {return Err("invalid query");}
        if self.lo==self.hi {return Ok(None);}
        let start=(self.lo+1).max(2);
        let q=self.modulus;
        let a=self.residue%q;
        let r=start%q;
        let delta=if a>=r {a-r} else {q-(r-a)};
        Ok(start.checked_add(delta).filter(|&n|n<=self.hi))
    }
    /// Cursor is a continuation, not an authenticated receipt of prior coverage.
    /// A complete search must start at first() and preserve every returned page.
    pub fn page(&self, cursor:Option<u64>, budget:u64)->Result<ResultPage,&'static str> {
        let first=self.first()?;
        if let Some(n)=cursor {
            if first.map_or(true,|f|n<f) || n>self.hi || n%self.modulus!=self.residue%self.modulus {
                return Err("invalid cursor");
            }
        }
        let mut next=cursor;
        let mut primes=Vec::new();
        let mut decisions=0;
        while decisions<budget {
            let n=match next {Some(n)=>n,None=>break};
            if prime(n) {primes.push(n);}
            decisions+=1;
            next=n.checked_add(self.modulus).filter(|&v|v<=self.hi);
        }
        Ok(ResultPage{primes,next,decisions})
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn referee(n:u64)->bool {n>=2 && (2..n).all(|d|n%d!=0)}
    #[test] fn full_and_resumed() {
        for q in 1..=64 {for a in 0..q {for (lo,hi) in [(0,128),(19,97),(97,97),(99,101)] {
            let query=Query{modulus:q,residue:a,lo,hi};
            let expected:Vec<_>=(lo+1..=hi).filter(|&n|n%q==a&&referee(n)).collect();
            let mut next=query.first().unwrap();
            let mut got=Vec::new();
            while next.is_some() {
                let p=query.page(next,1).unwrap();
                assert_eq!(p.decisions,1);
                got.extend(p.primes);
                next=p.next;
            }
            assert_eq!(got,expected);
        }}}
    }
    #[test] fn refusal_and_overflow() {
        let q=Query{modulus:8,residue:1,lo:0,hi:9};
        let start=q.first().unwrap();
        assert_eq!(start,Some(9));
        assert_eq!(q.page(start,0).unwrap().next,start);
        let p=q.page(start,1).unwrap();
        assert!(p.primes.is_empty()&&p.next.is_none());
        assert!(q.page(Some(8),1).is_err());
        let edge=Query{modulus:2,residue:0,lo:u64::MAX-2,hi:u64::MAX};
        let p=edge.page(edge.first().unwrap(),1).unwrap();
        assert_eq!(p.decisions,1);assert!(p.next.is_none());
        assert!(Query{modulus:0,residue:0,lo:0,hi:1}.first().is_err());
    }
}
