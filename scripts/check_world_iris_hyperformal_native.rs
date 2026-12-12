//! Synthetic-only cleartext reference; not a secure matcher or MPC service.
//! Daugman and Bloemen et al. own iris matching and masked trit reduction.
//! Layout pinned to worldcoin/iris-mpc 0036bbabb15b97a0359172b91682b00e2ae442df.
//! Independent DASHI block composition and residual arithmetic.
const N: usize = 12800;
const COLS: usize = 200;
const PAIRS: usize = N / 2;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Score { m: i64, d: i64, s: i64 }
impl Score {
    fn add(self, rhs: Self) -> Self {
        Self { m: self.m + rhs.m, d: self.d + rhs.d, s: self.s + rhs.s }
    }
    fn local(x: i8, y: i8) -> Self {
        let p = i64::from(x) * i64::from(y);
        Self { m: p.abs(), d: i64::from(p == -1), s: p }
    }
    fn margin(self, a: i64, b: i64) -> i64 {
        assert!(0 <= a && a <= b && b <= 65536 && b > 0);
        a*self.m - b*self.d
    }
    fn matches(self, a: i64, b: i64) -> bool {
        self.m > 0 && self.margin(a,b) > 0
    }
}
struct Synthetic {
    bits: Vec<bool>,
    masks: Vec<bool>, // one validity bit per two phase bits
}
impl Synthetic {
    fn trit(&self, i: usize) -> i8 {
        if !self.masks[i/2] { 0 } else if self.bits[i] { -1 } else { 1 }
    }
}
fn shifted(i: usize, r: i32) -> usize {
    let row = i / 800;
    let col = (i % 800) / 4;
    let lane = i % 4;
    let src = (col as i32 - r).rem_euclid(COLS as i32) as usize;
    row*800 + src*4 + lane
}
// Coordinate permutation as documented in pinned galois_engine.rs.
fn remap(i: usize) -> usize {
    let b=i/6400; let w=i%6400/3200; let r1=i%3200/800;
    let c=i%800/4; let r2=i%4;
    800*(4*r2+r1)+4*c+2*w+b
}
fn remapped_shift(i: usize, r: i32) -> usize {
    let col=i%800/4;
    i/800*800 + (col as i32-r).rem_euclid(200) as usize*4 + i%4
}
fn raw_score(x: &Synthetic, y: &Synthetic, r: i32) -> Score {
    let mut m=0; let mut d=0;
    for i in 0..N {
        let j=shifted(i,r);
        if x.masks[i/2] && y.masks[j/2] {
            m+=1; d+=i64::from(x.bits[i]!=y.bits[j]);
        }
    }
    Score { m,d,s:m-2*d }
}
fn block_score(x: &Synthetic, y: &Synthetic, r: i32) -> Score {
    let mut total=Score::default();
    for block in 0..N.div_ceil(9) {
        let mut sub=Score::default();
        for j in 0..9 {
            let i=block*9+j;
            // Seven implicit neutral padding coordinates.
            if i<N { sub=sub.add(Score::local(x.trit(i),y.trit(shifted(i,r)))); }
        }
        total=total.add(sub);
    }
    total
}
fn pair_mask_score(x: &Synthetic, y: &Synthetic, r: i32) -> Score {
    let mut m=0; let mut s=0;
    for i in 0..PAIRS {
        let j=shifted(2*i,r)/2;
        m+=2*i64::from(x.masks[i] && y.masks[j]);
        s+=i64::from(x.trit(2*i))*i64::from(y.trit(2*j));
        s+=i64::from(x.trit(2*i+1))*i64::from(y.trit(2*j+1));
    }
    Score { m, d:(m-s)/2, s }
}
fn clear_ring_score(x: &Synthetic, y: &Synthetic, r: i32) -> Score {
    let mut m=0u16; let mut s=0u16;
    for i in 0..N {
        let j=shifted(i,r);
        let p=(x.trit(i) as i16).wrapping_mul(y.trit(j) as i16);
        s=s.wrapping_add(p as u16);
        m=m.wrapping_add(p.unsigned_abs());
    }
    let m=i64::from(m);
    let s=i64::from(s as i16);
    Score { m, d:(m-s)/2, s }
}
// Reference bound; no early exit, timing or leakage guarantee.
fn enclosure(prefix: Score, remaining: usize, a:i64,b:i64)->(i64,i64) {
    let f=prefix.margin(a,b); let k=remaining as i64;
    (f-k*(b-a), f+k*a)
}
fn random_bit(state:&mut u64)->bool {
    *state ^= *state<<13; *state ^= *state>>7; *state ^= *state<<17;
    *state & 1 != 0
}
fn synthetic(seed:u64)->Synthetic {
    let mut state=seed;
    Synthetic { bits:(0..N).map(|_|random_bit(&mut state)).collect(),
        masks:(0..PAIRS).map(|_|random_bit(&mut state)).collect() }
}
fn main() {
    let mut seen=vec![false;N];
    for i in 0..N {
        let j=remap(i); assert!(j<N && !seen[j]); seen[j]=true;
        for r in -15..=15 {
            assert_eq!(remap(remapped_shift(i,r)),shifted(j,r));
        }
    }
    let mut comparisons=0;
    let mut bounds=0;
    for seed in 1..=16 {
        let x=synthetic(seed); let y=synthetic(seed+100);
        for r in -15..=15 {
            let raw=raw_score(&x,&y,r);
            assert_eq!(raw,block_score(&x,&y,r));
            assert_eq!(raw,pair_mask_score(&x,&y,r));
            assert_eq!(raw,clear_ring_score(&x,&y,r));
            assert_eq!(raw.s+2*raw.d,raw.m);
            for (a,b) in [(0,8),(3,8),(4,8),(8,8),(32768,65536)] {
                assert_eq!(raw.matches(a,b),raw.m>0 && b*raw.s>(b-2*a)*raw.m);
                let signed_margin=(b*raw.s-(b-2*a)*raw.m) as i32;
                assert_eq!(signed_margin>0,raw.matches(a,b));
                let mut prefix=Score::default();
                for i in 0..N {
                    prefix=prefix.add(Score::local(x.trit(i),y.trit(shifted(i,r))));
                    if i%9==8 || i+1==N {
                        let (lo,hi)=enclosure(prefix,N-i-1,a,b);
                        assert!(lo<=raw.margin(a,b) && raw.margin(a,b)<=hi);
                        if lo>0 { assert!(raw.matches(a,b)); }
                        if hi<=0 { assert!(!raw.matches(a,b)); }
                        bounds+=1;
                    }
                }
            }
            comparisons+=1;
        }
    }
    let x=Synthetic{bits:vec![false;N],masks:vec![true;PAIRS]};
    let y=Synthetic{bits:vec![true;N],masks:vec![true;PAIRS]};
    let z=Synthetic{bits:vec![false;N],masks:vec![false;PAIRS]};
    assert_eq!(clear_ring_score(&x,&x,0),Score{m:N as i64,d:0,s:N as i64});
    assert_eq!(clear_ring_score(&x,&y,0),Score{m:N as i64,d:N as i64,s:-(N as i64)});
    assert!(!clear_ring_score(&x,&z,0).matches(3,8));
    println!("layout commuting checks={} synthetic comparisons={} enclosure checks={}",N*31,comparisons,bounds);
}
