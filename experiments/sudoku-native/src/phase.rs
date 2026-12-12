//! Exact C3^6 character phase carrier over Z[omega], omega²+omega+1=0.
//! The forward transform is unnormalized. Inverse divides by 729.
//! This is a reference receiver, not yet a spectral search producer.
use super::{verify,InputError};

const N:usize=729;
const OBS:[usize;4]=[15,51,60,53];

#[derive(Debug,Default,Clone,Copy,PartialEq,Eq)]
pub struct Eisenstein { pub a:i64, pub b:i64 }

impl Eisenstein{
    fn add(self,r:Self)->Self{Self{a:self.a+r.a,b:self.b+r.b}}
    fn omega(self)->Self{Self{a:-self.b,b:self.a-self.b}}
    fn omega2(self)->Self{self.omega().omega()}
}

fn transform(mut x:Vec<Eisenstein>,inverse:bool)->Vec<Eisenstein>{
    let mut stride=1;
    for _ in 0..6{
        let block=stride*3;
        for base in (0..N).step_by(block){
            for j in 0..stride{
                let (a,b,c)=(x[base+j],x[base+j+stride],x[base+j+2*stride]);
                let lo=a.add(b.omega2()).add(c.omega());
                let hi=a.add(b.omega()).add(c.omega2());
                x[base+j]=a.add(b).add(c);
                x[base+j+stride]=if inverse{hi}else{lo};
                x[base+j+2*stride]=if inverse{lo}else{hi};
            }
        }
        stride=block;
    }
    x
}

pub fn ternary_forward(x:&[u8])->Result<Vec<Eisenstein>,InputError>{
    if x.len()!=N{return Err(InputError::WrongLength);}
    if x.iter().any(|&v|v>1){return Err(InputError::InvalidDigit);}
    Ok(transform(x.iter().map(|&v|Eisenstein{a:v as i64,b:0}).collect(),false))
}

fn valid_coefficients(z:&[Eisenstein])->bool{
    z.len()==N && z.iter().all(|v|(-729..=729).contains(&v.a)&&(-729..=729).contains(&v.b))
}

fn support(mut i:usize)->usize{
    let mut mask=0;
    for a in (0..6).rev(){if i%3!=0{mask|=1<<a;}i/=3;}
    mask
}

/// Exact linear phase receiver: DC is 81, all other observed characters zero.
/// Alone this is not a Boolean/clue receiver.
pub fn ternary_zero_residual(z:&[Eisenstein])->bool{
    if !valid_coefficients(z)||z[0]!=(Eisenstein{a:81,b:0}){return false;}
    for (i,&v) in z.iter().enumerate().skip(1){
        let s=support(i);
        if OBS.iter().any(|&t|s&t==s)&&v!=Eisenstein::default(){return false;}
    }
    true
}

/// Exact convolution-idempotence receiver via inverse transform.
/// Inverse numerator must be literally 0 or 729 in Z[omega], not rounded.
pub fn ternary_inverse_boolean(z:&[Eisenstein])->Option<Vec<u8>>{
    if !valid_coefficients(z){return None;}
    transform(z.to_vec(),true).into_iter().map(|v|{
        if v.b!=0{return None;}
        match v.a{0=>Some(0),729=>Some(1),_=>None}
    }).collect()
}

/// Spectral solution receiver includes Boolean inverse and original clues.
/// Does not rely on a scalar energy or on a particular spectral producer.
pub fn verify_ternary_solution(clues:&[usize],z:&[Eisenstein])->bool{
    if !ternary_zero_residual(z){return false;}
    let Some(x)=ternary_inverse_boolean(z) else{return false;};
    let mut board=vec![0;81];
    for (i,&v) in x.iter().enumerate(){
        if v==1{
            if board[i/9]!=0{return false;}
            board[i/9]=i%9+1;
        }
    }
    verify(3,clues,&board)
}

/// Relative character delta for one Boolean candidate toggle. No admission
/// of a toggle is implied: callers must preserve the original mask/selection.
pub fn ternary_toggle(z:&mut [Eisenstein],candidate:usize,select:bool)->bool{
    if !valid_coefficients(z)||candidate>=N{return false;}
    let sign=if select{1}else{-1};
    let mut next=z.to_vec();
    for (k,v) in next.iter_mut().enumerate(){
        let (mut a,mut b,mut dot)=(k,candidate,0);
        for _ in 0..6{dot+=(a%3)*(b%3);a/=3;b/=3;}
        let phase=match dot%3{
            0=>Eisenstein{a:sign,b:0},
            1=>Eisenstein{a:-sign,b:-sign},
            _=>Eisenstein{a:0,b:sign},
        };
        *v=v.add(phase);
    }
    if !valid_coefficients(&next){return false;}
    z.copy_from_slice(&next);true
}

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn roundtrip_phase_and_clue_receiver(){
        let mut x=vec![0;N];let mut clues=vec![0;81];
        for r in 0..9{for c in 0..9{
            let d=(r*3+r/3+c)%9;
            x[(r*9+c)*9+d]=1;
            if (r+c)%3==0{clues[r*9+c]=d+1;}
        }}
        let z=ternary_forward(&x).unwrap();
        assert!(ternary_zero_residual(&z));
        assert_eq!(ternary_inverse_boolean(&z),Some(x.clone()));
        assert!(verify_ternary_solution(&clues,&z));
        clues[0]=2;assert!(!verify_ternary_solution(&clues,&z));
        let mut fractional=vec![Eisenstein::default();N];fractional[0]=Eisenstein{a:81,b:0};
        assert!(ternary_zero_residual(&fractional));
        assert!(ternary_inverse_boolean(&fractional).is_none());
        let mut bad=z.clone();bad[364].a+=1;
        assert!(ternary_zero_residual(&bad));
        assert!(ternary_inverse_boolean(&bad).is_none());
    }
    #[test]
    fn exact_relative_toggle(){
        let mut x=vec![0;N];let mut z=ternary_forward(&x).unwrap();
        for i in [0,1,80,81,364,728]{
            assert!(ternary_toggle(&mut z,i,true));x[i]=1;
            assert_eq!(z,ternary_forward(&x).unwrap());
        }
        for i in [728,364,0]{
            assert!(ternary_toggle(&mut z,i,false));x[i]=0;
            assert_eq!(z,ternary_forward(&x).unwrap());
        }
        assert_eq!(ternary_inverse_boolean(&z),Some(x));
    }
}
