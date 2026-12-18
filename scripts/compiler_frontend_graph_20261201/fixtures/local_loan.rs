#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_local_loan(a: u8, b: u8) -> u8 {
    let mut x = a;
    {
        let r = &mut x;
        *r = b;
    }
    x
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    hf_local_loan(1, 2);
    0
}
