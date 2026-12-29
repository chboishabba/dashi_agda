#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_memory_join(a: u8, i: u8, v: u8) -> u8 {
    let mut first = [0u8; 3];
    let mut second = [0u8; 1];
    match a {
        0 => { first[i as usize] = v; }
        _ => { first[i as usize] = 0; }
    }
    second[0] = first[i as usize];
    second[0]
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    hf_memory_join(0, 2, 7);
    0
}
