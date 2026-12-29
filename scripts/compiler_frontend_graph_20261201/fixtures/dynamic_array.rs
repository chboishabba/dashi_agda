#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_indexed(i: u8, v: u8) -> u8 {
    let mut memory = [0u8; 3];
    memory[i as usize] = v;
    memory[i as usize]
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    hf_indexed(2, 7);
    0
}
