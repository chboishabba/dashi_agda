#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_frame(a: u8, b: u8) -> u8 {
    let mut memory = [0u8; 1];
    memory[0] = a;
    match a {
        0 => b,
        _ => {
            let value = hf_frame(0, b);
            match value {
                0 => 0,
                _ => memory[0],
            }
        }
    }
}

pub fn hf_linked(a: u8, b: u8) -> u8 {
    let mut x = a;
    {
        let r = &mut x;
        let value = hf_frame(a, b);
        *r = value;
    }
    x
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    hf_linked(7, 42);
    0
}
