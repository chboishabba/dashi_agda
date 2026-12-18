#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}
#[lang = "copy"]
trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_leaf(a: u8, b: u8) -> u8 {
    match a { 0 => b, _ => a }
}

pub fn hf_middle(a: u8, b: u8) -> u8 {
    hf_leaf(b, a)
}

pub fn hf_linked(a: u8, b: u8) -> u8 {
    hf_middle(hf_leaf(a, b), b)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    hf_linked(7, 42);
    0
}
