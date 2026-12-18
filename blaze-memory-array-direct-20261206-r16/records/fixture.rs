#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}
#[lang = "copy"]
trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_memory_array(a: u8, b: u8) -> u8 {
    let mut memory = [0u8; 1];
    memory[0] = a;
    memory[0] = memory[0] + b;
    memory[0]
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    hf_memory_array(1, 2);
    0
}
