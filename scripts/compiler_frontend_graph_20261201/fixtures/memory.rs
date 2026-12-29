#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}

pub fn hf_memory(a:u8,b:u8)->u8 {
    let mut slot = a;
    slot = slot + b;
    slot
}

#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { hf_memory(1,2); 0 }
