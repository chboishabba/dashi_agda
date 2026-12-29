#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u16 {}
impl Copy for i32 {}

pub fn hf_wide_add(a:u16,b:u16)->u16 { a + b }
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { hf_wide_add(1,2); 0 }
