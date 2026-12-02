#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}
pub fn hf_identity(a:u8)->u8 { a }
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { hf_identity(1); 0 }
pub fn hf_literal()->u8 { 42 }
