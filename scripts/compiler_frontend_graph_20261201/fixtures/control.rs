#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for i32 {}
pub fn hf_identity(a:u8)->u8 { a }
#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { hf_identity(1); hf_literal(); hf_branch(0,42); hf_loop(1); 0 }
pub fn hf_literal()->u8 { 42 }
pub fn hf_branch(a:u8,b:u8)->u8 { match a { 0 => b, _ => a } }
pub fn hf_loop(mut a:u8)->u8 { loop { match a { 0 => return a, _ => a=0 } } }
