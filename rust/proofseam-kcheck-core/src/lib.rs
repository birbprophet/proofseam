#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod check;
pub mod defeq;
pub mod env;
pub mod error;
pub mod expr;
pub mod inductive;
pub mod level;
pub mod limits;
pub mod nat;
pub mod nbe;
pub mod policy;
pub mod subst;
pub mod whnf;

mod limbs;
mod primitive;
pub(crate) mod table;
