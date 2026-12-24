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
pub mod limbs;
pub mod limits;
pub mod nat;
pub mod nbe;
pub mod policy;
pub mod subst;
pub mod whnf;

mod admission;
mod infer;
mod literal;
mod primitive;
mod signature;
mod spine;
mod state;
pub(crate) mod table;
