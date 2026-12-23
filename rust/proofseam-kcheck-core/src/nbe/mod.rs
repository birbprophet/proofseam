mod check;
mod conv;
mod decl;
mod eval;
mod fuel;
mod import;
mod inductive;
mod infer;
mod machine;
mod natural;
mod primitive;
mod quote;
mod source;
mod state;
mod table;
mod term;
mod value;

pub use import::Checker;
pub use state::Switches;
pub use term::Terms;

use state::{
    Code, Constant, Core, Ctor, EPOCH, Fail, Inductive, Kind, Mode, Native, Proof, Reason,
    Recursor, Res, Rule, Side, Traits, Word,
};
