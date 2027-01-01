mod pi_cases_test;
mod proj_cases_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Code, Fail};
use super::super::model::script::{LIMITS, Made, Script, Setup};
use super::super::state::{Core, Switches};
use super::super::value::{Cell, Val};
use crate::level::{Level as Known, LevelId, NameId};
use pi_cases_test::{check_deep_pi_cases, check_pi_parity};
use proj_cases_test::{check_proj_cases, check_proj_parity};

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn struct_script(
    name: &str,
    params: &str,
    field_tys: &[String],
    target: &str,
    large_elim: bool,
) -> Made<Script> {
    let mut text = String::from(
        "(axiom A () Type) (axiom P () (-> A Type)) (axiom step () (! (x A) (y (P x)) A))\n\
         (axiom Q () (-> A Prop)) (axiom HP () Prop) (axiom R () (-> HP Prop))\n",
    );
    let mut mk_binders = String::new();
    let mut args = String::new();
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(args, " f{idx}");
    }
    let count = field_tys.len();
    let (np, ind_ty, param_binders, param_args) = if params.is_empty() {
        (0_usize, String::from(target), String::new(), String::new())
    } else {
        (
            1_usize,
            format!("(-> Type {target})"),
            format!("({params} Type) "),
            format!(" {params}"),
        )
    };
    let applied = if params.is_empty() {
        String::from(name)
    } else {
        format!("({name}{param_args})")
    };
    let ctor = format!("{name}.mk");
    let ctor_applied = if params.is_empty() {
        format!("({ctor}{args})")
    } else {
        format!("({ctor}{param_args}{args})")
    };
    let (rec_params, rec_sort) = if large_elim {
        ("(u)", "(S u)")
    } else {
        ("()", "Prop")
    };
    let _ = writeln!(
        text,
        "(data {name} () {np} 0 0 - {ind_ty} (({ctor} {count} (! {param_binders}{mk_binders} {applied})))\n\
         (({name}.rec {rec_params} n 1 1 ({param_binders}(m (-> {applied} {rec_sort})) (i (! {mk_binders} (m {ctor_applied}))))\n\
         (! (t {applied}) (m t)) (({ctor} {count} (\\ {mk_binders} (i{args})))))))"
    );
    if params.is_empty() {
        let _ = writeln!(text, "(axiom s () {name})");
    } else {
        let _ = writeln!(text, "(axiom s () ({name} A))");
    }
    Script::parse(&text)
}

fn lookup_const(core: &mut Core<'_>, name: &str) -> Result<(NameId, Val), Code> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let val = core.heap.make(Cell::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, val))
}

fn format_level(core: &Core<'_>, id: LevelId, out: &mut String) {
    match core.levels.get(id) {
        Some(Known::Zero) => out.push('0'),
        Some(Known::Succ(inner)) => {
            out.push_str("(s ");
            format_level(core, inner, out);
            out.push(')');
        }
        Some(Known::Max(lhs, rhs)) => {
            out.push_str("(max ");
            format_level(core, lhs, out);
            out.push(' ');
            format_level(core, rhs, out);
            out.push(')');
        }
        Some(Known::IMax(lhs, rhs)) => {
            out.push_str("(imax ");
            format_level(core, lhs, out);
            out.push(' ');
            format_level(core, rhs, out);
            out.push(')');
        }
        Some(Known::Param(name)) => {
            let _ = write!(out, "(p {})", core.names.get(name).unwrap_or("?"));
        }
        None => out.push('?'),
    }
}

fn format_val(core: &Core<'_>, val: Val, out: &mut String) {
    match core.heap.cell(val) {
        Cell::App { .. } | Cell::AppStep { .. } => {
            out.push('(');
            format_val(core, core.heap.head(val), out);
            let mut args = Vec::new();
            assert!(core.heap.extend_args(val, &mut args).is_ok());
            for arg in args.into_iter().rev() {
                out.push(' ');
                format_val(core, arg, out);
            }
            out.push(')');
        }
        Cell::Const { name, levels } => {
            let _ = write!(out, "{}", core.names.get(name).unwrap_or("?"));
            let list = core.heap.terms.levels(levels);
            if !list.is_empty() {
                out.push('[');
                for (at, &lvl) in list.iter().enumerate() {
                    if at > 0 {
                        out.push(',');
                    }
                    format_level(core, lvl, out);
                }
                out.push(']');
            }
        }
        Cell::Sort(level) => {
            out.push_str("(Sort ");
            format_level(core, level, out);
            out.push(')');
        }
        Cell::Proj { name, idx, value } => {
            let _ = write!(out, "(proj {} {idx} ", core.names.get(name).unwrap_or("?"));
            format_val(core, value, out);
            out.push(')');
        }
        Cell::Local { level, ty } => {
            let _ = write!(out, "(loc {level} ");
            format_val(core, ty, out);
            out.push(')');
        }
        other => {
            let _ = write!(out, "{other:?}");
        }
    }
}

#[derive(Clone, Copy)]
enum Expect {
    Ok,
    Proj,
    Steps,
    Any,
}

#[derive(Clone, Copy)]
struct PiCase {
    count: usize,
    seed: u64,
    bad_at: Option<usize>,
    max_steps: u64,
    pi_of: bool,
    setup: Setup,
    exact_steps: bool,
}

#[test]
fn infer_frame_stepping_matches_closure_stepping_and_steps() -> Made<()> {
    let unlimited = LIMITS.max_steps;
    check_proj_cases(unlimited)?;

    let no_share = Setup {
        switches: without(8),
        ..Setup::PLAIN
    };
    let pi_script = Script::parse(
        "(axiom A () Type) (axiom P () (-> A Type)) (axiom Q () (-> A Prop)) (axiom x0 () A)",
    )?;
    for count in [16_usize, 32, 64, 120] {
        for seed in 0..8_u64 {
            let base = PiCase {
                count,
                seed,
                bad_at: None,
                max_steps: unlimited,
                pi_of: false,
                setup: Setup::PLAIN,
                exact_steps: true,
            };
            check_pi_parity(&pi_script, base)?;
            check_pi_parity(
                &pi_script,
                PiCase {
                    setup: no_share,
                    ..base
                },
            )?;
        }
        for bad_at in [0_usize, count.wrapping_shr(1), count.saturating_sub(1)] {
            let base = PiCase {
                count,
                seed: 7,
                bad_at: Some(bad_at),
                max_steps: unlimited,
                pi_of: false,
                setup: Setup::PLAIN,
                exact_steps: true,
            };
            check_pi_parity(&pi_script, base)?;
            check_pi_parity(
                &pi_script,
                PiCase {
                    setup: no_share,
                    ..base
                },
            )?;
        }
    }
    for limit in [1_u64, 2, 3, 5, 10, 20, 40, unlimited] {
        let pi_of_case = PiCase {
            count: 24,
            seed: 0,
            bad_at: None,
            max_steps: limit,
            pi_of: true,
            setup: Setup::PLAIN,
            exact_steps: true,
        };
        check_pi_parity(&pi_script, pi_of_case)?;
        check_pi_parity(
            &pi_script,
            PiCase {
                setup: no_share,
                ..pi_of_case
            },
        )?;
    }

    let budget_tys: Vec<String> = (0..32)
        .map(|idx| {
            if idx == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let budget_struct = struct_script("Budget", "", &budget_tys, "Type", true)?;
    for limit in [1_u64, 5, 16, 40, 80, 140, 200, 400] {
        check_proj_parity(&budget_struct, "Budget", &[31], limit, Expect::Any)?;
        check_pi_parity(
            &pi_script,
            PiCase {
                count: 32,
                seed: 3,
                bad_at: None,
                max_steps: limit,
                pi_of: false,
                setup: no_share,
                exact_steps: true,
            },
        )?;
    }
    check_deep_pi_cases(&pi_script, no_share, unlimited)
}
