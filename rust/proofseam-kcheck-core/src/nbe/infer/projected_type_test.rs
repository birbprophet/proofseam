mod anchor_limits_test;
mod astra_r1_anchor_test;
mod chain_scope_test;
mod deep_domains_test;
mod extend_chain_test;
mod harness_test;
mod limits_and_steps_test;
mod parity_scaling_test;
mod wide_subjects_and_pi_test;

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use harness_test::{StructSpec, lookup_const, open_and_run, struct_script_ex};

use super::super::constant::{
    ProjHost, ProjIndMeta, ProjSlot, TickOp, ValOp, projected_type_entry,
};
use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Setup};
use super::super::state::Core;
#[cfg(feature = "verify-caches")]
use super::super::state::audit::{Claim, Site};
use super::super::table::index;
use super::super::value::{Heap, Val};
use crate::level::NameId;

struct Lookup<'c, 'a> {
    core: &'c mut Core<'a>,
    hit: bool,
    evaluations: usize,
    checks: usize,
}

impl<'a> ProjHost<'a> for Lookup<'_, 'a> {
    fn heap_and_args(&mut self) -> (&mut Heap<'a>, &mut Vec<Val>) {
        self.core.heap_and_args()
    }
    fn heap_ref(&self) -> &Heap<'a> {
        self.core.heap_ref()
    }
    fn tick_op(&mut self, op: TickOp) -> Res<()> {
        self.core.tick_op(op)
    }
    fn val_op(&mut self, op: ValOp<'_>) -> Res<Val> {
        if self.hit {
            match op {
                ValOp::Eval(..) => self.evaluations = self.evaluations.saturating_add(1),
                ValOp::IsProp(_) => self.checks = self.checks.saturating_add(1),
                _ => {}
            }
        }
        self.core.val_op(op)
    }
    fn uses_bound_val(&self, at: Val) -> bool {
        self.core.uses_bound_val(at)
    }
    fn ind_meta(&self, found: NameId, name: NameId) -> Option<ProjIndMeta> {
        self.core.ind_meta(found, name)
    }
    fn cache_take(&mut self, key: u64) -> ProjSlot {
        let slot = self.core.cache_take(key);
        self.hit = matches!(slot, ProjSlot::Hit(_));
        slot
    }
    #[cfg(feature = "verify-caches")]
    fn audit(&self, site: Site, claim: &Claim<'_>) {
        self.core.audit(site, claim);
    }
}

fn check_cached_refusal(
    core: &mut Core<'_>,
    width: usize,
    failed: u32,
    warm: &mut Option<u64>,
) -> Res<()> {
    core.reset();
    let (name, _) = lookup_const(core, "BadPrefix")?;
    let (_, subject) = lookup_const(core, "s0")?;
    let ty = core.infer(subject)?;
    let fail = |idx| Err(Fail::Projection(name, idx).into());
    let last = failed.saturating_add(2);
    assert_eq!(core.projected_type(name, last, subject, ty), fail(last));
    let next = failed.saturating_add(1);
    for idx in (next..u32::try_from(width).map_err(|_| Fail::Invalid)?).chain([failed, next]) {
        let before = core.steps;
        core.fault = idx;
        let mut lookup = Lookup {
            core,
            hit: false,
            evaluations: 0,
            checks: 0,
        };
        assert_eq!(
            projected_type_entry(&mut lookup, name, idx, subject, ty),
            fail(idx)
        );
        assert!(lookup.hit);
        let cost = lookup.core.steps.checked_sub(before).ok_or(Fail::Invalid)?;
        let work = (lookup.evaluations, lookup.checks);
        if idx == failed {
            assert_eq!(work, (1, 1));
        } else {
            assert_eq!(work, (0, 0), "width {width}, field {idx}, steps {cost}");
            assert_eq!(
                cost,
                *warm.get_or_insert(cost),
                "width {width}, field {idx}"
            );
        }
    }
    Ok(())
}

#[test]
fn replay_invariant_cached_strict_failure_matches_warm_lookup_without_rechecking() -> Made<()> {
    let mut warm = None;
    for width in [4_usize, 8, 16, 32] {
        for failed in [1_u32, 3, 5]
            .into_iter()
            .filter(|f| index(*f).saturating_add(2) < width)
        {
            let mut fields = vec![String::from("HP"); index(failed)];
            fields.extend([
                String::from("(-> (HQ f0) A)"),
                String::from("(HQ f0)"),
                format!("(QP (f{failed} f{}))", failed.saturating_add(1)),
            ]);
            fields.resize(width, String::from("HP"));
            let script = struct_script_ex(&StructSpec {
                name: "BadPrefix",
                universe_params: "",
                param_binders: &[],
                field_tys: &fields,
                target: "Prop",
                large_elim: false,
                subject_args: "",
                v320: false,
                subject_count: 1,
            })?;
            let mut session = open_and_run(&script, Setup::PLAIN)?;
            let mut ran = Err(Fail::Invalid.into());
            session
                .checker
                .inside(&mut session.own.store, |core| {
                    ran = check_cached_refusal(core, width, failed, &mut warm);
                })
                .map_err(|e| format!("{e:?}"))?;
            ran.map_err(|e| format!("{e:?}"))?;
        }
    }
    Ok(())
}
