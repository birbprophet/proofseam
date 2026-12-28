use alloc::format;

use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Script, Session, Setup, Verdict, current};
use super::super::state::{Core, Mode, Switches};
use super::super::value::{Cell, Val};
use crate::error::KernelError;
use crate::level::NameId;

const BASE_SCRIPT: &str = "\
(data False () 0 0 0 - Prop ()\n\
 ((False.rec (u) n 1 0 ((m (-> False (S u)))) (! (t False) (m t)) ())))\n\
(data Bool () 0 0 0 - Type ((Bool.false 0 Bool) (Bool.true 0 Bool))\n\
 ((Bool.rec (u) n 1 2 ((m (-> Bool (S u))) (i0 (m Bool.false)) (i1 (m Bool.true)))\n\
  (! (t Bool) (m t)) ((Bool.false 0 i0) (Bool.true 0 i1)))))\n\
(data Eq (u) 2 1 0 - (! (A (S u)) (-> A A Prop))\n\
 ((Eq.refl 0 (! (A (S u)) (x A) ((@ Eq u) A x x))))\n\
 ((Eq.rec (v u) k 1 1 ((A (S u)) (x A) (m (! (y A) (-> ((@ Eq u) A x y) (S v)))) (i (m x ((@ Eq.refl u) A x))))\n\
  (! (y A) (e ((@ Eq u) A x y)) (m y e))\n\
  ((Eq.refl 0 i)))))\n\
(data Gate () 0 0 0 rx Prop ((Gate.mk 1 (-> (-> False Gate) Gate)))\n\
 ((Gate.rec (u) n 1 1 ((m (-> Gate (S u))) (i (! (f (-> False Gate)) (ih (! (x False) (m (f x)))) (m (Gate.mk f)))))\n\
  (! (t Gate) (m t))\n\
  ((Gate.mk 1 (\\ (f (-> False Gate)) (i f (\\ (x False) ((@ Gate.rec u) m i (f x))))))))))\n\
(def eval () (-> Gate Bool) (\\ (g Gate) ((@ Gate.rec 1) (\\ (t Gate) Bool) (\\ (f (-> False Gate)) (\\ (ih (-> False Bool)) Bool.false)) g)))\n\
(def open () Gate (Gate.mk (\\ (f False) ((@ False.rec 0) (\\ (x False) Gate) f))))\n\
(opaque seed () Gate open)\n\
(def a () Bool (eval seed))\n\
(def b () Bool (eval open))\n\
(def c () Bool Bool.false)\n\
(def P () Prop ((@ Eq 1) Bool a b))\n\
(def Q () Prop ((@ Eq 1) Bool a c))\n\
(def gate () (-> P Type) (\\ (h P) ((((((@ Eq.rec 2 1) Bool a) (\\ (x Bool) (\\ (e ((@ Eq 1) Bool a x)) Type))) Prop) b) h)))\n\
(data Owner () 1 0 0 - (! (h P) (gate h))\n\
 ((Owner.mk 1 (! (h P) (bit Bool) (Owner h))))\n\
 ((Owner.rec () n 1 1 ((h P) (m (-> (Owner h) Prop)) (i (! (bit Bool) (m (Owner.mk h bit)))))\n\
  (! (t (Owner h)) (m t)) ((Owner.mk 1 (\\ (bit Bool) (i bit)))))))\n\
(data PropOwner () 1 0 0 - (! (h P) (gate h))\n\
 ((PropOwner.mk 1 (! (h P) (ev P) (PropOwner h))))\n\
 ((PropOwner.rec (u) n 1 1 ((h P) (m (-> (PropOwner h) (S u))) (i (! (ev P) (m (PropOwner.mk h ev)))))\n\
  (! (t (PropOwner h)) (m t)) ((PropOwner.mk 1 (\\ (ev P) (i ev)))))))\n\
(data GoodTypeBox () 0 0 0 - Type\n\
 ((GoodTypeBox.mk 1 (-> Bool GoodTypeBox)))\n\
 ((GoodTypeBox.rec (u) n 1 1 ((m (-> GoodTypeBox (S u))) (i (! (bit Bool) (m (GoodTypeBox.mk bit)))))\n\
  (! (t GoodTypeBox) (m t)) ((GoodTypeBox.mk 1 (\\ (bit Bool) (i bit)))))))\n\
(data GoodPropBox () 0 0 0 - Prop\n\
 ((GoodPropBox.mk 1 (-> P GoodPropBox)))\n\
 ((GoodPropBox.rec (u) n 1 1 ((m (-> GoodPropBox (S u))) (i (! (ev P) (m (GoodPropBox.mk ev)))))\n\
  (! (t GoodPropBox) (m t)) ((GoodPropBox.mk 1 (\\ (ev P) (i ev)))))))\n\
(thm aEq () ((@ Eq 1) Bool a Bool.false)\n\
 ((@ Gate.rec 0) (\\ (g Gate) ((@ Eq 1) Bool (eval g) Bool.false))\n\
  (\\ (f (-> False Gate)) (\\ (ih (! (x False) ((@ Eq 1) Bool (eval (f x)) Bool.false))) ((@ Eq.refl 1) Bool Bool.false))) seed))\n\
(opaque w () Q aEq)\n\
(def asProp () (-> P Prop) (\\ (h P) (Owner h)))\n\
(def asPropP () (-> P Prop) (\\ (h P) (PropOwner h)))\n\
(def stuckOwner () Prop (asProp w))\n\
(def stuckPropOwner () Prop (asPropP w))\n\
(axiom stuckVal () stuckOwner)\n\
(axiom stuckPropVal () stuckPropOwner)\n\
(axiom typeBoxVal () GoodTypeBox)\n\
(axiom propBoxVal () GoodPropBox)\n";

fn lookup_const(core: &mut Core<'_>, name: &str) -> Res<(NameId, Val)> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let val = core.heap.make(Cell::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, val))
}

fn with_core<T>(
    script: &Script,
    switches: Switches,
    work: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<T> {
    let setup = Setup {
        switches,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = Err(Fail::Invalid.into());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let vars = core.heap.vars_len();
            let args = core.args.len();
            let depth = core.depth;
            out = work(core);
            assert_eq!(core.heap.vars_len(), vars);
            assert_eq!(core.args.len(), args);
            assert_eq!(core.depth, depth);
        })
        .map_err(|err| format!("{err:?}"))?;
    out.map_err(|code| format!("{:?}", code.fail(0)))
}

#[test]
fn is_prop_rejects_stuck_sorts_and_preserves_valid_projections() -> Made<()> {
    let base = Script::parse(BASE_SCRIPT)?;
    for v320 in [false, true] {
        assert_eq!(current(&base, v320), Some(Verdict::Accept));
    }
    for switches in [Switches::ALL, Switches::NONE] {
        with_core(&base, switches, |core| {
            let (owner_name, _) = lookup_const(core, "Owner")?;
            let (_, stuck_ty) = lookup_const(core, "stuckOwner")?;
            let stuck_owner = core.whnf(stuck_ty, Mode::Full)?;
            let (_, stuck_val) = lookup_const(core, "stuckVal")?;
            let is_prop_err = core.is_prop(stuck_owner);
            assert!(matches!(
                is_prop_err.err().map(|code| code.fail(0)),
                Some(Fail::NotSort(_))
            ));
            let proj_err = core.projected_type(owner_name, 0, stuck_val, stuck_ty);
            assert!(matches!(
                proj_err.err().map(|code| code.fail(0)),
                Some(Fail::NotSort(_))
            ));

            let (prop_owner_name, _) = lookup_const(core, "PropOwner")?;
            let (_, stuck_prop_ty) = lookup_const(core, "stuckPropOwner")?;
            let (_, stuck_prop_val) = lookup_const(core, "stuckPropVal")?;
            let stuck_prop_proj =
                core.projected_type(prop_owner_name, 0, stuck_prop_val, stuck_prop_ty);
            assert!(matches!(
                stuck_prop_proj.err().map(|code| code.fail(0)),
                Some(Fail::NotSort(_))
            ));

            let (_, non_type) = lookup_const(core, "a")?;
            let non_type_err = core.is_prop(non_type);
            assert!(matches!(
                non_type_err.err().map(|code| code.fail(0)),
                Some(Fail::NotSort(_))
            ));

            let (type_box_name, type_box_ty) = lookup_const(core, "GoodTypeBox")?;
            let (_, type_box_val) = lookup_const(core, "typeBoxVal")?;
            let (_, bool_ty) = lookup_const(core, "Bool")?;
            assert!(!core.is_prop(type_box_ty)?);
            let field_ty = core.projected_type(type_box_name, 0, type_box_val, type_box_ty)?;
            assert!(core.conv(field_ty, bool_ty)?);

            let (prop_box_name, prop_box_ty) = lookup_const(core, "GoodPropBox")?;
            let (_, prop_box_val) = lookup_const(core, "propBoxVal")?;
            let (_, p_ty) = lookup_const(core, "P")?;
            assert!(core.is_prop(prop_box_ty)?);
            let prop_field_ty = core.projected_type(prop_box_name, 0, prop_box_val, prop_box_ty)?;
            assert!(core.conv(prop_field_ty, p_ty)?);
            Ok(())
        })?;
    }

    let observe_text = format!(
        "{BASE_SCRIPT}(def observe () (-> stuckOwner Bool) (\\ (proof stuckOwner) (. Owner 0 proof)))\n"
    );
    let observe_script = Script::parse(&observe_text)?;
    for v320 in [false, true] {
        assert_eq!(current(&observe_script, v320), Some(Verdict::Reject));
    }
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session =
            Session::open(&observe_script, setup).map_err(|err| format!("{err:?}"))?;
        let res = session.run(&observe_script);
        assert!(matches!(res, Err(KernelError::ExpectedSort { .. })));
    }

    let good_text = format!(
        "{BASE_SCRIPT}\
         (def projType () (-> GoodTypeBox Bool) (\\ (x GoodTypeBox) (. GoodTypeBox 0 x)))\n\
         (def projProp () (-> GoodPropBox P) (\\ (x GoodPropBox) (. GoodPropBox 0 x)))\n"
    );
    let good_script = Script::parse(&good_text)?;
    for v320 in [false, true] {
        assert_eq!(current(&good_script, v320), Some(Verdict::Accept));
    }
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&good_script, setup).map_err(|err| format!("{err:?}"))?;
        session
            .run(&good_script)
            .map_err(|err| format!("{err:?}"))?;
    }

    Ok(())
}
