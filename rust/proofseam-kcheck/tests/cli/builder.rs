use super::run_cli;
use super::streams::meta_line;

#[derive(Clone)]
pub(crate) struct NdjsonBuilder {
    pub(crate) lines: Vec<String>,
    pub(crate) next_name: u64,
    pub(crate) next_level: u64,
    pub(crate) next_expr: u64,
}

pub(crate) const fn take_id(slot: &mut u64) -> u64 {
    let id = *slot;
    *slot = id.saturating_add(1);
    id
}

impl NdjsonBuilder {
    pub(crate) fn new() -> Self {
        Self::version("3.1.0")
    }

    pub(crate) fn version(version: &str) -> Self {
        Self {
            lines: vec![meta_line(version)],
            next_name: 1,
            next_level: 1,
            next_expr: 0,
        }
    }

    pub(crate) fn name(&mut self, pre: u64, part: &str) -> u64 {
        let id = take_id(&mut self.next_name);
        self.lines.push(format!(
            r#"{{"in":{id},"str":{{"pre":{pre},"str":"{part}"}}}}"#
        ));
        id
    }

    pub(crate) fn lvl_param(&mut self, name: u64) -> u64 {
        let id = take_id(&mut self.next_level);
        self.lines.push(format!(r#"{{"il":{id},"param":{name}}}"#));
        id
    }

    pub(crate) fn lvl_succ(&mut self, inner: u64) -> u64 {
        let id = take_id(&mut self.next_level);
        self.lines.push(format!(r#"{{"il":{id},"succ":{inner}}}"#));
        id
    }

    pub(crate) fn sort(&mut self, lvl: u64) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"sort":{lvl}}}"#));
        id
    }

    pub(crate) fn bvar(&mut self, idx: u64) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"bvar":{idx}}}"#));
        id
    }

    pub(crate) fn c(&mut self, name: u64, us: &[u64]) -> u64 {
        let id = take_id(&mut self.next_expr);
        let us_s = us.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
        self.lines.push(format!(
            r#"{{"ie":{id},"const":{{"name":{name},"us":[{us_s}]}}}}"#
        ));
        id
    }

    pub(crate) fn app(&mut self, fn_e: u64, arg_e: u64) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(
            r#"{{"ie":{id},"app":{{"fn":{fn_e},"arg":{arg_e}}}}}"#
        ));
        id
    }

    pub(crate) fn app2(&mut self, f: u64, a: u64, b: u64) -> u64 {
        let fa = self.app(f, a);
        self.app(fa, b)
    }

    pub(crate) fn app3(&mut self, f: u64, a: u64, b: u64, c: u64) -> u64 {
        let fab = self.app2(f, a, b);
        self.app(fab, c)
    }

    pub(crate) fn forall(&mut self, name: u64, ty: u64, body: u64, info: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(
            r#"{{"ie":{id},"forallE":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}}}"#
        ));
        id
    }

    pub(crate) fn lam(&mut self, name: u64, ty: u64, body: u64, info: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(
            r#"{{"ie":{id},"lam":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}}}"#
        ));
        id
    }

    pub(crate) fn level_pair(&mut self, kind: &str, lhs: u64, rhs: u64) -> u64 {
        let id = take_id(&mut self.next_level);
        self.push(format!(r#"{{"il":{id},"{kind}":[{lhs},{rhs}]}}"#));
        id
    }

    pub(crate) fn definition(&mut self, name: u64, levels: &str, ty: u64, value: u64) {
        self.push(format!(
            r#"{{"def":{{"name":{name},"levelParams":[{levels}],"type":{ty},"value":{value},"hints":"abbrev","safety":"safe","all":[{name}]}}}}"#
        ));
    }

    pub(crate) fn theorem(&mut self, name: &str, ty: u64, value: u64) {
        let name = self.name(0, name);
        self.push(format!(
            r#"{{"thm":{{"name":{name},"levelParams":[],"type":{ty},"value":{value},"all":[{name}]}}}}"#
        ));
    }

    pub(crate) fn nat_lit(&mut self, n: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"natVal":"{n}"}}"#));
        id
    }

    pub(crate) fn str_lit(&mut self, s: &str) -> u64 {
        let id = take_id(&mut self.next_expr);
        self.lines.push(format!(r#"{{"ie":{id},"strVal":"{s}"}}"#));
        id
    }

    pub(crate) fn push(&mut self, line: String) {
        self.lines.push(line);
    }

    pub(crate) fn finish(self) -> String {
        self.lines.join("\n")
    }
}

pub(crate) struct CoreIds {
    pub(crate) u: u64,
    pub(crate) u1: u64,
    pub(crate) lu: u64,
    pub(crate) lu1: u64,
    pub(crate) l1: u64,
    pub(crate) prop: u64,
    pub(crate) type0: u64,
    pub(crate) sort_u: u64,
    pub(crate) sort_u1: u64,
    pub(crate) type_u: u64,
    pub(crate) b0: u64,
    pub(crate) b1: u64,
    pub(crate) b2: u64,
    pub(crate) b3: u64,
    pub(crate) b4: u64,
    pub(crate) b5: u64,
}

impl CoreIds {
    pub(crate) fn new(b: &mut NdjsonBuilder) -> Self {
        let u = b.name(0, "u");
        let u1 = b.name(0, "u_1");
        let lu = b.lvl_param(u);
        let lu1 = b.lvl_param(u1);
        let l1 = b.lvl_succ(0);
        let l_u_succ = b.lvl_succ(lu);
        Self {
            u,
            u1,
            lu,
            lu1,
            l1,
            prop: b.sort(0),
            type0: b.sort(l1),
            sort_u: b.sort(lu),
            sort_u1: b.sort(lu1),
            type_u: b.sort(l_u_succ),
            b0: b.bvar(0),
            b1: b.bvar(1),
            b2: b.bvar(2),
            b3: b.bvar(3),
            b4: b.bvar(4),
            b5: b.bvar(5),
        }
    }
}

pub(crate) fn emit_nat(b: &mut NdjsonBuilder, ids: &CoreIds) -> u64 {
    let nat = b.name(0, "Nat");
    let nat_zero = b.name(nat, "zero");
    let nat_succ = b.name(nat, "succ");
    let nat_rec = b.name(nat, "rec");
    let nat_c = b.c(nat, &[]);
    let nat_to_nat = b.forall(0, nat_c, nat_c, "default");
    let nat_motive_ty = b.forall(0, nat_c, ids.sort_u, "default");
    let nat_zero_c = b.c(nat_zero, &[]);
    let nat_succ_c = b.c(nat_succ, &[]);
    let nat_succ_b1 = b.app(nat_succ_c, ids.b1);
    let nat_m_zero = b.app(ids.b0, nat_zero_c);
    let nat_m_succ_ih = b.app(ids.b2, ids.b0);
    let nat_m_succ_body = b.app(ids.b3, nat_succ_b1);
    let nat_m_succ_step = b.forall(0, nat_m_succ_ih, nat_m_succ_body, "default");
    let nat_minor_succ_ty = b.forall(0, nat_c, nat_m_succ_step, "default");
    let nat_m_major = b.app(ids.b3, ids.b0);
    let nat_rec_body = b.forall(0, nat_c, nat_m_major, "default");
    let nat_rec_body = b.forall(0, nat_minor_succ_ty, nat_rec_body, "default");
    let nat_rec_body = b.forall(0, nat_m_zero, nat_rec_body, "default");
    let nat_rec_ty = b.forall(0, nat_motive_ty, nat_rec_body, "implicit");
    let nat_rhs_zero = b.lam(0, nat_minor_succ_ty, ids.b1, "default");
    let nat_rhs_zero = b.lam(0, nat_m_zero, nat_rhs_zero, "default");
    let nat_rhs_zero = b.lam(0, nat_motive_ty, nat_rhs_zero, "implicit");
    let nat_rec_u = b.c(nat_rec, &[ids.lu]);
    let nat_ih_call = {
        let a = b.app3(nat_rec_u, ids.b3, ids.b2, ids.b1);
        b.app(a, ids.b0)
    };
    let nat_succ_rhs_body = b.app2(ids.b1, ids.b0, nat_ih_call);
    let nat_rhs_succ = b.lam(0, nat_c, nat_succ_rhs_body, "default");
    let nat_rhs_succ = b.lam(0, nat_minor_succ_ty, nat_rhs_succ, "default");
    let nat_rhs_succ = b.lam(0, nat_m_zero, nat_rhs_succ, "default");
    let nat_rhs_succ = b.lam(0, nat_motive_ty, nat_rhs_succ, "implicit");
    let u = ids.u;
    let type0 = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{nat},"levelParams":[],"type":{type0},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{nat}],"ctors":[{nat_zero},{nat_succ}],"isRec":true,"isReflexive":false}}],"ctors":[{{"name":{nat_zero},"levelParams":[],"type":{nat_c},"isUnsafe":false,"induct":{nat},"cidx":0,"numParams":0,"numFields":0}},{{"name":{nat_succ},"levelParams":[],"type":{nat_to_nat},"isUnsafe":false,"induct":{nat},"cidx":1,"numParams":0,"numFields":1}}],"recs":[{{"name":{nat_rec},"levelParams":[{u}],"type":{nat_rec_ty},"isUnsafe":false,"all":[{nat}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"k":false,"rules":[{{"ctor":{nat_zero},"nfields":0,"rhs":{nat_rhs_zero}}},{{"ctor":{nat_succ},"nfields":1,"rhs":{nat_rhs_succ}}}]}}]}}}}"#
    ));
    nat_c
}

pub(crate) fn emit_char(
    b: &mut NdjsonBuilder,
    ids: &CoreIds,
    nat_c: u64,
    field: u64) -> (u64, u64,
) {
    let ch = b.name(0, "Char");
    let ch_of_nat = b.name(ch, "ofNat");
    let ch_rec = b.name(ch, "rec");
    let ch_c = b.c(ch, &[]);
    let ch_of_nat_ty = b.forall(0, field, ch_c, "default");
    let ch_of_nat_c = b.c(ch_of_nat, &[]);
    let ch_motive_ty = b.forall(0, ch_c, ids.sort_u, "default");
    let ch_ctor_b0 = b.app(ch_of_nat_c, ids.b0);
    let ch_m_ctor = b.app(ids.b1, ch_ctor_b0);
    let ch_minor_ty = b.forall(0, nat_c, ch_m_ctor, "default");
    let ch_m_major = b.app(ids.b2, ids.b0);
    let ch_rec_body = b.forall(0, ch_c, ch_m_major, "default");
    let ch_rec_body = b.forall(0, ch_minor_ty, ch_rec_body, "default");
    let ch_rec_ty = b.forall(0, ch_motive_ty, ch_rec_body, "implicit");
    let ch_rhs_body = b.app(ids.b1, ids.b0);
    let ch_rhs = b.lam(0, nat_c, ch_rhs_body, "default");
    let ch_rhs = b.lam(0, ch_minor_ty, ch_rhs, "default");
    let ch_rhs = b.lam(0, ch_motive_ty, ch_rhs, "implicit");
    let u = ids.u;
    let type0 = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{ch},"levelParams":[],"type":{type0},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{ch}],"ctors":[{ch_of_nat}],"isRec":false,"isReflexive":false}}],"ctors":[{{"name":{ch_of_nat},"levelParams":[],"type":{ch_of_nat_ty},"isUnsafe":false,"induct":{ch},"cidx":0,"numParams":0,"numFields":1}}],"recs":[{{"name":{ch_rec},"levelParams":[{u}],"type":{ch_rec_ty},"isUnsafe":false,"all":[{ch}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"k":false,"rules":[{{"ctor":{ch_of_nat},"nfields":1,"rhs":{ch_rhs}}}]}}]}}}}"#
    ));
    (ch_c, ch_of_nat_c)
}

pub(crate) fn accept(stream: &str) -> Result<(), String> {
    let out = run_cli(&["--strict-axioms", "-"], stream)?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("axioms=0"));
    Ok(())
}

pub(crate) fn emit_bool(b: &mut NdjsonBuilder, ids: &CoreIds) -> (u64, u64, u64, u64) {
    let name = b.name(0, "Bool");
    let no = b.name(name, "false");
    let yes = b.name(name, "true");
    let rec = b.name(name, "rec");
    let ty = b.c(name, &[]);
    let f = b.c(no, &[]);
    let t = b.c(yes, &[]);
    let motive = b.forall(0, ty, ids.sort_u, "default");
    let mf = b.app(ids.b0, f);
    let mt = b.app(ids.b1, t);
    let major = b.app(ids.b3, ids.b0);
    let sig = b.forall(0, ty, major, "default");
    let sig = b.forall(0, mt, sig, "default");
    let sig = b.forall(0, mf, sig, "default");
    let sig = b.forall(0, motive, sig, "implicit");
    let mut rule = |rhs| {
        let rhs = b.lam(0, mt, rhs, "default");
        let rhs = b.lam(0, mf, rhs, "default");
        b.lam(0, motive, rhs, "implicit")
    };
    let rf = rule(ids.b1);
    let rt = rule(ids.b0);
    let u = ids.u;
    let sort = ids.type0;
    b.push(format!(
        r#"{{"inductive":{{"types":[{{"name":{name},"levelParams":[],"type":{sort},"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":[{name}],"ctors":[{no},{yes}],"isRec":false,"isReflexive":false}}],"ctors":[{{"name":{no},"levelParams":[],"type":{ty},"isUnsafe":false,"induct":{name},"cidx":0,"numParams":0,"numFields":0}},{{"name":{yes},"levelParams":[],"type":{ty},"isUnsafe":false,"induct":{name},"cidx":1,"numParams":0,"numFields":0}}],"recs":[{{"name":{rec},"levelParams":[{u}],"type":{sig},"isUnsafe":false,"all":[{name}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"k":false,"rules":[{{"ctor":{no},"nfields":0,"rhs":{rf}}},{{"ctor":{yes},"nfields":0,"rhs":{rt}}}]}}]}}}}"#
    ));
    (ty, f, t, rec)
}
