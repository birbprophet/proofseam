use std::borrow::Cow;
use std::cell::Cell;
use std::fmt;
use std::io::BufRead;

use proofseam_kcheck_core::check::{KernelError, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, EnvCounts, EnvError, Environment, InductiveFlags, QuotKind,
    RecursorRule, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId};
use proofseam_kcheck_core::inductive::check_and_insert_inductive;
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::{Limits, MAX_NAT_BITS, payload_limit};
use proofseam_kcheck_core::nat::{Nat, decimal_parse_cost};
use proofseam_kcheck_core::policy::AxiomPolicy;

use crate::json::{JsonBuffers, JsonObject, JsonValue, parse_json};

const MAX_LINE_BYTES: usize = 32 << 20;
const MAX_NAT_DIGITS: usize = 1 << 20;
const _: () = assert!(MAX_NAT_DIGITS * 4 <= MAX_NAT_BITS);
const EXPR_LIMIT: &str = "expression limit exceeded";
const LEVEL_LIMIT: &str = "universe level limit exceeded";
const ID_LIMIT: &str = "external id limit exceeded";
const LITERAL_STEP_LIMIT: &str = "natural literal conversion step limit exceeded";
const ANONYMOUS: NameId = NameId(0);

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckErrorKind {
    Parse,
    TypeCheck,
    Policy,
    Duplicate,
    Io,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckError {
    pub kind: CheckErrorKind,
    pub line: usize,
    pub message: String,
}

impl CheckError {
    fn parse(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Parse,
            line,
            message: message.into(),
        }
    }

    fn type_check(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::TypeCheck,
            line,
            message: message.into(),
        }
    }

    fn policy(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Policy,
            line,
            message: message.into(),
        }
    }

    fn duplicate(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Duplicate,
            line,
            message: message.into(),
        }
    }

    fn io(line: usize, message: impl Into<String>) -> Self {
        Self {
            kind: CheckErrorKind::Io,
            line,
            message: message.into(),
        }
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line == 0 {
            f.write_str(&self.message)
        } else {
            write!(f, "line {}: {}", self.line, self.message)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamSummary {
    pub format_version: String,
    pub lean_version: String,
    pub names_count: usize,
    pub levels_count: usize,
    pub exprs_count: usize,
    pub total_decls: usize,
    pub counts: EnvCounts,
}

struct StreamState {
    name_ids: Vec<NameId>,
    names: NameTable,
    level_ids: Vec<LevelId>,
    level_args: Vec<LevelId>,
    expr_ids: Vec<ExprId>,
    free_ids: u32,
    literal_steps: u64,
    levels: LevelArena,
    exprs: ExprArena,
    env: Environment,
    parse_only: bool,
    payload: Cell<usize>,
    max_payload: usize,
    format_version: Option<&'static str>,
    lean_version: Option<String>,
}

impl StreamState {
    fn new(policy: AxiomPolicy, limits: Limits, parse_only: bool) -> Self {
        let levels = LevelArena::with_limits(limits);
        let zero = levels.zero();
        Self {
            name_ids: vec![NameId(0)],
            names: NameTable::with_max_bytes(payload_limit(limits.max_nodes)),
            level_ids: vec![zero],
            level_args: Vec::new(),
            expr_ids: Vec::new(),
            free_ids: limits.max_nodes,
            literal_steps: limits.max_steps,
            levels,
            exprs: ExprArena::with_max_nodes(limits.max_nodes),
            env: Environment::with_limits(policy, limits),
            parse_only,
            payload: Cell::new(0),
            max_payload: payload_limit(limits.max_nodes),
            format_version: None,
            lean_version: None,
        }
    }

    fn handle_line(&mut self, line_no: usize, value: &JsonValue<'_>) -> Result<(), CheckError> {
        let obj = value
            .as_object()
            .ok_or_else(|| CheckError::parse(line_no, "expected JSON object"))?;
        if self.format_version.is_none() {
            return self.handle_meta(line_no, obj);
        }
        if obj.contains_key("in") {
            return self.handle_name(line_no, obj);
        }
        if obj.contains_key("il") {
            return self.handle_level(line_no, obj);
        }
        if obj.contains_key("ie") {
            return self.handle_expr(line_no, obj);
        }
        self.handle_decl(line_no, obj)
    }

    fn admit_id(&mut self, line_no: usize) -> Result<(), CheckError> {
        self.free_ids = self
            .free_ids
            .checked_sub(1)
            .ok_or_else(|| CheckError::parse(line_no, ID_LIMIT))?;
        Ok(())
    }

    fn handle_meta(&mut self, line_no: usize, obj: &JsonObject<'_>) -> Result<(), CheckError> {
        if obj.len() != 1 {
            return Err(CheckError::parse(
                line_no,
                "meta line must contain only 'meta'",
            ));
        }
        let meta = req_obj(obj, "meta", line_no)?;
        expect_fields(meta, 3, "meta", line_no)?;
        let exporter = req_obj(meta, "exporter", line_no)?;
        expect_fields(exporter, 2, "exporter", line_no)?;
        let exporter_name = req_str(exporter, "name", line_no)?;
        if exporter_name != "lean4export" {
            return Err(CheckError::parse(
                line_no,
                format!("unsupported exporter: {exporter_name}"),
            ));
        }
        let _ = req_str(exporter, "version", line_no)?;
        let format = req_obj(meta, "format", line_no)?;
        let format_version = req_str(format, "version", line_no)?;
        expect_fields(format, 1, "format", line_no)?;
        let format_version = match format_version {
            "3.1.0" => "3.1.0",
            "3.2.0" => "3.2.0",
            _ => {
                return Err(CheckError::parse(
                    line_no,
                    format!("unsupported format version: {format_version}"),
                ));
            }
        };
        let lean = req_obj(meta, "lean", line_no)?;
        expect_fields(lean, 2, "lean", line_no)?;
        let lean_version = req_str(lean, "version", line_no)?;
        let _ = req_str(lean, "githash", line_no)?;
        self.env.set_v320(format_version == "3.2.0");
        self.format_version = Some(format_version);
        self.lean_version = Some(lean_version.to_string());
        Ok(())
    }

    fn handle_name(&mut self, line_no: usize, obj: &JsonObject<'_>) -> Result<(), CheckError> {
        if obj.len() != 2 {
            return Err(CheckError::parse(line_no, "invalid name record fields"));
        }
        let id = req_usize(obj, "in", line_no)?;
        if id != self.name_ids.len() {
            return Err(CheckError::parse(
                line_no,
                format!("expected name id {}, got {id}", self.name_ids.len()),
            ));
        }
        let full = if let Some(str_val) = obj.get("str") {
            let s_obj = str_val
                .as_object()
                .ok_or_else(|| CheckError::parse(line_no, "expected object for 'str'"))?;
            expect_fields(s_obj, 2, "str", line_no)?;
            let pre_idx = req_usize(s_obj, "pre", line_no)?;
            let part = req_str(s_obj, "str", line_no)?;
            let pre = self.resolve_name_str_by_idx(pre_idx, line_no)?;
            if part.is_empty() {
                return Err(CheckError::parse(line_no, "empty name component"));
            }
            let numeric = part.bytes().all(|b| b.is_ascii_digit());
            if pre.is_empty() && !numeric && !part.contains(['.', '\\']) {
                Cow::Borrowed(part)
            } else {
                let mut full =
                    String::with_capacity(pre.len().saturating_add(part.len()).saturating_add(2));
                if !pre.is_empty() {
                    full.push_str(pre);
                    full.push('.');
                }
                if numeric {
                    full.push('\\');
                }
                for c in part.chars() {
                    if matches!(c, '.' | '\\') {
                        full.push('\\');
                    }
                    full.push(c);
                }
                Cow::Owned(full)
            }
        } else if let Some(num_val) = obj.get("num") {
            let n_obj = num_val
                .as_object()
                .ok_or_else(|| CheckError::parse(line_no, "expected object for 'num'"))?;
            expect_fields(n_obj, 2, "num", line_no)?;
            let pre_idx = req_usize(n_obj, "pre", line_no)?;
            let num = req_u64(n_obj, "i", line_no)?;
            let pre = self.resolve_name_str_by_idx(pre_idx, line_no)?;
            if pre.is_empty() {
                Cow::Owned(num.to_string())
            } else {
                Cow::Owned(format!("{pre}.{num}"))
            }
        } else {
            return Err(CheckError::parse(
                line_no,
                "name record requires 'str' or 'num'",
            ));
        };
        let interned = self
            .names
            .intern_name(full)
            .ok_or_else(|| CheckError::parse(line_no, "name limit exceeded"))?;
        self.admit_id(line_no)?;
        self.name_ids.push(interned);
        Ok(())
    }

    fn handle_level(&mut self, line_no: usize, obj: &JsonObject<'_>) -> Result<(), CheckError> {
        if obj.len() != 2 {
            return Err(CheckError::parse(line_no, "invalid level record fields"));
        }
        let id = req_usize(obj, "il", line_no)?;
        if id != self.level_ids.len() {
            return Err(CheckError::parse(
                line_no,
                format!("expected level id {}, got {id}", self.level_ids.len()),
            ));
        }
        let level_id = if let Some(v) = obj.get("succ") {
            let inner = self.resolve_level_val(v, line_no)?;
            self.levels
                .succ(inner)
                .ok_or_else(|| CheckError::parse(line_no, LEVEL_LIMIT))?
        } else if let Some(v) = obj.get("param") {
            let name_id = self.resolve_name_id_val(v, line_no)?;
            self.levels
                .param(name_id)
                .ok_or_else(|| CheckError::parse(line_no, LEVEL_LIMIT))?
        } else if let Some(v) = obj.get("max") {
            let (a, b) = self.resolve_level_pair(v, line_no)?;
            self.levels
                .max(a, b)
                .ok_or_else(|| CheckError::parse(line_no, LEVEL_LIMIT))?
        } else if let Some(v) = obj.get("imax") {
            let (a, b) = self.resolve_level_pair(v, line_no)?;
            self.levels
                .imax(a, b)
                .ok_or_else(|| CheckError::parse(line_no, LEVEL_LIMIT))?
        } else {
            return Err(CheckError::parse(line_no, "unknown level record variant"));
        };
        self.admit_id(line_no)?;
        self.level_ids.push(level_id);
        Ok(())
    }

    fn handle_expr(&mut self, line_no: usize, obj: &JsonObject<'_>) -> Result<(), CheckError> {
        if obj.len() != 2 {
            return Err(CheckError::parse(line_no, "invalid expr record fields"));
        }
        let id = req_usize(obj, "ie", line_no)?;
        if id != self.expr_ids.len() {
            return Err(CheckError::parse(
                line_no,
                format!("expected expr id {}, got {id}", self.expr_ids.len()),
            ));
        }
        let expr_id = self.decode_expr_variant(line_no, obj)?;
        self.admit_id(line_no)?;
        self.expr_ids.push(expr_id);
        Ok(())
    }

    fn decode_expr_variant(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<ExprId, CheckError> {
        if let Some(v) = obj.get("bvar") {
            let idx = as_u32(v, line_no, "bvar")?;
            return self
                .exprs
                .bvar(idx)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("sort") {
            let lvl = self.resolve_level_val(v, line_no)?;
            return self
                .exprs
                .sort(lvl)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("const") {
            let c_obj = record(v, 2, "const", line_no)?;
            let name_id = self.resolve_name_id_key(c_obj, "name", line_no)?;
            let us_arr = req_arr(c_obj, "us", line_no)?;
            self.level_args.clear();
            for item in us_arr {
                self.level_args.push(self.resolve_level_val(item, line_no)?);
            }
            return self
                .exprs
                .const_expr(name_id, &self.level_args)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("app") {
            let a_obj = record(v, 2, "app", line_no)?;
            let fn_id = self.resolve_expr_key(a_obj, "fn", line_no)?;
            let arg_id = self.resolve_expr_key(a_obj, "arg", line_no)?;
            return self
                .exprs
                .app(fn_id, arg_id)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("lam") {
            return self.decode_binder(v, false, line_no);
        }
        if let Some(v) = obj.get("forallE") {
            return self.decode_binder(v, true, line_no);
        }
        if let Some(v) = obj.get("letE") {
            let l_obj = record(v, 5, "letE", line_no)?;
            let _ = self.resolve_prefix_id_key(l_obj, "name", line_no)?;
            let ty_id = self.resolve_expr_key(l_obj, "type", line_no)?;
            let val_id = self.resolve_expr_key(l_obj, "value", line_no)?;
            let body_id = self.resolve_expr_key(l_obj, "body", line_no)?;
            let _ = req_bool(l_obj, "nondep", line_no)?;
            return self
                .exprs
                .let_expr(ANONYMOUS, ty_id, val_id, body_id, false)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("proj") {
            let p_obj = record(v, 3, "proj", line_no)?;
            let type_name = self.resolve_name_id_key(p_obj, "typeName", line_no)?;
            let idx = req_u32(p_obj, "idx", line_no)?;
            let struct_id = self.resolve_expr_key(p_obj, "struct", line_no)?;
            return self
                .exprs
                .proj(type_name, idx, struct_id)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("natVal") {
            let raw = v
                .as_str()
                .ok_or_else(|| CheckError::parse(line_no, "expected string for 'natVal'"))?;
            if raw.len() > MAX_NAT_DIGITS {
                return Err(CheckError::parse(line_no, "natural literal limit exceeded"));
            }
            self.literal_steps = self
                .literal_steps
                .checked_sub(decimal_parse_cost(raw.len()))
                .ok_or_else(|| CheckError::parse(line_no, LITERAL_STEP_LIMIT))?;
            let nat = Nat::parse_decimal_canonical(raw)
                .map_err(|err| CheckError::parse(line_no, err.to_string()))?;
            return self
                .exprs
                .nat_lit(nat)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("strVal") {
            let raw = v
                .as_str()
                .ok_or_else(|| CheckError::parse(line_no, "expected string for 'strVal'"))?;
            return self
                .exprs
                .intern_str(Cow::Borrowed(raw))
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("mdata") {
            let m_obj = record(v, 2, "mdata", line_no)?;
            let _ = req_obj(m_obj, "data", line_no)?;
            return self.resolve_expr_key(m_obj, "expr", line_no);
        }
        Err(CheckError::parse(line_no, "unknown expr record variant"))
    }

    fn decode_binder(
        &mut self,
        val: &JsonValue<'_>,
        is_forall: bool,
        line_no: usize,
    ) -> Result<ExprId, CheckError> {
        let obj = record(val, 4, if is_forall { "forallE" } else { "lam" }, line_no)?;
        let _ = self.resolve_prefix_id_key(obj, "name", line_no)?;
        let ty_id = self.resolve_expr_key(obj, "type", line_no)?;
        let body_id = self.resolve_expr_key(obj, "body", line_no)?;
        check_binder_info(req_str(obj, "binderInfo", line_no)?, line_no)?;
        let info = BinderInfo::Default;
        let created = if is_forall {
            self.exprs.forall(ANONYMOUS, ty_id, body_id, info)
        } else {
            self.exprs.lam(ANONYMOUS, ty_id, body_id, info)
        };
        created.ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))
    }

    fn handle_decl(&mut self, line_no: usize, obj: &JsonObject<'_>) -> Result<(), CheckError> {
        if obj.len() != 1 {
            return Err(CheckError::parse(
                line_no,
                "declaration line must contain exactly one key",
            ));
        }
        if let Some(v) = obj.get("axiom") {
            let a = record(v, 4, "axiom", line_no)?;
            let header = self.parse_header(a, line_no)?;
            let is_unsafe = req_bool(a, "isUnsafe", line_no)?;
            if is_unsafe {
                return Err(CheckError::parse(line_no, "unsafe axiom rejected"));
            }
            return self.insert_decl(line_no, Declaration::Axiom { header, is_unsafe });
        }
        if let Some(v) = obj.get("def") {
            let d = record(v, 7, "def", line_no)?;
            let header = self.parse_header(d, line_no)?;
            let value = self.resolve_closed_expr_key(d, "value", line_no)?;
            let hints = parse_hints(
                d.get("hints")
                    .ok_or_else(|| CheckError::parse(line_no, "missing 'hints' field"))?,
                line_no,
            )?;
            let safety = parse_safety(req_str(d, "safety", line_no)?, line_no)?;
            if safety != Safety::Safe {
                return Err(CheckError::parse(line_no, "non-safe definition rejected"));
            }
            let all = self.parse_name_list(d, "all", line_no)?;
            return self.insert_decl(
                line_no,
                Declaration::Definition {
                    header,
                    value,
                    hints,
                    safety,
                    all,
                },
            );
        }
        if let Some(v) = obj.get("thm") {
            let t = record(v, 5, "thm", line_no)?;
            let header = self.parse_header(t, line_no)?;
            let value = self.resolve_closed_expr_key(t, "value", line_no)?;
            let all = self.parse_name_list(t, "all", line_no)?;
            return self.insert_decl(line_no, Declaration::Theorem { header, value, all });
        }
        if let Some(v) = obj.get("opaque") {
            let o = record(v, 6, "opaque", line_no)?;
            let header = self.parse_header(o, line_no)?;
            let value = self.resolve_closed_expr_key(o, "value", line_no)?;
            let is_unsafe = req_bool(o, "isUnsafe", line_no)?;
            if is_unsafe {
                return Err(CheckError::parse(line_no, "unsafe opaque rejected"));
            }
            let all = self.parse_name_list(o, "all", line_no)?;
            return self.insert_decl(
                line_no,
                Declaration::Opaque {
                    header,
                    value,
                    is_unsafe,
                    all,
                },
            );
        }
        if let Some(v) = obj.get("quot") {
            let q = record(v, 4, "quot", line_no)?;
            let header = self.parse_header(q, line_no)?;
            let kind = parse_quot_kind(req_str(q, "kind", line_no)?, line_no)?;
            return self.insert_decl(line_no, Declaration::Quot { header, kind });
        }
        if let Some(v) = obj.get("inductive") {
            return self.handle_inductive(v, line_no);
        }
        Err(CheckError::parse(line_no, "unknown record kind"))
    }

    fn handle_inductive(&mut self, val: &JsonValue<'_>, line_no: usize) -> Result<(), CheckError> {
        let ind = record(val, 3, "inductive", line_no)?;
        let types = req_arr(ind, "types", line_no)?;
        if types.is_empty() {
            return Err(CheckError::parse(
                line_no,
                "inductive 'types' must not be empty",
            ));
        }
        let ctors = req_arr(ind, "ctors", line_no)?;
        let recs = req_arr(ind, "recs", line_no)?;
        let format = self
            .format_version
            .ok_or_else(|| CheckError::parse(line_no, "missing meta header"))?;
        let v320 = format == "3.2.0";
        let mut block = Vec::new();
        for entry in types {
            let fields = if v320 { 15 } else { 11 };
            let obj = record(entry, fields, "inductive.type", line_no)?;
            let header = self.parse_header(obj, line_no)?;
            let is_unsafe = req_bool(obj, "isUnsafe", line_no)?;
            if is_unsafe {
                return Err(CheckError::parse(line_no, "unsafe inductive rejected"));
            }
            let num_params = req_u32(obj, "numParams", line_no)?;
            let num_indices = req_u32(obj, "numIndices", line_no)?;
            let num_nested = req_u32(obj, "numNested", line_no)?;
            let all = self.parse_name_list(obj, "all", line_no)?;
            let ctor_names = self.parse_name_list(obj, "ctors", line_no)?;
            let is_rec = req_bool(obj, "isRec", line_no)?;
            let is_reflexive = if v320 {
                false
            } else {
                req_bool(obj, "isReflexive", line_no)?
            };
            let flags = if v320 {
                InductiveFlags::V320 {
                    is_impredicative: req_bool(obj, "isImpredicative", line_no)?,
                    is_k: req_bool(obj, "isK", line_no)?,
                    has_projections: req_bool(obj, "hasProjections", line_no)?,
                    has_eta: req_bool(obj, "hasEta", line_no)?,
                    has_large_elim: req_bool(obj, "hasLargeElim", line_no)?,
                }
            } else {
                InductiveFlags::V310
            };
            block.push(Declaration::Inductive {
                header,
                is_unsafe,
                num_params,
                num_indices,
                num_nested,
                all,
                ctors: ctor_names,
                is_rec,
                is_reflexive,
                flags,
            });
        }
        for entry in ctors {
            let obj = record(entry, 8, "inductive.ctor", line_no)?;
            let header = self.parse_header(obj, line_no)?;
            let is_unsafe = req_bool(obj, "isUnsafe", line_no)?;
            if is_unsafe {
                return Err(CheckError::parse(line_no, "unsafe constructor rejected"));
            }
            let induct = self.resolve_name_key(obj, "induct", line_no)?;
            let cidx = req_u32(obj, "cidx", line_no)?;
            let num_params = req_u32(obj, "numParams", line_no)?;
            let num_fields = req_u32(obj, "numFields", line_no)?;
            block.push(Declaration::Constructor {
                header,
                is_unsafe,
                induct,
                cidx,
                num_params,
                num_fields,
            });
        }
        for entry in recs {
            block.push(self.parse_recursor(entry, line_no)?);
        }
        if !self.parse_only {
            return check_and_insert_inductive(
                &mut self.env,
                &mut self.names,
                &mut self.levels,
                &mut self.exprs,
                block,
            )
            .map_err(|err| map_kernel_err(line_no, err));
        }
        for decl in block {
            self.insert_decl(line_no, decl)?;
        }
        Ok(())
    }

    fn parse_recursor(
        &self,
        entry: &JsonValue<'_>,
        line_no: usize,
    ) -> Result<Declaration, CheckError> {
        let obj = record(entry, 11, "inductive.rec", line_no)?;
        let header = self.parse_header(obj, line_no)?;
        let is_unsafe = req_bool(obj, "isUnsafe", line_no)?;
        if is_unsafe {
            return Err(CheckError::parse(line_no, "unsafe recursor rejected"));
        }
        let all = self.parse_name_list(obj, "all", line_no)?;
        let num_params = req_u32(obj, "numParams", line_no)?;
        let num_indices = req_u32(obj, "numIndices", line_no)?;
        let num_motives = req_u32(obj, "numMotives", line_no)?;
        let num_minors = req_u32(obj, "numMinors", line_no)?;
        let k = req_bool(obj, "k", line_no)?;
        let rules_arr = req_arr(obj, "rules", line_no)?;
        let mut rules = Vec::with_capacity(rules_arr.len());
        for rule_val in rules_arr {
            let r_obj = record(rule_val, 3, "recursor.rule", line_no)?;
            let ctor = self.resolve_name_key(r_obj, "ctor", line_no)?;
            let nfields = req_u32(r_obj, "nfields", line_no)?;
            let rhs = self.resolve_closed_expr_key(r_obj, "rhs", line_no)?;
            rules.push(RecursorRule { ctor, nfields, rhs });
        }
        Ok(Declaration::Recursor {
            header,
            is_unsafe,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        })
    }

    fn insert_decl(&mut self, line_no: usize, decl: Declaration) -> Result<(), CheckError> {
        if self.parse_only {
            return self
                .env
                .insert(decl)
                .map_err(|err| map_env_err(line_no, err));
        }
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
        .map_err(|err| map_kernel_err(line_no, err))
    }

    fn resolve_name_str_by_idx(&self, idx: usize, line_no: usize) -> Result<&str, CheckError> {
        let &id = self
            .name_ids
            .get(idx)
            .ok_or_else(|| CheckError::parse(line_no, "name prefix id out of bounds"))?;
        self.names
            .get(id)
            .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))
    }

    fn resolve_name_id_val(
        &self,
        val: &JsonValue<'_>,
        line_no: usize,
    ) -> Result<NameId, CheckError> {
        let idx = as_name_index(val, self.name_ids.len(), line_no)?;
        self.name_ids
            .get(idx)
            .copied()
            .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))
    }

    fn resolve_name_id_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<NameId, CheckError> {
        let val = obj
            .get(key)
            .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
        self.resolve_name_id_val(val, line_no)
    }

    fn resolve_prefix_id_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<NameId, CheckError> {
        let idx = req_usize(obj, key, line_no)?;
        self.name_ids.get(idx).copied().ok_or_else(|| {
            CheckError::parse(line_no, format!("prefix name id {idx} out of bounds"))
        })
    }

    fn parse_header(
        &self,
        obj: &JsonObject<'_>,
        line_no: usize,
    ) -> Result<DeclarationHeader, CheckError> {
        let name = self.resolve_name_key(obj, "name", line_no)?;
        let level_params = self.parse_name_list(obj, "levelParams", line_no)?;
        let ty = self.resolve_closed_expr_key(obj, "type", line_no)?;
        Ok(DeclarationHeader {
            name,
            level_params,
            ty,
        })
    }

    fn parse_name_list(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<Vec<String>, CheckError> {
        let items = req_arr(obj, key, line_no)?;
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let name_id = self.resolve_name_id_val(item, line_no)?;
            let name = self
                .names
                .get(name_id)
                .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))?;
            self.charge(name.len(), line_no)?;
            out.push(name.to_string());
        }
        Ok(out)
    }

    fn resolve_name_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<String, CheckError> {
        let name_id = self.resolve_name_id_key(obj, key, line_no)?;
        let name = self
            .names
            .get(name_id)
            .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))?;
        self.charge(name.len(), line_no)?;
        Ok(name.to_string())
    }

    fn charge(&self, bytes: usize, line_no: usize) -> Result<(), CheckError> {
        let used = self.payload.get().saturating_add(bytes).saturating_add(24);
        if used > self.max_payload {
            return Err(CheckError::parse(line_no, "declaration limit exceeded"));
        }
        self.payload.set(used);
        Ok(())
    }

    fn resolve_level_val(
        &self,
        val: &JsonValue<'_>,
        line_no: usize,
    ) -> Result<LevelId, CheckError> {
        let idx = as_usize(val, line_no, "level id")?;
        self.level_ids
            .get(idx)
            .copied()
            .ok_or_else(|| CheckError::parse(line_no, "level id out of bounds"))
    }

    fn resolve_level_pair(
        &self,
        val: &JsonValue<'_>,
        line_no: usize,
    ) -> Result<(LevelId, LevelId), CheckError> {
        let arr = val
            .as_array()
            .ok_or_else(|| CheckError::parse(line_no, "expected level pair array"))?;
        let [first, second] = arr else {
            return Err(CheckError::parse(line_no, "level pair must have length 2"));
        };
        Ok((
            self.resolve_level_val(first, line_no)?,
            self.resolve_level_val(second, line_no)?,
        ))
    }

    fn resolve_expr_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<ExprId, CheckError> {
        let val = obj
            .get(key)
            .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
        let idx = as_usize(val, line_no, key)?;
        self.expr_ids
            .get(idx)
            .copied()
            .ok_or_else(|| CheckError::parse(line_no, "expr id out of bounds"))
    }

    fn resolve_closed_expr_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<ExprId, CheckError> {
        let id = self.resolve_expr_key(obj, key, line_no)?;
        if !self.exprs.is_closed(id) {
            return Err(CheckError::parse(
                line_no,
                format!("expression '{key}' contains loose bound variables"),
            ));
        }
        Ok(id)
    }

    fn finish(self) -> Result<StreamSummary, CheckError> {
        let format_version = self
            .format_version
            .ok_or_else(|| CheckError::parse(0, "empty NDJSON stream: missing meta header"))?;
        let lean_version = self
            .lean_version
            .ok_or_else(|| CheckError::parse(0, "empty NDJSON stream: missing lean version"))?;
        Ok(StreamSummary {
            format_version: format_version.to_string(),
            lean_version,
            names_count: self.name_ids.len().saturating_sub(1),
            levels_count: self.level_ids.len().saturating_sub(1),
            exprs_count: self.expr_ids.len(),
            total_decls: self.env.len(),
            counts: self.env.counts(),
        })
    }
}

fn map_kernel_err(line_no: usize, err: KernelError) -> CheckError {
    match err {
        KernelError::Policy(err) => CheckError::policy(line_no, err.to_string()),
        KernelError::Env(err) => map_env_err(line_no, err),
        other => CheckError::type_check(line_no, other.to_string()),
    }
}

fn map_env_err(line_no: usize, err: EnvError) -> CheckError {
    match err {
        EnvError::PolicyViolation(policy_err) => {
            CheckError::policy(line_no, policy_err.to_string())
        }
        EnvError::DuplicateDeclaration { .. } | EnvError::DuplicateLevelParam { .. } => {
            CheckError::duplicate(line_no, err.to_string())
        }
        EnvError::EmptyName
        | EnvError::EmptyLevelParam { .. }
        | EnvError::TooManyDeclarations => CheckError::parse(line_no, err.to_string()),
    }
}

pub fn check_ndjson_stream<R: BufRead>(
    mut reader: R,
    policy: AxiomPolicy,
    limits: Limits,
    parse_only: bool,
) -> Result<StreamSummary, CheckError> {
    let mut state = StreamState::new(policy, limits, parse_only);
    let mut spill = Vec::with_capacity(256);
    let mut line_no = 1_usize;
    loop {
        let buf = match reader.fill_buf() {
            Ok(buf) => buf,
            Err(err) if err.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(CheckError::io(line_no, err.to_string())),
        };
        if buf.is_empty() {
            if !spill.is_empty() {
                handle_bytes(&mut state, line_no, &spill, &mut JsonBuffers::default())?;
            }
            break;
        }
        let len = buf.len();
        let mut buffers = JsonBuffers::default();
        let mut start = 0_usize;
        while let Some(rel) = find_newline(buf.get(start..).unwrap_or(&[])) {
            let Some(end) = start.checked_add(rel) else {
                return Err(CheckError::parse(line_no, "line length limit exceeded"));
            };
            let line = buf.get(start..end).unwrap_or(&[]);
            if spill.is_empty() {
                if line.len() > MAX_LINE_BYTES {
                    return Err(CheckError::parse(line_no, "line length limit exceeded"));
                }
                handle_bytes(&mut state, line_no, line, &mut buffers)?;
            } else {
                if spill.len().saturating_add(line.len()) > MAX_LINE_BYTES {
                    return Err(CheckError::parse(line_no, "line length limit exceeded"));
                }
                spill.extend_from_slice(line);
                handle_bytes(&mut state, line_no, &spill, &mut JsonBuffers::default())?;
                spill.clear();
            }
            line_no = line_no.saturating_add(1);
            start = end.saturating_add(1);
        }
        if start < len {
            let line = buf.get(start..).unwrap_or(&[]);
            if spill.len().saturating_add(line.len()) > MAX_LINE_BYTES {
                return Err(CheckError::parse(line_no, "line length limit exceeded"));
            }
            spill.extend_from_slice(line);
        }
        reader.consume(len);
    }
    state.finish()
}

#[inline]
fn find_newline(bytes: &[u8]) -> Option<usize> {
    const ONES: u64 = 0x0101_0101_0101_0101_u64;
    const HIGHS: u64 = 0x8080_8080_8080_8080_u64;
    const NEWLINES: u64 = 0x0a0a_0a0a_0a0a_0a0a_u64;
    let mut base = 0_usize;
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        let Ok(array) = <[u8; 8]>::try_from(chunk) else {
            return None;
        };
        let word = u64::from_le_bytes(array) ^ NEWLINES;
        let mask = word.wrapping_sub(ONES) & !word & HIGHS;
        if mask != 0 {
            let shift = u32::try_from(mask.trailing_zeros()).ok()?;
            let rel = usize::try_from(shift.wrapping_shr(3)).ok()?;
            return base.checked_add(rel);
        }
        base = base.checked_add(8)?;
    }
    for (i, &byte) in chunks.remainder().iter().enumerate() {
        if byte == b'\n' {
            return base.checked_add(i);
        }
    }
    None
}

fn handle_bytes<'a>(
    state: &mut StreamState,
    line_no: usize,
    bytes: &'a [u8],
    buffers: &mut JsonBuffers<'a>,
) -> Result<(), CheckError> {
    let Some(&first) = bytes.first() else {
        return Ok(());
    };
    if matches!(first, b' ' | b'\t' | b'\r')
        && bytes.iter().all(|&b| matches!(b, b' ' | b'\t' | b'\r'))
    {
        return Ok(());
    }
    if state.format_version.is_some() {
        if try_fast_expr(state, line_no, bytes)? {
            return Ok(());
        }
        if try_fast_name(state, line_no, bytes)? {
            return Ok(());
        }
    }
    let line = std::str::from_utf8(bytes)
        .map_err(|_| CheckError::io(line_no, "stream did not contain valid UTF-8"))?
        .trim();
    if line.is_empty() {
        return Ok(());
    }
    let value = parse_json(line, buffers).map_err(|err| CheckError::parse(line_no, err.message))?;
    state.handle_line(line_no, &value)?;
    buffers.recycle(value);
    Ok(())
}

#[inline]
fn eat(bytes: &[u8], pos: &mut usize, lit: &[u8]) -> Option<()> {
    let rest = bytes.get(*pos..)?;
    if !rest.starts_with(lit) {
        return None;
    }
    *pos = pos.wrapping_add(lit.len());
    Some(())
}

#[inline(always)]
fn eat_u32(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let mut at = *pos;
    let first = *bytes.get(at)?;
    if !first.is_ascii_digit() {
        return None;
    }
    at = at.wrapping_add(1);
    let mut value = u64::from(first.wrapping_sub(b'0'));
    if first == b'0' {
        if bytes.get(at).is_some_and(u8::is_ascii_digit) {
            return None;
        }
        *pos = at;
        return Some(0);
    }
    let mut digits = 1_u32;
    while let Some(&b) = bytes.get(at) {
        if !b.is_ascii_digit() {
            break;
        }
        if digits >= 10 {
            return None;
        }
        value = value
            .wrapping_mul(10)
            .wrapping_add(u64::from(b.wrapping_sub(b'0')));
        digits = digits.wrapping_add(1);
        at = at.wrapping_add(1);
    }
    *pos = at;
    u32::try_from(value).ok()
}

#[inline(always)]
fn eat_u64(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let mut at = *pos;
    let first = *bytes.get(at)?;
    if !first.is_ascii_digit() {
        return None;
    }
    at = at.wrapping_add(1);
    let mut value = u128::from(first.wrapping_sub(b'0'));
    if first == b'0' {
        if bytes.get(at).is_some_and(u8::is_ascii_digit) {
            return None;
        }
        *pos = at;
        return Some(0);
    }
    let mut digits = 1_u32;
    while let Some(&b) = bytes.get(at) {
        if !b.is_ascii_digit() {
            break;
        }
        if digits >= 20 {
            return None;
        }
        value = value
            .wrapping_mul(10)
            .wrapping_add(u128::from(b.wrapping_sub(b'0')));
        digits = digits.wrapping_add(1);
        at = at.wrapping_add(1);
    }
    *pos = at;
    u64::try_from(value).ok()
}

#[inline(always)]
fn eat_binder_info(bytes: &[u8], pos: &mut usize) -> Option<()> {
    for info in [
        b"\"default\"".as_slice(),
        b"\"implicit\"".as_slice(),
        b"\"strictImplicit\"".as_slice(),
        b"\"instImplicit\"".as_slice(),
    ] {
        if bytes.get(*pos..).is_some_and(|rest| rest.starts_with(info)) {
            *pos = pos.checked_add(info.len())?;
            return Some(());
        }
    }
    None
}

fn try_fast_expr(
    state: &mut StreamState,
    line_no: usize,
    bytes: &[u8],
) -> Result<bool, CheckError> {
    let mut pos = 0_usize;
    let parsed = (|| -> Option<(u32, FastKind)> {
        let kind = match bytes.get(2).copied() {
            Some(b'a') => {
                eat(bytes, &mut pos, b"{\"app\":{\"arg\":")?;
            let arg = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b",\"fn\":")?;
            let fun = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b"},\"ie\":")?;
            let id = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b"}")?;
            Some((id, FastKind::App(fun, arg)))
            }
            Some(b'b') => {
                eat(bytes, &mut pos, b"{\"bvar\":")?;
            let idx = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b",\"ie\":")?;
            let id = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b"}")?;
            Some((id, FastKind::BVar(idx)))
            }
            Some(b'c') => {
                eat(bytes, &mut pos, b"{\"const\":{\"name\":")?;
            let name = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b",\"us\":[")?;
            let mut levels = [LevelId(0); 4];
            let mut len = 0_usize;
            if !bytes.get(pos..).is_some_and(|r| r.starts_with(b"]")) {
                loop {
                    let lvl = eat_u32(bytes, &mut pos)?;
                    *levels.get_mut(len)? = LevelId(lvl);
                    len = len.checked_add(1)?;
                    match bytes.get(pos)? {
                        b',' => pos = pos.checked_add(1)?,
                        b']' => break,
                        _ => return None,
                    }
                }
            }
            eat(bytes, &mut pos, b"]},\"ie\":")?;
            let id = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b"}")?;
            Some((id, FastKind::Const(name, levels, len)))
            }
            Some(b'f') => {
                eat(bytes, &mut pos, b"{\"forallE\":{\"binderInfo\":")?;
            eat_binder_info(bytes, &mut pos)?;
            eat(bytes, &mut pos, b",\"body\":")?;
            let body = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b",\"name\":")?;
            let name = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b",\"type\":")?;
            let ty = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b"},\"ie\":")?;
            let id = eat_u32(bytes, &mut pos)?;
            eat(bytes, &mut pos, b"}")?;
            Some((id, FastKind::Binder(name, ty, body, true)))
            }
            Some(b'i') => {
                eat(bytes, &mut pos, b"{\"ie\":")?;
            let id = eat_u32(bytes, &mut pos)?;
            if bytes.get(pos..).is_some_and(|r| r.starts_with(b",\"lam\":{")) {
                eat(bytes, &mut pos, b",\"lam\":{\"binderInfo\":")?;
                eat_binder_info(bytes, &mut pos)?;
                eat(bytes, &mut pos, b",\"body\":")?;
                let body = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b",\"name\":")?;
                let name = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b",\"type\":")?;
                let ty = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b"}}")?;
                Some((id, FastKind::Binder(name, ty, body, false)))
            } else if bytes.get(pos..).is_some_and(|r| r.starts_with(b",\"proj\":{")) {
                eat(bytes, &mut pos, b",\"proj\":{\"idx\":")?;
                let idx = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b",\"struct\":")?;
                let st = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b",\"typeName\":")?;
                let ty_name = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b"}}")?;
                Some((id, FastKind::Proj(ty_name, idx, st)))
            } else if bytes.get(pos..).is_some_and(|r| r.starts_with(b",\"sort\":")) {
                eat(bytes, &mut pos, b",\"sort\":")?;
                let lvl = eat_u32(bytes, &mut pos)?;
                eat(bytes, &mut pos, b"}")?;
                Some((id, FastKind::Sort(lvl)))
                } else {
                    None
                }
            }
            _ => None,
        };
        if pos != bytes.len() {
            return None;
        }
        kind
    })();
    let Some((id, kind)) = parsed else {
        return Ok(false);
    };
    if usize::try_from(id).ok() != Some(state.expr_ids.len()) {
        return Ok(false);
    }
    let expr_id = match kind {
        FastKind::BVar(idx) => state.exprs.bvar(idx),
        FastKind::Sort(lvl) => {
            let Ok(idx) = usize::try_from(lvl) else {
                return Ok(false);
            };
            let Some(&level) = state.level_ids.get(idx) else {
                return Ok(false);
            };
            state.exprs.sort(level)
        }
        FastKind::App(fun, arg) => {
            let (Ok(fun), Ok(arg)) = (usize::try_from(fun), usize::try_from(arg)) else {
                return Ok(false);
            };
            let (Some(&fn_id), Some(&arg_id)) =
                (state.expr_ids.get(fun), state.expr_ids.get(arg))
            else {
                return Ok(false);
            };
            state.exprs.app(fn_id, arg_id)
        }
        FastKind::Binder(name, ty, body, is_forall) => {
            let Ok(name_idx) = usize::try_from(name) else {
                return Ok(false);
            };
            if state.name_ids.get(name_idx).is_none() {
                return Ok(false);
            }
            let (Ok(ty_idx), Ok(body_idx)) =
                (usize::try_from(ty), usize::try_from(body))
            else {
                return Ok(false);
            };
            let (Some(&ty_id), Some(&body_id)) =
                (state.expr_ids.get(ty_idx), state.expr_ids.get(body_idx))
            else {
                return Ok(false);
            };
            if is_forall {
                state.exprs.forall(ANONYMOUS, ty_id, body_id, BinderInfo::Default)
            } else {
                state.exprs.lam(ANONYMOUS, ty_id, body_id, BinderInfo::Default)
            }
        }
        FastKind::Const(name, levels, len) => {
            if name == 0 {
                return Ok(false);
            }
            let Ok(name_idx) = usize::try_from(name) else {
                return Ok(false);
            };
            let Some(&name_id) = state.name_ids.get(name_idx) else {
                return Ok(false);
            };
            let Some(slice) = levels.get(..len) else {
                return Ok(false);
            };
            let mut resolved = [LevelId(0); 4];
            for (dst, lvl) in resolved.iter_mut().zip(slice) {
                let Ok(idx) = usize::try_from(lvl.0) else {
                    return Ok(false);
                };
                let Some(&level) = state.level_ids.get(idx) else {
                    return Ok(false);
                };
                *dst = level;
            }
            let Some(slice) = resolved.get(..len) else {
                return Ok(false);
            };
            state.exprs.const_expr(name_id, slice)
        }
        FastKind::Proj(name, idx, st) => {
            if name == 0 {
                return Ok(false);
            }
            let Ok(name_idx) = usize::try_from(name) else {
                return Ok(false);
            };
            let Ok(st_idx) = usize::try_from(st) else {
                return Ok(false);
            };
            let Some(&name_id) = state.name_ids.get(name_idx) else {
                return Ok(false);
            };
            let Some(&st_id) = state.expr_ids.get(st_idx) else {
                return Ok(false);
            };
            state.exprs.proj(name_id, idx, st_id)
        }
    };
    let expr_id = expr_id.ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))?;
    state.admit_id(line_no)?;
    state.expr_ids.push(expr_id);
    Ok(true)
}

fn try_fast_name(
    state: &mut StreamState,
    line_no: usize,
    bytes: &[u8],
) -> Result<bool, CheckError> {
    let parsed = (|| -> Option<(u32, TextOrNum<'_>)> {
        let mut pos = 0_usize;
        eat(bytes, &mut pos, b"{\"in\":")?;
        let id = eat_u32(bytes, &mut pos)?;
        match bytes.get(pos)? {
            b',' => {
                if bytes.get(pos..)?.starts_with(b",\"str\":{\"pre\":") {
                    eat(bytes, &mut pos, b",\"str\":{\"pre\":")?;
                    let pre = eat_u32(bytes, &mut pos)?;
                    eat(bytes, &mut pos, b",\"str\":\"")?;
                    let start = pos;
                    while let Some(&b) = bytes.get(pos) {
                        if b == b'"' {
                            break;
                        }
                        if b == b'\\' || b < 0x20 {
                            return None;
                        }
                        pos = pos.wrapping_add(1);
                    }
                    let part = bytes.get(start..pos)?;
                    eat(bytes, &mut pos, b"\"}}")?;
                    if pos != bytes.len() {
                        return None;
                    }
                    Some((id, TextOrNum::Str(pre, part)))
                } else if bytes.get(pos..)?.starts_with(b",\"num\":{\"i\":") {
                    eat(bytes, &mut pos, b",\"num\":{\"i\":")?;
                    let num = eat_u64(bytes, &mut pos)?;
                    eat(bytes, &mut pos, b",\"pre\":")?;
                    let pre = eat_u32(bytes, &mut pos)?;
                    eat(bytes, &mut pos, b"}}")?;
                    if pos != bytes.len() {
                        return None;
                    }
                    Some((id, TextOrNum::Num(pre, num)))
                } else {
                    None
                }
            }
            _ => None,
        }
    })();
    let Some((id, kind)) = parsed else {
        return Ok(false);
    };
    let Ok(id_usize) = usize::try_from(id) else {
        return Ok(false);
    };
    if id_usize != state.name_ids.len() {
        return Ok(false);
    }
    let full = match kind {
        TextOrNum::Str(pre_idx, part_bytes) => {
            let Ok(part) = std::str::from_utf8(part_bytes) else {
                return Ok(false);
            };
            let Ok(pre_usize) = usize::try_from(pre_idx) else {
                return Ok(false);
            };
            let Some(pre) = state.resolve_name_str_by_idx(pre_usize, line_no).ok() else {
                return Ok(false);
            };
            if part.is_empty() {
                return Ok(false);
            }
            let numeric = part.bytes().all(|b| b.is_ascii_digit());
            if pre.is_empty() && !numeric && !part.contains(['.', '\\']) {
                Cow::Borrowed(part)
            } else {
                let mut full = String::with_capacity(
                    pre.len().saturating_add(part.len()).saturating_add(2),
                );
                if !pre.is_empty() {
                    full.push_str(pre);
                    full.push('.');
                }
                if numeric {
                    full.push('\\');
                }
                for c in part.chars() {
                    if matches!(c, '.' | '\\') {
                        full.push('\\');
                    }
                    full.push(c);
                }
                Cow::Owned(full)
            }
        }
        TextOrNum::Num(pre_idx, num) => {
            let Ok(pre_usize) = usize::try_from(pre_idx) else {
                return Ok(false);
            };
            let Some(pre) = state.resolve_name_str_by_idx(pre_usize, line_no).ok() else {
                return Ok(false);
            };
            if pre.is_empty() {
                Cow::Owned(num.to_string())
            } else {
                Cow::Owned(format!("{pre}.{num}"))
            }
        }
    };
    let Some(interned) = state.names.intern_name(full) else {
        return Err(CheckError::parse(line_no, "name limit exceeded"));
    };
    state.admit_id(line_no)?;
    state.name_ids.push(interned);
    Ok(true)
}

enum TextOrNum<'a> {
    Str(u32, &'a [u8]),
    Num(u32, u64),
}

enum FastKind {
    BVar(u32),
    Sort(u32),
    App(u32, u32),
    Binder(u32, u32, u32, bool),
    Const(u32, [LevelId; 4], usize),
    Proj(u32, u32, u32),
}

fn check_binder_info(raw: &str, line_no: usize) -> Result<(), CheckError> {
    match raw {
        "default" | "implicit" | "strictImplicit" | "instImplicit" => Ok(()),
        _ => Err(CheckError::parse(
            line_no,
            format!("invalid binderInfo: {raw}"),
        )),
    }
}

fn parse_safety(raw: &str, line_no: usize) -> Result<Safety, CheckError> {
    match raw {
        "safe" => Ok(Safety::Safe),
        "partial" => Ok(Safety::Partial),
        "unsafe" => Ok(Safety::Unsafe),
        _ => Err(CheckError::parse(line_no, format!("invalid safety: {raw}"))),
    }
}

fn parse_quot_kind(raw: &str, line_no: usize) -> Result<QuotKind, CheckError> {
    match raw {
        "type" => Ok(QuotKind::Type),
        "ctor" => Ok(QuotKind::Ctor),
        "lift" => Ok(QuotKind::Lift),
        "ind" => Ok(QuotKind::Ind),
        _ => Err(CheckError::parse(
            line_no,
            format!("invalid quot kind: {raw}"),
        )),
    }
}

fn parse_hints(val: &JsonValue<'_>, line_no: usize) -> Result<ReducibilityHint, CheckError> {
    if let Some(s) = val.as_str() {
        return match s {
            "abbrev" => Ok(ReducibilityHint::Abbrev),
            "opaque" => Ok(ReducibilityHint::Opaque),
            _ => Err(CheckError::parse(line_no, format!("invalid hint: {s}"))),
        };
    }
    if let Some(obj) = val.as_object() {
        expect_fields(obj, 1, "hints", line_no)?;
        return Ok(ReducibilityHint::Regular(req_u32(obj, "regular", line_no)?));
    }
    Err(CheckError::parse(line_no, "invalid 'hints' value"))
}

fn expect_fields(
    obj: &JsonObject<'_>,
    count: usize,
    label: &str,
    line_no: usize,
) -> Result<(), CheckError> {
    if obj.len() <= count {
        return Ok(());
    }
    Err(CheckError::parse(
        line_no,
        format!("unexpected field in '{label}'"),
    ))
}

fn record<'a>(
    val: &'a JsonValue<'a>,
    count: usize,
    label: &str,
    line_no: usize,
) -> Result<&'a JsonObject<'a>, CheckError> {
    let obj = val
        .as_object()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected object for '{label}'")))?;
    expect_fields(obj, count, label, line_no)?;
    Ok(obj)
}

fn as_u64(val: &JsonValue<'_>, line_no: usize, label: &str) -> Result<u64, CheckError> {
    val.as_u64().ok_or_else(|| {
        CheckError::parse(
            line_no,
            format!("expected non-negative integer for '{label}'"),
        )
    })
}

fn as_u32(val: &JsonValue<'_>, line_no: usize, label: &str) -> Result<u32, CheckError> {
    let n = as_u64(val, line_no, label)?;
    u32::try_from(n)
        .map_err(|_| CheckError::parse(line_no, format!("integer overflow for '{label}'")))
}

fn as_usize(val: &JsonValue<'_>, line_no: usize, label: &str) -> Result<usize, CheckError> {
    let n = as_u64(val, line_no, label)?;
    usize::try_from(n)
        .map_err(|_| CheckError::parse(line_no, format!("index overflow for '{label}'")))
}

fn as_name_index(
    val: &JsonValue<'_>,
    names_len: usize,
    line_no: usize,
) -> Result<usize, CheckError> {
    let idx = as_usize(val, line_no, "name id")?;
    if idx == 0 || idx >= names_len {
        return Err(CheckError::parse(
            line_no,
            format!("name id {idx} out of valid range 1..{names_len}"),
        ));
    }
    Ok(idx)
}

fn req_obj<'a>(
    obj: &'a JsonObject<'a>,
    key: &str,
    line_no: usize,
) -> Result<&'a JsonObject<'a>, CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_object()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected object for '{key}'")))
}

fn req_arr<'a>(
    obj: &'a JsonObject<'a>,
    key: &str,
    line_no: usize,
) -> Result<&'a [JsonValue<'a>], CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_array()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected array for '{key}'")))
}

fn req_str<'a>(obj: &'a JsonObject<'a>, key: &str, line_no: usize) -> Result<&'a str, CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_str()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected string for '{key}'")))
}

fn req_bool(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<bool, CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_bool()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected boolean for '{key}'")))
}

fn req_u64(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<u64, CheckError> {
    let val = obj
        .get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
    as_u64(val, line_no, key)
}

fn req_u32(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<u32, CheckError> {
    let val = obj
        .get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
    as_u32(val, line_no, key)
}

fn req_usize(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<usize, CheckError> {
    let val = obj
        .get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
    as_usize(val, line_no, key)
}

#[cfg(test)]
mod tests {
    use std::io::BufReader;

    use super::{AxiomPolicy, CheckError, CheckErrorKind, Limits, check_ndjson_stream};

    const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;

    #[test]
    fn every_buffer_boundary_preserves_strings_and_final_record() -> Result<(), CheckError> {
        let records = [
            META,
            "",
            r#"{"in":1,"str":{"pre":0,"str":"α.β\\x"}}"#,
            r#"{"ie":0,"strVal":"π\uD83D\uDE00中文"}"#,
            r#"{"ie":1,"strVal":"π😀中文"}"#,
            r#"{"ie":2,"sort":0}"#,
        ]
        .join("\r\n");
        for size in 1..=records.len() {
            let reader = BufReader::with_capacity(size, records.as_bytes());
            let summary =
                check_ndjson_stream(reader, AxiomPolicy::strict(), Limits::DEFAULT, false)?;
            assert_eq!(summary.names_count, 1);
            assert_eq!(summary.exprs_count, 3);
        }
        Ok(())
    }

    #[test]
    fn rejects_duplicate_decoded_keys_invalid_utf8_and_surrogates() {
        for bad in [
            r#"{"ie":0,"\u0069e":0,"sort":0}"#,
            r#"{"ie":0,"mdata":{"data":{"a":0,"b":0,"c":0,"d":0,"e":0,"f":0,"g":0,"h":0,"\u0061":1},"expr":0}}"#,
            r#"{"ie":0,"strVal":"\ud800"}"#,
            r#"{"ie":0,"strVal":"\udc00"}"#,
        ] {
            let input = format!("{META}\n\n{bad}");
            let result = check_ndjson_stream(
                input.as_bytes(),
                AxiomPolicy::strict(),
                Limits::DEFAULT,
                false,
            );
            assert!(
                matches!(result, Err(CheckError { kind: CheckErrorKind::Parse, line: 3, ref message }) if message.contains("duplicate key") || message.contains("surrogate"))
            );
        }
        let input = [META.as_bytes(), b"\n\xff"].concat();
        let result = check_ndjson_stream(
            input.as_slice(),
            AxiomPolicy::strict(),
            Limits::DEFAULT,
            false,
        );
        assert!(matches!(
            result,
            Err(CheckError {
                kind: CheckErrorKind::Io,
                line: 2,
                ..
            })
        ));
    }
}
