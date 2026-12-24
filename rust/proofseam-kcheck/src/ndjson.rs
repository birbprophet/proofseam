use std::borrow::Cow;
use std::cell::Cell;
use std::fmt;
use std::io::BufRead;

use proofseam_kcheck_core::check::{KernelError, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, EnvCounts, EnvError, Environment, InductiveFlags, QuotKind,
    RecursorRule, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{ExportId, ExportNode, ExprId, Literal, Proof, is_byte_hex};
use proofseam_kcheck_core::inductive::check_and_insert_inductive;
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::{Limits, MAX_NAT_BITS, payload_limit};
use proofseam_kcheck_core::nat::{Nat, decimal_parse_cost};
use proofseam_kcheck_core::nbe::tally::{Event, hit, hit_many};
use proofseam_kcheck_core::nbe::{Binding, Checker, Entry, Records, Switches};
use proofseam_kcheck_core::policy::AxiomPolicy;

use crate::json::{
    Cursor, Decimal, JsonBuffers, JsonObject, JsonValue, application, binder, parse_json,
};

const MAX_LINE_BYTES: usize = 32 << 20;
const MAX_PLAIN_NAME: usize = 1 << 16;
const MAX_NAT_DIGITS: usize = 1 << 20;
const _: () = assert!(MAX_NAT_DIGITS * 4 <= MAX_NAT_BITS);
const EXPR_LIMIT: &str = "expression limit exceeded";
const LEVEL_LIMIT: &str = "universe level limit exceeded";
const ID_LIMIT: &str = "external id limit exceeded";
const LITERAL_STEP_LIMIT: &str = "natural literal conversion step limit exceeded";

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Engine {
    Current,
    Nbe(Switches, u32),
}

mod store;

use store::Store;

struct Lines<'a> {
    rest: &'a [u8],
    next: Decimal,
    names: usize,
}

impl Lines<'_> {
    #[inline]
    fn pass(&mut self, len: usize, at: usize) -> Option<()> {
        self.rest = self.rest.get(len..)?;
        self.next.advance(at.wrapping_add(1));
        Some(())
    }
}

impl Records for Lines<'_> {
    #[inline]
    fn application(&mut self, at: usize) -> Option<(u32, u32)> {
        let found = application(self.rest, &self.next)?;
        if usize::try_from(found.function.max(found.arg)).ok()? >= at {
            return None;
        }
        self.pass(found.len, at)?;
        Some((found.function, found.arg))
    }

    #[inline(never)]
    fn binding(&mut self, at: usize) -> Option<Binding> {
        let found = binder(self.rest, &self.next, at)?;
        let known = usize::try_from(found.name).ok()? < self.names
            && usize::try_from(found.ty.max(found.body)).ok()? < at;
        if !known {
            return None;
        }
        self.pass(found.len, at)?;
        Some(Binding {
            is_forall: found.is_forall,
            ty: found.ty,
            body: found.body,
        })
    }
}

struct StreamState {
    engine: Engine,
    checker: Option<Checker>,
    name_ids: Vec<NameId>,
    names: NameTable,
    level_ids: Vec<LevelId>,
    level_args: Vec<LevelId>,
    entry_names: Vec<NameId>,
    next_expr: Decimal,
    free_ids: u32,
    literal_steps: u64,
    levels: LevelArena,
    exprs: Store,
    env: Environment,
    parse_only: bool,
    payload: Cell<usize>,
    max_payload: usize,
    format_version: Option<&'static str>,
    lean_version: Option<String>,
}

impl StreamState {
    fn new(policy: AxiomPolicy, limits: Limits, parse_only: bool, engine: Engine) -> Self {
        let export = match engine {
            Engine::Current => limits.max_nodes,
            Engine::Nbe(_, export) => export,
        };
        let levels = LevelArena::with_limits(limits);
        let zero = levels.zero();
        Self {
            engine,
            checker: None,
            name_ids: vec![NameId(0)],
            names: NameTable::with_max_bytes(payload_limit(export)),
            level_ids: vec![zero],
            level_args: Vec::new(),
            entry_names: Vec::new(),
            next_expr: Decimal::new(0),
            free_ids: export,
            literal_steps: limits.max_steps,
            exprs: Store::new(engine, limits),
            levels,
            env: Environment::with_limits(policy, limits),
            parse_only,
            payload: Cell::new(0),
            max_payload: payload_limit(export),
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
        self.handle_decl(line_no, obj)?;
        self.exprs.settle_exports();
        Ok(())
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
        if let Engine::Nbe(switches, _) = self.engine {
            let checker = Checker::new(
                &mut self.names,
                self.env.policy().clone(),
                self.env.limits(),
                switches,
                format_version == "3.2.0",
            )
            .map_err(|err| map_kernel_err(line_no, err))?;
            if let Store::Shared(terms) = &mut self.exprs {
                terms.follow_copies(checker.follows_copies() && !self.parse_only);
            }
            self.checker = Some(checker);
        }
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
            let prefix = self.resolve_name_str_by_idx(pre_idx, line_no)?;
            extend_name(prefix, part)
                .ok_or_else(|| CheckError::parse(line_no, "empty name component"))?
        } else if let Some(num_val) = obj.get("num") {
            let n_obj = num_val
                .as_object()
                .ok_or_else(|| CheckError::parse(line_no, "expected object for 'num'"))?;
            expect_fields(n_obj, 2, "num", line_no)?;
            let pre_idx = req_usize(n_obj, "pre", line_no)?;
            let num = req_u64(n_obj, "i", line_no)?;
            number_name(self.resolve_name_str_by_idx(pre_idx, line_no)?, num)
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
        if id != self.exprs.export_len() {
            return Err(CheckError::parse(
                line_no,
                format!("expected expr id {}, got {id}", self.exprs.export_len()),
            ));
        }
        let node = self.decode_expr_variant(line_no, obj)?;
        self.admit_id(line_no)?;
        self.exprs
            .push_export(&self.levels, node)
            .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))?;
        self.next_expr.advance(self.exprs.export_len());
        Ok(())
    }

    #[inline]
    fn expr_after<const N: usize>(
        &self,
        at: &mut Cursor<'_>,
        prefix: &[u8; N],
    ) -> Option<ExportId> {
        self.exprs.export_id(at.index_after(prefix)?)
    }

    #[inline]
    fn name_after<const N: usize>(&self, at: &mut Cursor<'_>, prefix: &[u8; N]) -> Option<NameId> {
        let index = at.index_after(prefix)?;
        self.name_ids.get(index).copied().filter(|_| index != 0)
    }

    #[inline]
    fn end_after<const N: usize>(&self, at: &mut Cursor<'_>, prefix: &[u8; N]) -> Option<()> {
        at.skip(prefix)?;
        (at.index_after(b"")? == self.exprs.export_len()).then_some(())?;
        at.skip(b"}\n")
    }

    #[inline]
    fn next_id_after<const N: usize>(&self, at: &mut Cursor<'_>, prefix: &[u8; N]) -> Option<()> {
        at.skip(prefix)?;
        (at.index_after(b"")? == self.exprs.export_len()).then_some(())
    }

    #[inline]
    fn read_app(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        let arg = self.expr_after(at, b"{\"app\":{\"arg\":")?;
        let function = self.expr_after(at, b",\"fn\":")?;
        self.end_after(at, b"},\"ie\":")?;
        self.exprs.push_app(function, arg)
    }

    #[inline]
    fn read_forall(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        at.skip(b"{\"forallE\":{")?;
        let (ty, body) = self.read_binder(at)?;
        self.end_after(at, b"},\"ie\":")?;
        self.exprs.push_forall(ty, body)
    }

    #[inline]
    fn read_binder(&self, at: &mut Cursor<'_>) -> Option<(ExportId, ExportId)> {
        at.skip(b"\"binderInfo\":\"")?;
        at.skip(b"default")
            .or_else(|| at.skip(b"implicit"))
            .or_else(|| at.skip(b"instImplicit"))
            .or_else(|| at.skip(b"strictImplicit"))?;
        let body = self.expr_after(at, b"\",\"body\":")?;
        self.name_ids.get(at.index_after(b",\"name\":")?)?;
        let ty = self.expr_after(at, b",\"type\":")?;
        Some((ty, body))
    }

    fn read_const(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        let name = self.name_after(at, b"{\"const\":{\"name\":")?;
        self.level_args.clear();
        if at.skip(b",\"us\":[]").is_none() {
            let mut index = at.index_after(b",\"us\":[")?;
            loop {
                self.level_args.push(*self.level_ids.get(index)?);
                if at.skip(b"]").is_some() {
                    break;
                }
                index = at.index_after(b",")?;
            }
        }
        self.end_after(at, b"},\"ie\":")?;
        let levels = self.exprs.intern_levels(&self.level_args)?;
        self.exprs
            .push_export(&self.levels, ExportNode::Const(name, levels))
    }

    #[inline]
    fn read_numbered(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        self.next_id_after(at, b"{\"ie\":")?;
        if at.skip(b",\"lam\":{").is_some() {
            let (ty, body) = self.read_binder(at)?;
            at.skip(b"}}\n")?;
            return self.exprs.push_lam(ty, body);
        }
        if at.skip(b",\"letE\":{").is_some() {
            let body = self.expr_after(at, b"\"body\":")?;
            self.name_ids.get(at.index_after(b",\"name\":")?)?;
            at.skip(b",\"nondep\":false")
                .or_else(|| at.skip(b",\"nondep\":true"))?;
            let ty = self.expr_after(at, b",\"type\":")?;
            let value = self.expr_after(at, b",\"value\":")?;
            at.skip(b"}}\n")?;
            return self
                .exprs
                .push_export(&self.levels, ExportNode::Let(ty, value, body));
        }
        let idx = at.index_after(b",\"proj\":{\"idx\":")?;
        let inner = self.expr_after(at, b",\"struct\":")?;
        let type_name = self.name_after(at, b",\"typeName\":")?;
        at.skip(b"}}\n")?;
        let node = ExportNode::Proj(type_name, u32::try_from(idx).ok()?, inner);
        self.exprs.push_export(&self.levels, node)
    }

    fn read_name(&mut self, at: &mut Cursor<'_>) -> Option<()> {
        if at.index_after(b"{\"in\":")? != self.name_ids.len() {
            return None;
        }
        let full = if at.skip(b",\"str\":{\"pre\":").is_some() {
            let prefix = self.name_text(at.index_after(b"")?)?;
            at.skip(b",\"str\":")?;
            let part = at
                .plain_string()
                .filter(|part| part.len() <= MAX_PLAIN_NAME)?;
            extend_name(prefix, part)?
        } else {
            let part = at.index_after(b",\"num\":{\"i\":")?;
            let prefix = self.name_text(at.index_after(b",\"pre\":")?)?;
            number_name(prefix, u64::try_from(part).ok()?)
        };
        at.skip(b"}}\n")?;
        let interned = self.names.intern_name(full)?;
        self.name_ids.push(interned);
        Some(())
    }

    fn read_run<'a>(&mut self, bytes: &'a [u8]) -> (&'a [u8], usize) {
        let Store::Shared(terms) = &mut self.exprs else {
            return (bytes, 0);
        };
        if self.format_version.is_none() {
            return (bytes, 0);
        }
        let free = usize::try_from(self.free_ids).unwrap_or(0);
        let mut records = Lines {
            rest: bytes,
            next: self.next_expr,
            names: self.name_ids.len(),
        };
        let count = terms.append_run(free, &mut records);
        let rest = records.rest;
        self.next_expr = records.next;
        let Some(count) = count else {
            self.free_ids = 0;
            return (rest, 0);
        };
        self.free_ids = self
            .free_ids
            .saturating_sub(u32::try_from(count).unwrap_or(u32::MAX));
        (rest, count)
    }

    #[inline]
    fn read_record<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        let Some(window) = bytes.get(..=MAX_LINE_BYTES) else {
            return self.read_direct(bytes);
        };
        let left = self.read_direct(window)?.len();
        bytes.get(window.len().saturating_sub(left)..)
    }

    fn read_entry<'a>(
        &mut self,
        bytes: &'a [u8],
        line_no: usize,
    ) -> Option<Result<&'a [u8], CheckError>> {
        if self.parse_only || self.checker.is_none() || self.format_version.is_none() {
            return None;
        }
        let paid = self.payload.get();
        let read = self.read_known(bytes, line_no);
        if read.is_none() {
            self.payload.set(paid);
        }
        read
    }

    fn read_known<'a>(
        &mut self,
        bytes: &'a [u8],
        line_no: usize,
    ) -> Option<Result<&'a [u8], CheckError>> {
        let window = bytes.get(..=MAX_LINE_BYTES).unwrap_or(bytes);
        let mut at = Cursor(window);
        let defines = at.skip(b"{\"thm\":{").is_none();
        if defines {
            at.skip(b"{\"def\":{")?;
        }
        self.entry_names.clear();
        at.skip(b"\"all\":")?;
        self.read_names(&mut at)?;
        self.entry_names.clear();
        let hints = if defines {
            at.skip(b",\"hints\":")?;
            Some(read_hints(&mut at)?)
        } else {
            None
        };
        at.skip(b",\"levelParams\":")?;
        self.read_names(&mut at)?;
        let name = self.name_after(&mut at, b",\"name\":")?;
        self.charge_name(name)?;
        if defines {
            at.skip(b",\"safety\":\"safe\"")?;
        }
        let ty = self.closed_after(&mut at, b",\"type\":")?;
        let value = self.closed_after(&mut at, b",\"value\":")?;
        at.skip(b"}}\n")?;
        let read = window.len().checked_sub(at.0.len())?;
        let rest = bytes.get(read..)?;
        let entry = Entry {
            name,
            params: &self.entry_names,
            ty,
            value,
            hints,
        };
        let Store::Shared(terms) = &mut self.exprs else {
            return None;
        };
        let result =
            self.checker
                .as_mut()?
                .admit_entry(&self.names, &mut self.levels, terms, &entry);
        Some(match result {
            Ok(()) => Ok(rest),
            Err(err) => Err(map_kernel_err(line_no, err)),
        })
    }

    fn read_names(&mut self, at: &mut Cursor<'_>) -> Option<()> {
        if at.skip(b"[]").is_some() {
            return Some(());
        }
        let mut name = self.name_after(at, b"[")?;
        loop {
            self.charge_name(name)?;
            self.entry_names.push(name);
            if at.skip(b"]").is_some() {
                return Some(());
            }
            name = self.name_after(at, b",")?;
        }
    }

    fn charge_name(&self, name: NameId) -> Option<()> {
        self.charge(self.names.get(name)?.len(), 0).ok()
    }

    fn closed_after<const N: usize>(
        &self,
        at: &mut Cursor<'_>,
        prefix: &[u8; N],
    ) -> Option<ExportId> {
        self.expr_after(at, prefix)
            .filter(|&id| self.exprs.export_is_closed(id))
    }

    fn read_direct<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        let free_ids = self.free_ids.checked_sub(1)?;
        self.format_version?;
        let mut at = Cursor(bytes);
        if bytes.starts_with(b"{\"in\"") {
            self.read_name(&mut at)?;
        } else {
            match bytes.get(2)? {
                b'a' => self.read_app(&mut at),
                b'i' => self.read_numbered(&mut at),
                b'f' => self.read_forall(&mut at),
                b'c' => self.read_const(&mut at),
                _ => None,
            }?;
            self.next_expr.advance(self.exprs.export_len());
        }
        self.free_ids = free_ids;
        Some(at.0)
    }

    fn decode_expr_variant(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<ExportNode, CheckError> {
        if let Some(v) = obj.get("bvar") {
            let idx = as_u32(v, line_no, "bvar")?;
            return Ok(ExportNode::BVar(idx));
        }
        if let Some(v) = obj.get("sort") {
            let lvl = self.resolve_level_val(v, line_no)?;
            return Ok(ExportNode::Sort(lvl));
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
                .intern_levels(&self.level_args)
                .map(|levels| ExportNode::Const(name_id, levels))
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("app") {
            let a_obj = record(v, 2, "app", line_no)?;
            let fn_id = self.resolve_expr_key(a_obj, "fn", line_no)?;
            let arg_id = self.resolve_expr_key(a_obj, "arg", line_no)?;
            return Ok(ExportNode::App(fn_id, arg_id));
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
            return Ok(ExportNode::Let(ty_id, val_id, body_id));
        }
        if let Some(v) = obj.get("proj") {
            let p_obj = record(v, 3, "proj", line_no)?;
            let type_name = self.resolve_name_id_key(p_obj, "typeName", line_no)?;
            let idx = req_u32(p_obj, "idx", line_no)?;
            let struct_id = self.resolve_expr_key(p_obj, "struct", line_no)?;
            return Ok(ExportNode::Proj(type_name, idx, struct_id));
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
                .intern_nat(nat)
                .map(ExportNode::Lit)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("strVal") {
            let raw = v
                .as_str()
                .ok_or_else(|| CheckError::parse(line_no, "expected string for 'strVal'"))?;
            return self
                .exprs
                .intern_text(raw)
                .map(|text| ExportNode::Lit(Literal::Str(text)))
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let (true, Some(v)) = (self.env.is_v320(), obj.get("byteArrayVal")) {
            return self.decode_bytes(v, line_no);
        }
        if let Some(v) = obj.get("mdata") {
            let m_obj = record(v, 2, "mdata", line_no)?;
            let _ = req_obj(m_obj, "data", line_no)?;
            return self
                .resolve_expr_key(m_obj, "expr", line_no)
                .map(ExportNode::Alias);
        }
        Err(CheckError::parse(line_no, "unknown expr record variant"))
    }

    fn decode_bytes(
        &mut self,
        val: &JsonValue<'_>,
        line_no: usize,
    ) -> Result<ExportNode, CheckError> {
        let raw = val.as_str().filter(|raw| is_byte_hex(raw)).ok_or_else(|| {
            CheckError::parse(line_no, "expected lowercase hex bytes for 'byteArrayVal'")
        })?;
        self.exprs
            .intern_text(raw)
            .map(|text| ExportNode::Lit(Literal::Bytes(text)))
            .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))
    }

    fn decode_binder(
        &self,
        val: &JsonValue<'_>,
        is_forall: bool,
        line_no: usize,
    ) -> Result<ExportNode, CheckError> {
        let obj = record(val, 4, if is_forall { "forallE" } else { "lam" }, line_no)?;
        let _ = self.resolve_prefix_id_key(obj, "name", line_no)?;
        let ty_id = self.resolve_expr_key(obj, "type", line_no)?;
        let body_id = self.resolve_expr_key(obj, "body", line_no)?;
        check_binder_info(req_str(obj, "binderInfo", line_no)?, line_no)?;
        Ok(if is_forall {
            ExportNode::Forall(ty_id, body_id)
        } else {
            ExportNode::Lam(ty_id, body_id)
        })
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
            let value = Proof::Export(self.closed_export_key(t, "value", line_no)?);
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
        self.insert_family(line_no, block)
    }

    fn insert_family(&mut self, line_no: usize, block: Vec<Declaration>) -> Result<(), CheckError> {
        if let Some(result) = self.admit_nbe(line_no, &block) {
            return result;
        }
        if !self.parse_only {
            let Store::Tree(exprs) = &mut self.exprs else {
                return Err(missing_store(line_no));
            };
            return check_and_insert_inductive(
                &mut self.env,
                &mut self.names,
                &mut self.levels,
                exprs,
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
        &mut self,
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

    fn admit_nbe(
        &mut self,
        line_no: usize,
        declarations: &[Declaration],
    ) -> Option<Result<(), CheckError>> {
        let checker = self.checker.as_mut().filter(|_| !self.parse_only)?;
        let Store::Shared(terms) = &mut self.exprs else {
            return Some(Err(missing_store(line_no)));
        };
        Some(
            checker
                .admit(&mut self.names, &mut self.levels, terms, declarations)
                .map_err(|err| map_kernel_err(line_no, err)),
        )
    }

    fn insert_decl(&mut self, line_no: usize, decl: Declaration) -> Result<(), CheckError> {
        if let Some(result) = self.admit_nbe(line_no, core::slice::from_ref(&decl)) {
            return result;
        }
        if self.parse_only {
            return self
                .env
                .insert(decl)
                .map_err(|err| map_env_err(line_no, err));
        }
        let Store::Tree(exprs) = &mut self.exprs else {
            return Err(missing_store(line_no));
        };
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            exprs,
            decl,
        )
        .map_err(|err| map_kernel_err(line_no, err))
    }

    fn name_text(&self, index: usize) -> Option<&str> {
        self.names.get(*self.name_ids.get(index)?)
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
        &mut self,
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
    ) -> Result<ExportId, CheckError> {
        let val = obj
            .get(key)
            .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
        let idx = as_usize(val, line_no, key)?;
        self.exprs
            .export_id(idx)
            .ok_or_else(|| CheckError::parse(line_no, "expr id out of bounds"))
    }

    fn resolve_closed_expr_key(
        &mut self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<ExprId, CheckError> {
        let id = self.closed_export_key(obj, key, line_no)?;
        let term = if key == "type" {
            self.exprs.resolve_export(id)
        } else {
            self.exprs.resolve_body(id)
        };
        term.ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))
    }

    fn closed_export_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<ExportId, CheckError> {
        let id = self.resolve_expr_key(obj, key, line_no)?;
        if !self.exprs.export_is_closed(id) {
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
            exprs_count: self.exprs.export_len(),
            total_decls: self
                .checker
                .as_ref()
                .map_or_else(|| self.env.len(), Checker::len),
            counts: self
                .checker
                .as_ref()
                .map_or_else(|| self.env.counts(), Checker::counts),
        })
    }
}

fn extend_name<'a>(prefix: &str, part: &'a str) -> Option<Cow<'a, str>> {
    if part.is_empty() {
        return None;
    }
    let mut numeric = true;
    let mut escaped = false;
    for b in part.bytes() {
        numeric &= b.is_ascii_digit();
        escaped |= matches!(b, b'.' | b'\\');
    }
    if prefix.is_empty() && !numeric && !escaped {
        return Some(Cow::Borrowed(part));
    }
    let mut full = String::with_capacity(prefix.len().saturating_add(part.len()).saturating_add(2));
    if !prefix.is_empty() {
        full.push_str(prefix);
        full.push('.');
    }
    if numeric {
        full.push('\\');
    }
    if escaped {
        for c in part.chars() {
            if matches!(c, '.' | '\\') {
                full.push('\\');
            }
            full.push(c);
        }
    } else {
        full.push_str(part);
    }
    Some(Cow::Owned(full))
}

fn number_name(prefix: &str, part: u64) -> Cow<'static, str> {
    let mut digits = [b'0'; 20];
    let (mut rest, mut from) = (part, digits.len());
    for (at, digit) in digits.iter_mut().enumerate().rev() {
        let (next, last) = (rest.div_euclid(10), rest.rem_euclid(10));
        *digit = b'0'.wrapping_add(u8::try_from(last).unwrap_or(0));
        (rest, from) = (next, at);
        if rest == 0 {
            break;
        }
    }
    let text = digits
        .get(from..)
        .and_then(|digits| std::str::from_utf8(digits).ok())
        .unwrap_or_default();
    let mut full = String::with_capacity(prefix.len().saturating_add(21));
    if !prefix.is_empty() {
        full.push_str(prefix);
        full.push('.');
    }
    full.push_str(text);
    Cow::Owned(full)
}

fn missing_store(line_no: usize) -> CheckError {
    CheckError::type_check(line_no, "declaration store does not match the engine")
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
        EnvError::EmptyName | EnvError::EmptyLevelParam { .. } => {
            CheckError::parse(line_no, err.to_string())
        }
    }
}

pub fn check_ndjson_stream<R: BufRead>(
    mut reader: R,
    policy: AxiomPolicy,
    limits: Limits,
    parse_only: bool,
    engine: Engine,
) -> Result<StreamSummary, CheckError> {
    let mut state = StreamState::new(policy, limits, parse_only, engine);
    read_stream(&mut reader, &mut state)?;
    state.finish()
}

fn read_stream<R: BufRead>(reader: &mut R, state: &mut StreamState) -> Result<(), CheckError> {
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
                handle_bytes(state, line_no, &spill, &mut JsonBuffers::default())?;
            }
            return Ok(());
        }
        let len = buf.len();
        let mut buffers = JsonBuffers::default();
        let mut rest = buf;
        loop {
            if spill.is_empty() {
                let count;
                (rest, count) = state.read_run(rest);
                line_no = line_no.saturating_add(count);
                hit_many(Event::ReadRun, count);
            }
            if spill.is_empty()
                && let Some(next) = state.read_record(rest)
            {
                hit(Event::ReadDirect);
                rest = next;
                line_no = line_no.saturating_add(1);
                continue;
            }
            if spill.is_empty()
                && let Some(next) = state.read_entry(rest, line_no)
            {
                hit(Event::ReadDirect);
                rest = next?;
                line_no = line_no.saturating_add(1);
                continue;
            }
            let line = rest;
            let taken = rest.skip_until(b'\n').unwrap_or(0);
            let line = line.get(..taken).unwrap_or(line);
            let ended = line.strip_suffix(b"\n");
            let line = ended.unwrap_or(line);
            if spill.len().saturating_add(line.len()) > MAX_LINE_BYTES {
                return Err(CheckError::parse(line_no, "line length limit exceeded"));
            }
            if ended.is_none() {
                spill.extend_from_slice(line);
                break;
            }
            if spill.is_empty() {
                handle_bytes(state, line_no, line, &mut buffers)?;
            } else {
                spill.extend_from_slice(line);
                handle_bytes(state, line_no, &spill, &mut JsonBuffers::default())?;
                spill.clear();
            }
            line_no = line_no.saturating_add(1);
        }
        reader.consume(len);
    }
}

fn handle_bytes<'a>(
    state: &mut StreamState,
    line_no: usize,
    bytes: &'a [u8],
    buffers: &mut JsonBuffers<'a>,
) -> Result<(), CheckError> {
    let line = std::str::from_utf8(bytes)
        .map_err(|_| CheckError::io(line_no, "stream did not contain valid UTF-8"))?
        .trim();
    if line.is_empty() {
        return Ok(());
    }
    hit(Event::ReadGeneric);
    let value = parse_json(line, buffers).map_err(|err| CheckError::parse(line_no, err.message))?;
    state.handle_line(line_no, &value)?;
    buffers.recycle(value);
    Ok(())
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

fn read_hints(at: &mut Cursor<'_>) -> Option<ReducibilityHint> {
    if at.skip(b"\"abbrev\"").is_some() {
        return Some(ReducibilityHint::Abbrev);
    }
    if at.skip(b"\"opaque\"").is_some() {
        return Some(ReducibilityHint::Opaque);
    }
    let height = at.index_after(b"{\"regular\":")?;
    at.skip(b"}")?;
    u32::try_from(height).ok().map(ReducibilityHint::Regular)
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
mod model;

#[cfg(test)]
mod tests {
    use std::io::BufReader;

    use super::{AxiomPolicy, CheckError, CheckErrorKind, Engine, Limits, check_ndjson_stream};

    pub const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;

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
            let summary = check_ndjson_stream(
                reader,
                AxiomPolicy::strict(),
                Limits::DEFAULT,
                false,
                Engine::Current,
            )?;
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
                Engine::Current,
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
            Engine::Current,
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
