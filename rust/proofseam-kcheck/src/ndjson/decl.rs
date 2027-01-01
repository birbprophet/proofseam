use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, InductiveFlags, RecursorRule, Safety,
};
use proofseam_kcheck_core::expr::{ExportId, ExprId, Proof};
use proofseam_kcheck_core::level::{LevelId, NameId};

use super::codec::{
    as_usize, map_env_err, map_kernel_err, parse_hints, parse_quot_kind, parse_safety, record,
    req_arr, req_bool, req_str, req_u32, req_usize,
};
use super::error::CheckError;
use super::store::Store;
use super::{EXPR_LIMIT, StreamState};
use crate::json::{JsonObject, JsonValue};

const DECL_LIMIT: &str = "declaration limit exceeded";
const NAME_BYTES: usize = 24;

impl<S: Store> StreamState<S> {
    pub(super) fn handle_decl(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<(), CheckError> {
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
        let count = types.len().saturating_add(ctors.len());
        self.afford(count.saturating_add(recs.len()), line_no)?;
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
            let all = self.parse_counted_names(obj, "all", line_no)?;
            let ctor_names = self.parse_counted_names(obj, "ctors", line_no)?;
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
        self.insert(line_no, block)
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
        let all = self.parse_counted_names(obj, "all", line_no)?;
        let num_params = req_u32(obj, "numParams", line_no)?;
        let num_indices = req_u32(obj, "numIndices", line_no)?;
        let num_motives = req_u32(obj, "numMotives", line_no)?;
        let num_minors = req_u32(obj, "numMinors", line_no)?;
        let k = req_bool(obj, "k", line_no)?;
        let rules_arr = req_arr(obj, "rules", line_no)?;
        self.afford(rules_arr.len(), line_no)?;
        self.reserve(rules_arr.len(), line_no)?;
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

    fn insert(&mut self, line_no: usize, block: Vec<Declaration>) -> Result<(), CheckError> {
        if !self.parse_only {
            self.admitted.push(line_no);
            let admitted = self.store.admit(block);
            return admitted.map_err(|err| map_kernel_err(line_no, err));
        }
        for decl in block {
            self.env
                .insert(decl)
                .map_err(|err| map_env_err(line_no, err))?;
        }
        Ok(())
    }

    fn insert_decl(&mut self, line_no: usize, decl: Declaration) -> Result<(), CheckError> {
        self.insert(line_no, vec![decl])
    }

    pub(super) fn resolve_name_at(
        &self,
        val: &JsonValue<'_>,
        line_no: usize,
        allow_zero: bool,
    ) -> Result<NameId, CheckError> {
        let idx = as_usize(val, line_no, "name id")?;
        let min = usize::from(!allow_zero);
        if idx < min || idx >= self.name_ids.len() {
            let len = self.name_ids.len();
            return Err(CheckError::parse(
                line_no,
                format!("name id {idx} out of valid range {min}..{len}"),
            ));
        }
        self.name_ids
            .get(idx)
            .copied()
            .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))
    }

    pub(super) fn resolve_name_id_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<NameId, CheckError> {
        let val = obj
            .get(key)
            .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
        self.resolve_name_at(val, line_no, !self.parse_only)
    }

    pub(super) fn resolve_prefix_id_key(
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
        let level_params = self.parse_counted_names(obj, "levelParams", line_no)?;
        let ty = self.resolve_closed_expr_key(obj, "type", line_no)?;
        Ok(DeclarationHeader {
            name,
            level_params,
            ty,
        })
    }

    fn afford(&self, count: usize, line_no: usize) -> Result<(), CheckError> {
        let steps = u64::try_from(count).unwrap_or(u64::MAX);
        if self.parse_only || steps <= self.env.limits().max_steps {
            return Ok(());
        }
        Err(map_kernel_err(
            line_no,
            proofseam_kcheck_core::check::KernelError::StepLimitExceeded,
        ))
    }

    fn reserve(&self, count: usize, line_no: usize) -> Result<(), CheckError> {
        let bytes = count.saturating_mul(NAME_BYTES);
        if self.payload.get().saturating_add(bytes) > self.max_payload {
            return Err(CheckError::parse(line_no, DECL_LIMIT));
        }
        Ok(())
    }

    fn parse_counted_names(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<Vec<String>, CheckError> {
        self.afford(req_arr(obj, key, line_no)?.len(), line_no)?;
        self.parse_name_list(obj, key, line_no)
    }

    fn parse_name_list(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<Vec<String>, CheckError> {
        let items = req_arr(obj, key, line_no)?;
        self.reserve(items.len(), line_no)?;
        let mut out = Vec::with_capacity(items.len());
        for item in items {
            let name_id = self.resolve_name_at(item, line_no, !self.parse_only)?;
            let name = self
                .store
                .name(name_id)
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
            .store
            .name(name_id)
            .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))?;
        self.charge(name.len(), line_no)?;
        Ok(name.to_string())
    }

    pub(super) fn charge(&self, bytes: usize, line_no: usize) -> Result<(), CheckError> {
        let used = self.payload.get().saturating_add(bytes);
        let used = used.saturating_add(NAME_BYTES);
        if used > self.max_payload {
            return Err(CheckError::parse(line_no, DECL_LIMIT));
        }
        self.payload.set(used);
        Ok(())
    }

    pub(super) fn resolve_level_val(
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

    pub(super) fn resolve_level_pair(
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

    pub(super) fn resolve_expr_key(
        &self,
        obj: &JsonObject<'_>,
        key: &str,
        line_no: usize,
    ) -> Result<ExportId, CheckError> {
        let val = obj
            .get(key)
            .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
        let idx = as_usize(val, line_no, key)?;
        self.store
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
            self.store.resolve_type(id)
        } else {
            self.store.resolve_body(id)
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
        if !self.store.export_is_closed(id) {
            return Err(CheckError::parse(
                line_no,
                format!("expression '{key}' contains loose bound variables"),
            ));
        }
        Ok(id)
    }
}
