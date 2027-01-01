use proofseam_kcheck_core::expr::{ExportNode, Literal};
use proofseam_kcheck_core::level::Level;
use proofseam_kcheck_core::limits::MAX_NAT_BITS;

use super::codec::{
    as_u32, check_binder_info, expect_fields, extend_name_into, map_kernel_err, number_name_into,
    record, req_arr, req_bool, req_obj, req_str, req_u32, req_u64, req_usize,
};
use super::error::{CheckError, CheckErrorKind};
use super::store::Store;
use super::{EXPR_LIMIT, StreamState};
use crate::json::{JsonObject, JsonValue};

const MAX_NAT_DIGITS: usize = 1 << 20;
const _: () = assert!(MAX_NAT_DIGITS * 4 <= MAX_NAT_BITS);
const LEVEL_LIMIT: &str = "universe level limit exceeded";
const LITERAL_STEP_LIMIT: &str = "natural literal conversion step limit exceeded";

impl<S: Store> StreamState<S> {
    pub(super) fn handle_meta(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<(), CheckError> {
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
        if exporter_name != "lean4export" && !self.any_exporter {
            return Err(CheckError {
                kind: CheckErrorKind::Exporter,
                line: line_no,
                message: format!("unsupported exporter: {exporter_name}"),
            });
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
        let v320 = format_version == "3.2.0";
        self.env.set_v320(v320);
        if !self.parse_only {
            self.store
                .begin(self.env.policy().clone(), v320)
                .map_err(|err| map_kernel_err(line_no, err))?;
        }
        self.format_version = Some(format_version);
        self.lean_version = Some(lean_version.to_string());
        Ok(())
    }

    pub(super) fn handle_name(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<(), CheckError> {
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
        let interned = if let Some(str_val) = obj.get("str") {
            let s_obj = str_val
                .as_object()
                .ok_or_else(|| CheckError::parse(line_no, "expected object for 'str'"))?;
            expect_fields(s_obj, 2, "str", line_no)?;
            let pre_idx = req_usize(s_obj, "pre", line_no)?;
            let part = req_str(s_obj, "str", line_no)?;
            let &pre_id = self
                .name_ids
                .get(pre_idx)
                .ok_or_else(|| CheckError::parse(line_no, "name prefix id out of bounds"))?;
            let prefix = self
                .store
                .name(pre_id)
                .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))?;
            let full = extend_name_into(&mut self.name_buf, prefix, part)
                .ok_or_else(|| CheckError::parse(line_no, "empty name component"))?;
            self.store
                .intern_name(full)
                .ok_or_else(|| CheckError::parse(line_no, "name limit exceeded"))?
        } else if let Some(num_val) = obj.get("num") {
            let n_obj = num_val
                .as_object()
                .ok_or_else(|| CheckError::parse(line_no, "expected object for 'num'"))?;
            expect_fields(n_obj, 2, "num", line_no)?;
            let pre_idx = req_usize(n_obj, "pre", line_no)?;
            let num = req_u64(n_obj, "i", line_no)?;
            let &pre_id = self
                .name_ids
                .get(pre_idx)
                .ok_or_else(|| CheckError::parse(line_no, "name prefix id out of bounds"))?;
            let prefix = self
                .store
                .name(pre_id)
                .ok_or_else(|| CheckError::parse(line_no, "name id out of bounds"))?;
            let full = number_name_into(&mut self.name_buf, prefix, num);
            self.store
                .intern_name(full)
                .ok_or_else(|| CheckError::parse(line_no, "name limit exceeded"))?
        } else {
            return Err(CheckError::parse(
                line_no,
                "name record requires 'str' or 'num'",
            ));
        };
        self.admit_id(line_no)?;
        self.name_ids.push(interned);
        Ok(())
    }

    pub(super) fn handle_level(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<(), CheckError> {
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
        let level = if let Some(v) = obj.get("succ") {
            Level::Succ(self.resolve_level_val(v, line_no)?)
        } else if let Some(v) = obj.get("param") {
            Level::Param(self.resolve_name_at(v, line_no, false)?)
        } else if let Some(v) = obj.get("max") {
            let (a, b) = self.resolve_level_pair(v, line_no)?;
            Level::Max(a, b)
        } else if let Some(v) = obj.get("imax") {
            let (a, b) = self.resolve_level_pair(v, line_no)?;
            Level::IMax(a, b)
        } else {
            return Err(CheckError::parse(line_no, "unknown level record variant"));
        };
        let level_id = self
            .store
            .push_level(level)
            .ok_or_else(|| CheckError::parse(line_no, LEVEL_LIMIT))?;
        self.admit_id(line_no)?;
        self.level_ids.push(level_id);
        Ok(())
    }

    pub(super) fn handle_expr(
        &mut self,
        line_no: usize,
        obj: &JsonObject<'_>,
    ) -> Result<(), CheckError> {
        if obj.len() != 2 {
            return Err(CheckError::parse(line_no, "invalid expr record fields"));
        }
        let id = req_usize(obj, "ie", line_no)?;
        if id != self.store.export_len() {
            return Err(CheckError::parse(
                line_no,
                format!("expected expr id {}, got {id}", self.store.export_len()),
            ));
        }
        let node = self.decode_expr_variant(line_no, obj)?;
        self.admit_id(line_no)?;
        self.store
            .push_export(node)
            .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT))?;
        self.next_expr.advance(self.store.export_len());
        Ok(())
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
                .store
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
                .checked_sub(proofseam_kcheck_core::nat::decimal_parse_cost(raw.len()))
                .ok_or_else(|| CheckError::parse(line_no, LITERAL_STEP_LIMIT))?;
            let nat = proofseam_kcheck_core::limbs::parse_decimal_canonical(raw)
                .map_err(|err| CheckError::parse(line_no, err.to_string()))?;
            return self
                .store
                .intern_nat(nat)
                .map(ExportNode::Lit)
                .ok_or_else(|| CheckError::parse(line_no, EXPR_LIMIT));
        }
        if let Some(v) = obj.get("strVal") {
            let raw = v
                .as_str()
                .ok_or_else(|| CheckError::parse(line_no, "expected string for 'strVal'"))?;
            return self
                .store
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
}
