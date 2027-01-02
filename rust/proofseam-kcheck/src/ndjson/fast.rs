use proofseam_kcheck_core::expr::{ExportId, ExportNode};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::nbe::Records;

use super::codec::{
    FastName, extend_name_into, extend_plain_name_into, join_name_into, number_name_into,
    parse_fast_const, parse_fast_name, skip_binder_info,
};
use super::error::CheckError;
use super::store::Store;
use super::{EXPR_LIMIT, ID_LIMIT, Lines, MAX_LINE_BYTES, StreamState};
use crate::json::{Cursor, Decimal};

const MAX_PLAIN_NAME: usize = 1 << 16;

impl<S: Store> StreamState<S> {
    #[inline]
    pub(super) fn expr_after<const N: usize>(
        &self,
        at: &mut Cursor<'_>,
        prefix: &[u8; N],
    ) -> Option<ExportId> {
        self.store.export_id(at.index_after(prefix)?)
    }

    #[inline]
    pub(super) fn name_after<const N: usize>(
        &self,
        at: &mut Cursor<'_>,
        prefix: &[u8; N],
    ) -> Option<NameId> {
        let idx = at.index_after(prefix)?;
        (!self.parse_only || idx != 0)
            .then(|| self.name_ids.get(idx).copied())
            .flatten()
    }

    #[inline]
    pub(super) fn end_after<const N: usize>(
        &self,
        at: &mut Cursor<'_>,
        prefix: &[u8; N],
    ) -> Option<()> {
        at.skip(prefix)?;
        (at.index_after(b"")? == self.store.export_len()).then_some(())?;
        at.skip(b"}\n")
    }

    #[inline]
    fn next_id_after<const N: usize>(&self, at: &mut Cursor<'_>, prefix: &[u8; N]) -> Option<()> {
        at.skip(prefix)?;
        (at.index_after(b"")? == self.store.export_len()).then_some(())
    }

    #[inline]
    fn read_app_fields(&self, at: &mut Cursor<'_>) -> Option<(ExportId, ExportId)> {
        if at.skip(b"\"arg\":").is_some() {
            let arg = self.expr_after(at, b"")?;
            let function = self.expr_after(at, b",\"fn\":")?;
            return Some((function, arg));
        }
        let function = self.expr_after(at, b"\"fn\":")?;
        let arg = self.expr_after(at, b",\"arg\":")?;
        Some((function, arg))
    }

    #[inline]
    fn read_app(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        at.skip(b"{\"app\":{")?;
        let (function, arg) = self.read_app_fields(at)?;
        self.end_after(at, b"},\"ie\":")?;
        self.store.push_app(function, arg)
    }

    #[inline]
    fn read_forall(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        at.skip(b"{\"forallE\":{")?;
        let (ty, body) = self.read_binder(at)?;
        self.end_after(at, b"},\"ie\":")?;
        self.store.push_export(ExportNode::Forall(ty, body))
    }

    #[inline]
    fn read_binder(&self, at: &mut Cursor<'_>) -> Option<(ExportId, ExportId)> {
        if at.skip(b"\"binderInfo\":\"").is_some() {
            skip_binder_info(at)?;
            let body = self.expr_after(at, b"\",\"body\":")?;
            self.name_ids.get(at.index_after(b",\"name\":")?)?;
            let ty = self.expr_after(at, b",\"type\":")?;
            return Some((ty, body));
        }
        self.name_ids.get(at.index_after(b"\"name\":")?)?;
        let ty = self.expr_after(at, b",\"type\":")?;
        let body = self.expr_after(at, b",\"body\":")?;
        at.skip(b",\"binderInfo\":\"")?;
        skip_binder_info(at)?;
        at.skip(b"\"")?;
        Some((ty, body))
    }

    fn read_const_fields(&mut self, at: &mut Cursor<'_>) -> Option<NameId> {
        let name = self.name_after(at, b"\"name\":")?;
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
        Some(name)
    }

    fn read_const(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        if let Some((name_idx, empty, end)) =
            parse_fast_const(at.0, &self.next_expr, &self.level_ids, &mut self.level_args)
        {
            let name = (!self.parse_only || name_idx != 0)
                .then(|| self.name_ids.get(name_idx).copied())
                .flatten()?;
            at.0 = at.0.get(end..)?;
            let args = if empty {
                &[]
            } else {
                self.level_args.as_slice()
            };
            let levels = self.store.intern_levels(args)?;
            return self.store.push_export(ExportNode::Const(name, levels));
        }
        at.skip(b"{\"const\":{")?;
        let name = self.read_const_fields(at)?;
        self.end_after(at, b"},\"ie\":")?;
        let levels = self.store.intern_levels(&self.level_args)?;
        self.store.push_export(ExportNode::Const(name, levels))
    }

    #[inline]
    fn read_let_fields(&self, at: &mut Cursor<'_>) -> Option<(ExportId, ExportId, ExportId)> {
        if at.skip(b"\"body\":").is_some() {
            let body = self.expr_after(at, b"")?;
            self.name_ids.get(at.index_after(b",\"name\":")?)?;
            at.skip(b",\"nondep\":false")
                .or_else(|| at.skip(b",\"nondep\":true"))?;
            let ty = self.expr_after(at, b",\"type\":")?;
            let value = self.expr_after(at, b",\"value\":")?;
            return Some((ty, value, body));
        }
        self.name_ids.get(at.index_after(b"\"name\":")?)?;
        let ty = self.expr_after(at, b",\"type\":")?;
        let value = self.expr_after(at, b",\"value\":")?;
        let body = self.expr_after(at, b",\"body\":")?;
        at.skip(b",\"nondep\":false")
            .or_else(|| at.skip(b",\"nondep\":true"))?;
        Some((ty, value, body))
    }

    #[inline]
    fn read_proj_fields(&self, at: &mut Cursor<'_>) -> Option<(NameId, u32, ExportId)> {
        if at.skip(b"\"idx\":").is_some() {
            let idx = u32::try_from(at.index_after(b"")?).ok()?;
            let inner = self.expr_after(at, b",\"struct\":")?;
            let type_name = self.name_after(at, b",\"typeName\":")?;
            return Some((type_name, idx, inner));
        }
        let type_name = self.name_after(at, b"\"typeName\":")?;
        let idx = u32::try_from(at.index_after(b",\"idx\":")?).ok()?;
        let inner = self.expr_after(at, b",\"struct\":")?;
        Some((type_name, idx, inner))
    }

    #[inline]
    fn read_numbered(&mut self, at: &mut Cursor<'_>) -> Option<ExportId> {
        if let Some(used) = self.next_expr.matches_ie_prefix(at.0) {
            at.0 = at.0.get(used..)?;
        } else {
            self.next_id_after(at, b"{\"ie\":")?;
        }
        match at.0.get(2)? {
            b'l' if at.skip(b",\"lam\":{").is_some() => {
                let (ty, body) = self.read_binder(at)?;
                at.skip(b"}}\n")?;
                self.store.push_export(ExportNode::Lam(ty, body))
            }
            b'l' => {
                at.skip(b",\"letE\":{")?;
                let (ty, value, body) = self.read_let_fields(at)?;
                at.skip(b"}}\n")?;
                self.store.push_export(ExportNode::Let(ty, value, body))
            }
            b'f' => {
                at.skip(b",\"forallE\":{")?;
                let (ty, body) = self.read_binder(at)?;
                at.skip(b"}}\n")?;
                self.store.push_export(ExportNode::Forall(ty, body))
            }
            b'b' => {
                let idx = u32::try_from(at.index_after(b",\"bvar\":")?).ok()?;
                at.skip(b"}\n")?;
                self.store.push_export(ExportNode::BVar(idx))
            }
            b's' => {
                let &level = self.level_ids.get(at.index_after(b",\"sort\":")?)?;
                at.skip(b"}\n")?;
                self.store.push_export(ExportNode::Sort(level))
            }
            b'a' => {
                at.skip(b",\"app\":{")?;
                let (function, arg) = self.read_app_fields(at)?;
                at.skip(b"}}\n")?;
                self.store.push_app(function, arg)
            }
            b'c' => {
                at.skip(b",\"const\":{")?;
                let name = self.read_const_fields(at)?;
                at.skip(b"}}\n")?;
                let levels = self.store.intern_levels(&self.level_args)?;
                self.store.push_export(ExportNode::Const(name, levels))
            }
            b'p' => {
                at.skip(b",\"proj\":{")?;
                let (type_name, idx, inner) = self.read_proj_fields(at)?;
                at.skip(b"}}\n")?;
                self.store
                    .push_export(ExportNode::Proj(type_name, idx, inner))
            }
            _ => None,
        }
    }

    fn read_name(&mut self, at: &mut Cursor<'_>) -> Option<()> {
        if let Some(fast) = parse_fast_name(at.0, self.name_ids.len()) {
            let (interned, end) = match fast {
                FastName::Num { pre, part, end } => {
                    let &pre_id = self.name_ids.get(pre)?;
                    let prefix = self.store.name(pre_id)?;
                    let full = join_name_into(&mut self.name_buf, prefix, part);
                    (self.store.intern_name(full)?, end)
                }
                FastName::Str { pre, part, end } if part.len() <= MAX_PLAIN_NAME => {
                    let &pre_id = self.name_ids.get(pre)?;
                    let prefix = self.store.name(pre_id)?;
                    let full = extend_plain_name_into(&mut self.name_buf, prefix, part)?;
                    (self.store.intern_name(full)?, end)
                }
                FastName::Str { .. } => return None,
            };
            self.name_ids.push(interned);
            at.0 = at.0.get(end..)?;
            return Some(());
        }
        if at.index_after(b"{\"in\":")? != self.name_ids.len() {
            return None;
        }
        let interned = if at.skip(b",\"str\":{\"pre\":").is_some() {
            let pre_idx = at.index_after(b"")?;
            at.skip(b",\"str\":")?;
            let part = at
                .plain_string()
                .filter(|part| part.len() <= MAX_PLAIN_NAME)?;
            at.skip(b"}}\n")?;
            let &pre_id = self.name_ids.get(pre_idx)?;
            let prefix = self.store.name(pre_id)?;
            let full = extend_name_into(&mut self.name_buf, prefix, part)?;
            self.store.intern_name(full)?
        } else if at.skip(b",\"num\":{").is_some() {
            let (pre_idx, part) = if at.skip(b"\"i\":").is_some() {
                let part = at.index_after(b"")?;
                let pre_idx = at.index_after(b",\"pre\":")?;
                (pre_idx, part)
            } else {
                let pre_idx = at.index_after(b"\"pre\":")?;
                let part = at.index_after(b",\"i\":")?;
                (pre_idx, part)
            };
            at.skip(b"}}\n")?;
            let &pre_id = self.name_ids.get(pre_idx)?;
            let prefix = self.store.name(pre_id)?;
            let full = number_name_into(&mut self.name_buf, prefix, u64::try_from(part).ok()?);
            self.store.intern_name(full)?
        } else {
            return None;
        };
        self.name_ids.push(interned);
        Some(())
    }

    pub(super) fn read_run<'a>(
        &mut self,
        bytes: &'a [u8],
        line_no: usize,
    ) -> Result<(&'a [u8], usize), CheckError> {
        if self.format_version.is_none() {
            return Ok((bytes, 0));
        }
        let free = usize::try_from(self.free_ids).unwrap_or(0);
        let mut records = Lines {
            rest: bytes,
            next: self.next_expr,
            names: self.name_ids.len(),
        };
        let count = self.append(&mut records, free, line_no)?;
        self.next_expr = records.next;
        Ok((records.rest, count))
    }

    pub(super) fn append(
        &mut self,
        records: &mut impl Records,
        most: usize,
        line_no: usize,
    ) -> Result<usize, CheckError> {
        let start = self.store.export_len();
        let appended = self.store.append_run(most, records);
        let count = appended.unwrap_or_else(|| self.store.export_len().saturating_sub(start));
        self.free_ids = u32::try_from(count)
            .ok()
            .and_then(|count| self.free_ids.checked_sub(count))
            .ok_or_else(|| CheckError::parse(line_no, ID_LIMIT))?;
        if appended.is_none() {
            self.next_expr = Decimal::new(self.store.export_len());
            let refused = line_no.saturating_add(count);
            self.admit_id(refused)?;
            return Err(CheckError::parse(refused, EXPR_LIMIT));
        }
        Ok(count)
    }

    #[inline]
    pub(super) fn read_record<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        if bytes.len() <= MAX_LINE_BYTES {
            return self.read_direct(bytes);
        }
        let window = bytes.get(..=MAX_LINE_BYTES)?;
        let left = self.read_direct(window)?.len();
        bytes.get(window.len().saturating_sub(left)..)
    }

    fn read_direct<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        let free_ids = self.free_ids.checked_sub(1)?;
        self.format_version?;
        let mut at = Cursor(bytes);
        match (bytes.get(2)?, bytes.get(3)?) {
            (b'i', b'n') => self.read_name(&mut at)?,
            (b'i', b'e') => {
                self.read_numbered(&mut at)?;
                self.next_expr.advance(self.store.export_len());
            }
            (b'a', _) => {
                self.read_app(&mut at)?;
                self.next_expr.advance(self.store.export_len());
            }
            (b'f', _) => {
                self.read_forall(&mut at)?;
                self.next_expr.advance(self.store.export_len());
            }
            (b'c', _) => {
                self.read_const(&mut at)?;
                self.next_expr.advance(self.store.export_len());
            }
            _ => return None,
        }
        self.free_ids = free_ids;
        Some(at.0)
    }
}
