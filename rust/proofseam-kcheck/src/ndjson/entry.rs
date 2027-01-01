use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, Safety};
use proofseam_kcheck_core::expr::{ExportId, Proof};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::nbe::Entry;

use super::codec::{map_env_err, map_kernel_err, read_hints};
use super::error::CheckError;
use super::store::Store;
use super::{MAX_LINE_BYTES, StreamState};
use crate::json::Cursor;

impl<S: Store> StreamState<S> {
    pub(super) fn read_entry<'a>(
        &mut self,
        bytes: &'a [u8],
        line_no: usize,
    ) -> Option<Result<&'a [u8], CheckError>> {
        self.format_version?;
        let paid = self.payload.get();
        let read = if self.parse_only {
            self.read_known_parse_only(bytes, line_no)
        } else {
            self.read_known(bytes, line_no)
        };
        if read.is_none() {
            self.payload.set(paid);
        }
        read
    }

    fn read_parse_only_names(&self, at: &mut Cursor<'_>) -> Option<Vec<String>> {
        if at.skip(b"[]").is_some() {
            return Some(Vec::new());
        }
        let first_id = self.name_after(at, b"[")?;
        let first_name = self.store.name(first_id)?;
        self.charge(first_name.len(), 0).ok()?;
        let first = first_name.to_string();
        if at.skip(b"]").is_some() {
            return Some(vec![first]);
        }
        let mut out = Vec::with_capacity(2);
        out.push(first);
        loop {
            let id = self.name_after(at, b",")?;
            let name = self.store.name(id)?;
            self.charge(name.len(), 0).ok()?;
            out.push(name.to_string());
            if at.skip(b"]").is_some() {
                return Some(out);
            }
        }
    }

    fn read_known_parse_only<'a>(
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
        at.skip(b"\"all\":")?;
        let all = self.read_parse_only_names(&mut at)?;
        let hints = if defines {
            at.skip(b",\"hints\":")?;
            Some(read_hints(&mut at)?)
        } else {
            None
        };
        at.skip(b",\"levelParams\":")?;
        let level_params = self.read_parse_only_names(&mut at)?;
        let name_id = self.name_after(&mut at, b",\"name\":")?;
        let name = self.store.name(name_id)?;
        self.charge(name.len(), 0).ok()?;
        let name = name.to_string();
        if defines {
            at.skip(b",\"safety\":\"safe\"")?;
        }
        let ty_export = self.closed_after(&mut at, b",\"type\":")?;
        let value_export = self.closed_after(&mut at, b",\"value\":")?;
        at.skip(b"}}\n")?;
        let read = window.len().checked_sub(at.0.len())?;
        let rest = bytes.get(read..)?;
        let ty = self.store.resolve_type(ty_export)?;
        let header = DeclarationHeader {
            name,
            level_params,
            ty,
        };
        let decl = if let Some(hints) = hints {
            let value = self.store.resolve_body(value_export)?;
            Declaration::Definition {
                header,
                value,
                hints,
                safety: Safety::Safe,
                all,
            }
        } else {
            Declaration::Theorem {
                header,
                value: Proof::Export(value_export),
                all,
            }
        };
        let inserted = self
            .env
            .insert(decl)
            .map_err(|err| map_env_err(line_no, err));
        Some(inserted.map(|()| rest))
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
        let admitted = self.store.admit_entry(&entry)?;
        self.admitted.push(line_no);
        Some(match admitted {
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
        self.charge(self.store.name(name)?.len(), 0).ok()
    }

    fn closed_after<const N: usize>(
        &self,
        at: &mut Cursor<'_>,
        prefix: &[u8; N],
    ) -> Option<ExportId> {
        self.expr_after(at, prefix)
            .filter(|&id| self.store.export_is_closed(id))
    }
}
