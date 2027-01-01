use proofseam_kcheck_core::expr::ExportNode;
use proofseam_kcheck_core::level::Level;

use super::super::super::{Store, StreamState};
use crate::json::{Cursor, number_in};

#[inline]
fn eq_bytes<const N: usize, const M: usize>(
    chunk: &[u8; N],
    at: usize,
    expected: &[u8; M],
) -> bool {
    chunk.get(at..).and_then(<[u8]>::first_chunk::<M>) == Some(expected)
}

impl<S: Store> StreamState<S> {
    fn level_record(&mut self, at: &mut Cursor<'_>) -> Option<()> {
        if at.index_after(b"{\"il\":")? != self.level_ids.len() {
            return None;
        }
        let level = match at.0.get(2)? {
            b's' => Level::Succ(*self.level_ids.get(at.index_after(b",\"succ\":")?)?),
            b'p' => {
                let index = at.index_after(b",\"param\":")?;
                if index == 0 {
                    return None;
                }
                Level::Param(*self.name_ids.get(index)?)
            }
            b'm' | b'i' => {
                let max = at.skip(b",\"max\":[").is_some();
                if !max {
                    at.skip(b",\"imax\":[")?;
                }
                let left = *self.level_ids.get(at.index_after(b"")?)?;
                let right = *self.level_ids.get(at.index_after(b",")?)?;
                at.skip(b"]")?;
                if max {
                    Level::Max(left, right)
                } else {
                    Level::IMax(left, right)
                }
            }
            _ => return None,
        };
        at.skip(b"}\n")?;
        let id = self.store.push_level(level)?;
        self.level_ids.push(id);
        Some(())
    }

    #[inline]
    fn fast_bvar_first<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        let chunk = bytes.first_chunk::<48>()?;
        if !eq_bytes(chunk, 0, b"{\"bvar\":") {
            return None;
        }
        let (idx, width) = number_in(chunk, 8)?;
        let end = self
            .next_expr
            .ends_flat(chunk, 8_usize.wrapping_add(width))?;
        let free = self.free_ids.checked_sub(1)?;
        self.store.push_export(ExportNode::BVar(idx))?;
        self.next_expr.advance(self.store.export_len());
        self.free_ids = free;
        bytes.get(end..)
    }

    #[inline]
    fn fast_sort_first<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        let chunk = bytes.first_chunk::<48>()?;
        if !eq_bytes(chunk, 0, b"{\"sort\":") {
            return None;
        }
        let (lvl_raw, width) = number_in(chunk, 8)?;
        let end = self
            .next_expr
            .ends_flat(chunk, 8_usize.wrapping_add(width))?;
        let level = *self.level_ids.get(usize::try_from(lvl_raw).ok()?)?;
        let free = self.free_ids.checked_sub(1)?;
        self.store.push_export(ExportNode::Sort(level))?;
        self.next_expr.advance(self.store.export_len());
        self.free_ids = free;
        bytes.get(end..)
    }

    fn fast_ie_proj<'a>(
        &mut self,
        bytes: &'a [u8],
        chunk: &[u8; 128],
        pos: usize,
    ) -> Option<&'a [u8]> {
        if !eq_bytes(chunk, pos, b",\"proj\":{\"idx\":") {
            return None;
        }
        let (idx, w0) = number_in(chunk, pos.wrapping_add(15))?;
        let at_struct = pos.wrapping_add(15).wrapping_add(w0);
        if !eq_bytes(chunk, at_struct, b",\"struct\":") {
            return None;
        }
        let (inner_raw, w1) = number_in(chunk, at_struct.wrapping_add(10))?;
        let at_type = at_struct.wrapping_add(10).wrapping_add(w1);
        if !eq_bytes(chunk, at_type, b",\"typeName\":") {
            return None;
        }
        let (name_raw, w2) = number_in(chunk, at_type.wrapping_add(12))?;
        let end = at_type.wrapping_add(12).wrapping_add(w2);
        if !eq_bytes(chunk, end, b"}}\n") {
            return None;
        }
        let inner = self.store.export_id(usize::try_from(inner_raw).ok()?)?;
        let name_idx = usize::try_from(name_raw).ok()?;
        let type_name = (!self.parse_only || name_idx != 0)
            .then(|| self.name_ids.get(name_idx).copied())
            .flatten()?;
        let free = self.free_ids.checked_sub(1)?;
        self.store
            .push_export(ExportNode::Proj(type_name, idx, inner))?;
        self.next_expr.advance(self.store.export_len());
        self.free_ids = free;
        bytes.get(end.wrapping_add(3)..)
    }

    fn fast_ie_let<'a>(
        &mut self,
        bytes: &'a [u8],
        chunk: &[u8; 128],
        pos: usize,
    ) -> Option<&'a [u8]> {
        if !eq_bytes(chunk, pos, b",\"letE\":{\"body\":") {
            return None;
        }
        let (body_raw, w0) = number_in(chunk, pos.wrapping_add(16))?;
        let at_name = pos.wrapping_add(16).wrapping_add(w0);
        if !eq_bytes(chunk, at_name, b",\"name\":") {
            return None;
        }
        let (name_raw, w1) = number_in(chunk, at_name.wrapping_add(8))?;
        let at_nondep = at_name.wrapping_add(8).wrapping_add(w1);
        let at_type = if eq_bytes(chunk, at_nondep, b",\"nondep\":false") {
            at_nondep.wrapping_add(15)
        } else if eq_bytes(chunk, at_nondep, b",\"nondep\":true") {
            at_nondep.wrapping_add(14)
        } else {
            return None;
        };
        if !eq_bytes(chunk, at_type, b",\"type\":") {
            return None;
        }
        let (ty_raw, w2) = number_in(chunk, at_type.wrapping_add(8))?;
        let at_value = at_type.wrapping_add(8).wrapping_add(w2);
        if !eq_bytes(chunk, at_value, b",\"value\":") {
            return None;
        }
        let (val_raw, w3) = number_in(chunk, at_value.wrapping_add(9))?;
        let end = at_value.wrapping_add(9).wrapping_add(w3);
        if !eq_bytes(chunk, end, b"}}\n") {
            return None;
        }
        self.name_ids.get(usize::try_from(name_raw).ok()?)?;
        let ty = self.store.export_id(usize::try_from(ty_raw).ok()?)?;
        let value = self.store.export_id(usize::try_from(val_raw).ok()?)?;
        let body = self.store.export_id(usize::try_from(body_raw).ok()?)?;
        let free = self.free_ids.checked_sub(1)?;
        self.store.push_export(ExportNode::Let(ty, value, body))?;
        self.next_expr.advance(self.store.export_len());
        self.free_ids = free;
        bytes.get(end.wrapping_add(3)..)
    }

    fn fast_ie_const<'a>(
        &mut self,
        bytes: &'a [u8],
        chunk: &[u8; 128],
        pos: usize,
    ) -> Option<&'a [u8]> {
        if !eq_bytes(chunk, pos, b",\"const\":{\"name\":") {
            return None;
        }
        let (name_raw, w0) = number_in(chunk, pos.wrapping_add(17))?;
        let mut cursor = pos.wrapping_add(17).wrapping_add(w0);
        let empty = if eq_bytes(chunk, cursor, b",\"us\":[]}}\n") {
            cursor = cursor.wrapping_add(11);
            true
        } else {
            if !eq_bytes(chunk, cursor, b",\"us\":[") {
                return None;
            }
            cursor = cursor.wrapping_add(7);
            self.level_args.clear();
            let mut count = 0_usize;
            while count < 16 {
                let (lvl_raw, lvl_w) = number_in(chunk, cursor)?;
                let lvl_id = *self.level_ids.get(usize::try_from(lvl_raw).ok()?)?;
                self.level_args.push(lvl_id);
                count = count.wrapping_add(1);
                cursor = cursor.wrapping_add(lvl_w);
                match chunk.get(cursor) {
                    Some(b',') => cursor = cursor.wrapping_add(1),
                    Some(b']') => {
                        cursor = cursor.wrapping_add(1);
                        break;
                    }
                    _ => return None,
                }
            }
            if count >= 16 || !eq_bytes(chunk, cursor, b"}}\n") {
                return None;
            }
            cursor = cursor.wrapping_add(3);
            false
        };
        let name_idx = usize::try_from(name_raw).ok()?;
        let name = (!self.parse_only || name_idx != 0)
            .then(|| self.name_ids.get(name_idx).copied())
            .flatten()?;
        let free = self.free_ids.checked_sub(1)?;
        if self.store.room() == 0 {
            return None;
        }
        let args = if empty {
            &[]
        } else {
            self.level_args.as_slice()
        };
        let levels = self.store.intern_levels(args)?;
        self.store.push_export(ExportNode::Const(name, levels))?;
        self.next_expr.advance(self.store.export_len());
        self.free_ids = free;
        bytes.get(cursor..)
    }

    #[inline]
    fn fast_ie_record<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        let chunk = bytes.first_chunk::<128>()?;
        let pos = self.next_expr.matches_ie_prefix(chunk)?;
        match chunk.get(pos.wrapping_add(2))? {
            b's' => {
                if !eq_bytes(chunk, pos, b",\"sort\":") {
                    return None;
                }
                let (lvl_raw, width) = number_in(chunk, pos.wrapping_add(8))?;
                let end = pos.wrapping_add(8).wrapping_add(width);
                if !eq_bytes(chunk, end, b"}\n") {
                    return None;
                }
                let level = *self.level_ids.get(usize::try_from(lvl_raw).ok()?)?;
                let free = self.free_ids.checked_sub(1)?;
                self.store.push_export(ExportNode::Sort(level))?;
                self.next_expr.advance(self.store.export_len());
                self.free_ids = free;
                bytes.get(end.wrapping_add(2)..)
            }
            b'b' => {
                if !eq_bytes(chunk, pos, b",\"bvar\":") {
                    return None;
                }
                let (idx, width) = number_in(chunk, pos.wrapping_add(8))?;
                let end = pos.wrapping_add(8).wrapping_add(width);
                if !eq_bytes(chunk, end, b"}\n") {
                    return None;
                }
                let free = self.free_ids.checked_sub(1)?;
                self.store.push_export(ExportNode::BVar(idx))?;
                self.next_expr.advance(self.store.export_len());
                self.free_ids = free;
                bytes.get(end.wrapping_add(2)..)
            }
            b'p' => self.fast_ie_proj(bytes, chunk, pos),
            b'l' => self.fast_ie_let(bytes, chunk, pos),
            b'c' => self.fast_ie_const(bytes, chunk, pos),
            _ => None,
        }
    }

    #[inline]
    pub(in super::super) fn consume_record<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        match (bytes.get(2)?, bytes.get(3)?) {
            (b'b', b'v') => {
                self.format_version?;
                if let Some(next) = self.fast_bvar_first(bytes) {
                    return Some(next);
                }
                let mut at = Cursor(bytes);
                let free = self.free_ids.checked_sub(1)?;
                let idx = u32::try_from(at.index_after(b"{\"bvar\":")?).ok()?;
                self.end_after(&mut at, b",\"ie\":")?;
                self.store.push_export(ExportNode::BVar(idx))?;
                self.next_expr.advance(self.store.export_len());
                self.free_ids = free;
                Some(at.0)
            }
            (b's', b'o') => {
                self.format_version?;
                self.fast_sort_first(bytes)
            }
            (b'i', b'l') => {
                self.format_version?;
                let mut at = Cursor(bytes);
                let free = self.free_ids.checked_sub(1)?;
                self.level_record(&mut at)?;
                self.free_ids = free;
                Some(at.0)
            }
            (b'i', b'e') => {
                self.format_version?;
                if let Some(next) = self.fast_ie_record(bytes) {
                    return Some(next);
                }
                self.read_record(bytes)
            }
            _ => self.read_record(bytes),
        }
    }
}
