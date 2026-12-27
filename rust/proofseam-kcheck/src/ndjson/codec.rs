use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::env::{EnvCounts, EnvError, QuotKind, ReducibilityHint, Safety};

use super::error::{CheckError, CheckErrorKind};
use crate::json::{Cursor, Decimal, JsonObject, JsonValue, number_in, plain_bytes_end};
use proofseam_kcheck_core::level::LevelId;

pub enum FastName<'a> {
    Str {
        pre: usize,
        part: &'a str,
        end: usize,
    },
    Num {
        pre: usize,
        part: u64,
        end: usize,
    },
}

pub fn parse_fast_name(bytes: &[u8], expected_id: usize) -> Option<FastName<'_>> {
    let chunk = bytes.first_chunk::<72>()?;
    if chunk.get(..6) != Some(b"{\"in\":") {
        return None;
    }
    let (id_raw, id_w) = number_in(chunk, 6)?;
    if usize::try_from(id_raw).ok()? != expected_id {
        return None;
    }
    let pos = 6_usize.wrapping_add(id_w);
    if chunk.get(pos..pos.wrapping_add(12)) == Some(b",\"num\":{\"i\":")
        && let Some((part_raw, part_w)) = number_in(chunk, pos.wrapping_add(12))
    {
        let p2 = pos.wrapping_add(12).wrapping_add(part_w);
        if chunk.get(p2..p2.wrapping_add(7)) == Some(b",\"pre\":")
            && let Some((pre_raw, pre_w)) = number_in(chunk, p2.wrapping_add(7))
        {
            let p3 = p2.wrapping_add(7).wrapping_add(pre_w);
            if chunk.get(p3..p3.wrapping_add(3)) == Some(b"}}\n") {
                return Some(FastName::Num {
                    pre: usize::try_from(pre_raw).ok()?,
                    part: u64::from(part_raw),
                    end: p3.wrapping_add(3),
                });
            }
        }
    } else if chunk.get(pos..pos.wrapping_add(14)) == Some(b",\"str\":{\"pre\":")
        && let Some((pre_raw, pre_w)) = number_in(chunk, pos.wrapping_add(14))
    {
        let p2 = pos.wrapping_add(14).wrapping_add(pre_w);
        if chunk.get(p2..p2.wrapping_add(8)) == Some(b",\"str\":\"") {
            let s_start = p2.wrapping_add(8);
            let tail = bytes.get(s_start..)?;
            let end_rel = plain_bytes_end(tail);
            if tail.get(end_rel..end_rel.wrapping_add(4)) == Some(b"\"}}\n") {
                let part = std::str::from_utf8(tail.get(..end_rel)?).ok()?;
                return Some(FastName::Str {
                    pre: usize::try_from(pre_raw).ok()?,
                    part,
                    end: s_start.wrapping_add(end_rel).wrapping_add(4),
                });
            }
        }
    }
    None
}

pub fn parse_fast_const(
    bytes: &[u8],
    next_expr: &Decimal,
    level_ids: &[LevelId],
    level_args: &mut Vec<LevelId>,
) -> Option<(usize, bool, usize)> {
    let chunk = bytes.first_chunk::<72>()?;
    if chunk.get(..17) != Some(b"{\"const\":{\"name\":") {
        return None;
    }
    let (name_raw, width) = number_in(chunk, 17)?;
    let mut pos = 17_usize.wrapping_add(width);
    if chunk.get(pos..).and_then(<[u8]>::first_chunk::<8>) == Some(b",\"us\":[]")
        && let Some(end) = next_expr.ends(chunk, pos.wrapping_add(8))
    {
        return Some((usize::try_from(name_raw).ok()?, true, end));
    }
    if chunk.get(pos..).and_then(<[u8]>::first_chunk::<7>) != Some(b",\"us\":[") {
        return None;
    }
    pos = pos.wrapping_add(7);
    level_args.clear();
    let mut levels_count = 0_usize;
    while levels_count < 16 {
        let (lvl_raw, lvl_w) = number_in(chunk, pos)?;
        let lvl_id = usize::try_from(lvl_raw)
            .ok()
            .and_then(|idx| level_ids.get(idx).copied())?;
        level_args.push(lvl_id);
        levels_count = levels_count.wrapping_add(1);
        pos = pos.wrapping_add(lvl_w);
        match chunk.get(pos) {
            Some(b',') => pos = pos.wrapping_add(1),
            Some(b']') => {
                pos = pos.wrapping_add(1);
                break;
            }
            _ => return None,
        }
    }
    if levels_count >= 16 {
        return None;
    }
    let end = next_expr.ends(chunk, pos)?;
    Some((usize::try_from(name_raw).ok()?, false, end))
}

pub const fn total(counts: EnvCounts) -> usize {
    counts
        .axioms
        .saturating_add(counts.definitions)
        .saturating_add(counts.theorems)
        .saturating_add(counts.opaques)
        .saturating_add(counts.quots)
        .saturating_add(counts.inductives)
        .saturating_add(counts.constructors)
        .saturating_add(counts.recursors)
}

pub fn extend_plain_name_into<'a>(
    buf: &'a mut String,
    prefix: &str,
    part: &'a str,
) -> Option<&'a str> {
    let bytes = part.as_bytes();
    let &first = bytes.first()?;
    let numeric = first.is_ascii_digit() && bytes.iter().all(u8::is_ascii_digit);
    let has_dot = !numeric && bytes.contains(&b'.');
    if prefix.is_empty() && !numeric && !has_dot {
        return Some(part);
    }
    buf.clear();
    if !prefix.is_empty() {
        buf.push_str(prefix);
        buf.push('.');
    }
    if numeric {
        buf.push('\\');
    }
    if has_dot {
        for c in part.chars() {
            if c == '.' {
                buf.push('\\');
            }
            buf.push(c);
        }
    } else {
        buf.push_str(part);
    }
    Some(buf.as_str())
}

pub fn extend_name_into<'a>(buf: &'a mut String, prefix: &str, part: &'a str) -> Option<&'a str> {
    let &first = part.as_bytes().first()?;
    let mut numeric = first.is_ascii_digit();
    let mut escaped = false;
    for b in part.bytes() {
        numeric &= b.is_ascii_digit();
        escaped |= matches!(b, b'.' | b'\\');
    }
    if prefix.is_empty() && !numeric && !escaped {
        return Some(part);
    }
    buf.clear();
    if !prefix.is_empty() {
        buf.push_str(prefix);
        buf.push('.');
    }
    if numeric {
        buf.push('\\');
    }
    if escaped {
        for c in part.chars() {
            if matches!(c, '.' | '\\') {
                buf.push('\\');
            }
            buf.push(c);
        }
    } else {
        buf.push_str(part);
    }
    Some(buf.as_str())
}

pub fn number_name_into<'a>(buf: &'a mut String, prefix: &str, mut part: u64) -> &'a str {
    buf.clear();
    if !prefix.is_empty() {
        buf.push_str(prefix);
        buf.push('.');
    }
    if part < 10 {
        buf.push(char::from(
            b'0'.wrapping_add(u8::try_from(part).unwrap_or(0)),
        ));
        return buf.as_str();
    }
    let mut digits = [0_u8; 20];
    let mut start = digits.len();
    while let (Some(next), Some(digit)) = (part.checked_div(10), part.checked_rem(10)) {
        start = start.wrapping_sub(1);
        if let Some(slot) = digits.get_mut(start) {
            *slot = b'0'.wrapping_add(u8::try_from(digit).unwrap_or(0));
        }
        part = next;
        if part == 0 {
            break;
        }
    }
    if let Some(written) = digits.get(start..)
        && let Ok(text) = core::str::from_utf8(written)
    {
        buf.push_str(text);
    }
    buf.as_str()
}

pub fn map_kernel_err(line_no: usize, err: KernelError) -> CheckError {
    match err {
        KernelError::Policy(err) => CheckError::policy(line_no, err),
        KernelError::Env(err) => map_env_err(line_no, err),
        KernelError::StepLimitExceeded
        | KernelError::DepthLimitExceeded
        | KernelError::ArenaExhausted
        | KernelError::NatLimitExceeded => CheckError {
            kind: CheckErrorKind::Limit,
            line: line_no,
            message: err.to_string(),
        },
        other => CheckError::type_check(line_no, other.to_string()),
    }
}

pub fn map_env_err(line_no: usize, err: EnvError) -> CheckError {
    match err {
        EnvError::PolicyViolation(policy_err) => CheckError::policy(line_no, policy_err),
        EnvError::DuplicateDeclaration { .. } | EnvError::DuplicateLevelParam { .. } => {
            CheckError::duplicate(line_no, err.to_string())
        }
        EnvError::EmptyName | EnvError::EmptyLevelParam { .. } => {
            CheckError::parse(line_no, err.to_string())
        }
    }
}

#[inline]
pub const fn is_json_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

#[inline]
pub fn skip_binder_info(at: &mut Cursor<'_>) -> Option<()> {
    match at.0.first()? {
        b'd' => at.skip(b"default"),
        b's' => at.skip(b"strictImplicit"),
        b'i' => match at.0.get(1)? {
            b'm' => at.skip(b"implicit"),
            b'n' => at.skip(b"instImplicit"),
            _ => None,
        },
        _ => None,
    }
}

pub fn check_binder_info(raw: &str, line_no: usize) -> Result<(), CheckError> {
    match raw {
        "default" | "implicit" | "strictImplicit" | "instImplicit" => Ok(()),
        _ => Err(CheckError::parse(
            line_no,
            format!("invalid binderInfo: {raw}"),
        )),
    }
}

pub fn parse_safety(raw: &str, line_no: usize) -> Result<Safety, CheckError> {
    match raw {
        "safe" => Ok(Safety::Safe),
        "partial" => Ok(Safety::Partial),
        "unsafe" => Ok(Safety::Unsafe),
        _ => Err(CheckError::parse(line_no, format!("invalid safety: {raw}"))),
    }
}

pub fn parse_quot_kind(raw: &str, line_no: usize) -> Result<QuotKind, CheckError> {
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

pub fn read_hints(at: &mut Cursor<'_>) -> Option<ReducibilityHint> {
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

pub fn parse_hints(val: &JsonValue<'_>, line_no: usize) -> Result<ReducibilityHint, CheckError> {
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

pub fn expect_fields(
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

pub fn record<'a>(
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

pub fn as_u64(val: &JsonValue<'_>, line_no: usize, label: &str) -> Result<u64, CheckError> {
    val.as_u64().ok_or_else(|| {
        CheckError::parse(
            line_no,
            format!("expected non-negative integer for '{label}'"),
        )
    })
}

pub fn as_u32(val: &JsonValue<'_>, line_no: usize, label: &str) -> Result<u32, CheckError> {
    let n = as_u64(val, line_no, label)?;
    u32::try_from(n)
        .map_err(|_| CheckError::parse(line_no, format!("integer overflow for '{label}'")))
}

pub fn as_usize(val: &JsonValue<'_>, line_no: usize, label: &str) -> Result<usize, CheckError> {
    let n = as_u64(val, line_no, label)?;
    usize::try_from(n)
        .map_err(|_| CheckError::parse(line_no, format!("index overflow for '{label}'")))
}

pub fn req_obj<'a>(
    obj: &'a JsonObject<'a>,
    key: &str,
    line_no: usize,
) -> Result<&'a JsonObject<'a>, CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_object()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected object for '{key}'")))
}

pub fn req_arr<'a>(
    obj: &'a JsonObject<'a>,
    key: &str,
    line_no: usize,
) -> Result<&'a [JsonValue<'a>], CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_array()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected array for '{key}'")))
}

pub fn req_str<'a>(
    obj: &'a JsonObject<'a>,
    key: &str,
    line_no: usize,
) -> Result<&'a str, CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_str()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected string for '{key}'")))
}

pub fn req_bool(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<bool, CheckError> {
    obj.get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?
        .as_bool()
        .ok_or_else(|| CheckError::parse(line_no, format!("expected boolean for '{key}'")))
}

pub fn req_u64(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<u64, CheckError> {
    let val = obj
        .get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
    as_u64(val, line_no, key)
}

pub fn req_u32(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<u32, CheckError> {
    let val = obj
        .get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
    as_u32(val, line_no, key)
}

pub fn req_usize(obj: &JsonObject<'_>, key: &str, line_no: usize) -> Result<usize, CheckError> {
    let val = obj
        .get(key)
        .ok_or_else(|| CheckError::parse(line_no, format!("missing '{key}' field")))?;
    as_usize(val, line_no, key)
}
