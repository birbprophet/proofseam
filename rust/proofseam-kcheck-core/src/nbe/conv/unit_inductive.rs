use super::super::constant::Traits;
use super::{Core, Fail, Kind, Res, Val};

impl Core<'_> {
    pub(super) fn unit_inductive(&mut self, at: Val) -> Res<bool> {
        let Some((name, levels)) = self.head_const(at) else {
            return Ok(false);
        };
        let Some(info) = self.inductive(name) else {
            return Ok(false);
        };
        let params = info.params;
        let &[ctor] = info.ctors.as_slice() else {
            return Ok(false);
        };
        if !info.traits.has(Traits::ETA) || self.arity(at) != params {
            return Ok(false);
        }
        let Some(Kind::Constructor(shape)) = self.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid.into());
        };
        if shape.fields != 0 && !self.v320 {
            return Ok(false);
        }
        let mut tail = self.ctor_type(ctor, levels, at)?;
        for _ in 0..shape.fields {
            tail = self.as_pi(tail)?.ok_or(Fail::Invalid)?;
            let domain = self.domain(tail)?;
            if !self.is_prop(domain)? && !self.unit_like(domain)? {
                return Ok(false);
            }
            let local = self.open_with(&[tail], domain)?;
            tail = self.codomain(tail, local)?;
        }
        Ok(true)
    }
}
