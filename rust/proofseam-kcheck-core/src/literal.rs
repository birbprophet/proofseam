use alloc::vec::Vec;

use crate::error::KernelError;
use crate::expr::{Expr, ExprId, LitId, Literal};
use crate::limits::MAX_NAT_BITS;
use crate::nat::{Nat, NatOp};
use crate::state::State;

impl State<'_> {
    pub(crate) fn scale_nat(
        &mut self,
        op: NatOp,
        a: &Nat,
        b: &Nat,
    ) -> Result<Option<Nat>, KernelError> {
        let count = b.to_u64().and_then(|count| usize::try_from(count).ok());
        if matches!(op, NatOp::Pow)
            && let Some(log) = a.exact_log2().filter(|&log| log > 0)
        {
            let shift = count
                .and_then(|count| count.checked_mul(log))
                .and_then(|shift| u64::try_from(shift).ok());
            return shift.map_or(Ok(None), |shift| {
                self.scale_nat(NatOp::ShiftLeft, &Nat::ONE, &Nat::from_u64(shift))
            });
        }
        let growth = match op {
            NatOp::ShiftRight => {
                return Ok(Some(count.map_or(Nat::ZERO, |count| a.shr(count))));
            }
            NatOp::Pow if b.is_zero() => return Ok(Some(Nat::ONE)),
            NatOp::Pow if a.bit_len() <= 1 => return Ok(Some(a.clone())),
            _ if a.is_zero() => return Ok(Some(Nat::ZERO)),
            NatOp::Pow => count.and_then(|count| count.checked_mul(a.bit_len())),
            _ => count.and_then(|count| count.checked_add(a.bit_len())),
        };
        let (Some(count), Some(_)) = (count, growth.filter(|&bits| bits <= MAX_NAT_BITS)) else {
            return Ok(None);
        };
        if !matches!(op, NatOp::Pow) {
            self.spend_limbs(count.wrapping_shr(6))?;
            return Ok(Some(a.shl(count)));
        }
        let mut value = Nat::ONE;
        for bit in (0..usize::BITS.saturating_sub(count.leading_zeros())).rev() {
            self.spend_op(NatOp::Mul, &value, &value)?;
            value = value.mul(&value);
            if count.wrapping_shr(bit) & 1 == 1 {
                self.spend_op(NatOp::Mul, &value, a)?;
                value = value.mul(a);
            }
        }
        Ok(Some(value))
    }

    pub(crate) fn spend_op(&mut self, op: NatOp, lhs: &Nat, rhs: &Nat) -> Result<(), KernelError> {
        let limbs = |nat: &Nat| u64::try_from(nat.as_limbs().len()).ok();
        let cost = limbs(lhs)
            .zip(limbs(rhs))
            .and_then(|(lhs, rhs)| op.cost(lhs, rhs));
        self.spend(cost.ok_or(KernelError::StepLimitExceeded)?)
    }

    pub(crate) fn spend_limbs(&mut self, limbs: usize) -> Result<(), KernelError> {
        self.spend(u64::try_from(limbs).unwrap_or(u64::MAX))
    }

    pub(crate) fn literal(&mut self, lit: LitId) -> Result<Nat, KernelError> {
        let limbs = self.exprs.get_nat_lit(lit).map(|nat| nat.as_limbs().len());
        self.spend_limbs(limbs.ok_or(KernelError::InvalidExpr)?.wrapping_shr(3))?;
        self.exprs
            .get_nat_lit(lit)
            .cloned()
            .ok_or(KernelError::InvalidExpr)
    }

    pub(crate) fn mk_nat_lit(&mut self, value: Nat) -> Result<ExprId, KernelError> {
        if value.bit_len() > MAX_NAT_BITS {
            return Err(KernelError::NatLimitExceeded);
        }
        self.exprs.nat_lit(value).ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn succ_argument(&self, expr: ExprId) -> Result<Option<ExprId>, KernelError> {
        if let Some(Expr::App { fn_expr, arg_expr }) = self.exprs.get(expr) {
            let head = self.strip_mdata(fn_expr)?;
            if let Some(Expr::Const { name, .. }) = self.exprs.get(head)
                && self.is_name(name, "Nat.succ")
            {
                return Ok(Some(arg_expr));
            }
        }
        Ok(None)
    }

    pub(crate) fn mk_bool_const(&mut self, value: bool) -> Result<ExprId, KernelError> {
        self.mk_const_expr(if value { "Bool.true" } else { "Bool.false" }, &[])
    }

    pub(crate) fn expand_nat_lit(&mut self, lit_id: LitId) -> Result<Option<ExprId>, KernelError> {
        if !self.env.primitives.contains("Nat") {
            return Ok(None);
        }
        if let Some(pred) = self.literal(lit_id)?.pred() {
            let succ_name = self
                .names
                .intern("Nat.succ")
                .ok_or(KernelError::ArenaExhausted)?;
            let succ_const = self
                .exprs
                .const_expr(succ_name, &[])
                .ok_or(KernelError::ArenaExhausted)?;
            let pred_lit = self
                .exprs
                .nat_lit(pred)
                .ok_or(KernelError::ArenaExhausted)?;
            let app = self
                .exprs
                .app(succ_const, pred_lit)
                .ok_or(KernelError::ArenaExhausted)?;
            Ok(Some(app))
        } else {
            let zero_name = self
                .names
                .intern("Nat.zero")
                .ok_or(KernelError::ArenaExhausted)?;
            let zero_const = self
                .exprs
                .const_expr(zero_name, &[])
                .ok_or(KernelError::ArenaExhausted)?;
            Ok(Some(zero_const))
        }
    }

    pub(crate) fn expand_bytes_lit(&mut self, lit_id: LitId) -> Result<ExprId, KernelError> {
        let digits = self
            .exprs
            .get_str_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?
            .len();
        self.spend(u64::try_from(digits).unwrap_or(u64::MAX))?;
        let values: Option<Vec<u32>> = self
            .exprs
            .get_str_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?
            .as_bytes()
            .chunks(2)
            .map(|pair| {
                pair.iter().try_fold(0_u32, |value, &digit| {
                    let digit = char::from(digit).to_digit(16)?;
                    value.checked_mul(16)?.checked_add(digit)
                })
            })
            .collect();
        let zero = self.levels.zero();
        let bytes = self.mk_declared_const("ByteArray.mk", &[])?;
        let array = self.mk_declared_const("Array.mk", &[zero])?;
        let byte = self.mk_declared_const("UInt8", &[])?;
        let of_nat = self.mk_declared_const("UInt8.ofNat", &[])?;
        let nil = self.mk_declared_const("List.nil", &[zero])?;
        let cons = self.mk_declared_const("List.cons", &[zero])?;
        let mut list = self.rebuild_app(nil, &[byte])?;
        for value in values.ok_or(KernelError::InvalidExpr)?.into_iter().rev() {
            let code = self.mk_nat_lit(Nat::from_u64(u64::from(value)))?;
            let head = self.rebuild_app(of_nat, &[code])?;
            list = self.rebuild_app(cons, &[byte, head, list])?;
        }
        let array = self.rebuild_app(array, &[byte, list])?;
        self.rebuild_app(bytes, &[array])
    }

    pub(crate) fn expand_str_lit(&mut self, lit_id: LitId) -> Result<ExprId, KernelError> {
        let chars: Vec<u32> = self
            .exprs
            .get_str_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?
            .chars()
            .map(u32::from)
            .collect();
        let zero = self.levels.zero();
        let string = self.mk_declared_const("String.ofList", &[])?;
        let char_ty = self.mk_declared_const("Char", &[])?;
        let char_of_nat = self.mk_declared_const("Char.ofNat", &[])?;
        let nil_const = self.mk_declared_const("List.nil", &[zero])?;
        let cons_const = self.mk_declared_const("List.cons", &[zero])?;
        let cons_char = self
            .exprs
            .app(cons_const, char_ty)
            .ok_or(KernelError::ArenaExhausted)?;

        let mut list = self
            .exprs
            .app(nil_const, char_ty)
            .ok_or(KernelError::ArenaExhausted)?;
        for code in chars.into_iter().rev() {
            let nat_expr = self
                .exprs
                .nat_lit(Nat::from_u64(u64::from(code)))
                .ok_or(KernelError::ArenaExhausted)?;
            let ch_expr = self
                .exprs
                .app(char_of_nat, nat_expr)
                .ok_or(KernelError::ArenaExhausted)?;
            let cons_head = self
                .exprs
                .app(cons_char, ch_expr)
                .ok_or(KernelError::ArenaExhausted)?;
            list = self
                .exprs
                .app(cons_head, list)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        self.exprs
            .app(string, list)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn nat_predecessor(&mut self, expr: ExprId) -> Result<Option<ExprId>, KernelError> {
        if let Some(Expr::Lit(Literal::Nat(lit))) = self.exprs.get(expr) {
            return self
                .literal(lit)?
                .pred()
                .map(|pred| self.exprs.nat_lit(pred).ok_or(KernelError::ArenaExhausted))
                .transpose();
        }
        self.succ_argument(expr)
    }

    pub(crate) fn is_nat_zero(&self, expr: ExprId) -> bool {
        match self.exprs.get(expr) {
            Some(Expr::Lit(Literal::Nat(lit))) => self
                .exprs
                .get_nat_lit(lit)
                .is_some_and(crate::nat::Nat::is_zero),
            Some(Expr::Const { name, .. }) => self.is_name(name, "Nat.zero"),
            _ => false,
        }
    }
}
