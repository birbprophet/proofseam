use crate::env::Declaration;
use crate::error::KernelError;
use crate::expr::{Expr, ExprId};
use crate::infer::TypeChecker;

use KernelError::{ArenaExhausted, InvalidExpr};

type Result<T> = core::result::Result<T, KernelError>;

pub trait PrimitiveRules {
    fn certify_primitive(&mut self, decl: &Declaration) -> Result<Option<&'static str>>;
    fn named_app(&mut self, name: &str, args: &[ExprId]) -> Result<ExprId>;
    fn equation(&mut self, body: ExprId, x: ExprId, y: ExprId, expected: ExprId) -> Result<bool>;
    fn nat_eq(&mut self, lhs: ExprId, rhs: ExprId) -> Result<bool>;
    fn scaling_equations(
        &mut self,
        name: &str,
        value: ExprId,
        x: ExprId,
        y: ExprId,
    ) -> Result<bool>;
    fn proof_argument(&mut self, function: ExprId) -> Result<ExprId>;
    fn ble_branches(
        &mut self,
        body: ExprId,
        x: ExprId,
        y: ExprId,
        otherwise: ExprId,
    ) -> Result<(ExprId, ExprId)>;
    fn division_equations(
        &mut self,
        name: &str,
        body: ExprId,
        x: ExprId,
        y: ExprId,
        zero: ExprId,
    ) -> Result<bool>;
}

impl PrimitiveRules for TypeChecker<'_> {
    fn certify_primitive(&mut self, decl: &Declaration) -> Result<Option<&'static str>> {
        let Declaration::Definition { header, value, .. } = decl else {
            return Ok(None);
        };
        let Some(name) = [
            "Nat.add",
            "Nat.sub",
            "Nat.mul",
            "Nat.beq",
            "Nat.ble",
            "Nat.div",
            "Nat.modCore",
            "Nat.mod",
            "Nat.shiftLeft",
            "Nat.shiftRight",
            "Nat.pow",
        ]
        .into_iter()
        .find(|s| *s == header.name) else {
            return Ok(None);
        };
        if !self.env.primitives.contains("Nat") || !header.level_params.is_empty() {
            return Ok(None);
        }
        let nat = self.mk_const_expr("Nat", &[])?;
        let comparison = matches!(name, "Nat.beq" | "Nat.ble");
        let result = if comparison {
            if !self.env.primitives.contains("Bool") {
                return Ok(None);
            }
            self.mk_const_expr("Bool", &[])?
        } else {
            nat
        };
        let mut ty = header.ty;
        for _ in 0..2 {
            let Some(Expr::Forall { ty: dom, body, .. }) = self.exprs.get(ty) else {
                return Ok(None);
            };
            if dom != nat {
                return Ok(None);
            }
            ty = body;
        }
        if ty != result {
            return Ok(None);
        }
        let x = self.local(nat)?;
        let y = self.local(nat)?;
        let zero = self.mk_const_expr("Nat.zero", &[])?;
        let sx = self.named_app("Nat.succ", &[x])?;
        let sy = self.named_app("Nat.succ", &[y])?;
        let xy = self.rebuild_app(*value, &[x, y])?;
        let valid = match name {
            "Nat.add" | "Nat.mul" | "Nat.sub" => {
                let base = if name == "Nat.mul" { zero } else { x };
                let step = match name {
                    "Nat.add" => self.named_app("Nat.succ", &[xy])?,
                    "Nat.mul" if self.env.primitives.contains("Nat.add") => {
                        self.named_app("Nat.add", &[xy, x])?
                    }
                    "Nat.sub" => {
                        let pred_zero = self.named_app("Nat.pred", &[zero])?;
                        let pred_succ = self.named_app("Nat.pred", &[sx])?;
                        if !self.nat_eq(pred_zero, zero)? || !self.nat_eq(pred_succ, x)? {
                            return Ok(None);
                        }
                        self.named_app("Nat.pred", &[xy])?
                    }
                    _ => return Ok(None),
                };
                self.equation(*value, x, zero, base)? && self.equation(*value, x, sy, step)?
            }
            "Nat.shiftLeft" | "Nat.shiftRight" | "Nat.pow" => {
                self.scaling_equations(name, *value, x, y)?
            }
            "Nat.beq" | "Nat.ble" => {
                let t = self.mk_const_expr("Bool.true", &[])?;
                let f = self.mk_const_expr("Bool.false", &[])?;
                let zs = if name == "Nat.ble" { t } else { f };
                self.equation(*value, zero, zero, t)?
                    && self.equation(*value, zero, sy, zs)?
                    && self.equation(*value, sx, zero, f)?
                    && self.equation(*value, sx, sy, xy)?
            }
            "Nat.div" | "Nat.modCore"
                if self.env.primitives.contains("Nat.ble")
                    && self.env.primitives.contains("Nat.sub") =>
            {
                self.division_equations(name, xy, x, y, zero)?
            }
            "Nat.mod" if self.env.primitives.contains("Nat.modCore") => {
                let body = self.rebuild_app(*value, &[sx, y])?;
                let core = self.named_app("Nat.modCore", &[sx, y])?;
                let (_, yes) = self.ble_branches(body, y, sx, sx)?;
                self.equation(*value, zero, y, zero)? && self.nat_eq(yes, core)?
            }
            _ => false,
        };
        Ok(valid.then_some(name))
    }

    fn named_app(&mut self, name: &str, args: &[ExprId]) -> Result<ExprId> {
        let head = self.mk_const_expr(name, &[])?;
        self.rebuild_app(head, args)
    }

    fn equation(&mut self, body: ExprId, x: ExprId, y: ExprId, expected: ExprId) -> Result<bool> {
        let actual = self.rebuild_app(body, &[x, y])?;
        self.is_def_eq(actual, expected)
    }

    fn nat_eq(&mut self, lhs: ExprId, rhs: ExprId) -> Result<bool> {
        let nat = self.mk_const_expr("Nat", &[])?;
        let a = self.infer_type(lhs)?;
        let b = self.infer_type(rhs)?;
        Ok(self.is_def_eq(a, nat)? && self.is_def_eq(b, nat)? && self.is_def_eq(lhs, rhs)?)
    }

    fn scaling_equations(
        &mut self,
        name: &str,
        value: ExprId,
        x: ExprId,
        y: ExprId,
    ) -> Result<bool> {
        let operation = if name == "Nat.shiftRight" {
            "Nat.div"
        } else {
            "Nat.mul"
        };
        if !self.env.primitives.contains(operation) {
            return Ok(false);
        }
        let zero = self.mk_const_expr("Nat.zero", &[])?;
        let one = self.named_app("Nat.succ", &[zero])?;
        let two = self.named_app("Nat.succ", &[one])?;
        let next = self.named_app("Nat.succ", &[y])?;
        let previous = self.rebuild_app(value, &[x, y])?;
        let (base, step) = match name {
            "Nat.pow" => (one, self.named_app(operation, &[previous, x])?),
            "Nat.shiftRight" => (x, self.named_app(operation, &[previous, two])?),
            _ => {
                let doubled = self.named_app(operation, &[two, x])?;
                (x, self.rebuild_app(value, &[doubled, y])?)
            }
        };
        Ok(self.equation(value, x, zero, base)? && self.equation(value, x, next, step)?)
    }

    fn proof_argument(&mut self, function: ExprId) -> Result<ExprId> {
        let ty = self.infer_type(function)?;
        let pi = self.whnf(ty)?;
        let Some(Expr::Forall { ty: domain, .. }) = self.exprs.get(pi) else {
            return Err(InvalidExpr);
        };
        if !self.is_prop(domain)? {
            return Err(InvalidExpr);
        }
        self.local(domain)
    }

    fn ble_branches(
        &mut self,
        body: ExprId,
        x: ExprId,
        y: ExprId,
        otherwise: ExprId,
    ) -> Result<(ExprId, ExprId)> {
        let ty = self.infer_type(body)?;
        let nat = self.mk_const_expr("Nat", &[])?;
        if !self.is_def_eq(ty, nat)? {
            return Err(InvalidExpr);
        }
        let reduced = self.whnf(body)?;
        let (head, args) = self.unwind_app(reduced)?;
        let [_, no, yes, test, _] = args.as_slice() else {
            return Err(InvalidExpr);
        };
        let expected = self.named_app("Nat.ble", &[x, y])?;
        let zero = self.levels.zero();
        let one = self.levels.succ(zero).ok_or(ArenaExhausted)?;
        let rec = self.mk_const_expr("Bool.rec", &[one])?;
        if head != rec || !self.is_def_eq(*test, expected)? {
            return Err(InvalidExpr);
        }
        let neg = self.proof_argument(*no)?;
        let fallback = self.rebuild_app(*no, &[neg])?;
        if !self.nat_eq(fallback, otherwise)? {
            return Err(InvalidExpr);
        }
        let pos = self.proof_argument(*yes)?;
        Ok((pos, self.rebuild_app(*yes, &[pos])?))
    }

    fn division_equations(
        &mut self,
        name: &str,
        body: ExprId,
        x: ExprId,
        y: ExprId,
        zero: ExprId,
    ) -> Result<bool> {
        let div = name == "Nat.div";
        let go = if div { "Nat.div.go" } else { "Nat.modCore.go" };
        let fallback = if div { zero } else { x };
        let one = self.named_app("Nat.succ", &[zero])?;
        let (positive, start) = self.ble_branches(body, one, y, fallback)?;
        let sx = self.named_app("Nat.succ", &[x])?;
        let bound = self.named_app("Nat.lt_succ_self", &[x])?;
        let initial = self.named_app(go, &[y, positive, sx, x, bound])?;
        if !self.nat_eq(start, initial)? {
            return Ok(false);
        }
        let nat = self.mk_const_expr("Nat", &[])?;
        let x = self.local(nat)?;
        let fallback = if div { zero } else { x };
        let fuel = self.local(nat)?;
        let next = self.named_app("Nat.succ", &[fuel])?;
        let partial = self.named_app(go, &[y, positive, next, x])?;
        let bound = self.proof_argument(partial)?;
        let call = self.rebuild_app(partial, &[bound])?;
        let (le, step) = self.ble_branches(call, y, x, fallback)?;
        let smaller = self.named_app("Nat.sub", &[x, y])?;
        let proof = self.named_app("Nat.div_rec_fuel_lemma", &[x, y, fuel, positive, le, bound])?;
        let recursive = self.named_app(go, &[y, positive, fuel, smaller, proof])?;
        let expected = if div {
            self.named_app("Nat.succ", &[recursive])?
        } else {
            recursive
        };
        self.nat_eq(step, expected)
    }
}
