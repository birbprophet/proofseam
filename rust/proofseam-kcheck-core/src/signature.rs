use crate::env::{DeclarationHeader, QuotKind};
use crate::error::KernelError;
use crate::expr::{BinderInfo, ExprId};
use crate::level::{LevelId, NameId};
use crate::state::State;

impl State<'_> {
    pub(crate) fn mk_quot_type_sig(
        &mut self,
        u: LevelId,
        result: LevelId,
    ) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let sort_result = self.exprs.sort(result).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self
            .exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let body = self
            .exprs
            .forall(anon, rel_ty, sort_result, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, body, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn mk_quot_ctor_sig(&mut self, u: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let b2 = self.exprs.bvar(2).ok_or(KernelError::ArenaExhausted)?;
        let quot_name = self
            .names
            .intern("Quot")
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_c = self
            .exprs
            .const_expr(quot_name, &[u])
            .ok_or(KernelError::ArenaExhausted)?;
        let q_a = self
            .exprs
            .app(quot_c, b2)
            .ok_or(KernelError::ArenaExhausted)?;
        let q_ar = self.exprs.app(q_a, b1).ok_or(KernelError::ArenaExhausted)?;
        let a_to_q = self
            .exprs
            .forall(anon, b1, q_ar, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self
            .exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let r_to_rest = self
            .exprs
            .forall(anon, rel_ty, a_to_q, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, r_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn mk_quot_lift_sig(
        &mut self,
        u: LevelId,
        v: LevelId,
    ) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let sort_v = self.exprs.sort(v).ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let b2 = self.exprs.bvar(2).ok_or(KernelError::ArenaExhausted)?;
        let b3 = self.exprs.bvar(3).ok_or(KernelError::ArenaExhausted)?;
        let b4 = self.exprs.bvar(4).ok_or(KernelError::ArenaExhausted)?;

        let quot_c = self.mk_const_expr("Quot", &[u])?;
        let eq_c = self.mk_const_expr("Eq", &[v])?;
        let q_ar = self.mk_app2(quot_c, b4, b3)?;
        let final_arr = self
            .exprs
            .forall(anon, q_ar, b3, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let eq_beta = self
            .exprs
            .app(eq_c, b4)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_a = self.exprs.app(b3, b2).ok_or(KernelError::ArenaExhausted)?;
        let f_b = self.exprs.app(b3, b1).ok_or(KernelError::ArenaExhausted)?;
        let eq_fa_fb = self.mk_app2(eq_beta, f_a, f_b)?;
        let r_ab = self.mk_app2(b4, b1, b0)?;
        let h_step3 = self
            .exprs
            .forall(anon, r_ab, eq_fa_fb, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let h_step2 = self
            .exprs
            .forall(anon, b4, h_step3, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let h_ty = self
            .exprs
            .forall(anon, b3, h_step2, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let h_to_final = self
            .exprs
            .forall(anon, h_ty, final_arr, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_ty = self
            .exprs
            .forall(anon, b2, b1, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_to_rest = self
            .exprs
            .forall(anon, f_ty, h_to_final, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_to_rest = self
            .exprs
            .forall(anon, sort_v, f_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self.mk_rel_ty()?;
        let r_to_rest = self
            .exprs
            .forall(anon, rel_ty, beta_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, r_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn mk_quot_ind_sig(&mut self, u: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let b2 = self.exprs.bvar(2).ok_or(KernelError::ArenaExhausted)?;
        let b3 = self.exprs.bvar(3).ok_or(KernelError::ArenaExhausted)?;

        let quot_name = self
            .names
            .intern("Quot")
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_c = self
            .exprs
            .const_expr(quot_name, &[u])
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_name = self
            .names
            .intern("Quot.mk")
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_c = self
            .exprs
            .const_expr(mk_name, &[u])
            .ok_or(KernelError::ArenaExhausted)?;

        let beta_q = self.exprs.app(b2, b0).ok_or(KernelError::ArenaExhausted)?;
        let quot_app_alpha_outer = self
            .exprs
            .app(quot_c, b3)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_outer = self
            .exprs
            .app(quot_app_alpha_outer, b2)
            .ok_or(KernelError::ArenaExhausted)?;
        let forall_q = self
            .exprs
            .forall(anon, quot_outer, beta_q, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let mk_a = self
            .exprs
            .app(mk_c, b3)
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_ar = self
            .exprs
            .app(mk_a, b2)
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_ara = self
            .exprs
            .app(mk_ar, b0)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_mk = self
            .exprs
            .app(b1, mk_ara)
            .ok_or(KernelError::ArenaExhausted)?;
        let h_ty = self
            .exprs
            .forall(anon, b2, beta_mk, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let h_to_q = self
            .exprs
            .forall(anon, h_ty, forall_q, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_app_alpha_inner = self
            .exprs
            .app(quot_c, b1)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_inner = self
            .exprs
            .app(quot_app_alpha_inner, b0)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_ty = self
            .exprs
            .forall(anon, quot_inner, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_to_rest = self
            .exprs
            .forall(anon, beta_ty, h_to_q, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self
            .exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let r_to_rest = self
            .exprs
            .forall(anon, rel_ty, beta_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, r_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn mk_app2(
        &mut self,
        f: ExprId,
        a: ExprId,
        b: ExprId,
    ) -> Result<ExprId, KernelError> {
        let fa = self.exprs.app(f, a).ok_or(KernelError::ArenaExhausted)?;
        self.exprs.app(fa, b).ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn mk_rel_ty(&mut self) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn axiom_level(
        &mut self,
        header: &DeclarationHeader,
    ) -> Result<Option<LevelId>, KernelError> {
        let [param] = header.level_params.as_slice() else {
            return Ok(None);
        };
        let id = self
            .names
            .intern(param)
            .ok_or(KernelError::ArenaExhausted)?;
        self.levels
            .param(id)
            .map(Some)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn propext_type(
        &mut self,
        header: &DeclarationHeader,
    ) -> Result<Option<ExprId>, KernelError> {
        if !header.level_params.is_empty()
            || !self.env.primitives.contains("Iff")
            || !self.env.primitives.contains("Eq")
        {
            return Ok(None);
        }
        let zero = self.levels.zero();
        let one = self.levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
        let prop = self.exprs.sort(zero).ok_or(KernelError::ArenaExhausted)?;
        let a = self.local(prop)?;
        let b = self.local(prop)?;
        let iff = self.mk_const_expr("Iff", &[])?;
        let iff = self.mk_app2(iff, a, b)?;
        let hypothesis = self.local(iff)?;
        let eq = self.mk_const_expr("Eq", &[one])?;
        let goal = self.rebuild_app(eq, &[prop, a, b])?;
        self.bind(&[a, b, hypothesis], goal, false).map(Some)
    }

    pub(crate) fn choice_type(
        &mut self,
        header: &DeclarationHeader,
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(u) = self.axiom_level(header)? else {
            return Ok(None);
        };
        if !self.env.primitives.contains("Nonempty") {
            return Ok(None);
        }
        let sort = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let alpha = self.local(sort)?;
        let nonempty = self.mk_const_expr("Nonempty", &[u])?;
        let nonempty = self.rebuild_app(nonempty, &[alpha])?;
        let hypothesis = self.local(nonempty)?;
        self.bind(&[alpha, hypothesis], alpha, false).map(Some)
    }

    pub(crate) fn quot_sound_type(
        &mut self,
        header: &DeclarationHeader,
        raised: bool,
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(u) = self.axiom_level(header)? else {
            return Ok(None);
        };
        if !self.env.primitives.contains("Eq")
            || !self.env.has_quot("Quot", QuotKind::Type)
            || !self.env.has_quot("Quot.mk", QuotKind::Ctor)
        {
            return Ok(None);
        }
        let sort = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let alpha = self.local(sort)?;
        let a = self.local(alpha)?;
        let b = self.local(alpha)?;
        let relation = self.bind(&[a, b], prop, false)?;
        let rel = self.local(relation)?;
        let related = self.mk_app2(rel, a, b)?;
        let hypothesis = self.local(related)?;
        let quot = self.mk_const_expr("Quot", &[u])?;
        let quot = self.mk_app2(quot, alpha, rel)?;
        let mk = self.mk_const_expr("Quot.mk", &[u])?;
        let mk = self.mk_app2(mk, alpha, rel)?;
        let left = self.exprs.app(mk, a).ok_or(KernelError::ArenaExhausted)?;
        let right = self.exprs.app(mk, b).ok_or(KernelError::ArenaExhausted)?;
        let eq_level = if raised {
            let one = self
                .levels
                .succ(self.levels.zero())
                .ok_or(KernelError::ArenaExhausted)?;
            self.levels.max(one, u).ok_or(KernelError::ArenaExhausted)?
        } else {
            u
        };
        let eq = self.mk_const_expr("Eq", &[eq_level])?;
        let goal = self.rebuild_app(eq, &[quot, left, right])?;
        self.bind(&[alpha, rel, a, b, hypothesis], goal, false)
            .map(Some)
    }
}
