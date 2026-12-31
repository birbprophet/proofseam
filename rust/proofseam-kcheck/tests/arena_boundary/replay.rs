use proofseam_kcheck_core::expr::{Expr, ExprArena, ExprId, ExprMark};
use proofseam_kcheck_core::level::{Level, LevelArena, LevelId};
use proofseam_kcheck_core::limits::Limits;

use super::Result;
use super::model::{
    ArenaOp, Tokens, apply_expr_node, apply_level_node, snapshot_expr_arena, snapshot_level_arena,
};

pub(crate) struct ArenaReplay {
    pub(crate) exp_only_expr: ExprArena,
    pub(crate) dual_expr: ExprArena,
    pub(crate) exp_only_lvl: LevelArena,
    pub(crate) dual_lvl: LevelArena,
    pub(crate) in_session: bool,
    pub(crate) expr_mark: Option<ExprMark>,
    pub(crate) prefix_marks: Vec<ExprMark>,
    pub(crate) session_ops: Vec<ArenaOp>,
    pub(crate) export_expr_snap: Vec<Expr>,
    pub(crate) export_lvl_snap: Vec<Level>,
    pub(crate) export_len: usize,
}

impl ArenaReplay {
    pub(crate) fn new(export_cap: u32, session_cap: u32) -> Self {
        let total_cap = export_cap.saturating_add(session_cap);
        let dual_expr = ExprArena::with_max_nodes(total_cap);
        let mut init_mark_arena = dual_expr.clone();
        let prefix_marks = vec![init_mark_arena.open_scope()];
        Self {
            exp_only_expr: ExprArena::with_max_nodes(export_cap),
            dual_expr,
            exp_only_lvl: LevelArena::with_limits(Limits {
                max_nodes: export_cap.saturating_add(1),
                ..Limits::DEFAULT
            }),
            dual_lvl: LevelArena::with_limits(Limits {
                max_nodes: total_cap.saturating_add(1),
                ..Limits::DEFAULT
            }),
            in_session: false,
            expr_mark: None,
            prefix_marks,
            session_ops: Vec::new(),
            export_expr_snap: Vec::new(),
            export_lvl_snap: Vec::new(),
            export_len: 0,
        }
    }

    pub(crate) fn ensure_session(&mut self) {
        if !self.in_session {
            self.in_session = true;
            self.export_expr_snap = snapshot_expr_arena(&self.dual_expr);
            self.export_lvl_snap = snapshot_level_arena(&self.dual_lvl);
            self.expr_mark = Some(self.dual_expr.open_scope());
        }
    }

    pub(crate) fn mark_for_len(&self, target: usize) -> Result<ExprMark> {
        if let Some(&mark) = self.prefix_marks.get(target) {
            return Ok(mark);
        }
        let target_u32 = u32::try_from(target)?;
        let mut scratch = ExprArena::with_max_nodes(target_u32);
        for idx in 0..target_u32 {
            scratch.bvar(idx).ok_or("build mark scratch node")?;
        }
        assert_eq!(scratch.len(), target);
        Ok(scratch.open_scope())
    }

    pub(crate) fn step_export(&mut self, op: ArenaOp, expected_ok: bool) {
        assert!(!self.in_session);
        let before_expr = snapshot_expr_arena(&self.exp_only_expr);
        let before_len = self.dual_expr.len();
        let res_expr = apply_expr_node(&mut self.exp_only_expr, op);
        assert_eq!(res_expr.is_some(), expected_ok, "op={op:?}");
        if res_expr.is_none() {
            assert_eq!(snapshot_expr_arena(&self.exp_only_expr), before_expr);
        } else {
            assert_eq!(apply_expr_node(&mut self.dual_expr, op), res_expr);
            if self.dual_expr.len() > before_len {
                let mut mark_arena = self.dual_expr.clone();
                self.prefix_marks.push(mark_arena.open_scope());
            }
        }
        let before_lvl = snapshot_level_arena(&self.exp_only_lvl);
        let res_lvl = apply_level_node(&mut self.exp_only_lvl, op);
        assert_eq!(res_lvl.is_some(), expected_ok, "lvl op={op:?}");
        if res_lvl.is_none() {
            assert_eq!(snapshot_level_arena(&self.exp_only_lvl), before_lvl);
        } else {
            assert_eq!(apply_level_node(&mut self.dual_lvl, op), res_lvl);
        }
        self.export_len = self.exp_only_expr.len();
        assert_eq!(self.dual_expr.len(), self.export_len);
        assert_eq!(self.dual_lvl.len().saturating_sub(1), self.export_len);
        assert_eq!(self.prefix_marks.len(), self.export_len.saturating_add(1));
    }

    pub(crate) fn step_session(&mut self, op: ArenaOp, expected_ok: bool) {
        self.ensure_session();
        let before_lvl = snapshot_level_arena(&self.dual_lvl);
        let res_lvl = apply_level_node(&mut self.dual_lvl, op);
        assert_eq!(res_lvl.is_some(), expected_ok, "ses lvl op={op:?}");
        if res_lvl.is_none() {
            assert_eq!(snapshot_level_arena(&self.dual_lvl), before_lvl);
        }
        assert_eq!(
            snapshot_level_arena(&self.dual_lvl).get(..self.export_lvl_snap.len()),
            Some(self.export_lvl_snap.as_slice())
        );

        let before_expr = snapshot_expr_arena(&self.dual_expr);
        let before_expr_len = self.dual_expr.len();
        let res_expr = apply_expr_node(&mut self.dual_expr, op);
        assert_eq!(res_expr.is_some(), expected_ok, "ses expr op={op:?}");
        if res_expr.is_none() {
            assert_eq!(snapshot_expr_arena(&self.dual_expr), before_expr);
        } else if self.dual_expr.len() > before_expr_len {
            self.session_ops.push(op);
        }
        assert_eq!(self.dual_expr.len(), self.dual_lvl.len().saturating_sub(1));
        assert_eq!(
            self.session_ops.len(),
            self.dual_expr.len().saturating_sub(self.export_len)
        );
        assert_eq!(
            snapshot_expr_arena(&self.dual_expr).get(..self.export_expr_snap.len()),
            Some(self.export_expr_snap.as_slice())
        );
    }

    pub(crate) fn step_rollback(&mut self, mark: usize, expected_ok: bool) -> Result<()> {
        self.ensure_session();
        let total_lvl = self.dual_lvl.len().saturating_sub(1);
        let total_expr = self.dual_expr.len();
        assert_eq!(total_lvl, total_expr);
        let legal = mark >= self.export_len && mark <= total_lvl;
        assert_eq!(legal, expected_ok, "rb mark={mark} exp={}", self.export_len);
        if legal {
            let before_lvl_len = self.dual_lvl.len();
            let target_lvl = mark.saturating_add(1);
            assert!(self.dual_lvl.rollback(target_lvl).is_some());
            assert_eq!(self.dual_lvl.len(), target_lvl);
            for evicted in target_lvl..before_lvl_len {
                assert_eq!(self.dual_lvl.get(LevelId(u32::try_from(evicted)?)), None);
            }
            assert_eq!(
                snapshot_level_arena(&self.dual_lvl).get(..self.export_lvl_snap.len()),
                Some(self.export_lvl_snap.as_slice())
            );

            let before_expr = snapshot_expr_arena(&self.dual_expr);
            let before_expr_len = self.dual_expr.len();
            let scope_mark = self.expr_mark.take().ok_or("missing expr scope mark")?;
            assert!(self.dual_expr.close_scope(scope_mark).is_some());
            assert_eq!(self.dual_expr.len(), self.export_len);
            assert_eq!(snapshot_expr_arena(&self.dual_expr), self.export_expr_snap);
            for evicted in self.export_len..before_expr_len {
                assert_eq!(self.dual_expr.get(ExprId(u32::try_from(evicted)?)), None);
            }
            self.expr_mark = Some(self.dual_expr.open_scope());
            let keep_session = mark.saturating_sub(self.export_len);
            self.session_ops.truncate(keep_session);
            for (offset, &kept_op) in self.session_ops.iter().enumerate() {
                let expected_id = ExprId(u32::try_from(self.export_len.saturating_add(offset))?);
                assert_eq!(
                    apply_expr_node(&mut self.dual_expr, kept_op),
                    Some(expected_id)
                );
            }
            assert_eq!(self.dual_expr.len(), mark);
            assert_eq!(
                snapshot_expr_arena(&self.dual_expr).as_slice(),
                before_expr.get(..mark).ok_or("rollback expr prefix")?
            );
            for evicted in mark..before_expr_len {
                assert_eq!(self.dual_expr.get(ExprId(u32::try_from(evicted)?)), None);
            }
        } else {
            let supplied_mark = self.mark_for_len(mark)?;
            let before_expr = snapshot_expr_arena(&self.dual_expr);
            let mut probe = self.dual_expr.clone();
            assert_eq!(probe.close_scope(supplied_mark), None);
            assert_eq!(snapshot_expr_arena(&probe), before_expr);
            assert_eq!(self.dual_expr.len(), total_expr);
            assert_eq!(self.dual_lvl.len().saturating_sub(1), total_lvl);
        }
        Ok(())
    }

    pub(crate) fn step_evict(&mut self, expected_ok: bool) -> Result<()> {
        assert!(expected_ok);
        let before_lvl_len = self.dual_lvl.len();
        let target_lvl = self.export_len.saturating_add(1);
        assert!(self.dual_lvl.rollback(target_lvl).is_some());
        assert_eq!(self.dual_lvl.len(), target_lvl);
        for evicted in target_lvl..before_lvl_len {
            assert_eq!(self.dual_lvl.get(LevelId(u32::try_from(evicted)?)), None);
        }
        if self.in_session {
            assert_eq!(snapshot_level_arena(&self.dual_lvl), self.export_lvl_snap);
        }
        if let Some(m) = self.expr_mark.take() {
            let before_expr_len = self.dual_expr.len();
            assert!(self.dual_expr.close_scope(m).is_some());
            assert_eq!(self.dual_expr.len(), self.export_len);
            for evicted in self.export_len..before_expr_len {
                assert_eq!(self.dual_expr.get(ExprId(u32::try_from(evicted)?)), None);
            }
            assert_eq!(snapshot_expr_arena(&self.dual_expr), self.export_expr_snap);
            self.expr_mark = Some(self.dual_expr.open_scope());
        } else {
            assert_eq!(self.dual_expr.len(), self.export_len);
        }
        self.session_ops.clear();
        Ok(())
    }
}

pub(crate) fn replay_arena_vector(tokens: &mut Tokens<'_>, expected_verdict: bool) -> Result<()> {
    assert!(expected_verdict);
    let export_cap = tokens.u32_val()?;
    let session_cap = tokens.u32_val()?;
    let final_exp = tokens.usize_val()?;
    let final_ses = tokens.usize_val()?;
    let op_count = tokens.usize_val()?;
    let mut outcomes = Vec::with_capacity(op_count);
    for _ in 0..op_count {
        outcomes.push(tokens.bool_flag()?);
    }
    let mut ops = Vec::with_capacity(op_count);
    for _ in 0..op_count {
        ops.push(tokens.arena_op()?);
    }
    let mut state = ArenaReplay::new(export_cap, session_cap);
    for (&op, &expected_ok) in ops.iter().zip(outcomes.iter()) {
        match op {
            ArenaOp::ExpBVar(_)
            | ArenaOp::ExpApp(_, _)
            | ArenaOp::ExpLam(_, _)
            | ArenaOp::ExpForall(_, _) => state.step_export(op, expected_ok),
            ArenaOp::SesBVar(_)
            | ArenaOp::SesApp(_, _)
            | ArenaOp::SesLam(_, _)
            | ArenaOp::SesForall(_, _) => state.step_session(op, expected_ok),
            ArenaOp::Rollback(mark) => state.step_rollback(mark, expected_ok)?,
            ArenaOp::Evict => state.step_evict(expected_ok)?,
        }
    }
    assert_eq!(state.export_len, final_exp);
    assert_eq!(state.dual_expr.len(), final_exp.saturating_add(final_ses));
    assert_eq!(
        state.dual_lvl.len().saturating_sub(1),
        final_exp.saturating_add(final_ses)
    );
    Ok(())
}
