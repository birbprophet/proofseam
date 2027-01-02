use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::constant::{Kind, Traits};
use super::super::decl::{check_params, check_scope};
use super::super::fail::{Fail, Reason, Res};
use super::super::state::Core;
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::Scope;
use super::super::words::Word;
use super::telescope::{
    BoundPrefix, call_telescope, case_telescope_with, exact, mentions_cached, open_declared_type,
    peel_prefix, telescope_term_with,
};
use super::{
    Call, Case, Family, Member, Shape, TypeDecl, count, declared, require, same_mutual_flags,
};
use crate::env::InductiveFlags;
use crate::level::NameId;

impl Family<'_> {
    pub(super) fn mentions(&mut self, core: &mut Core<'_>, term: TermId) -> Res<bool> {
        mentions_cached(core, term, &self.pending, &mut self.mentions_cache)
    }

    pub(super) fn free(&mut self, core: &mut Core<'_>, term: TermId) -> Res<()> {
        require(
            !self.mentions(core, term)?,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        )
    }

    pub(super) fn split(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
    ) -> Res<(TermId, Vec<TermId>)> {
        let (head, args) = core.unwind(term);
        let Node::Const { name, .. } = core.node(head) else {
            return Err(Fail::Inductive(Reason::ExpectedInductiveApplication).into());
        };
        let params = if self.pending.contains(&name) {
            self.params.len()
        } else if let Some(info) = core.inductive(name) {
            info.params
        } else {
            return Err(
                Fail::Inductive(Reason::NonPositiveOccurrenceUnderUnknownTypeFormer).into(),
            );
        };
        let (params, indices) = args
            .split_at_checked(params)
            .ok_or(Fail::Inductive(Reason::MissingParameters))?;
        for &arg in indices {
            self.free(core, arg)?;
        }
        Ok((core.apps(head, params)?, indices.to_vec()))
    }

    pub(super) fn cases(&mut self, core: &mut Core<'_>) -> Res<bool> {
        let roots = self.block.types.len();
        let mut at = 0;
        let mut recursive = false;
        let mut reflexive = false;
        while at < self.members.len() {
            let member = self.members.get(at).ok_or(Fail::Invalid)?;
            let (name, base) = (member.name, member.base);
            let ctors = match self.block.types.get(at) {
                Some(decl) => decl.ctors.clone(),
                None => core.inductive(name).ok_or(Fail::Invalid)?.ctors.clone(),
            };
            let mut cases = Vec::new();
            for ctor in ctors {
                let case = self.case(core, base, ctor)?;
                recursive |= !case.calls.is_empty();
                reflexive |= case.calls.iter().any(|call| !call.binders.is_empty());
                cases.push(case);
            }
            self.members.get_mut(at).ok_or(Fail::Invalid)?.cases = cases;
            at = at.saturating_add(1);
        }
        let nested = self.block.types.first().ok_or(Fail::Invalid)?.nested;
        require(
            count(self.members.len().saturating_sub(roots))? == nested,
            Reason::NestedFamilyCountMismatch,
        )?;
        for decl in &self.block.types {
            let (agrees, reason) = if decl.flags == InductiveFlags::V310 {
                (decl.reflexive == reflexive, Reason::IncorrectRecursionFlags)
            } else {
                (true, Reason::IncorrectRecursiveFlag)
            };
            require(decl.recursive == recursive && agrees, reason)?;
        }
        Ok(recursive)
    }

    pub(super) fn case(&mut self, core: &mut Core<'_>, base: TermId, ctor: NameId) -> Res<Case> {
        let (head, params) = core.unwind(base);
        let Node::Const { levels, .. } = core.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let Some(Kind::Constructor(shape)) = core.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid.into());
        };
        let head = core.con(ctor, &levels)?;
        let Node::Const {
            levels: levels_id, ..
        } = core.node(head)
        else {
            return Err(Fail::Invalid.into());
        };
        let applied = core.apps(head, &params)?;
        let (ctor_ty, root) = open_declared_type(core, ctor, levels_id)?;
        let (fields, target) = case_telescope_with(
            core,
            ctor_ty,
            root,
            &params,
            count(shape.fields)?,
            Some(&mut self.closed_cache),
        )?;
        let (target, result) = self.split(core, target)?;
        require(
            target == base,
            Reason::WrongConstructorResultOrNonuniformParameters,
        )?;
        let mut case = Case {
            name: ctor,
            sorts: Vec::new(),
            mentions: false,
            result,
            value: core.apps(applied, &fields)?,
            calls: Vec::new(),
            singleton: true,
            fields,
        };
        for at in 0..case.fields.len() {
            let field = *case.fields.get(at).ok_or(Fail::Invalid)?;
            let domain = core.var_type(field)?;
            self.discover(core, domain)?;
            let sort = core.sort_term(domain)?;
            case.singleton &= core.level_zero(sort)? || case.result.contains(&field);
            case.sorts.push(sort);
            if self.mentions(core, domain)? {
                case.mentions = true;
                let call = self.call(core, field, domain)?;
                case.calls.push(call);
            }
        }
        Ok(case)
    }

    pub(super) fn call(&mut self, core: &mut Core<'_>, field: TermId, domain: TermId) -> Res<Call> {
        let (binders, ty) = call_telescope(core, domain, &self.pending, &mut self.mentions_cache)?;
        let (base, mut args) = self.split(core, ty)?;
        let target = match self.members.iter().position(|m| m.base == base) {
            Some(at) => at,
            None => self.nested(core, base)?,
        };
        require(
            self.members.get(target).ok_or(Fail::Invalid)?.indices.len() == args.len(),
            Reason::RecursiveIndexCountMismatch,
        )?;
        args.push(core.apps(field, &binders)?);
        Ok(Call {
            target,
            binders,
            args,
        })
    }

    pub(super) fn discover(&mut self, core: &mut Core<'_>, root: TermId) -> Res<()> {
        let mut todo = Vec::from([root]);
        let mut seen = BTreeSet::new();
        while let Some(term) = todo.pop() {
            if !seen.insert(term) {
                continue;
            }
            if !self.mentions(core, term)? {
                continue;
            }
            core.tick()?;
            match core.node(term) {
                Node::App(..) => {
                    let (head, args) = core.unwind(term);
                    if let Node::Const { name, .. } = core.node(head)
                        && let Some(params) = core.inductive(name).map(|i| i.params)
                        && let Some(params) = args.get(..params)
                    {
                        let mut found = false;
                        for &param in params {
                            if self.mentions(core, param)? {
                                found = true;
                                break;
                            }
                        }
                        if found {
                            let base = core.apps(head, params)?;
                            self.nested(core, base)?;
                            continue;
                        }
                    }
                    todo.extend(args.iter().rev());
                    todo.push(head);
                }
                Node::Lam(ty, body, _) | Node::Pi(ty, body, _) => todo.extend([body, ty]),
                Node::Let(ty, value, body) => todo.extend([body, value, ty]),
                Node::Proj { value, .. } => todo.push(value),
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn nested(&mut self, core: &mut Core<'_>, base: TermId) -> Res<usize> {
        let (head, params) = core.unwind(base);
        let Node::Const { name, levels } = core.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let info = core
            .inductive(name)
            .ok_or(Fail::Inductive(Reason::NonuniformRecursiveApplication))?;
        require(
            info.params == params.len(),
            Reason::NestedFamilyParameterMismatch,
        )?;
        let mut target = None;
        for sibling in info.all.clone() {
            let info = core
                .inductive(sibling)
                .ok_or(Fail::Inductive(Reason::NestedMemberNotInductive))?;
            require(
                info.params == params.len(),
                Reason::NestedFamilyParameterMismatch,
            )?;
            let indices = count(info.indices)?;
            let head = core.con(sibling, &levels)?;
            let base = core.apps(head, &params)?;
            let at = match self.members.iter().position(|m| m.base == base) {
                Some(at) => at,
                None => self.add_nested(core, sibling, base, indices)?,
            };
            if sibling == name {
                target = Some(at);
            }
        }
        target.ok_or_else(|| Fail::Inductive(Reason::NestedMemberMissing).into())
    }

    pub(super) fn add_nested(
        &mut self,
        core: &mut Core<'_>,
        name: NameId,
        base: TermId,
        indices: u32,
    ) -> Res<usize> {
        let at = self.members.len();
        let extra = at.saturating_sub(self.block.types.len()).saturating_add(1);
        let nested = self.block.types.first().ok_or(Fail::Invalid)?.nested;
        require(
            count(extra)? <= nested && at < self.block.recs.len(),
            Reason::UnexpectedNestedInductive,
        )?;
        let closed = core.bound(&self.params, base, true)?;
        require(
            core.heap.terms.level(closed).is_empty(),
            Reason::NestedParameterCapturesALocalField,
        )?;
        let (head, params) = core.unwind(base);
        let Node::Const {
            levels: levels_id, ..
        } = core.node(head)
        else {
            return Err(Fail::Invalid.into());
        };
        core.check(base, &Scope::empty(), false)?;
        let (decl_ty, root) = open_declared_type(core, name, levels_id)?;
        let (indices, sort) = telescope_term_with(
            core,
            decl_ty,
            root,
            &params,
            indices,
            Some(&mut self.closed_cache),
        )?;
        for &var in &indices {
            let domain = core.var_type(var)?;
            self.free(core, domain)?;
        }
        let Node::Sort(level) = core.node(sort) else {
            return Err(Fail::Invalid.into());
        };
        require(
            core.levels_equal(level, self.level)?,
            Reason::NestedUniverseMismatch,
        )?;
        self.members.push(Member {
            name,
            base,
            indices,
            cases: Vec::new(),
        });
        Ok(at)
    }

    pub(super) const fn singleton(&self) -> bool {
        match self.members.as_slice() {
            [member] => match member.cases.as_slice() {
                [] => true,
                [case] => case.singleton,
                _ => false,
            },
            _ => false,
        }
    }

    pub(super) fn predicative(&self, core: &mut Core<'_>) -> Res<bool> {
        for case in self.members.iter().flat_map(|m| &m.cases) {
            for &sort in &case.sorts {
                if !core.level_leq(sort, self.level)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    pub(super) fn format(&self, core: &Core<'_>, first: &TypeDecl) -> Res<bool> {
        let v320 = first.flags != InductiveFlags::V310;
        require(v320 == core.v320, Reason::IncorrectFamilyFlagFormat)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let own = core.inductive(member.name).ok_or(Fail::Invalid)?;
            require(own.v320 == v320, Reason::NestedMemberFlagFormat)?;
        }
        Ok(v320)
    }

    pub(super) fn shape(&self, core: &mut Core<'_>, recursive: bool) -> Res<Shape> {
        let first = self.block.types.first().ok_or(Fail::Invalid)?;
        let v320 = self.format(core, first)?;
        let zero = core.level_zero(self.level)?;
        let nonzero = core.levels.is_nonzero(self.level);
        let predicative = self.predicative(core)?;
        require(
            predicative || zero,
            Reason::FieldUniverseExceedsInductiveUniverse,
        )?;
        let single = self.members.len() == 1;
        let member = self.members.first().ok_or(Fail::Invalid)?;
        let empty = matches!(member.cases.as_slice(), [case] if case.fields.is_empty());
        if !v320 {
            require(
                nonzero || zero || self.singleton(),
                Reason::UniverseMaySpecializeToProp,
            )?;
            require(
                self.block
                    .types
                    .iter()
                    .all(|t| t.flags == InductiveFlags::V310),
                Reason::MixedInductiveFlagFormats,
            )?;
            return Ok(Shape {
                v320: false,
                traits: Traits(0)
                    .with(Traits::LARGE, nonzero || self.singleton())
                    .with(Traits::K, single && zero && empty)
                    .with(
                        Traits::ETA,
                        self.block.types.len() == 1
                            && member.cases.len() == 1
                            && member.indices.is_empty()
                            && !recursive
                            && predicative,
                    )
                    .with(Traits::IMPREDICATIVE, !predicative),
            });
        }
        let mut shared = None;
        for (at, decl) in self.block.types.iter().enumerate() {
            let InductiveFlags::V320 {
                is_impredicative: impredicative,
                is_k: k,
                has_projections: projections,
                has_eta: eta,
                has_large_elim: large,
            } = decl.flags
            else {
                return Err(Fail::Inductive(Reason::MixedInductiveFlagFormats).into());
            };
            let own = self.members.get(at).ok_or(Fail::Invalid)?;
            require(!impredicative || zero, Reason::IncorrectImpredicativityFlag)?;
            require(
                impredicative || predicative,
                Reason::FieldUniverseExceedsInductiveUniverse,
            )?;
            require(
                !projections || (own.cases.len() == 1 && own.indices.is_empty() && !impredicative),
                Reason::IncorrectProjectionsFlag,
            )?;
            require(
                !eta || (projections && !own.cases.iter().any(|c| c.mentions) && !recursive),
                Reason::IncorrectEtaFlag,
            )?;
            require(!k || (single && zero && empty), Reason::IncorrectKLikeFlag)?;
            require(
                !large
                    || nonzero
                    || (single && !impredicative && (own.cases.is_empty() || eta || k)),
                Reason::IncorrectLargeEliminationFlag,
            )?;
            let traits = declared(decl.flags);
            same_mutual_flags(*shared.get_or_insert(traits), traits)?;
        }
        let traits = shared.ok_or(Fail::Invalid)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let own = core.inductive(member.name).ok_or(Fail::Invalid)?.traits;
            require(!own.has(Traits::K), Reason::IncorrectNestedKLikeFlag)?;
            require(
                own.has(Traits::LARGE) || !traits.has(Traits::LARGE),
                Reason::IncorrectNestedLargeEliminationFlag,
            )?;
            require(
                !(traits.has(Traits::IMPREDICATIVE) && own.has(Traits::PROJECTIONS)),
                Reason::IncorrectNestedProjectionsFlag,
            )?;
            require(
                !own.has(Traits::IMPREDICATIVE) || traits.has(Traits::IMPREDICATIVE),
                Reason::IncorrectNestedImpredicativityFlag,
            )?;
        }
        Ok(Shape { v320: true, traits })
    }

    pub(super) fn primitive(&self, core: &mut Core<'_>) -> Res<Option<Word>> {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        for member in self.members.iter().take(self.block.types.len()) {
            let nat = core.is(member.name, Word::Nat);
            if !nat && !core.is(member.name, Word::Bool) {
                continue;
            }
            let plain = self.members.len() == 1
                && self.params.is_empty()
                && member.indices.is_empty()
                && self
                    .block
                    .types
                    .first()
                    .is_some_and(|t| t.header.params.is_empty())
                && core.levels_equal(self.level, one)?;
            require(plain, Reason::InvalidPrimitiveFamily)?;
            let [first, second] = member.cases.as_slice() else {
                return Err(Fail::Inductive(Reason::InvalidPrimitiveConstructors).into());
            };
            let shaped = if nat {
                core.is(first.name, Word::Zero)
                    && core.is(second.name, Word::Succ)
                    && matches!(second.fields.as_slice(), [n] if core.var_type(*n)? == member.base)
            } else {
                core.is(first.name, Word::False)
                    && core.is(second.name, Word::True)
                    && second.fields.is_empty()
            };
            require(
                first.fields.is_empty() && shaped,
                Reason::InvalidPrimitiveConstructors,
            )?;
            return Ok(Some(if nat { Word::Nat } else { Word::Bool }));
        }
        let [member] = self.members.as_slice() else {
            return Ok(None);
        };
        let [case] = member.cases.as_slice() else {
            return Ok(None);
        };
        if !core.level_zero(self.level)? {
            return Ok(None);
        }
        let types: Vec<TermId> = self
            .params
            .iter()
            .chain(&member.indices)
            .chain(&case.fields)
            .map(|&var| core.var_type(var))
            .collect::<Res<_>>()?;
        let params = &self.block.types.first().ok_or(Fail::Invalid)?.header.params;
        let sort = match params.as_slice() {
            [] => core.levels.zero(),
            [u] => core.levels.param(*u).ok_or(Fail::Nodes)?,
            _ => return Ok(None),
        };
        let universe = core.make(Node::Sort(sort))?;
        let counts = (
            params.len(),
            self.params.len(),
            member.indices.len(),
            case.fields.len(),
        );
        if core.is(member.name, Word::Eq) && counts == (1, 2, 1, 0) {
            let ([alpha, a], [first, second, third]) = (self.params.as_slice(), types.as_slice())
            else {
                return Ok(None);
            };
            let valid = *first == universe
                && second == alpha
                && third == alpha
                && core.is(case.name, Word::EqRefl)
                && case.result == [*a];
            return Ok(valid.then_some(Word::Eq));
        }
        if core.is(member.name, Word::Nonempty) && counts == (1, 1, 0, 1) {
            let valid = types == [universe, *self.params.first().ok_or(Fail::Invalid)?];
            return Ok(valid.then_some(Word::Nonempty));
        }
        if core.is(member.name, Word::Iff) && counts == (0, 2, 0, 2) {
            let ([a, b], [first, second, forward, backward]) =
                (self.params.as_slice(), types.as_slice())
            else {
                return Ok(None);
            };
            let left = core.var(*a)?;
            let left = core.bound(&[left], *b, false)?;
            let right = core.var(*b)?;
            let right = core.bound(&[right], *a, false)?;
            let valid = *first == universe
                && *second == universe
                && core.equal(*forward, left)?
                && core.equal(*backward, right)?;
            return Ok(valid.then_some(Word::Iff));
        }
        Ok(None)
    }

    pub(super) fn major_type(
        core: &mut Core<'_>,
        member: &Member,
        motive: Option<TermId>,
        sort: TermId,
    ) -> Res<TermId> {
        let ty = core.apps(member.base, &member.indices)?;
        let major = core.var(ty)?;
        let mut vars = member.indices.clone();
        vars.push(major);
        let body = match motive {
            Some(motive) => core.apps(motive, &vars)?,
            None => sort,
        };
        core.bound(&vars, body, false)
    }

    pub(super) fn recursors(&self, core: &mut Core<'_>, shape: Shape) -> Res<()> {
        let block = self.block;
        let first = block.types.first().ok_or(Fail::Invalid)?;
        let recs = block.recs.first();
        let universes = &recs
            .ok_or(Fail::Inductive(Reason::MissingRecursors))?
            .header
            .params;
        require(
            universes.get(usize::from(shape.large())..) == Some(first.header.params.as_slice()),
            Reason::ForbiddenLargeEliminationOrWrongEliminationLevel,
        )?;
        let mut levels = Vec::new();
        for &name in universes {
            levels.push(core.levels.param(name).ok_or(Fail::Nodes)?);
        }
        let elim = if shape.large() {
            *levels.first().ok_or(Fail::Invalid)?
        } else {
            core.levels.zero()
        };
        let sort = core.make(Node::Sort(elim))?;
        let mut motives = Vec::new();
        for member in &self.members {
            let ty = Self::major_type(core, member, None, sort)?;
            motives.push(core.var(ty)?);
        }
        let mut minors = Vec::new();
        for (member, &motive) in self.members.iter().zip(&motives) {
            for case in &member.cases {
                let mut vars = case.fields.clone();
                for call in &case.calls {
                    let ty = call.apply(core, &motives, false)?;
                    vars.push(core.var(ty)?);
                }
                let body = core.apps(motive, &case.result)?;
                let body = core.app(body, case.value)?;
                let ty = core.bound(&vars, body, false)?;
                minors.push(core.var(ty)?);
            }
        }
        let mut prefix = self.params.clone();
        prefix.extend(&motives);
        prefix.extend(&minors);
        let rec_names = self.rec_names(core)?;
        let mut functions = Vec::new();
        for &name in &rec_names {
            let head = core.con(name, &levels)?;
            functions.push(core.apps(head, &prefix)?);
        }
        require(
            block.recs.len() == self.members.len(),
            Reason::MissingOrExtraRecursor,
        )?;
        let bound_prefix = BoundPrefix::build(core, &prefix)?;
        let mut verified = alloc::vec![None; bound_prefix.domains().len()];
        let mut rest = minors.as_slice();
        for ((member, &motive), name) in self.members.iter().zip(&motives).zip(rec_names) {
            let decl = block
                .recs
                .iter()
                .find(|r| r.header.name == name)
                .ok_or(Fail::Inductive(Reason::IncorrectRecursorName))?;
            require(
                core.constant(name).is_none()
                    && decl.header.params == *universes
                    && decl.all == first.all
                    && decl.params == first.params
                    && index(decl.indices) == member.indices.len()
                    && index(decl.motives) == motives.len()
                    && index(decl.minors) == minors.len()
                    && decl.k == shape.traits.has(Traits::K),
                Reason::RecursorMetadataMismatch,
            )?;
            check_params(core, &decl.header)?;
            check_scope(core, &decl.header, decl.header.ty)?;
            let tail = Self::major_type(core, member, Some(motive), sort)?;
            Self::check_recursor_sig(core, decl.header.ty, &bound_prefix, &mut verified, tail)?;
            let (own, others) = rest
                .split_at_checked(member.cases.len())
                .ok_or(Fail::Invalid)?;
            rest = others;
            let ruled = if shape.ruled() { member.cases.len() } else { 0 };
            require(decl.rules.len() == ruled, Reason::RecursorMetadataMismatch)?;
            for ((rule, case), &minor) in decl.rules.iter().zip(&member.cases).zip(own) {
                check_scope(core, &decl.header, rule.rhs)?;
                case.check_rule(core, rule, minor, &bound_prefix, &mut verified, &functions)?;
            }
        }
        Ok(())
    }

    pub(super) fn check_recursor_sig(
        core: &mut Core<'_>,
        ty: TermId,
        prefix: &BoundPrefix,
        verified: &mut [Option<TermId>],
        tail: TermId,
    ) -> Res<()> {
        let expected_tail = prefix.bind(core, &[], tail, false)?;
        let raw_tail = peel_prefix(
            core,
            ty,
            prefix.domains(),
            verified,
            false,
            Reason::RecursorSignatureMismatch,
        )?;
        let own_tail = core.imported(raw_tail)?;
        exact(
            core,
            own_tail,
            expected_tail,
            Reason::RecursorSignatureMismatch,
        )
    }

    pub(super) fn rec_names(&self, core: &Core<'_>) -> Res<Vec<NameId>> {
        let names = core.names;
        let first = self.block.types.first().ok_or(Fail::Invalid)?.header.name;
        let first = names.get(first).ok_or(Fail::Invalid)?;
        let mut found = Vec::new();
        for (at, member) in self.members.iter().enumerate() {
            let text = if at < self.block.types.len() {
                let base = names.get(member.name).ok_or(Fail::Invalid)?;
                if base.is_empty() {
                    String::from("rec")
                } else {
                    format!("{base}.rec")
                }
            } else {
                let extra = at.saturating_sub(self.block.types.len()).saturating_add(1);
                if first.is_empty() {
                    format!("rec_{extra}")
                } else {
                    format!("{first}.rec_{extra}")
                }
            };
            found.push(names.lookup(&text).unwrap_or(NameId(u32::MAX)));
        }
        Ok(found)
    }
}
