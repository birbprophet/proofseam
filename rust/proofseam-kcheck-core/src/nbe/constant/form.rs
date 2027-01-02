use super::super::source::Source;
use super::super::term::{Node, Term, TermId};
use super::super::value::FLAT_APP_LIMIT;
use crate::level::NameId;

const HEADLESS: NameId = NameId(u32::MAX);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct Form {
    pub(in super::super) body: TermId,
    pub(in super::super) head: NameId,
    pub(in super::super) binders: u16,
    pub(in super::super) spine: u16,
}

impl Form {
    pub(in super::super) const fn plain(body: TermId) -> Self {
        Self {
            body,
            head: HEADLESS,
            binders: 0,
            spine: 0,
        }
    }

    pub(in super::super) fn of(source: &Source, value: TermId) -> Self {
        let node = |at: TermId| source.base().get(at.0).map(Term::node);
        let mut form = Self::plain(value);
        while let Some(Node::Lam(_, inner, _)) = node(form.body) {
            let Some(binders) = form.binders.checked_add(1) else {
                return Self::plain(value);
            };
            (form.body, form.binders) = (inner, binders);
        }
        let (mut head, mut spine) = (form.body, 0_u16);
        while let Some(Node::App(f, _, _)) = node(head) {
            if usize::from(spine) >= FLAT_APP_LIMIT {
                return form;
            }
            (head, spine) = (f, spine.wrapping_add(1));
        }
        form.spine = spine;
        if let Some(Node::Const { name, .. }) = node(head) {
            form.head = name;
        }
        form
    }

    pub(in super::super) fn walked(self, term: TermId) -> bool {
        self.spine != 0 && self.body == term
    }
}
