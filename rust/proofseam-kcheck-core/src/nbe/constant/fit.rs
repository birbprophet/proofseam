use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Val};
use super::TelHost;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::nbe) struct Place {
    pub(in crate::nbe) term: TermId,
    pub(in crate::nbe) actual: Val,
    pub(in crate::nbe) past: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::nbe) enum Fit {
    Yes,
    No,
    Rest(Place),
}

impl Fit {
    #[inline]
    const fn of(same: bool) -> Self {
        if same { Self::Yes } else { Self::No }
    }
}

#[inline(never)]
pub(in crate::nbe) fn fits_ready<'a, H: TelHost<'a>>(
    host: &H,
    term: TermId,
    scope: &Scope,
    actual: Val,
) -> Fit {
    let heap = host.tel_heap();
    let (terms, root) = (heap.terms.base(), scope.root());
    let mut at = Place {
        term,
        actual,
        past: 0,
    };
    let Some(mut info) = terms.get(index(term.0)).filter(|_| heap.current(scope)) else {
        return Fit::Rest(at);
    };
    let own = heap.args(actual);
    if !own.is_empty() {
        while let Node::App(f, x, _) = info.node()
            && !info.closed()
        {
            let Some(&arg) = own.get(at.past) else {
                return Fit::No;
            };
            let (Some(operand), Some(next)) = (terms.get(index(x.0)), terms.get(index(f.0))) else {
                return Fit::Rest(at);
            };
            let Node::BVar(idx) = operand.node() else {
                return Fit::Rest(at);
            };
            let known = heap.read(scope, idx);
            if known != arg || known == Val::NONE {
                return Fit::No;
            }
            (at.term, at.past, info) = (f, at.past.wrapping_add(1), next);
        }
        if at.past == own.len() {
            (at.actual, at.past) = (heap.head(actual), 0);
        }
    }
    let known = match info.node() {
        Node::BVar(idx) => heap.read(scope, idx),
        _ if info.closed() && (root == 0 || info.params() == 0) => host.tel_fixed_get(at.term),
        _ => Val::NONE,
    };
    if known != Val::NONE {
        return if at.past == 0 {
            Fit::of(known == at.actual)
        } else {
            Fit::Rest(at)
        };
    }
    match (info.node(), heap.cell(at.actual)) {
        (Node::Const { name, .. }, Cell::Const { name: other, .. }) if name != other => Fit::No,
        (Node::Const { .. }, Cell::Const { .. }) | (Node::Sort(_), Cell::Sort(_)) => {
            let known = host.tel_rooted_get(at.term, root);
            if known == Val::NONE {
                return Fit::Rest(at);
            }
            Fit::of(known == at.actual)
        }
        (Node::Const { .. } | Node::Sort(_), _) => Fit::No,
        _ => Fit::Rest(at),
    }
}
