use super::{Cell, Core, Fail, Kind, Look, NAMELESS, Proof, Res, Val, Word};

impl Look {
    #[inline]
    pub(super) const fn settled(&self) -> bool {
        matches!(
            self.kind,
            Kind::Definition { .. }
                | Kind::Theorem { .. }
                | Kind::Inductive(_)
                | Kind::Constructor(_)
                | Kind::Axiom
        )
    }

    #[inline]
    pub(super) const fn native(&self) -> bool {
        matches!(
            self.kind,
            Kind::Definition {
                native: Some(_),
                ..
            }
        )
    }
}

impl Core<'_> {
    pub(in super::super) fn look(&self, at: Val) -> Res<Look> {
        let mut look = Look {
            name: NAMELESS,
            levels: 0,
            kind: Kind::Opaque,
            proof: Proof::Maybe,
        };
        match self.heap.cell(self.heap.head(at)) {
            Cell::Const { name, levels } => {
                let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
                look.name = name;
                look.levels = levels;
                look.kind = constant.kind;
                look.proof = constant.proof;
            }
            Cell::Sort(_)
            | Cell::Pi { .. }
            | Cell::PiOf(_)
            | Cell::Nat(_)
            | Cell::Str(_)
            | Cell::Bytes(_) => look.proof = Proof::Never,
            Cell::Erased => look.proof = Proof::Always,
            _ => {}
        }
        Ok(look)
    }

    pub(super) fn is_word(&self, at: Val, word: Word) -> bool {
        matches!(self.heap.cell(at), Cell::Const { name, .. } if self.is(name, word))
    }

    pub(super) fn is_true(&self, at: Val) -> bool {
        self.certified(Word::Bool)
            && matches!(self.heap.cell(at), Cell::Const { name, levels: 0 } if self.is(name, Word::True))
    }

    pub(super) const fn rank(&self, look: &Look) -> Option<u64> {
        match look.kind {
            Kind::Definition { rank, .. } => Some(rank),
            Kind::Theorem { .. } if !self.v320 => Some(0),
            _ => None,
        }
    }

    pub(super) const fn compares_first(look: &Look) -> bool {
        matches!(look.kind, Kind::Definition { method, .. } if method != 0)
    }
}
