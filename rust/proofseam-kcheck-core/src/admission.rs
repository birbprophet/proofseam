use crate::env::Declaration;
use crate::error::KernelError;

pub trait DeclarationAdmission {
    fn admit(&mut self, decl: &Declaration) -> Result<(), KernelError>;
}
