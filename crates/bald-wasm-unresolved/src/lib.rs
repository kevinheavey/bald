//! WebAssembly policy for live undefined symbols.
#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Action {
    #[default]
    Error,
    Warn,
    Ignore,
    ImportDynamic,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Policy {
    pub action: Action,
    /// Import undefined functions, independently of the reporting action.
    pub import_undefined: bool,
}

#[derive(Clone, Copy)]
pub enum Flag<'a> {
    Symbols(&'a str),
    Warn,
    Error,
    AllowUndefined,
    ImportUndefined,
}

#[derive(Clone, Copy, Default)]
pub struct Requests<'a> {
    symbols: Option<&'a str>,
    warn: bool,
    allow: bool,
    import: bool,
}

impl<'a> Requests<'a> {
    #[inline]
    pub fn apply(&mut self, flag: Flag<'a>) {
        match flag {
            Flag::Symbols(value) => self.symbols = Some(value),
            Flag::Warn => self.warn = true,
            Flag::Error => self.warn = false,
            Flag::AllowUndefined => self.allow = true,
            Flag::ImportUndefined => self.import = true,
        }
    }

    /// LLVM validates the final operand even if --allow-undefined overrides its action.
    #[inline]
    pub fn resolve(self) -> Result<Policy, &'a str> {
        let action = match self.symbols {
            None | Some("report-all") => {
                if self.warn {
                    Action::Warn
                } else {
                    Action::Error
                }
            }
            Some("ignore-all") => Action::Ignore,
            Some("import-dynamic") => Action::ImportDynamic,
            Some(value) => return Err(value),
        };
        Ok(Policy {
            action: if self.allow { Action::Ignore } else { action },
            import_undefined: self.import || self.allow,
        })
    }
}

#[cfg(kani)]
mod proofs;
