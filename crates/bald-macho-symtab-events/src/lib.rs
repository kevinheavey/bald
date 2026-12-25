use bald_macho_names::NameId;
use bald_macho_types::Nlist64;

pub enum Name<'data> {
    Bytes(&'data [u8]),
    Owned(Vec<u8>),
    Named(NameId),
    /// The number `bald-macho-strtab` gave a name of one of the first two kinds.
    Text(u32),
}

pub enum Event<'data> {
    Symbol { name: Name<'data>, n_type: u8, n_sect: u8, n_desc: u16, n_value: u64 },
    Intern(Name<'data>),
    Defined(&'data [u8], Nlist64),
}

pub fn symbol<'data>(name: Name<'data>, n_type: u8, n_sect: u8, n_value: u64) -> Event<'data> {
    Event::Symbol { name, n_type, n_sect, n_desc: 0, n_value }
}

/// STABS pairs a named N_FUN address with an empty-named N_FUN size.
/// Keep the decision across intervening records, until the next function.
#[derive(Default)]
pub struct FunctionStabs {
    omitted: bool,
}

impl FunctionStabs {
    #[inline(always)]
    pub fn forward<'a, E>(
        &mut self,
        symbol: &Nlist64,
        anonymous: bool,
        folded: impl FnOnce() -> bool,
        name: impl FnOnce() -> Name<'a>,
        translate: impl FnOnce() -> Result<Option<(u8, u64)>, E>,
    ) -> Result<Option<Event<'a>>, E> {
        if !anonymous {
            self.omitted = folded();
        }
        if self.omitted {
            return Ok(None);
        }
        let name = name();
        let (n_sect, n_value) = if anonymous {
            (symbol.n_sect, symbol.n_value)
        } else {
            let Some(pair) = translate()? else {
                // Intern the stripped name in input order, but omit both rows.
                self.omitted = true;
                return Ok(Some(Event::Intern(name)));
            };
            pair
        };
        Ok(Some(Event::Symbol { name, n_type: symbol.n_type, n_sect, n_desc: symbol.n_desc, n_value }))
    }
}
