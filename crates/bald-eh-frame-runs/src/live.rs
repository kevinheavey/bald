//! Which FDEs describe code that the link keeps.

/// What an input file and the layout say about the symbol of an FDE's code address.
pub trait Targets {
    /// Whether the link drops the section that defines this local symbol of the file. `None` if no section does.
    fn own(&self, symbol: u32) -> Option<bool>;
    /// The same for a global symbol.
    fn global(&self, symbol: u32) -> Option<bool>;
    fn absolute(&self, symbol: u32) -> bool;
}

/// Whether the FDE for code at `symbol` stays. Partial links leave symbol zero in place of discarded
/// copies, also in real PC-relative relocation types on RISC-V and LoongArch. LLD keeps no FDE for code
/// outside of all sections.
#[inline(always)]
pub fn keeps<T: Targets>(targets: &T, symbol: u32, first_global: usize, lld: bool) -> bool {
    if (symbol as usize) < first_global {
        match targets.own(symbol) {
            Some(dropped) => !dropped,
            None => !lld && symbol != 0,
        }
    } else if symbol == 0 || lld && targets.absolute(symbol) {
        false
    } else {
        match targets.global(symbol) {
            Some(dropped) => !dropped,
            None => !lld,
        }
    }
}

/// The answer for the last symbol. Neighbouring FDEs often share theirs.
#[derive(Default)]
pub struct Last(Option<(u32, bool)>);

impl Last {
    /// [`keeps`], for one file.
    #[inline(always)]
    pub fn keeps<T: Targets>(&mut self, targets: &T, symbol: u32, first_global: usize, lld: bool) -> bool {
        if let Some((last, keep)) = self.0
            && last == symbol
        {
            return keep;
        }
        let keep = keeps(targets, symbol, first_global, lld);
        self.0 = Some((symbol, keep));
        keep
    }
}
