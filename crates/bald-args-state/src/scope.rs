//! Options that change how the operands after them are taken.
use crate::{InputState, SavedInputState};
use bald_args_brackets::Bracket;

#[derive(Clone, Copy)]
pub enum ScopeOption {
    Push,
    Pop,
    AsNeeded(bool),
    WholeArchive(bool),
    Bracket(Bracket),
}

impl ScopeOption {
    /// The option that a word names, in the spelling left by the driver.
    pub fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "--as-needed" => Self::AsNeeded(true),
            "--no-as-needed" => Self::AsNeeded(false),
            "--whole-archive" => Self::WholeArchive(true),
            "--no-whole-archive" => Self::WholeArchive(false),
            "--push-state" => Self::Push,
            "--pop-state" => Self::Pop,
            "--start-group" | "-(" => Self::Bracket(Bracket::StartGroup),
            "--end-group" | "-)" => Self::Bracket(Bracket::EndGroup),
            "--start-lib" => Self::Bracket(Bracket::StartLib),
            "--end-lib" => Self::Bracket(Bracket::EndLib),
            _ => return None,
        })
    }
}

impl InputState<'_> {
    pub fn change_scope(&mut self, stack: &mut Vec<SavedInputState>, option: ScopeOption) -> Result<(), &'static str> {
        match option {
            ScopeOption::Push => self.push_state(stack),
            ScopeOption::Pop => {
                if !self.pop_state(stack) {
                    return Err("--pop-state has no matching --push-state");
                }
            }
            ScopeOption::AsNeeded(on) => self.as_needed = on,
            ScopeOption::WholeArchive(on) => self.whole_archive = on,
            ScopeOption::Bracket(bracket) => return self.groups.advance(bracket),
        }
        Ok(())
    }
}
