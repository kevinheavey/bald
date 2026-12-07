//! Deferred LLD bracket diagnostics. GNU group depth and lazy-input handling
//! are tracked independently because they also affect which inputs are loaded.

#[derive(Clone, Copy)]
pub enum Bracket {
    StartGroup,
    EndGroup,
    StartLib,
    EndLib,
}

#[derive(Default, Clone, Copy)]
enum State {
    #[default]
    Outside,
    Group,
    LibraryGroup,
    // --end-group can close the group started by --start-lib. Only --end-lib
    // clears the library flag. The parser checks GNU group depth separately.
    Library,
    Failed(Error),
}

#[derive(Clone, Copy)]
enum Error {
    NestedGroup,
    StrayEndGroup,
    NestedLib,
    LibInGroup,
    StrayEndLib,
}

#[derive(Default)]
pub struct LldBrackets(State);

impl LldBrackets {
    pub fn advance(&mut self, event: Bracket) {
        use Bracket::{EndGroup, EndLib, StartGroup, StartLib};
        use State::{Failed, Group, Library, LibraryGroup, Outside};
        self.0 = match (self.0, event) {
            (Outside, StartGroup) => Group,
            (Outside, StartLib) | (Library, StartGroup) => LibraryGroup,
            (Group | LibraryGroup, StartGroup) => Failed(Error::NestedGroup),
            (Outside | Library, EndGroup) => Failed(Error::StrayEndGroup),
            (Group, EndGroup) | (Library | LibraryGroup, EndLib) => Outside,
            (LibraryGroup, EndGroup) => Library,
            (Library | LibraryGroup, StartLib) => Failed(Error::NestedLib),
            (Group, StartLib) => Failed(Error::LibInGroup),
            (Outside | Group, EndLib) => Failed(Error::StrayEndLib),
            (Failed(_), _) => return,
        };
    }

    pub fn error(&self) -> Option<&'static str> {
        let State::Failed(error) = self.0 else { return None };
        Some(match error {
            Error::NestedGroup => "nested --start-group",
            Error::StrayEndGroup => "stray --end-group",
            Error::NestedLib => "nested --start-lib",
            Error::LibInGroup => "may not nest --start-lib in --start-group",
            Error::StrayEndLib => "stray --end-lib",
        })
    }
}
