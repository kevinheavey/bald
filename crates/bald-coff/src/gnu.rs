impl<'a> super::CoffObject<'a> {
    /// Whether any remaining directive lacks GNU support.
    pub fn has_non_gnu_directives(&self) -> bool {
        *self.non_gnu.get_or_init(|| self.notes.directives.iter().any(|source| !source.gnu_supported()))
    }
    /// Retain only directives with GNU PE semantics. Raw bytes remain for the DEF parser and
    /// diagnostics; synthetic command-line objects bypass this input-only policy in the driver.
    pub fn retain_gnu_directives(&mut self) {
        if bald_coff_types::SyntheticObject::from_options(&self.name) {
            return;
        }
        self.notes.directives.retain(super::Directive::gnu_supported);
        self.non_gnu = bald_par::Once::from(false);
        self.notes.directive_start = 0;
        self.directive_kinds = super::DirectiveKinds::of(self.notes.directives.iter().map(|d| d.name()));
    }
}
