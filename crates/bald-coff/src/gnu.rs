impl<'a> super::CoffObject<'a> {
    /// The directives `retain_gnu_directives` set aside, in order.
    pub fn non_gnu_directives(&self) -> &[super::Directive<'a>] {
        &self.non_gnu_directives
    }
    /// Whether a directive GNU does not act on is among the directives (not
    /// those set aside). Remembered: directives only change by retaining.
    pub fn has_non_gnu_directives(&self) -> bool {
        *self.non_gnu.get_or_init(|| self.directives.iter().any(|source| !source.gnu_supported()))
    }
    /// Retain only directives with GNU PE semantics. Raw bytes remain for the DEF parser and
    /// diagnostics; synthetic command-line objects bypass this input-only policy in the driver.
    pub fn retain_gnu_directives(&mut self) {
        if bald_coff_types::SyntheticObject::from_options(&self.name) {
            return;
        }
        let (kept, set_aside) = std::mem::take(&mut self.directives).into_iter().partition(|d| d.gnu_supported());
        (self.directives, self.non_gnu_directives) = (kept, set_aside);
        self.non_gnu = std::sync::OnceLock::from(false);
        self.directive_start = 0;
        self.directive_options = super::DirectiveOption::mask_of(self.directives.iter().map(|d| d.name()));
    }
}
