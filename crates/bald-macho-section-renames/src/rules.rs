impl Routing<'_> {
    #[inline]
    pub fn active(&self) -> bool {
        !self.sections.is_empty() || !self.segments.is_empty()
    }

    /// Classify ordinary inputs before merging, without explicit-rename lookups.
    pub fn unrouted<'b>(&self, segment: &'b str, section: &'b str) -> (&'b str, &'b str) {
        if segment == "__DATA" && const_data(self.header.data_const, self.header.data_const_default, segment, section) {
            ("__DATA_CONST", section)
        } else {
            (segment, section)
        }
    }

    /// The segment `-rename_segment` sends `segment` to.
    pub fn segment<'b>(&'b self, segment: &'b str) -> &'b str {
        self.segments.get(segment).copied().unwrap_or(segment)
    }

    /// A section rename overrides automatic classification; segment renames
    /// see the resulting name, including __DATA_CONST.
    pub fn input<'b>(&'b self, segment: &'b str, section: &'b str) -> (&'b str, &'b str) {
        let (segment, section) = match self.sections.get(&(segment, section)) {
            Some(&names) => names,
            None if const_data(self.header.data_const, self.header.data_const_default, segment, section) => {
                ("__DATA_CONST", section)
            }
            None => (segment, section),
        };
        (self.segments.get(segment).copied().unwrap_or(segment), section)
    }
}
