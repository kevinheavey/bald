impl FilePattern {
    #[inline]
    pub fn is_any(&self) -> bool {
        match self {
            Self::Scoped(scoped) => scoped.0.is_any(),
            Self::Registered(_) => false,
            Self::Name(_) | Self::Lld(_) | Self::Archive(_) => {
                matches!(self, Self::Name(Pattern::Any))
            }
        }
    }

    #[inline]
    pub fn matches(&self, file: Source<'_>) -> bool {
        self.matches_for::<false>(file)
    }
    #[inline]
    pub fn matches_exclusion(&self, file: Source<'_>) -> bool {
        self.matches_for::<true>(file)
    }
    #[inline]
    fn matches_for<const EXCLUDE: bool>(&self, file: Source<'_>) -> bool {
        if self.is_any() {
            return true;
        }
        if let Self::Scoped(scoped) = self {
            return scoped.0.matches_for::<EXCLUDE>(file);
        }
        if let Self::Registered(registered) = self {
            return registered.1.binary_search(&file.buffer_key()).is_ok();
        }
        if let Self::Lld(pattern) = self {
            return pattern.matches(file);
        }
        file.with_gnu_selector_parts(|archive, member| match self {
            Self::Name(pattern) => {
                ((member.is_none() || EXCLUDE || !pattern.is_wildcard()) && matches_name(pattern, archive))
                    || member.is_some_and(|member| matches_name(pattern, member))
            }
            Self::Lld(_) | Self::Scoped(_) | Self::Registered(_) => unreachable!(),
            // GNU: an empty member half takes every member, and an empty
            // archive half (`:file`) a file in no archive.
            Self::Archive(patterns) => match member {
                Some(member) => {
                    !is_empty(&patterns.0)
                        && matches_name(&patterns.0, archive)
                        && (is_empty(&patterns.1) || matches_name(&patterns.1, member))
                }
                None => is_empty(&patterns.0) && (is_empty(&patterns.1) || matches_name(&patterns.1, archive)),
            },
        })
    }
}

fn is_empty(pattern: &Pattern) -> bool {
    pattern.exact_name() == Some(b"".as_slice())
}

#[inline]
fn matches_name(pattern: &Pattern, name: &[u8]) -> bool {
    pattern.matches(name)
}

impl ScopedExclusions {
    pub fn section_matches(&self, index: usize, file: Source<'_>) -> bool {
        self.sections
            .iter()
            .find(|(at, _)| *at == index)
            .is_none_or(|(_, patterns)| !patterns.iter().any(|p| p.matches_exclusion(file)))
    }
}
