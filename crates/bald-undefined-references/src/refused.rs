//! Relocations that the link refuses: each error with its place, then all of
//! them in one report.
use crate::{Locations, at_relocation, lines::LineCache, lld_references};
use anyhow::Error;
use bald_args_diagnostics::Diagnostics;
use bald_input_types::ObjectFile;

/// The section and offset of a relocation.
pub type Place = (usize, u64);

/// Errors of one object, with the relocations that they are about.
#[derive(Debug, Default)]
pub struct Refused(Vec<(Option<Place>, Error)>);

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (index, (_, error)) in self.0.iter().enumerate() {
            write!(f, "{}{error:#}", if index == 0 { "" } else { "\n" })?;
        }
        Ok(())
    }
}

impl std::error::Error for Refused {}

impl Refused {
    /// `error` about the relocation at `place`, which its text then gives
    /// after the object. [`Reporter`] adds the source line and function.
    #[cold]
    #[inline(never)]
    pub fn at(object: &ObjectFile<'_>, (section, offset): Place, error: Error) -> Error {
        Self(vec![(Some((section, offset)), at_relocation(object, section, offset, error))]).into()
    }

    /// The errors of one object in `errors`, if any, as one error.
    pub fn join(errors: Vec<Error>) -> Option<Error> {
        let all: Vec<_> = errors.into_iter().flat_map(|error| Self::of(error).0).collect();
        (!all.is_empty()).then(|| Self(all).into())
    }

    /// The errors that `error` stands for.
    pub fn of(error: Error) -> Self {
        error.downcast::<Self>().unwrap_or_else(|error| Self(vec![(None, error)]))
    }

    /// The first error only.
    pub fn first(mut self) -> Self {
        self.0.truncate(1);
        self
    }

    /// Whether the first error has a place.
    pub fn placed(&self) -> bool {
        self.0.first().is_some_and(|(place, _)| place.is_some())
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// The errors met so far by a loop that goes on after each, to find them all.
#[derive(Default)]
pub struct Collector(Vec<Error>);

impl Collector {
    /// Note the error of the relocation at `place`.
    #[cold]
    #[inline(never)]
    pub fn refuse(&mut self, object: &ObjectFile<'_>, place: Place, error: Error) {
        self.push(Refused::at(object, place, error));
    }

    #[cold]
    #[inline(never)]
    pub fn push(&mut self, error: Error) {
        self.0.push(error);
    }

    #[inline]
    pub fn finish(self) -> anyhow::Result<()> {
        Refused::join(self.0).map_or(Ok(()), Err)
    }
}

/// How the personality writes these errors.
#[derive(Clone, Copy)]
pub struct Reporter<'a> {
    pub diagnostics: &'a Diagnostics,
    pub lld: bool,
    /// Demangle the names that the errors quote. Both linkers do it for a
    /// field that is out of range; ld.bfd and gold print other names as they are.
    pub demangle: bool,
}

/// The source lines of the object asked about last: the failures of an object
/// come one after another, and reading its line table for each would take
/// minutes for a large one with a section for each function.
#[derive(Default)]
pub struct Lines<'o, 'link>(Option<(&'o ObjectFile<'link>, LineCache)>);

impl<'o, 'link> Lines<'o, 'link> {
    fn of(&mut self, object: &'o ObjectFile<'link>, lld: bool) -> &LineCache {
        let known = self.0.take().filter(|(last, _)| std::ptr::eq(*last, object));
        &self.0.insert(known.unwrap_or_else(|| (object, LineCache::new(lld)))).1
    }
}

impl Reporter<'_> {
    fn symbol(&self, name: &[u8]) -> String {
        self.diagnostics.symbol(name).into_owned()
    }

    /// Each error of `refused` with its names, source line and function.
    pub fn describe<'o, 'link>(
        self,
        object: &'o ObjectFile<'link>,
        refused: &Refused,
        lines: &mut Lines<'o, 'link>,
    ) -> Vec<String> {
        let lines = lines.of(object, self.lld);
        refused.0.iter().map(|(place, error)| self.text(object, lines, *place, error)).collect()
    }

    fn text(self, object: &ObjectFile<'_>, lines: &LineCache, place: Option<Place>, error: &Error) -> String {
        let mut text = format!("{error:#}");
        if self.demangle {
            let quoted = |(index, part): (usize, &str)| match index % 2 {
                0 => part.to_owned(),
                _ => self.symbol(part.as_bytes()),
            };
            text = text.split('`').enumerate().map(quoted).collect::<Vec<_>>().join("`");
        }
        let Some((section, offset)) = place else { return text };
        let symbols = lines.symbols(&[object], 0);
        let known = symbols.source.is_some() || symbols.enclosing(section, offset).is_some();
        if known || lines.find(&[object], (0, section, offset)).is_some() {
            let mut site = Locations::default();
            site.push((0, section, offset), 1);
            text.push_str(&lld_references(&[object], (&site, lines), |name| self.symbol(name)));
        }
        text
    }

    /// The errors of each object as one, up to `--error-limit`.
    #[cold]
    pub fn report<'o, 'link: 'o>(
        self,
        refused: impl IntoIterator<Item = (&'o ObjectFile<'link>, Refused)>,
    ) -> Option<Error> {
        let limit = match self.diagnostics.error_limit() {
            0 => usize::MAX,
            limit => limit,
        };
        let (mut kind, mut texts, mut lines) = (None, Vec::new(), Lines::default());
        'all: for (object, refused) in refused {
            let lines = lines.of(object, self.lld);
            for (place, error) in &refused.0 {
                if texts.len() == limit {
                    texts.push("too many errors emitted, stopping now (use --error-limit=0 to see all errors)".into());
                    break 'all;
                }
                kind = kind.or_else(|| bald_error::category_in(error));
                texts.push(self.text(object, lines, *place, error));
            }
        }
        if texts.is_empty() {
            return None;
        }
        // Undefined symbols are listed in the same way.
        let text = texts.join(if self.lld { "\n\n" } else { "\n" });
        Some(match kind {
            Some(kind) => bald_error::message(kind, text).into(),
            None => Error::msg(text),
        })
    }
}
