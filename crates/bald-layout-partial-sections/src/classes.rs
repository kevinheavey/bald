//! Output sections of one name in links where many names have several classes.
use bald_gnu_section_policy::array_type;
use bald_layout_default_names::named_by_default_script;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_types::OutSecs;
use bald_layout_section_init::{compatible, default_statement, same_class};
use rustc_hash::FxHashMap;

/// Finds the later sections of a name, which [`OutSecs::by_name`] does not
/// hold: that search goes over all sections, for each input of such a class.
/// Nothing is indexed before a link has one, and enough sections.
#[derive(Default)]
pub struct Repeated {
    /// A name got a second section because its classes differ.
    met: bool,
    /// So many sections are in `ids`.
    indexed: usize,
    ids: FxHashMap<Box<[u8]>, Vec<OutputSectionId>>,
}

impl Repeated {
    /// Fewer sections are searched in turn.
    const MANY: usize = 256;

    /// One that searches all sections in turn, for a caller that keeps none.
    pub fn unindexed() -> Self {
        Self { indexed: usize::MAX, ..Self::default() }
    }

    /// The first section of this name that `wanted` is true of.
    pub fn first(
        &mut self,
        outputs: &OutSecs,
        name: &[u8],
        wanted: impl Fn(&OutputSection) -> bool,
    ) -> Option<OutputSectionId> {
        if outputs.secs.len() < Self::MANY || self.indexed == usize::MAX {
            let first = outputs.secs.iter().position(|section| section.name.as_ref() == name && wanted(section));
            return first.map(OutputSectionId::from_usize_unchecked);
        }
        for (index, section) in outputs.secs.iter().enumerate().skip(self.indexed) {
            self.ids.entry(section.name.clone()).or_default().push(OutputSectionId::from_usize_unchecked(index));
        }
        self.indexed = outputs.secs.len();
        self.ids.get(name)?.iter().copied().find(|&id| wanted(&outputs.secs[id]))
    }

    /// What `usual` gives, which is [`OutSecs::get_default_sec`], or
    /// [`OutSecs::get_sec`] unless `default`, for these arguments.
    #[inline]
    pub fn section(
        &mut self,
        outputs: &mut OutSecs,
        (name, flags, sh_type): (&[u8], u64, u32),
        default: bool,
        usual: impl FnOnce(&mut OutSecs) -> OutputSectionId,
    ) -> OutputSectionId {
        if self.met
            && let Some(id) = self.repeated(outputs, (name, flags, sh_type), default)
        {
            return id;
        }
        let before = (outputs.secs.len(), outputs.by_name.len());
        let id = usual(outputs);
        self.met |= outputs.secs.len() != before.0 && outputs.by_name.len() == before.1;
        id
    }

    /// The section of a class that differs from the one that has the name.
    #[cold]
    fn repeated(
        &mut self,
        outputs: &mut OutSecs,
        (name, flags, sh_type): (&[u8], u64, u32),
        default: bool,
    ) -> Option<OutputSectionId> {
        // An INSERT script's sections are all as `default`, and may stand beside
        // those of the default script.
        let inserted = outputs.append_descriptions;
        if outputs.secs.len() < Self::MANY || inserted && named_by_default_script(name) {
            return None;
        }
        let first = &outputs.secs[*outputs.by_name.get(name)?];
        let sh_type = array_type(name, sh_type);
        if first.script_index().is_some()
            || compatible(first.flags, first.sh_type, flags, sh_type)
            || (default || inserted) && default_statement(name)
        {
            return None;
        }
        let same = |section: &OutputSection| {
            same_class(section.flags, section.sh_type, flags, sh_type, false) && section.script_index().is_none()
        };
        Some(self.first(outputs, name, same).unwrap_or_else(|| outputs.add_unique(name, flags, sh_type)))
    }
}
