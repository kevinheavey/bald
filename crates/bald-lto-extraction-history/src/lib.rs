//! Optional pre-codegen extraction provenance, retained through generated inputs.
pub mod reads;
use bald_input_origin::{Origin, Source};
use bald_input_types::{FileId, RawInput};
use bald_resolve_extract_types::{WhyExtract, WhyReferrer};

pub struct History<'link> {
    pub sources: Vec<Source<'link>>,
    pub live: Vec<bool>,
    pub why: Vec<WhyExtract<'link>>,
}
impl<'link> History<'link> {
    pub fn capture(
        storage: &'link bald_input_storage::LinkStorage,
        raw: &[RawInput<'link>],
        live: Vec<bool>,
        why: Vec<WhyExtract<'link>>,
    ) -> Self {
        let sources = raw
            .iter()
            .map(|unit| {
                let (name, origin) = match unit {
                    RawInput::Object(object) => (object.name, object.origin),
                    RawInput::Lto(unit) => {
                        (unit.name, Origin::default().with_archive_name_len(unit.archive_name_len).with_rank(unit.rank))
                    }
                    RawInput::Member(unit) => {
                        (unit.name, Origin::default().with_archive_name_len(unit.archive_name_len).with_rank(unit.rank))
                    }
                    RawInput::Dso(dso) => {
                        (storage.retain(dso.name.clone()).as_str(), Origin::default().with_rank(dso.rank))
                    }
                };
                origin.source(name)
            })
            .collect();
        Self { sources, live, why }
    }
    pub fn warn(&self, raw: &[RawInput<'link>], diagnostics: &bald_args_diagnostics::Diagnostics) {
        bald_elf_reports::warn_backward_references::<false>(diagnostics, &self.why, raw, &|index| {
            self.sources[index.index()]
        });
    }
    /// Combine actual post-codegen extractions with original IR/native selection.
    /// Generated paths carry no input ownership and therefore do not enter trace.
    pub fn merge<'a>(
        &'a self,
        sources: Vec<Source<'a>>,
        live: &[bool],
        why: &[WhyExtract<'a>],
        generated: std::ops::Range<usize>,
    ) -> History<'a> {
        let mut result = History {
            sources: self.sources.clone(),
            live: self.live.clone(),
            why: self.why.iter().map(copy).collect(),
        };
        let mut by_name: rustc_hash::FxHashMap<_, _> =
            result.sources.iter().enumerate().map(|(i, source)| (identity(*source), i)).collect();
        let mut mapping = Vec::with_capacity(sources.len());
        for (index, source) in sources.into_iter().enumerate() {
            if generated.contains(&index) {
                mapping.push(None);
                continue;
            }
            let slot = *by_name.entry(identity(source)).or_insert_with(|| {
                let slot = result.sources.len();
                result.sources.push(source);
                result.live.push(false);
                slot
            });
            result.live[slot] |= live[index];
            mapping.push(Some(slot));
        }
        let mut recorded: rustc_hash::FxHashSet<_> = result.why.iter().map(|w| w.member.index()).collect();
        for record in why {
            let Some(member) = mapping[record.member.index()] else {
                continue;
            };
            if !recorded.insert(member) {
                continue;
            }
            let referrer = match record.referrer {
                WhyReferrer::CommandLine => WhyReferrer::CommandLine,
                WhyReferrer::File(file) => mapping[file.index()]
                    .map_or(WhyReferrer::CommandLine, |file| WhyReferrer::File(FileId::from_usize_unchecked(file))),
            };
            result.why.push(WhyExtract {
                member: FileId::from_usize_unchecked(member),
                referrer,
                symbol: record.symbol,
            });
        }
        result
    }
}
fn copy<'link>(record: &WhyExtract<'link>) -> WhyExtract<'link> {
    WhyExtract { member: record.member, referrer: record.referrer, symbol: record.symbol }
}

// Archive names can repeat on one command line, and a single archive may even
// contain several members with the same basename. Their retained buffers are
// stable across materialization; ordinary filenames keep name-based merging.
type SourceIdentity<'a> = ((&'a str, Option<&'a str>), Option<(usize, usize)>);
fn identity(source: Source<'_>) -> SourceIdentity<'_> {
    (source.encoded_parts(), source.encoded_parts().1.map(|_| source.buffer_key()))
}

#[cfg(test)]
mod tests {
    use super::History;
    use bald_input_origin::Origin;

    #[test]
    fn post_codegen_extraction_does_not_mark_a_different_archive_occurrence_live() {
        let names = ["lib.a(member.o)".to_owned(), "lib.a(member.o)".to_owned()];
        let sources: Vec<_> =
            names.iter().map(|name| Origin::default().with_archive_name_len(5).source(name)).collect();
        let history = History { sources: sources.clone(), live: vec![false, false], why: Vec::new() };
        let merged = history.merge(sources, &[true, false], &[], 0..0);
        assert_eq!(merged.live, [true, false]);
    }
}

pub mod versions;
