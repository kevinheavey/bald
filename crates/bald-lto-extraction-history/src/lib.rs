//! Optional pre-codegen extraction provenance, retained through generated inputs.
pub mod reads;
use bald_input_origin::{Origin, Source};
use bald_input_types::{FileId, RawInput};
use bald_resolve_extract_types::{WhyExtract, WhyReferrer};
use reads::{OutputOrigins, ReadOrder};

pub struct History<'link> {
    pub sources: Vec<Source<'link>>,
    pub live: Vec<bool>,
    pub why: Vec<WhyExtract<'link>>,
    /// Pre-compaction report rows in the order of the retained inputs and
    /// pending fat members. Without compaction the read numbers are row IDs.
    reads: Option<Vec<FileId>>,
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
        Self { sources, live, why, reads: None }
    }
    pub fn warn(&self, raw: &[RawInput<'link>], diagnostics: &bald_args_diagnostics::Diagnostics) {
        bald_elf_reports::warn_backward_references::<false>(diagnostics, &self.why, raw, &|index| {
            self.sources[index.index()]
        });
    }
    pub fn start_compaction(&mut self) {
        self.reads = Some(Vec::with_capacity(self.sources.len()));
    }

    pub fn record_read(&mut self, input: usize) {
        self.reads.as_mut().unwrap().push(FileId::from_usize_unchecked(input));
    }

    /// Combine selections using the input occurrences carried through the
    /// plugin. Backend-added libraries receive fresh report rows.
    fn merge<'a>(
        self,
        origins: &OutputOrigins,
        live: &[bool],
        why: &[WhyExtract<'a>],
        name_of: impl Fn(FileId) -> Source<'a>,
    ) -> History<'a>
    where
        'link: 'a,
    {
        let History { mut sources, live: mut selected, why: mut reasons, reads } = self;
        let mut mapping = Vec::with_capacity(live.len());
        for (input, &is_live) in live.iter().enumerate() {
            if origins.is_generated(input) {
                mapping.push(None);
                continue;
            }
            let slot = if let Some(read) = origins.original_read(input) {
                reads.as_ref().map_or(FileId::from_usize_unchecked(read), |reads| reads[read])
            } else {
                let slot = FileId::from_usize_unchecked(sources.len());
                sources.push(name_of(FileId::from_usize_unchecked(input)));
                selected.push(false);
                slot
            };
            selected[slot.index()] |= is_live;
            mapping.push(Some(slot));
        }
        let mut recorded = vec![false; selected.len()];
        for reason in &reasons {
            recorded[reason.member.index()] = true;
        }
        for record in why {
            let Some(member) = mapping[record.member.index()] else { continue };
            if std::mem::replace(&mut recorded[member.index()], true) {
                continue;
            }
            let referrer = match record.referrer {
                WhyReferrer::CommandLine => WhyReferrer::CommandLine,
                WhyReferrer::File(file) => mapping[file.index()].map_or(WhyReferrer::CommandLine, WhyReferrer::File),
            };
            reasons.push(WhyExtract { member, referrer, symbol: record.symbol });
        }
        History { sources, live: selected, why: reasons, reads: None }
    }
}

/// The same post-plugin input mapping serves GNU placement and both
/// personalities' optional extraction reports.
pub struct Provenance<'link> {
    origins: OutputOrigins,
    order: Option<ReadOrder>,
    history: Option<Box<History<'link>>>,
}

impl<'link> Provenance<'link> {
    pub fn new(origins: OutputOrigins, order: Option<ReadOrder>, history: Option<Box<History<'link>>>) -> Self {
        Self { origins, order, history }
    }

    pub fn has_read_order(&self) -> bool {
        self.order.is_some()
    }

    pub fn placements(&self, inputs: &[usize], extracted: &[u32]) -> Option<Vec<usize>> {
        self.order.as_ref().map(|order| self.origins.placements(order, inputs, extracted))
    }

    pub fn report<'a>(
        &mut self,
        live: &[bool],
        why: &[WhyExtract<'a>],
        name_of: impl Fn(FileId) -> Source<'a>,
    ) -> Option<History<'a>>
    where
        'link: 'a,
    {
        self.history.take().map(|history| history.merge(&self.origins, live, why, name_of))
    }
}

#[cfg(test)]
mod tests {
    use super::{History, OutputOrigins};
    use bald_input_origin::{Origin, Source};
    use bald_input_types::FileId;
    use bald_resolve_extract_types::{WhyExtract, WhyReferrer};

    #[test]
    fn reports_keep_original_rows_across_codegen() {
        let member = Origin::default().with_archive_name_len(5).source("lib.a(member.o)");
        let [first, second, ir, generated] = [0, 3, 2, 1].map(FileId::from_usize_unchecked);
        let sources = vec![member, Source::from("dropped.bc"), Source::from("input.bc"), member];
        let reasons = vec![WhyExtract { member: second, referrer: WhyReferrer::File(ir), symbol: b"initial" }];
        let mut history = History { sources, live: vec![false, false, true, true], why: reasons, reads: None };
        history.start_compaction();
        for input in [0, 2, 3] {
            history.record_read(input);
        }
        // The first archive occurrence is restored, the IR is compiled,
        // and a library from the backend follows the second occurrence.
        let origins = OutputOrigins::new(vec![1], [0].into_iter(), vec![(0, 0)], 1..2, 0);
        let named = [member, Source::from("output.lto.o"), member, Source::from("new.a(other.o)")];
        let why = [
            WhyExtract { member: first, referrer: WhyReferrer::File(generated), symbol: b"hook" },
            WhyExtract { member: ir, referrer: WhyReferrer::File(generated), symbol: b"another" },
        ];
        let merged = history.merge(&origins, &[true, true, true, false], &why, |id| named[id.index()]);
        assert_eq!(merged.live, [true, false, true, true, false]);
        assert_eq!(merged.why.len(), 2);
        assert_eq!(merged.why[0].member, second);
        assert_eq!(merged.why[0].symbol, b"initial");
        assert_eq!(merged.why[1].member, first);
        assert!(matches!(merged.why[1].referrer, WhyReferrer::CommandLine));
        assert_eq!(merged.sources.len(), 5);
    }
}

pub mod versions;
