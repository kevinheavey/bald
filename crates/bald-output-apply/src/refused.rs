//! Finding every relocation that a write refused. The writers stop at the
//! first one of a section, and some do not say where it is, so the failed
//! sections are applied again, in ever smaller parts, on a copy.
use anyhow::{Error, Result};
use bald_args_diagnostics::Diagnostics;
use bald_elf_types::Arch;
use bald_input_relocations::{OneSection, RelaTables};
use bald_input_types::{FileRef, ObjectFile};
use bald_output_apply_types::{Job, RelocationLayout, Survived};
use bald_par::Par;
use bald_reloc_records::Relocations;
use bald_resolve_types::Resolution;
use bald_undefined_references::refused::{Lines, Refused, Reporter};
use std::borrow::Cow;
use std::ops::Range;

/// How far from its offset a relaxed relocation can write.
const REACH: usize = 64;

/// Everything that the `failed` jobs refuse, up to the error limit.
#[cold]
pub fn report<'link>(
    par: &Par,
    reporter: Reporter<'_>,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    failed: Vec<(Job, Error)>,
) -> Option<Error> {
    // What a link that goes on after errors reports was printed already.
    let held = reporter.diagnostics.held();
    let layout = reporting(layout, layout.report_errors.and(Some(&held)));
    let limit = reporter.diagnostics.error_limit();
    let mut views = OneSection::default();
    reporter.report(failed.into_iter().map(|(job, error)| {
        let object = files[job.section.file().index()];
        let first = Refused::of(error);
        let all = if first.placed() && paired(layout.arch) {
            None
        } else {
            find(par, &job, object, resolution, &layout, limit, &mut views)
        };
        (object, all.map_or(first, Refused::of))
    }))
}

/// Apply a section for `--noinhibit-exec`, which reports a field that is out of
/// range and goes on. [`report_survived`] says where they all are.
#[cold]
#[inline(never)]
pub(crate) fn apply_reporting<'link>(
    par: &Par,
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
) -> Result<()> {
    let Some(diagnostics) = layout.report_errors else { return Ok(()) };
    let held = diagnostics.held();
    let result = super::apply::<false>(par, job, dst, obj, resolution, &reporting(layout, Some(&held)), src);
    let messages = held.take_retained_diagnostics();
    match layout.survived {
        _ if messages.is_empty() => {}
        Some(survived) if result.is_ok() => survived.with(|jobs| jobs.push((*job, messages))),
        _ => diagnostics.report(messages),
    }
    result
}

/// Report what `--noinhibit-exec` made the link go on after, with the place of
/// each: one object after another, and each in the order of the output.
#[cold]
pub fn report_survived<'link>(
    par: &Par,
    reporter: Reporter<'_>,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    survived: Survived,
) -> Result<()> {
    let mut jobs = survived.into_inner();
    jobs.sort_unstable_by_key(|(job, _)| (job.section.file().index(), job.output.start()));
    let strict = reporting(layout, None);
    let (mut views, mut lines) = (OneSection::default(), Lines::default());
    for (job, messages) in jobs {
        let object = files[job.section.file().index()];
        let found = find(par, &job, object, resolution, &strict, 0, &mut views).map(Refused::of);
        match found.filter(|found| found.len() >= messages.len()) {
            Some(refused) => {
                for text in reporter.describe(object, &refused, &mut lines) {
                    bald_elf_error_policy::report(Some(reporter.diagnostics), layout.lld, Error::msg(text))?;
                }
            }
            None => reporter.diagnostics.report(messages),
        }
    }
    Ok(())
}

/// `layout`, but errors that the link survives go to `diagnostics`.
fn reporting<'a, 'link>(
    layout: &RelocationLayout<'a, 'link>,
    diagnostics: Option<&'a Diagnostics>,
) -> RelocationLayout<'a, 'link> {
    let mut layout = *layout;
    layout.report_errors = diagnostics;
    layout
}

/// A relocation here can take its value from another one of the section, so
/// that a part of the section can fail where the whole does not.
fn paired(arch: Arch) -> bool {
    arch.is_riscv() || arch.is_loongarch() || arch.is_ppc64()
}

/// The relocations of `job` that cannot be applied, one more than `limit` at
/// most if that is not zero.
fn find<'link>(
    par: &Par,
    job: &Job,
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    limit: usize,
    views: &mut OneSection<'link>,
) -> Option<Error> {
    let section = job.section.section().index();
    let src = obj.section_bytes(section).ok()?;
    let relas = *obj.relas_for(section).ok()?;
    let clean = layout.deletions.relaxed(job.section, src);
    let mut view = obj.clone();
    view.lazy_relas = &[];
    let tables = views.tables(obj.storage, section);
    let limit = if limit == 0 { usize::MAX } else { limit + 1 };
    let mut probe = Probe {
        par,
        job,
        resolution,
        layout,
        view,
        tables,
        relas,
        src,
        scratch: clean.to_vec(),
        clean,
        limit,
        found: Vec::new(),
    };
    if !paired(layout.arch) {
        probe.search(0..relas.len());
    }
    if probe.found.is_empty() {
        probe.search_first();
    }
    Refused::join(probe.found)
}

struct Probe<'a, 'data, 'link> {
    par: &'a Par,
    job: &'a Job,
    resolution: &'a Resolution<'link>,
    layout: &'a RelocationLayout<'data, 'link>,
    /// The object, with only the relocations that are tried.
    view: ObjectFile<'link>,
    tables: RelaTables<'link>,
    relas: Relocations<'link>,
    src: &'link [u8],
    /// The section as it is before its relocations are applied.
    clean: Cow<'link, [u8]>,
    scratch: Vec<u8>,
    limit: usize,
    found: Vec<Error>,
}

impl Probe<'_, '_, '_> {
    /// Find what fails in `range` by halves, in order.
    fn search(&mut self, range: Range<usize>) {
        if self.found.len() >= self.limit {
            return;
        }
        let Some(error) = self.error(range.clone()) else { return };
        if range.len() > 1 {
            let middle = range.start + range.len() / 2;
            self.search(range.start..middle);
            self.search(middle..range.end);
            return;
        }
        // The call of a relaxed TLS sequence belongs to the relocation before
        // it, and that one needs the call: alone, either can fail.
        let index = range.start;
        if index > 0 && self.error(index - 1..index + 1).is_none()
            || index + 1 < self.relas.len() && self.error(index..index + 2).is_none()
        {
            return;
        }
        self.push(index, error);
    }

    /// Find the shortest prefix that fails as the whole section does.
    fn search_first(&mut self) {
        let (mut passes, mut end) = (0, self.relas.len());
        let Some(error) = self.error(0..end) else { return };
        let text = format!("{error:#}");
        while end - passes > 1 {
            let middle = passes + (end - passes) / 2;
            if self.error(0..middle).is_some_and(|earlier| format!("{earlier:#}") == text) {
                end = middle;
            } else {
                passes = middle;
            }
        }
        self.push(end - 1, error);
    }

    fn push(&mut self, index: usize, error: Error) {
        let place = (self.job.section.section().index(), self.relas.at(index).r_offset);
        self.found.push(if error.is::<Refused>() { error } else { Refused::at(&self.view, place, error) });
    }

    /// How the section fails with only the relocations of `range`.
    fn error(&mut self, range: Range<usize>) -> Option<Error> {
        let rows = self.relas.slice(range);
        self.view.relas = self.tables.with_rows(self.view.storage, rows);
        let (par, job, dst) = (self.par, self.job, &mut self.scratch);
        let result = super::apply::<true>(par, job, dst, &self.view, self.resolution, self.layout, self.src);
        // Undo what the relocations wrote. Deletions move their offsets.
        let written = if matches!(self.clean, Cow::Borrowed(_)) {
            let ends = rows.iter().fold((usize::MAX, 0), |(low, high), rela| {
                let offset = rela.r_offset as usize;
                (low.min(offset), high.max(offset))
            });
            let length = self.scratch.len();
            ends.0.saturating_sub(REACH).min(length)..ends.1.saturating_add(REACH).min(length)
        } else {
            0..self.scratch.len()
        };
        self.scratch[written.clone()].copy_from_slice(&self.clean[written]);
        result.err()
    }
}
