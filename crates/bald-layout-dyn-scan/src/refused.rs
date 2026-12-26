//! What a relocation scan reports.
use anyhow::{Error, Result};
use bald_args_diagnostics::{Diagnostics, RetainedDiagnostic};
use bald_elf_types::Arch;
use bald_input_types::{FileId, ObjectFile};
use bald_layout_placement::ScanTargets;
use bald_par::{Mutex, Par, ParIteratorExt};
use bald_reloc_scan::{ScanContext, ScanResult};
use bald_reloc_scan_dispatch::scan_file;
use bald_undefined_references::refused::{Refused, Reporter};
use rayon::prelude::*;

/// The warnings of a scan of all files in parallel, by file.
#[derive(Default)]
pub struct Warnings(Mutex<Vec<(usize, Vec<RetainedDiagnostic>)>>);

impl Warnings {
    /// [`scan_file`], which keeps its warnings here if it can have any.
    #[inline]
    pub fn scan(
        &self,
        par: &Par,
        context: &ScanContext<'_>,
        file: usize,
        object: &ObjectFile<'_>,
        placements: ScanTargets<'_>,
    ) -> Result<ScanResult> {
        if context.inputs.common.report_errors.is_some() || context.arch == Arch::X86 || context.arch.is_riscv() {
            return self.scan_held(par, context, file, object, placements, true);
        }
        scan_file(par, context, FileId::from_usize_unchecked(file), object, placements)
    }

    /// `errors`: also those that the link goes on after.
    #[inline(never)]
    fn scan_held(
        &self,
        par: &Par,
        context: &ScanContext<'_>,
        file: usize,
        object: &ObjectFile<'_>,
        placements: ScanTargets<'_>,
        errors: bool,
    ) -> Result<ScanResult> {
        let held = context.diagnostics.map(Diagnostics::held);
        let mut context = *context;
        context.diagnostics = held.as_ref();
        if errors {
            context.inputs.common.report_errors = context.inputs.common.report_errors.and(held.as_ref());
        }
        let result = scan_file(par, &context, FileId::from_usize_unchecked(file), object, placements);
        let messages = held.map(|held| held.take_retained_diagnostics()).unwrap_or_default();
        if !messages.is_empty() {
            self.0.with(move |all| all.push((file, messages)));
        }
        result
    }

    /// Report them in the order of the files.
    pub fn report(self, diagnostics: Option<&Diagnostics>) {
        let mut all = self.0.into_inner();
        all.sort_unstable_by_key(|&(file, _)| file);
        for (_, messages) in all {
            if let Some(diagnostics) = diagnostics {
                diagnostics.report(messages);
            }
        }
    }
}

/// Every relocation that the target refuses. The scan stopped with `first` at
/// one file, so it runs again to its end.
#[cold]
pub fn all(par: &Par, context: &ScanContext<'_>, placements: &[ScanTargets<'_>], gold: bool, first: Error) -> Error {
    let held = context.diagnostics.map(|diagnostics| diagnostics.held());
    let mut context = *context;
    context.inputs.common.report_errors = context.inputs.common.report_errors.and(held.as_ref());
    context.inputs.common.all_errors = true;
    let files = context.inputs.files;
    let warnings = Warnings::default();
    let errors: Vec<Option<Error>> = par
        .iter(files)
        .enumerate()
        .map_par(|par, (file, object)| warnings.scan_held(par, &context, file, object, placements[file], false).err())
        .collect();
    warnings.report(context.diagnostics);
    let Some(diagnostics) = context.diagnostics else {
        return Refused::join(errors.into_iter().flatten().collect()).unwrap_or(first);
    };
    let refused = files.iter().zip(errors).filter_map(|(object, error)| Some((*object, Refused::of(error?))));
    let reporter = Reporter { diagnostics, lld: context.lld, demangle: context.lld && !gold };
    reporter.report(refused).unwrap_or(first)
}
