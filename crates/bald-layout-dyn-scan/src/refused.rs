//! What a failed relocation scan reports.
use anyhow::Error;
use bald_input_types::FileId;
use bald_layout_placement::ScanTargets;
use bald_par::{Par, ParIteratorExt};
use bald_reloc_scan::ScanContext;
use bald_reloc_scan_dispatch::scan_file;
use bald_undefined_references::refused::{Refused, Reporter};
use rayon::prelude::*;

/// Every relocation that the target refuses. The scan stopped with `first` at
/// one file, so it runs again to its end.
#[cold]
pub fn all(par: &Par, context: &ScanContext<'_>, placements: &[ScanTargets<'_>], gold: bool, first: Error) -> Error {
    let held = context.diagnostics.map(|diagnostics| diagnostics.held());
    let mut context = *context;
    context.inputs.common.report_errors = context.inputs.common.report_errors.and(held.as_ref());
    context.inputs.common.all_errors = true;
    let files = context.inputs.files;
    let errors: Vec<Option<Error>> = par
        .iter(files)
        .enumerate()
        .map_par(|par, (file, object)| {
            scan_file(par, &context, FileId::from_usize_unchecked(file), object, placements[file]).err()
        })
        .collect();
    let Some(diagnostics) = context.diagnostics else {
        return Refused::join(errors.into_iter().flatten().collect()).unwrap_or(first);
    };
    let refused = files.iter().zip(errors).filter_map(|(object, error)| Some((*object, Refused::of(error?))));
    let reporter = Reporter { diagnostics, lld: context.lld, demangle: context.lld && !gold };
    reporter.report(refused).unwrap_or(first)
}
