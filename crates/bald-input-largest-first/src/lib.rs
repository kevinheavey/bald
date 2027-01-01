//! The order a link reads its command-line inputs in: the largest first.

use anyhow::Result;
use bald_args_common::{Input, InputKind};
use bald_input_expansion_group::RawGroup;
use bald_input_load::InputContext;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use std::path::{Path, PathBuf};

pub mod repeated;

/// Start the largest inputs first. In command-line order, one huge library
/// (Blender's libusd_ms.so: 106k exported symbols, one serial name map) can
/// start last and finish alone; the many small inputs keep their order.
pub const LARGEST_FIRST_INPUTS: usize = 64;
const LARGE_INPUT_BYTES: u64 = 16 << 20;
/// Sizes startup priced (`known`) spare a stat of each input here; one
/// that finds a regular file passes its length on to the input's read.
pub fn largest_first<'i, 'link, F>(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    inputs: &'i [Input],
    expand_one: &F,
    known: &(dyn Fn(usize) -> Option<u64> + Sync + '_),
) -> Vec<Result<RawGroup<'link>>>
where
    F: Fn(&bald_par::Par, usize, Option<(&'i str, usize)>) -> Result<RawGroup<'link>> + Sync,
{
    // A command input path and the regular-file length a stat found for it.
    let size = |index: usize| match (&inputs[index].kind, known(index)) {
        (InputKind::File(_), Some(bytes)) => (bytes, None),
        (InputKind::File(path), None) => match bald_input_io::regular_file_len(&context.resolve(Path::new(&**path))) {
            Ok(Some(len)) => (len, usize::try_from(len).ok().map(|len| (&**path, len))),
            _ => (0, None),
        },
        _ => (0, None),
    };
    let sizes: Vec<_> = par.into_iter(0..inputs.len()).map(size).collect();
    let mut large: Vec<_> = (0..sizes.len()).map(|i| (sizes[i].0, i)).filter(|l| l.0 >= LARGE_INPUT_BYTES).collect();
    if large.is_empty() {
        return par
            .into_iter(sizes)
            .enumerate()
            .map_par(|par, (index, (_, stat))| expand_one(par, index, stat))
            .collect();
    }
    large.sort_unstable_by_key(|&(size, index)| (std::cmp::Reverse(size), index));
    large.truncate(32);
    let slots: Vec<bald_par::Once<Result<RawGroup<'link>>>> =
        (0..inputs.len()).map(|_| bald_par::Once::new()).collect();
    let mut early = vec![false; inputs.len()];
    for &(_, index) in &large {
        early[index] = true;
    }
    let (cells, early, sizes) = (&slots, &early, &sizes);
    par.scope_fifo(|_, scope| {
        for &(_, index) in &large {
            scope.spawn_fifo(move |par, _| {
                let _ = cells[index].set(expand_one(par, index, sizes[index].1));
            });
        }
        scope.spawn_fifo(move |par, _| {
            par.into_iter(0..inputs.len()).filter(|&index| !early[index]).for_each_par(|par, index| {
                let _ = cells[index].set(expand_one(par, index, sizes[index].1));
            });
        });
    });
    slots.into_iter().map(|slot| slot.into_inner().expect("every input expands")).collect()
}

pub fn prefetch(inputs: &[Input<'_>], serial: bool) -> Option<bald_input_prefetch::Prefetch> {
    (!serial && inputs.len() >= bald_input_prefetch::MIN_INPUTS).then(|| {
        bald_input_prefetch::start(
            inputs
                .iter()
                .filter_map(|input| match &input.kind {
                    InputKind::File(path) => Some(PathBuf::from(&**path)),
                    InputKind::NativeFile(_)
                    | InputKind::ScriptFile(_)
                    | InputKind::Lib(_)
                    | InputKind::Framework(_) => None,
                })
                .collect(),
        )
    })
}

pub fn expand<'i, 'link, F>(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    inputs: &'i [Input],
    expand_one: &F,
    known: &(dyn Fn(usize) -> Option<u64> + Sync + '_),
    serial: bool,
) -> Vec<Result<RawGroup<'link>>>
where
    F: Fn(&bald_par::Par, usize, Option<(&'i str, usize)>) -> Result<RawGroup<'link>> + Sync,
{
    // With one lane there is no work to overlap with a large input. Keep
    // command order and avoid querying every file just to schedule the lane.
    if serial || (rayon::current_thread_index().is_some() && rayon::current_num_threads() == 1) {
        (0..inputs.len()).map(|index| expand_one(par, index, None)).collect()
    } else if inputs.len() >= LARGEST_FIRST_INPUTS {
        largest_first(par, context, inputs, expand_one, known)
    } else {
        par.into_iter(0..inputs.len()).map_par(|par, index| expand_one(par, index, None)).collect()
    }
}
