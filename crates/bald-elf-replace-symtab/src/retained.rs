use bald_elf_replace_elf::Symbol;
use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};

/// The rows of `symbols` that `keep` retains, in table order. With room
/// for `spare` more, the changed objects' own: a table of a million
/// entries is not copied to add the first of them.
pub(crate) fn retained(
    par: &bald_par::Par,
    symbols: &[Symbol],
    global: bool,
    spare: usize,
    keep: &(impl Fn(&Symbol, bool) -> Result<Option<Symbol>, String> + Sync),
) -> Result<Vec<Symbol>, String> {
    let share = |share: &[Symbol]| share.iter().filter_map(|symbol| keep(symbol, global).transpose()).collect();
    let shares: Vec<Result<Vec<Symbol>, String>> = par.chunks(symbols, 1 << 13).map(share).collect();
    let shares: Vec<Vec<Symbol>> = shares.into_iter().collect::<Result<_, _>>()?;
    let total: usize = shares.iter().map(Vec::len).sum();
    let mut kept = Vec::with_capacity(total + spare);
    // Copied to their places on every core: one thread took 13 ms to
    // gather the shares of a million entries.
    let mut rest = &mut kept.spare_capacity_mut()[..total];
    let mut places = Vec::with_capacity(shares.len());
    for share in &shares {
        let (place, after) = rest.split_at_mut(share.len());
        places.push(place);
        rest = after;
    }
    par.into_iter(places).zip(&shares).for_each(|(place, share)| {
        for (slot, symbol) in place.iter_mut().zip(share) {
            slot.write(*symbol);
        }
    });
    // SAFETY: the shares filled the first `total` slots, each once.
    unsafe { kept.set_len(total) };
    Ok(kept)
}
