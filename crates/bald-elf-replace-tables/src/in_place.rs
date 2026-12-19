use bald_elf_replace_elf::{Rela, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELA, DT_RELASZ};
use rayon::prelude::*;

macro_rules! table_extent {
    ($data:expr, $area:ident, $tagged:ident, $relative:expr, $table:ident, $count:ident, $split:ident) => {
        let $table = bald_elf_replace_elf::span($data, $area.offset(), $area.used())
            .filter(|_| $tagged == ($area.vaddr(), $area.used()))?;
        let ($count, $split) = ($table.len() / SIZE, usize::try_from($relative?).ok()?);
        // The others are few: a link binds what it can itself.
        if $split > $count || $count - $split > 1 << 12 {
            return None;
        }
    };
}

macro_rules! fill_relatives {
    ($split:ident, $holes:ident, $coming:ident, $record:ident, $writer:expr, $relatives:ident) => {
        let $relatives = $split - $holes.len() + $coming.len();
        let mut put = $writer;
        // A new record in each hole, and the rest after the last.
        let filled = $holes.len().min($coming.len());
        for (&hole, record) in $holes.iter().zip(&$coming) {
            put(hole, record);
        }
        for (n, record) in $coming[filled..].iter().enumerate() {
            put($split + n, record);
        }
        // The holes left are filled from the end, which closes up.
        let mut last = ($relatives..$split).rev().filter(|i| $holes.binary_search(i).is_err());
        for &hole in $holes[filled..].iter().filter(|&&hole| hole < $relatives) {
            put(hole, &$record(last.next()?)?);
        }
    };
}

/// Change the table an earlier patch left where this one changes it:
/// records at addresses `gone` holds of go, and `new` come. A
/// position-independent image has a million, of which a patch changes a
/// few, and the loader takes them in any order with the relative ones
/// first: a record that comes takes the place of one that goes, and the
/// few that are not relative are written after the others. Returns the
/// table's size and how many are relative, or `None` where the table is
/// not one to change so.
pub(crate) fn in_place(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &State,
    gone: &(dyn Fn(u64) -> bool + Sync),
    new: &[Rela],
    writes: &mut Writes,
) -> Option<(bald_elf_replace_spans::cursor::Area, u64)> {
    const SIZE: usize = bald_elf_replace_elf::RELA_SIZE;
    let dynamic = image.dynamic.as_ref()?;
    let relative = image.machine?.kinds().relative;
    let (area, tagged) = (state.rela_dyn, (dynamic.get(DT_RELA as u64)?.1, dynamic.get(DT_RELASZ as u64)?.1));
    table_extent!(image.elf.data, area, tagged, image.relative_count(), table, count, split);
    let record = |i: usize| Rela::read(table, i * SIZE);
    let goes = |&i: &usize| record(i).is_none_or(|record| gone(record.offset));
    let holes: Vec<usize> = par.into_iter(0..split).with_min_len(1 << 12).filter(goes).collect();
    let (coming, mut others): (Vec<Rela>, Vec<Rela>) = new.iter().partition(|record| record.kind == relative);
    fill_relatives!(
        split,
        holes,
        coming,
        record,
        |at: usize, record: &Rela| writes.put(area.offset() + (at * SIZE) as u64, record.encode().to_vec()),
        relatives
    );
    let kept = (split..count).filter_map(record).filter(|record| !gone(record.offset));
    others.splice(0..0, kept);
    let size = ((relatives + others.len()) * SIZE) as u64;
    let bytes: Vec<u8> = others.iter().flat_map(|record| record.encode()).collect();
    writes.put(area.offset() + (relatives * SIZE) as u64, bytes);
    Some((area.with_used(size)?, relatives as u64))
}
