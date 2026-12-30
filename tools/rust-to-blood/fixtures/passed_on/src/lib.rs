//! Structs of Bald with fields that have no Blood form. What passes them on is translated, and what
//! looks into them is refused.
use bald_input_archive_index::catalog::Catalog;
use bald_input_storage::LinkStorage;
use bald_layout_merge_types::{FragMap, MergeFrag, OutputSectionId};
use bald_output_reservation::Reservation;

#[derive(Default)]
struct Context<'a> {
    archives: Catalog<'a>,
    reservation: Reservation,
    paths: Vec<&'a str>,
}

impl<'a> Context<'a> {
    fn add(&mut self, path: &'a str) -> usize {
        self.paths.push(path);
        self.paths.len()
    }
}

fn longest(context: &Context) -> usize {
    context.paths.iter().map(|p| p.len()).max().unwrap_or(0)
}

fn rows_in(maps: &[FragMap]) -> usize {
    maps[..2].iter().map(|m| m.fragment_count()).sum()
}

fn row(in_off: u32, len: u32) -> MergeFrag {
    MergeFrag { in_off, out_off: in_off + 100, len, owned: true, shard: 0 }
}

fn bytes(maps: &[FragMap]) -> u32 {
    maps.iter().filter(|m| m.owns_fragments()).flat_map(|m| m.fragments()).map(|f| f.len).sum()
}

fn map<'link>(storage: &'link LinkStorage, rows: &'link [MergeFrag], at: u32) -> FragMap<'link> {
    FragMap::new(storage, OutputSectionId::from_u32(at), rows, false)
}

fn note(context: &Context<'static>) {
    context.archives.note_gnu("lib.a", b"", false);
}

fn looked_up(map: &FragMap, at: u64) -> Option<u64> {
    map.map_offset(at).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_context() {
        let mut context = Context::default();
        assert_eq!((context.add("a.o"), context.add("long.o")), (1, 2));
        assert_eq!(longest(&context), 6);
        let Context { archives, reservation, paths } = context;
        drop((archives, reservation));
        assert_eq!(paths, ["a.o", "long.o"]);
    }

    #[test]
    fn maps() {
        let storage = LinkStorage::new();
        let (first, second) = ([row(0, 4), row(4, 3)], [row(0, 9)]);
        let maps = [map(&storage, &first, 1), map(&storage, &second, 2), map(&storage, &first, 3).duplicate(&storage)];
        assert_eq!(rows_in(&maps), 3);
        assert_eq!(maps.iter().filter(|m| m.owns_fragments()).count(), 3);
        assert_eq!(maps[2].fragment_count(), 2);
        assert_eq!(maps[1].first_fragment().unwrap().out_off, 100);
        assert_eq!(maps[2].outsec, OutputSectionId::from_u32(3));
    }

    #[test]
    fn looks_into_them() {
        note(&Context::default());
        let storage = LinkStorage::new();
        let rows = [row(0, 4)];
        assert_eq!(bytes(&[map(&storage, &rows, 1)]), 4);
        assert_eq!(looked_up(&map(&storage, &rows, 1), 2), Some(102));
    }
}
