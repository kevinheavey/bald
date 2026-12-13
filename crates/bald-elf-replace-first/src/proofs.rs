use super::checked_room;
use bald_elf_replace_elf::{Section, Segment};
use bald_elf_types::{PT_LOAD, SHF_ALLOC, SHT_NOBITS, SHT_NULL};

fn section() -> Section {
    Section {
        flags: kani::any(),
        kind: kani::any(),
        addr: kani::any(),
        size: kani::any(),
        offset: kani::any(),
        ..Section::default()
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn reserved_table_bytes_have_an_exclusive_file_backed_placement() {
    let table = section();
    let other = section();
    let segment = Segment {
        kind: kani::any(),
        vaddr: kani::any(),
        offset: kani::any(),
        filesz: kani::any(),
        memsz: kani::any(),
        ..Segment::default()
    };
    let capacity: u64 = kani::any();
    let file_len: u64 = kani::any();
    let reverse: bool = kani::any();
    let sections = if reverse { [other, table] } else { [table, other] };
    let area = checked_room(&[segment], &sections, usize::from(reverse), capacity, file_len);

    // Widen before adding: these independent bounds are mathematical half-open intervals.
    let virtual_start = u128::from(table.addr);
    let virtual_end = virtual_start + u128::from(capacity);
    let file_start = u128::from(table.offset);
    let file_end = file_start + u128::from(capacity);
    let mapped = segment.kind == PT_LOAD
        && u128::from(segment.vaddr) <= virtual_start
        && virtual_end <= u128::from(segment.vaddr) + u128::from(segment.memsz)
        && virtual_end <= u128::from(segment.vaddr) + u128::from(segment.filesz)
        && file_start + u128::from(segment.vaddr) == virtual_start + u128::from(segment.offset);
    let meets = |a: u128, b: u128, at: u64| a.max(u128::from(at)) < b.min(u128::from(at) + u128::from(other.size));
    let live_alias =
        other.kind != SHT_NULL && other.flags & SHF_ALLOC != 0 && meets(virtual_start, virtual_end, other.addr);
    let file_alias = other.kind != SHT_NULL && other.kind != SHT_NOBITS && meets(file_start, file_end, other.offset);
    let fits = mapped
        && table.flags & SHF_ALLOC != 0
        && table.kind != SHT_NULL
        && table.kind != SHT_NOBITS
        && table.size <= capacity
        && virtual_end <= u128::from(u64::MAX)
        && file_end <= u128::from(file_len);
    let expected = fits && !live_alias && !file_alias;
    assert_eq!(area.is_some(), expected);
    if let Some(area) = area {
        assert_eq!(
            (area.vaddr(), area.offset(), area.used(), area.capacity()),
            (table.addr, table.offset, table.size, capacity)
        );
    }
    kani::cover!(
        expected && other.kind == SHT_NULL && other.offset == 0 && u128::from(other.size) > file_start && capacity != 0,
        "extended section count occupies no file bytes"
    );
    kani::cover!(
        expected
            && table.size > 0
            && capacity > table.size
            && virtual_end == u128::from(other.addr)
            && other.size > 0
            && other.flags == SHF_ALLOC
            && other.kind != SHT_NULL,
        "touching allocated neighbor permits growth"
    );
    kani::cover!(
        fits && !live_alias
            && file_alias
            && table.size > 0
            && other.offset > table.offset
            && other.offset - table.offset >= table.size,
        "file-only alias occupies the growth tail"
    );
    kani::cover!(
        fits && !file_alias
            && live_alias
            && other.addr == table.addr
            && other.size > table.size
            && table.size > 0
            && capacity > table.size,
        "same-start section extends into the reservation"
    );
}
