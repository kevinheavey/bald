use crate::{CHUNK_BYTES, RecordCopy, reserve_batch, write_runs};
use bald_elf_abi::Rela;

impl RecordCopy<'_, '_> {
    // Each run in the batch proof contains one ELF64 RELA row. Use the
    // single-row postconditions below to avoid nesting memcmp's unwind bound
    // inside the loops over input files and queued copies.
    fn same_row(&self) -> bool {
        let a: [u64; 3] = bytemuck::pod_read_unaligned(self.bytes);
        let b: [u64; 3] = bytemuck::pod_read_unaligned(self.source);
        a[0] == b[0] && a[1] == b[1] && a[2] == b[2]
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_second_comparison<const CHUNK: usize>(self) {
        unreachable!("single-worker reservation already compared these short runs");
    }

    fn commit_row<const CHUNK: usize>(self) {
        assert_eq!(CHUNK, CHUNK_BYTES);
        assert_eq!(self.bytes.len(), size_of::<Rela>());
        self.overwrite();
    }
}

#[kani::proof]
#[kani::unwind(25)]
fn comparison_and_changed_copy_match_the_single_row_postconditions() {
    let row = Rela { r_offset: kani::any(), r_info: kani::any(), r_addend: kani::any() };
    let source = bytemuck::bytes_of(&row);
    let mut out: [u8; 24] = kani::any();
    let mut modeled = out;
    let piece = RecordCopy { bytes: &mut out, source };
    assert_eq!(piece.matches_source(), piece.same_row());
    piece.copy_changed::<{ CHUNK_BYTES }>();
    RecordCopy { bytes: &mut modeled, source }.commit_row::<CHUNK_BYTES>();
    let at = usize::from(kani::any::<u8>());
    kani::assume(at < out.len());
    assert_eq!(out[at], source[at]);
    assert_eq!(out[at], modeled[at]);
}

// Batches that fit in one comparison chunk must stay on the serial path.
#[allow(dead_code, reason = "called through kani::stub")]
trait SmallBatch: rayon::iter::ParallelIterator {
    fn unexpected_parallel_for_each<F: Fn(Self::Item) + Sync + Send>(self, _: F) {
        unreachable!("a small batch must not launch parallel work");
    }
}
impl<I: rayon::iter::ParallelIterator> SmallBatch for I {}

#[allow(dead_code, reason = "called through kani::stub")]
fn one_worker() -> usize {
    1
}
#[allow(dead_code, reason = "called through kani::stub")]
fn four_workers() -> usize {
    4
}

#[kani::proof]
#[kani::stub(rayon::in_blocking_section, super::outside_blocking_section)]
#[kani::stub(rayon::iter::ParallelIterator::for_each, SmallBatch::unexpected_parallel_for_each)]
#[kani::stub(rayon::current_num_threads, one_worker)]
#[kani::stub(RecordCopy::matches_source, RecordCopy::same_row)]
#[kani::stub(RecordCopy::copy_changed, RecordCopy::unexpected_second_comparison)]
#[kani::unwind(4)]
fn one_worker_writes_retained_runs_in_file_order() {
    let rows = [CLEAN, DIRTY];
    let mut original = [0; 50];
    original[25..49].copy_from_slice(bytemuck::bytes_of(&rows[1]));
    let dirty: [bool; 2] = kani::any();
    for (offset, changed) in [1, 25].into_iter().zip(dirty) {
        original[offset] ^= u8::from(changed);
    }
    check_two_runs(&rows, original, true);
    kani::cover!(!dirty[0] && dirty[1], "skip the clean run before the dirty one");
    kani::cover!(dirty[0] && dirty[1], "retain both runs");
}

#[kani::proof]
#[kani::stub(rayon::in_blocking_section, super::outside_blocking_section)]
#[kani::stub(rayon::iter::ParallelIterator::for_each, SmallBatch::unexpected_parallel_for_each)]
#[kani::stub(rayon::current_num_threads, four_workers)]
#[kani::stub(RecordCopy::copy_changed, RecordCopy::commit_row)]
#[kani::unwind(4)]
fn small_batches_stay_serial_and_preserve_file_order() {
    let row = || Rela { r_offset: kani::any(), r_info: kani::any(), r_addend: kani::any() };
    let compare = kani::any();
    check_two_runs(&[row(), row()], kani::any(), compare);
    kani::cover!(compare, "compare before copying");
    kani::cover!(!compare, "overwrite without comparing");
}

fn check_two_runs(rows: &[Rela; 2], original: [u8; 50], compare: bool) {
    let runs = [&rows[..1], &[], &rows[1..]];
    let mut out = original;
    let end = bald_par::Par::enter(|par| write_runs(par, &mut out, 1, runs.iter().copied(), compare));
    assert_eq!(end, Some(49));
    let offset = usize::from(kani::any::<u8>());
    kani::assume(offset < out.len());
    let expected =
        if (1..49).contains(&offset) { bytemuck::cast_slice::<_, u8>(rows)[offset - 1] } else { original[offset] };
    assert_eq!(out[offset], expected);
}

static CLEAN: Rela = Rela { r_offset: 0, r_info: 0, r_addend: 0 };
static DIRTY: Rela = Rela { r_offset: 1, r_info: 0, r_addend: 0 };

impl RecordCopy<'_, '_> {
    // All destinations and sources are zero except for the DIRTY source.
    // Its identity gives exact equality for this fixture without unrolling
    // a page-sized memcmp. Comparing a long run here would do the work twice.
    #[allow(dead_code, reason = "called through kani::stub")]
    fn matches_queue_fixture(&self) -> bool {
        assert!(self.bytes.len() <= CHUNK_BYTES);
        self.source.as_ptr() != bytemuck::bytes_of(&DIRTY).as_ptr()
    }
}

#[kani::proof]
#[kani::stub(RecordCopy::matches_source, RecordCopy::matches_queue_fixture)]
#[kani::unwind(5)]
fn single_worker_queues_only_dirty_short_runs_and_defers_the_large_comparison() {
    const ROW_BYTES: usize = size_of::<Rela>();
    const LONG: usize = CHUNK_BYTES / ROW_BYTES + 1;
    let long = [CLEAN; LONG];
    let mut first_out = [0; LONG * ROW_BYTES];
    let first_is_long: bool = kani::any();
    let count = if first_is_long { LONG } else { LONG - 1 };
    let first = RecordCopy::take(&mut first_out.as_mut_slice(), &long[..count]).unwrap();
    let first_address = first.bytes.as_mut_ptr();
    let dirty: [bool; 2] = kani::any();
    let [second, third] = dirty.map(|d| std::slice::from_ref(if d { &DIRTY } else { &CLEAN }));
    let mut out = [0; 2 * ROW_BYTES];
    let image = out.as_mut_ptr();
    let mut remaining = out.as_mut_slice();
    let runs = std::iter::once(third);
    let (pieces, compare_large) = reserve_batch::<true>(&mut remaining, first, second, runs, 3).unwrap();
    assert_eq!(compare_large, first_is_long);
    assert!(remaining.is_empty());

    let mut pending = pieces.into_iter();
    if first_is_long {
        let piece = pending.next().unwrap();
        assert_eq!(piece.bytes.as_mut_ptr(), first_address);
        assert_eq!(piece.bytes.len(), LONG * ROW_BYTES);
    }
    for (offset, changed) in [0, ROW_BYTES].into_iter().zip(dirty) {
        if changed {
            let piece = pending.next().unwrap();
            assert_eq!(piece.bytes.as_mut_ptr(), image.wrapping_add(offset));
            assert_eq!(piece.bytes.len(), ROW_BYTES);
        }
    }
    assert!(pending.next().is_none());
}
