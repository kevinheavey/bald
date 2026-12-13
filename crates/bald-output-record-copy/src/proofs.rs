mod batch;

use super::RecordCopy;
use bald_elf_abi::Rela;

#[kani::proof]
#[kani::unwind(10)]
fn chunked_comparison_produces_the_source_and_preserves_neighbors() {
    let original: [u8; 8] = kani::any();
    let source: [u8; 8] = kani::any();
    let (a, b): (u8, u8) = kani::any();
    kani::assume(a <= b && b <= 8);
    let (a, b) = (usize::from(a), usize::from(b));
    let mut result = original;
    // Exercise multiple complete chunks and a partial final chunk.
    RecordCopy { bytes: &mut result[a..b], source: &source[..b - a] }.copy_changed::<3>();
    let i = usize::from(kani::any::<u8>());
    kani::assume(i < result.len());
    assert_eq!(result[i], if (a..b).contains(&i) { source[i - a] } else { original[i] });
}

#[kani::proof]
fn consecutive_runs_reserve_exactly_their_record_bytes() {
    let records = [Rela { r_offset: 0, r_info: 0, r_addend: 0 }; 3];
    let mut output = [0u8; 75];
    let (start, limit, n, m): (u8, u8, u8, u8) = kani::any();
    kani::assume(start <= limit && limit <= 75 && n <= 3 && m <= 3);
    let (start, limit) = (usize::from(start), usize::from(limit));
    let image = output.as_mut_ptr();
    let mut remaining = &mut output[start..limit];
    let mut cursor = start;
    for count in [n, m] {
        let run = &records[..usize::from(count)];
        let result = RecordCopy::take(&mut remaining, run);
        let end = cursor + usize::from(count) * 24;
        assert_eq!(result.is_some(), end <= limit);
        if let Some(RecordCopy { bytes: dest, source }) = result {
            assert_eq!(dest.as_mut_ptr(), image.wrapping_add(cursor));
            assert_eq!(dest.len(), end - cursor);
            assert!(core::ptr::eq(source, bytemuck::cast_slice(run)));
            cursor = end;
        }
        assert_eq!(remaining.len(), limit - cursor);
        assert_eq!(remaining.as_mut_ptr(), image.wrapping_add(cursor));
    }
}

// Each proof enters from the root, outside a Rayon blocking section.
// Avoid thread-local access while retaining Par::enter and its assertion.
#[allow(dead_code, reason = "called through kani::stub")]
fn outside_blocking_section() -> bool {
    false
}

// Only the distinction between one worker and multiple workers affects reservation.
#[allow(dead_code, reason = "called through kani::stub")]
fn worker_count() -> usize {
    if kani::any() { 1 } else { 4 }
}

// Failure must be atomic whether the first comparison queues its run or skips it.
impl RecordCopy<'_, '_> {
    #[allow(dead_code, reason = "called through kani::stub")]
    fn arbitrary_match(&self) -> bool {
        kani::any()
    }
}

#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_batch_dispatch<'out, 'src, T: Into<RecordCopy<'out, 'src>> + Send>(
    _: &bald_par::Par,
    _: Vec<T>,
    _: bool,
    _: bool,
) {
    unreachable!("batch dispatch must be unreachable in this harness");
}

#[kani::proof]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(crate::write_batch, unexpected_batch_dispatch)]
#[kani::stub(rayon::current_num_threads, worker_count)]
#[kani::unwind(3)]
fn direct_single_run_commits_its_exact_bytes_or_leaves_the_output_untouched() {
    let original: [u8; 26] = kani::any();
    let records = [Rela { r_offset: kani::any(), r_info: kani::any(), r_addend: kani::any() }];
    let start: usize = kani::any();
    let mut out = original;
    let end =
        bald_par::Par::enter(|par| super::write_runs(par, &mut out, start, [records.as_slice()].into_iter(), false));
    let index = usize::from(kani::any::<u8>());
    kani::assume(index < out.len());
    if start <= 2 {
        assert_eq!(end, Some(start + 24));
        let expected = if (start..start + 24).contains(&index) {
            bytemuck::bytes_of(&records[0])[index - start]
        } else {
            original[index]
        };
        assert_eq!(out[index], expected);
    } else {
        assert_eq!(end, None);
        assert_eq!(out[index], original[index]);
    }
    kani::cover!(start == 2 && index == 25, "last byte of an exact fit");
    kani::cover!(start == 3 && index == 3, "one byte short");
}

#[kani::proof]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(crate::write_batch, unexpected_batch_dispatch)]
#[kani::stub(rayon::current_num_threads, worker_count)]
#[kani::stub(RecordCopy::matches_source, RecordCopy::arbitrary_match)]
#[kani::unwind(4)]
fn short_final_run_leaves_even_previously_reserved_bytes_untouched() {
    let original: [u8; 47] = kani::any();
    let mut out = original;
    let row = [Rela { r_offset: 1, r_info: 2, r_addend: -1 }];
    let start = usize::from(kani::any::<u8>());
    kani::assume(start <= 23); // The first row fits, the second never does.
    let runs = [row.as_slice(), row.as_slice()];
    assert_eq!(
        bald_par::Par::enter(|par| super::write_runs(par, &mut out, start, runs.into_iter(), kani::any())),
        None
    );
    let i = usize::from(kani::any::<u8>());
    kani::assume(i < out.len());
    assert_eq!(out[i], original[i]);
    kani::cover!(start == 0 && i == 23, "second run one byte short");
}
