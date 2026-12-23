use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_write::write::write_msf;

const PAGE: usize = 512;

fn round_trip(first: &[u8; PAGE + 1], second: &[u8; 3], index: usize) {
    bald_test_support_par::par(|par| {
        let mut bytes = [0; PAGE * 8];
        let result = write_msf(par, &[&first[..], &second[..]], Some(PAGE), &mut |len, fill| {
            assert_eq!(len, bytes.len());
            fill(&mut bytes)
        });
        assert!(result.is_ok());
        // Pages 0–3 hold the header, two free maps and the directory map.
        // Check the physical directory independently of the reader.
        let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        assert_eq!(word(32), PAGE as u32);
        assert_eq!(word(40), 8);
        assert_eq!(word(44), 24);
        assert_eq!(word(52), 3);
        assert_eq!(word(PAGE * 3), 7);
        let dir = 7 * PAGE;
        for (i, value) in [2, PAGE as u32 + 1, 3, 4, 5, 6].into_iter().enumerate() {
            assert_eq!(word(dir + 4 * i), value);
        }
        let Ok(reader) = Reader::new(&bytes) else { panic!("invalid MSF") };
        assert_eq!(reader.stream_count(), 2);
        assert!(reader.unaliased().is_some());
        let Some(Some(a)) = reader.stream(par, 0).ok() else { panic!("missing first stream") };
        let Some(Some(b)) = reader.stream(par, 1).ok() else { panic!("missing second stream") };
        assert_eq!(a.len(), first.len());
        assert_eq!(b.len(), second.len());
        assert_eq!(a[index], first[index]);
        #[cfg(not(kani))]
        assert_eq!(a.as_slice(), first);
        for i in 0..3 {
            assert_eq!(b[i], second[i]);
        }

        #[cfg(not(kani))]
        {
            // The two pages are still exclusively owned after a swap, but their
            // directory order determines which byte crosses the page boundary.
            bytes[dir + 12..dir + 16].copy_from_slice(&5u32.to_le_bytes());
            bytes[dir + 16..dir + 20].copy_from_slice(&4u32.to_le_bytes());
            let Some(swapped) = Reader::new(&bytes).ok() else { panic!("swapped pages rejected") };
            assert!(swapped.unaliased().is_some());
            let Some(Some(s)) = swapped.stream(par, 0).ok() else { panic!("missing swapped stream") };
            assert_eq!(s[0], first[PAGE]);
            assert_eq!(s[PAGE], first[0]);

            // Both streams now claim page 5. The directory is structurally valid,
            // but the ownership check must refuse this image before patching.
            bytes[dir + 20..dir + 24].copy_from_slice(&5u32.to_le_bytes());
            let Some(aliased) = Reader::new(&bytes).ok() else { panic!("in-range alias rejected at parse") };
            assert!(aliased.unaliased().is_none());
        }
    })
}

#[cfg(kani)]
mod proofs {
    // At a test entry point there is no surrounding blocking section. No
    // Rayon jobs, stack captures or diagnostic rendering are needed.
    use super::{PAGE, round_trip};
    use bald_fill_regions::{Filled, Region};
    #[allow(dead_code, reason = "called through kani::stub")]
    fn outside_blocking_section() -> bool {
        false
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_message<M>(_: M) -> anyhow::Error {
        panic!("valid image rejected")
    }
    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_error(_: &mut anyhow::Error) {
        panic!("valid image rejected")
    }
    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        panic!("unexpected diagnostic")
    }
    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
        panic!("unexpected diagnostic")
    }

    // The entire image is 4 KiB, well below both parallel thresholds.
    #[allow(dead_code, reason = "called through kani::stub")]
    trait SmallImage: rayon::iter::ParallelIterator {
        fn unexpected_parallel<F: Fn(Self::Item) + Sync + Send>(self, _: F) {
            unreachable!("small MSF images use the serial path");
        }
    }
    impl<I: rayon::iter::ParallelIterator> SmallImage for I {}
    // Kani cannot compile the catch_unwind this reaches through Rayon.
    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_fill<T: Send, R: Send, E: Send>(
        _: &bald_par::Par,
        _: &mut Vec<T>,
        _: impl IntoIterator<Item = usize>,
        _: impl for<'a> Fn(usize, Region<'a, T>) -> Result<(Filled<'a, T>, R), E> + Sync,
    ) -> Result<Vec<R>, E> {
        unreachable!("small MSF streams use the serial path");
    }
    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_pool_query() -> usize {
        panic!("unexpected pool query")
    }

    // Equality before returning constants keeps CBMC from expanding the
    // parser's loops for arbitrary stream counts and page sizes.
    #[allow(dead_code, reason = "called through kani::stub")]
    fn checked_word(bytes: &[u8], at: usize) -> anyhow::Result<u32> {
        let expected = match (bytes.len(), at) {
            // Parsing reads the header and the directory map as their own
            // ranges; the ownership check reads both from the whole image.
            (56, 32) => 512,
            (56, 40) => 8,
            (56 | 4096, 44) => 24,
            (56 | 4096, 52) => 3,
            (4, 0) | (4096, 1536) => 7,
            (24, 0) => 2,
            (24, 4) => 513,
            (24, 8) => 3,
            (24, 12) => 4,
            (24, 16) => 5,
            (24, 20) => 6,
            _ => panic!("unexpected directory read"),
        };
        assert_eq!(bald_binary_read::read_u32_le(bytes, at), Some(expected));
        Ok(expected)
    }

    #[kani::proof]
    #[kani::unwind(7)]
    #[kani::stub(std::fmt::format, unexpected_format)]
    #[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
    #[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
    #[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
    fn directory_word_reads_use_the_checked_decoder() {
        let image: [u8; 4096] = kani::any();
        let directory: [u8; 24] = kani::any();
        for at in [32, 40, 44, 52, 1536] {
            let Some(word) = bald_codeview_types::u32_at(&image, at).ok() else { panic!("header") };
            assert_eq!(Some(word), bald_binary_read::read_u32_le(&image, at));
        }
        for at in [0, 4, 8, 12, 16, 20] {
            let Some(word) = bald_codeview_types::u32_at(&directory, at).ok() else { panic!("directory") };
            assert_eq!(Some(word), bald_binary_read::read_u32_le(&directory, at));
        }
        kani::cover!(image[32] == 0 && image[33] == 2 && directory[0] == 2, "fixture header and directory low bytes");
    }

    #[kani::proof]
    #[kani::stub(bald_codeview_types::u32_at, checked_word)]
    #[kani::stub(anyhow::Error::msg, unexpected_message)]
    #[kani::stub(rayon::iter::ParallelIterator::for_each, SmallImage::unexpected_parallel)]
    #[kani::stub(bald_fill_regions::append, unexpected_fill)]
    #[kani::stub(rayon::current_num_threads, unexpected_pool_query)]
    #[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
    #[kani::stub(std::fmt::format, unexpected_format)]
    #[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
    #[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
    #[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
    #[kani::unwind(33)]
    fn directory_recovers_each_byte() {
        let first = kani::any();
        let second = kani::any();
        let index = kani::any_where(|&i: &usize| i <= PAGE);
        round_trip(&first, &second, index);
        kani::cover!(index == PAGE - 1 && first[index] != first[PAGE], "last byte of full page");
        kani::cover!(index == PAGE && first[0] != first[PAGE], "distinct final partial page");
    }
}

#[test]
fn directory_order_and_page_ownership_are_independent() {
    let mut first = [0; PAGE + 1];
    for (i, b) in first.iter_mut().enumerate() {
        *b = i as u8;
    }
    first[PAGE] = 0xa5;
    round_trip(&first, &[1, 2, 3], PAGE);
}
