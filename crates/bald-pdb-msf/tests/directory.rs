use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_write::write::write_msf;

const PAGE: usize = 512;

fn round_trip(first: &[u8; PAGE + 1], second: &[u8; 3]) {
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
        assert_eq!(a.as_slice(), first);
        assert_eq!(b.as_slice(), second);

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
    })
}

#[test]
fn directory_order_and_page_ownership_are_independent() {
    let mut first = [0; PAGE + 1];
    for (i, b) in first.iter_mut().enumerate() {
        *b = i as u8;
    }
    first[PAGE] = 0xa5;
    round_trip(&first, &[1, 2, 3]);
}
