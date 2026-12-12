use super::SegmentStarts;

// Two page starts followed by at most two overflow words. The bytes after
// the segment remain readable, so a missing boundary check is observable.
#[kani::proof]
#[kani::unwind(4)]
fn page_chains_stop_at_the_marker_or_report_a_missing_terminator() {
    let [head, first, last]: [u16; 3] = kani::any();
    let page: u64 = kani::any();
    let end = kani::any_where(|&n: &usize| (4..=8).contains(&n));
    let mut blob = [0xff; 10];
    blob[2..4].copy_from_slice(&head.to_le_bytes());
    blob[4..6].copy_from_slice(&first.to_le_bytes());
    blob[6..8].copy_from_slice(&last.to_le_bytes());
    let segment = SegmentStarts {
        offset: 0,
        page_size: 4096,
        page_count: 2,
        starts: 0,
        arm64e: false,
        end,
        root: super::SegmentRoot(0),
        shift: 12,
    };
    let result = segment.chains(&blob, page);
    if page > 1 || (page == 1 && matches!(head, 0x8000 | 0x8001)) {
        assert!(result.is_err());
        return;
    }
    let mut chains = result.unwrap();
    if page == 1 && head != 0xffff {
        if head < 0x8000 {
            assert_eq!(chains.next().unwrap().unwrap(), head);
        } else {
            let mut index = usize::from(head - 0x8000);
            loop {
                let next = chains.next().unwrap();
                if index >= end / 2 {
                    assert!(next.is_err());
                    break;
                }
                let word = if index == 2 { first } else { last };
                assert_eq!(next.unwrap(), word % 0x8000);
                if word >= 0x8000 {
                    break;
                }
                index += 1;
            }
        }
    }
    assert!(chains.next().is_none());
    assert!(chains.next().is_none());
    kani::cover!(page == 1 && head == 0x8002 && first < 0x8000 && last >= 0x8000 && end == 8, "two starts");
    kani::cover!(page == 1 && head == 0x8002 && first < 0x8000 && end == 7, "truncated second word");
}
