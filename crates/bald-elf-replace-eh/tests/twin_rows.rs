//! Which rows of a search table a new function has to end before.
use bald_elf_replace_eh::ranges::apart;

/// A table at 0x1000 with a row for each start.
fn table(starts: &[u64]) -> Vec<u8> {
    let mut bytes = vec![1, 0x1b, 0x03, 0x3b, 0, 0, 0, 0];
    bytes.extend_from_slice(&u32::try_from(starts.len()).unwrap().to_le_bytes());
    for start in starts {
        bytes.extend_from_slice(&i32::try_from(*start - 0x1000).unwrap().to_le_bytes());
        bytes.extend_from_slice(&[0; 4]);
    }
    bytes
}

/// A function that others were folded into stays, and its object, laid out again, brings its record once more. The two
/// rows start at one address, and the function still ends before the next one.
#[test]
fn a_function_with_two_rows_does_not_reach_into_itself() {
    let twins = table(&[0x2000, 0x2010, 0x2010, 0x2020]);
    assert!(apart(&twins, 0x1000, [(0x2010, 0x10)].into_iter()));
    assert!(!apart(&twins, 0x1000, [(0x2010, 0x11)].into_iter()), "it reaches into the function at 0x2020");
    assert!(!apart(&twins, 0x1000, [(0x2000, 0x11)].into_iter()), "it reaches into the twins");
    assert!(!apart(&twins, 0x1000, [(0x2018, 1)].into_iter()), "it has no row");
    assert!(apart(&table(&[0x2010, 0x2010]), 0x1000, [(0x2010, 0x1000)].into_iter()), "nothing follows");
}
