#[kani::proof]
#[kani::unwind(17)]
fn ownership_is_union_of_metadata_and_streams() {
    let map: u32 = kani::any();
    let dirs: [u32; 2] = kani::any();
    let streams: [u32; 3] = kani::any();
    let p = kani::any_where(|&i: &u32| i < 16);
    let owned = super::owned_pages(16, super::BlockSize(8), map, &dirs, streams.iter());
    assert_eq!(owned.len(), 16);
    assert_eq!(
        owned[p as usize],
        matches!(p, 0 | 1 | 2 | 9 | 10) || map == p || dirs.contains(&p) || streams.contains(&p)
    );
    kani::cover!(p == 15 && streams[0] == p && dirs[1] == p, "aliased pages");
}

// A ten-page file, represented by just the map number and its two
// directory words. Check every read address in the real claim walker.
struct Header {
    map: u32,
    directory: [u32; 2],
}
impl Header {
    fn len(&self) -> usize {
        10 * 64
    }
}
fn u32_at(bytes: &Header, at: usize) -> Result<u32, ()> {
    Ok(match at {
        44 => 128,
        52 => bytes.map,
        _ => {
            let base = bytes.map as usize * 64;
            assert!((3..10).contains(&bytes.map) && at + 4 <= bytes.len());
            assert!(at == base || at == base + 4);
            bytes.directory[(at - base) / 4]
        }
    })
}

struct Reader<'a> {
    bytes: &'a Header,
    block_size: super::BlockSize,
    streams: [Option<(usize, [u32; 2])>; 2],
}
// Substitute fixed storage for the page bitmap, keeping its computed size.
macro_rules! vec {
    ($item:expr; $size:expr) => {{
        assert!($size == 10);
        [$item; 10]
    }};
}
impl Reader<'_> {
    fn unaliased(&self) -> Option<()> {
        include!("../../src/claims.rs")
    }
}

#[kani::proof]
#[kani::unwind(11)]
fn page_claims_preserve_multiplicity() {
    let [map, d, e, a, b, c, f]: [u32; 7] = kani::any();
    let reader = Reader {
        bytes: &Header { map, directory: [d, e] },
        block_size: super::BlockSize(64),
        streams: [Some((128, [a, b])), Some((128, [c, f]))],
    };
    let pages = [map, d, e, a, b, c, f];
    // In ten pages, three are reserved and seven are claimed explicitly.
    // A bijection with the remaining pages is therefore necessary and sufficient.
    let mut valid = true;
    for i in 0..7 {
        valid &= (3..10).contains(&pages[i]);
        for j in 0..i {
            valid &= pages[i] != pages[j];
        }
    }
    let actual = reader.unaliased().is_some();
    assert!(actual == valid);
    kani::cover!(actual && map == 9, "last page holds both directory pointers");
    // Make each negative witness fail for exactly the named reason.
    let directory = map == 3 && d == 4 && e == 5;
    let streams = a == 6 && b == 7 && c == 8 && f == 9;
    kani::cover!(!actual && directory && a == 6 && b == 6 && c == 8 && f == 9, "within-stream duplicate");
    kani::cover!(!actual && directory && a == 6 && b == 7 && c == 7 && f == 9, "streams share a page");
    kani::cover!(!actual && directory && a == 6 && b == 7 && c == 8 && f == 4, "stream aliases metadata");
    kani::cover!(!actual && map == 3 && d == 4 && e == u32::MAX && streams, "invalid directory page");
    kani::cover!(!actual && map == 3 && d == 3 && e == 5 && streams, "directory aliases map");
    kani::cover!(!actual && map == 2 && d == 4 && e == 5 && streams, "map aliases reserved page");
}
