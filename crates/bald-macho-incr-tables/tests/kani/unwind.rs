use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_core::{OutSec, SectionExtent};

// Use single-byte segment and section names to bound string comparison.
// Two segment commands in the immutable image. The first section has the
// right name but the wrong segment. The second has only the right segment.
struct Segment {
    command: usize,
}
struct Section {
    segname: &'static str,
    sectname: &'static str,
}
struct OutputImage {
    head: [u8; 416],
    segments: [Segment; 2],
    sections: [Section; 3],
}

// Observe every write. The overlay supplies the latest header and
// retains one arbitrary byte of the entire reserved output range.
type Overlay<'f, 'i> = File;
struct File {
    header: [u8; 8],
    probe: usize,
    byte: Option<u8>,
}
impl File {
    fn write(&mut self, at: u64, bytes: &[u8]) -> Option<()> {
        if at == 424 {
            assert!(bytes.len() == 76 && self.byte.is_none());
            self.byte = Some(bytes[self.probe]);
        } else {
            assert!(at == 376 && self.byte.is_some());
            self.header.copy_from_slice(bytes);
        }
        Some(())
    }
    fn peek(&self, at: u64, len: usize) -> Option<Vec<u8>> {
        assert!(at == 376 && len == 8);
        Some(self.header.to_vec())
    }
}

include!("../../src/unwind/publish.rs");

#[kani::proof]
#[kani::unwind(4)]
fn rewritten_unwind_table_is_visible_in_full_and_reserve_is_zeroed() {
    let mut image = OutputImage {
        head: [0; 416],
        segments: [Segment { command: 32 }, Segment { command: 184 }],
        sections: [
            Section { segname: "D", sectname: "U" },
            Section { segname: "T", sectname: "X" },
            Section { segname: "T", sectname: "U" },
        ],
    };
    image.head[96..100].copy_from_slice(&1u32.to_le_bytes());
    image.head[248..252].copy_from_slice(&2u32.to_le_bytes());
    image.head[376..384].copy_from_slice(&68u64.to_le_bytes());
    let advertised = kani::any_where(|n: &u64| *n <= 76);
    let probe = kani::any_where(|i: &usize| *i < 76);
    let mut file = File { header: advertised.to_le_bytes(), probe, byte: None };
    let section = OutSec {
        segname: "T".into(),
        sectname: "U".into(),
        flags: 0,
        align_pow2: 2,
        extent: SectionExtent::checked(76, 76 - advertised).unwrap(),
        addr: 424,
        offset: 424,
        zerofill: false,
        reserved1: 0,
        reserved2: 0,
        parts: vec![],
    };
    let size = if kani::any() {
        74
    } else if kani::any() {
        76
    } else {
        84
    };
    let byte: u8 = kani::any();
    let mut table = Vec::with_capacity(84);
    table.extend_from_slice(&[byte; 84][..size]);
    // Let the observed position differ from every other input position.
    // This includes uniform tables and makes a misplaced byte observable.
    let marker: u8 = kani::any();
    if probe < size {
        table[probe] = marker;
    }
    let expected = if probe < size { marker } else { 0 };
    let accepted = publish_table(&image, &mut file, &section, table).is_ok();
    assert!(accepted == (size <= 76));
    let published = u64::from_le_bytes(file.header);
    let visible = if accepted { advertised.max(size as u64) } else { advertised };
    assert!(published == visible);
    assert!(file.byte == accepted.then_some(expected));
    kani::cover!(accepted && probe == 1 && marker != byte, "the first two payload bytes differ");
    kani::cover!(size == 76 && advertised == 68 && probe == 75, "table grows to the final reserved byte");
    kani::cover!(size == 74 && advertised == 76 && probe == 75, "larger estimate retained with zero padding");
    kani::cover!(size == 74 && advertised == 0, "zero placement cursor repaired");
    kani::cover!(size == 84 && probe == 0, "oversize table rejected before writing");
}
