use super::{Arch, OutSec, OutputSectionId, SegmentInputs, write_segment_with_sects};
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_core::SectionExtent;

#[expect(dead_code, reason = "Kani stub")]
fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected diagnostic")
}

#[expect(dead_code, reason = "Kani stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic for valid input")
}

#[expect(dead_code, reason = "Kani stub")]
fn unexpected_error(_: &mut anyhow::Error) {
    panic!("unexpected error for valid input")
}

fn section(name: &str, size: u64, tail: u64, addr: u64, offset: Option<u32>) -> OutSec {
    let zerofill = offset.is_none();
    OutSec {
        segname: "__DATA".into(),
        sectname: name.into(),
        flags: u32::from(zerofill),
        align_pow2: 0,
        extent: SectionExtent::checked(size, tail).unwrap(),
        addr,
        offset: offset.unwrap_or(0),
        zerofill,
        reserved1: 0,
        reserved2: 0,
        parts: Vec::new(),
    }
}

fn check(arch: Arch, (base, offset): (u64, u32), data: u64, zero: u64, a: u64, b: u64) {
    let wide = !matches!(arch, Arch::Arm);
    let total = data + zero;
    let sections = [section("__z", zero, b, base + data, None), section("__d", data, a, base, Some(offset))];
    let segment = SegmentInputs {
        name: "__DATA",
        vmaddr: base,
        vmsize: total,
        fileoff: u64::from(offset),
        filesize: data,
        maxprot: 3,
        initprot: 3,
        flags: 0,
        members: &[OutputSectionId::from_usize_unchecked(1), OutputSectionId::from_usize_unchecked(0)],
    };
    let mut output = [0xa5; 232];
    let mut end = 0;
    assert!(write_segment_with_sects(&mut output, &mut end, &sections, arch, &segment).is_ok());
    let (head, stride, word) = if wide { (72, 80, 8) } else { (56, 68, 4) };
    let read = |at| if wide { read_u64_le(&output, at).unwrap() } else { u64::from(read_u32_le(&output, at).unwrap()) };
    assert!(end == head + 2 * stride && read_u32_le(&output, 4) == Some(end as u32));
    assert!(read(24) == base && read(24 + 2 * word) == u64::from(offset));
    assert!(read(24 + word) == total && read(24 + 3 * word) == data);
    for (i, addr, size, tail, offset) in [(0, base, data, a, offset), (1, base + data, zero, b, 0)] {
        let at = head + i * stride + 32;
        assert!(read(at) == addr);
        let published = read(at + word);
        assert!(published == size - tail);
        assert!(read_u32_le(&output, at + 2 * word) == Some(offset));
    }
}

// Decode the wire fields independently of the writer's structs and size
// helpers. Reversing storage order makes the segment member IDs significant.
#[kani::proof]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::unwind(3)]
fn segment_sizes_reserve_space_but_section_headers_hide_private_tails() {
    let wide: bool = kani::any();
    let (data, zero, a, b): (u64, u64, u64, u64) = kani::any();
    kani::assume(a <= data && b <= zero);
    let Some(total) = data.checked_add(zero) else { return };
    // Mach-O section file offsets stay 32 bits even in a 64-bit image.
    // Segment addresses and sizes use the selected architecture's width.
    let (base, offset): (u64, u32) = kani::any();
    let limit = if wide { u64::MAX } else { u64::from(u32::MAX) };
    kani::assume(total <= limit && base <= limit - total && u64::from(offset) <= limit - data);
    if wide {
        check(Arch::Arm64, (base, offset), data, zero, a, b);
    } else {
        check(Arch::Arm, (base, offset), data, zero, a, b);
    }
    kani::cover!(wide && base > u64::from(u32::MAX) && offset == 4096 && data > a, "high VM address, low file offset");
    kani::cover!(!wide && base < u64::from(offset) && data > a, "narrow file offset exceeds VM address");
    kani::cover!(wide && a > 0 && data - a > u64::from(u32::MAX), "wide initialized section with reserve");
    kani::cover!(!wide && a > 0 && b > 0 && zero > b, "both narrow sections have reserve");
    kani::cover!(wide && b > 0 && b == zero, "entire zerofill allocation private");
    kani::cover!(a == 0 && b == 0 && data > 0 && zero > 0, "no private bytes");
}
