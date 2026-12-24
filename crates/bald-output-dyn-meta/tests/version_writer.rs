//! Complete output buffers compared with Lean by verification/dyn_writer_native.py.
use bald_address_domains::FileOffset;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{DynStringOffset, VerDef, VerNeed, VersionRequirement};
use bald_output_dyn_meta::{VersionLayout, write_version_tables};
use bald_parallel_write::image::ImageMut;

fn section(at: usize, size: usize) -> OutputSection {
    OutputSection {
        offset: FileOffset::new(at as u64),
        inputs: bald_output_section_bits::HostedInputs::NONE,
        ..bald_test_support_output_section::section(b"", 0, 0, size as u64, 1, 0)
    }
}

fn offset(value: usize) -> DynStringOffset {
    DynStringOffset::from_usize_unchecked(value)
}

#[test]
fn version_writer() {
    for count in 0..=5 {
        let symbols = [0, 1, 2, 0x8003, 0x7fff, 0xffff];
        let needs: Vec<_> = (0..count)
            .map(|i| VerNeed {
                soname_off: offset(0x01020304 + i),
                auxes: (0..=i)
                    .map(|j| VersionRequirement {
                        hash: 0x10203040 + i as u32,
                        flags: (j as u16 % 2) * 2,
                        index: 0x1122 + j as u16,
                        name: offset(0xfedcba98 - j),
                    })
                    .collect(),
            })
            .collect();
        let defs: Vec<_> = (0..count)
            .map(|i| VerDef {
                ndx: (i + 1) as u16,
                flags: u16::from(i == 0),
                hash: 0x3456789a + i as u32,
                name_off: offset(0xaabbccdd + i),
                parent_name_offsets: (0..i).map(|j| offset(0x01234567 + j)).collect(),
            })
            .collect();
        let vs = (count + 1) * 2;
        let vn = 16 * count + 8 * count * (count + 1);
        let vd = 28 * count + 4 * count * count.saturating_sub(1);
        let offsets = [3, 8 + vs, 15 + vs + vn];
        let sections = [section(offsets[0], vs), section(offsets[1], vn), section(offsets[2], vd)];
        let write = |out: &mut [u8], sections: &[OutputSection]| {
            write_version_tables(
                &mut ImageMut::new(out),
                VersionLayout {
                    outsecs: sections,
                    gnu_version_sec: Some(OutputSectionId::from_u32(0)),
                    gnu_version_r_sec: Some(OutputSectionId::from_u32(1)),
                    gnu_version_d_sec: Some(OutputSectionId::from_u32(2)),
                    versym: &symbols[..=count],
                    verneeds: &needs,
                    verdefs: &defs,
                },
            )
        };
        let mut buf = vec![0xa5; 26 + vs + vn + vd];
        write(&mut buf, &sections).unwrap();
        assert_eq!(&buf[..3], &[0xa5; 3]);
        assert_eq!(&buf[3 + vs..offsets[1]], &[0xa5; 5]);
        assert_eq!(&buf[offsets[1] + vn..offsets[2]], &[0xa5; 7]);
        assert_eq!(&buf[offsets[2] + vd..], &[0xa5; 11]);
        println!("dyn-writer {count} {buf:?}");
        for i in 0..3 {
            if sections[i].size == 0 {
                continue;
            }
            let mut short = sections.clone();
            short[i].size -= 1;
            let mut failed = vec![0xa5; buf.len()];
            assert!(write(&mut failed, &short).is_err());
            assert!(failed[offsets[i]..].iter().all(|&b| b == 0xa5));
        }
    }
}
