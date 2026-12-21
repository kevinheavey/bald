use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_import::{Needed, plan, plan_mixed, write, write_into};
fn imports() -> Vec<Needed> {
    vec![Needed {
        dll: "kernel32.dll".into(),
        symbol: "ExitProcess".into(),
        name: "ExitProcess".into(),
        hint: 7,
        by_ordinal: false,
    }]
}
#[test]
fn rejects_rva_overflow_without_touching_mixed_output() {
    let plan = plan(&imports(), 8).unwrap();
    let mut bytes = vec![0xa5; usize::try_from(plan.size).unwrap()];
    let before = bytes.clone();
    let error = write_into(&plan, u64::from(u32::MAX), &mut bytes).unwrap_err();
    assert!(error.to_string().contains("exceeds u32"), "{error}");
    assert_eq!(bytes, before);
}

#[test]
fn rejects_short_buffers_and_overflowing_mixed_plans() {
    let plan = plan(&imports(), 8).unwrap();
    let error = write_into(&plan, 0, &mut []).unwrap_err();
    assert!(error.to_string().contains("buffer"), "{error}");

    let error = plan_mixed(&imports(), u64::MAX, 0, 0, 8, false).err().expect("overflowing mixed plan should fail");
    assert!(error.to_string().contains("overflows u64"), "{error}");
}

#[test]
fn empty_import_set_has_no_table() {
    let plan = plan(&[], 8).unwrap();
    assert_eq!((plan.size, plan.dir_size, plan.iat_size), (0, 0, 0));
    assert!(write(&plan, u64::MAX).unwrap().is_empty());
}

#[test]
fn dll_aliases_merge_without_alphabetizing_descriptors() {
    let mut needed = imports();
    needed[0].dll = "z.dll".into();
    let mut second = needed[0].clone();
    second.dll = "a.dll".into();
    second.symbol = "second".into();
    let mut alias = needed[0].clone();
    alias.dll = "Z.DLL".into();
    alias.symbol = "alias".into();
    needed.extend([second, alias]);
    let plan = plan(&needed, 8).unwrap();
    assert_eq!(plan.dir_size, 60); // two DLLs and the terminating descriptor
    let bytes = write(&plan, 0).unwrap();
    let names: Vec<_> = [12, 32]
        .map(|at| {
            let offset = Le::get_at::<u32>(&bytes, at) as usize;
            let name = &bytes[offset..];
            &name[..name.iter().position(|&byte| byte == 0).unwrap()]
        })
        .into_iter()
        .collect();
    assert_eq!(names, [b"z.dll".as_slice(), b"a.dll"]);
}

#[test]
fn dll_names_are_byte_aligned_while_hint_names_remain_word_aligned() {
    for width in [4, 8] {
        let mut needed = imports();
        needed[0].dll = "aa.dll".into(); // Seven bytes including the terminator.
        let mut second = needed[0].clone();
        second.dll = "b.dll".into();
        second.symbol = "__imp_second".into();
        needed.push(second);
        let plan = bald_pe_import::plan(&needed, width).unwrap();
        let bytes = bald_pe_import::write(&plan, 0x1000).unwrap();
        let word = |at: usize| Le::get_at::<u32>(&bytes, at) as usize;
        let first_name = word(12) - 0x1000;
        let second_name = word(32) - 0x1000;
        assert_eq!(second_name, first_name + 7);
        assert_eq!(&bytes[first_name..first_name + 7], b"aa.dll\0");
        assert_eq!(&bytes[second_name..second_name + 6], b"b.dll\0");
        for descriptor in [0, 20] {
            let lookup = word(descriptor) - 0x1000;
            let hint_name = word(lookup) - 0x1000;
            assert_eq!(hint_name % 2, 0);
        }
    }
}

#[test]
fn import_planners_reject_invalid_widths_even_for_empty_tables() {
    for width in [0, 1, 2, 3, 16] {
        assert!(plan(&[], width).is_err());
        assert!(bald_pe_import::plan_gnu(&[], width).is_err());
        assert!(plan_mixed(&imports(), 40, 96, 144, width, false).is_err());
    }
}

#[test]
fn mixed_import_overlay_uses_the_planned_thunk_width() {
    for width in [4, 8] {
        let mut table = plan_mixed(&imports(), 40, 96, 144, width, false).unwrap();
        assert_eq!(table.entry_width(), width);
        table.set_descriptor_offset(0, 0);
        let mut bytes = vec![0xa5; table.size as usize];
        write_into(&table, 0, &mut bytes).unwrap();
        assert_eq!(Le::get_at::<u32>(&bytes, 0), 144);
        assert_eq!(Le::get_at::<u32>(&bytes, 16), 96);
        assert!(bytes[20..60].iter().all(|&byte| byte == 0xa5));
        assert_eq!(&bytes[60..80], &[0; 20]);
        let end = 96 + 2 * width as usize;
        assert_eq!(&bytes[96..end], &bytes[144..144 + 2 * width as usize]);
        assert!(bytes[end..144].iter().all(|&byte| byte == 0xa5));
    }
}

#[test]
fn empty_gnu_directory_retains_the_planned_thunk_width() {
    for (width, size) in [(4, 20), (8, 24)] {
        let empty = bald_pe_import::plan_gnu(&[], width).unwrap();
        assert_eq!((empty.entry_width(), empty.dir_size, empty.iat_size), (width, size, 0));
    }
}
