use bald_input_archive::{lto_module_name, parse_archive_at_path_with_stats};
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;

#[test]
fn repeated_thin_members_keep_physical_lto_offsets() {
    let dir = tempfile::tempdir().unwrap();
    let entries = [("first.o", b"BC\xc0\xde"), ("native.o", b"\x7fELF"), ("second.o", b"\xde\xc0\x17\x0b")];
    let size = 24 << 10;
    for (name, magic) in entries {
        let mut bytes = vec![0; size];
        bytes[..4].copy_from_slice(magic);
        std::fs::write(dir.path().join(name), bytes).unwrap();
    }
    let mut bytes = b"!<thin>\n".to_vec();
    for (name, _) in entries.into_iter().cycle().take(96) {
        let header = format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", format!("{name}/"), 0, 0, 0, "100644", size);
        assert_eq!(header.len(), 60);
        bytes.extend_from_slice(header.as_bytes());
    }
    let path = dir.path().join("lib.a");
    for (workers, lld) in [(1, false), (4, true)] {
        let storage = LinkStorage::new();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let context = InputContext::new(&storage, Default::default(), false, false, None)
            .with_lld(lld)
            .with_read_cutoff(None, Some(workers));
        let members = bald_test_support_par::install(&pool, |par| {
            context.limit_reads_to_pool(par);
            parse_archive_at_path_with_stats(par, &context, "lib.a", &path, &bytes, true, 0, false)
        })
        .unwrap();
        assert_eq!(members.members().len(), 96);
        for (i, member) in members.members().iter().enumerate() {
            let (name, magic) = entries[i % entries.len()];
            assert_eq!(&member.data[..4], magic);
            let expected =
                if name == "native.o" { format!("lib.a({name})") } else { format!("lib.a({name} at {})", 8 + i * 60) };
            assert_eq!(lto_module_name(member.name, false), expected);
        }
    }
}
