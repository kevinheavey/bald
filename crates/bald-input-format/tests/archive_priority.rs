#![cfg(kani)]

mod detector {
    // Use the production module so its private I/O boundary can be modeled.
    include!("../src/lib.rs");

    fn member_kind(path: &Path) -> u8 {
        let bytes = path.as_os_str().as_encoded_bytes();
        assert_eq!(bytes.len(), 1);
        let kind = bytes[0].to_ascii_lowercase();
        assert!(matches!(kind, b'e' | b'b' | b'c' | b'w'));
        kind
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn fixture_header(
        root: Option<&Path>,
        path: &Path,
        remap: Option<InputRemap<'_>>,
        position: usize,
    ) -> std::io::Result<Header> {
        assert!(root.is_none() && remap.is_none());
        assert_eq!(position, usize::from(path.as_os_str().as_encoded_bytes()[0].is_ascii_uppercase()));
        let mut bytes = [0; 64];
        bytes[..8].copy_from_slice(bald_ar::ARCHIVE_MAGIC);
        Ok((bytes, if member_kind(path) == b'e' { 8 } else { 64 }))
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn fixture_members<'a, const COFF_MACHINE: bool>(
        root: Option<&Path>,
        path: &'a Path,
        _: &mut Metadata<COFF_MACHINE>,
        remap: Option<InputRemap<'_>>,
        (lld, position): (bool, usize),
    ) -> Detection<'a> {
        assert!(root.is_none() && remap.is_none() && !lld && !COFF_MACHINE);
        assert_eq!(position, usize::from(path.as_os_str().as_encoded_bytes()[0].is_ascii_uppercase()));
        match member_kind(path) {
            b'e' => Detection::Unknown { path: Some(path) },
            b'b' => Detection::AmbiguousBitcode { path },
            b'c' => Detection::Recognized(InputFormat::Coff),
            b'w' => Detection::Recognized(InputFormat::Wasm),
            _ => unreachable!(),
        }
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn no_definition(definitions: &[PathBuf], path: &Path) -> bool {
        assert!(definitions.is_empty());
        member_kind(path);
        false
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_header(_: &[u8]) -> HeaderEvidence {
        panic!("an archive envelope reached loose-object classification")
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_parallel_read(
        _: Option<&Path>,
        _: &[Input<'_>],
        _: &[PathBuf],
        _: Option<InputRemap<'_>>,
        _: usize,
    ) -> Vec<Option<std::io::Result<Header>>> {
        panic!("two inputs reached parallel header reading")
    }

    fn archive_input(name: &'static str) -> Input<'static> {
        Input {
            kind: InputKind::File(name.into()),
            direct: true,
            script_applied: false,
            as_needed: false,
            copy_needed: false,
            whole_archive: false,
            weak: false,
            lazy: false,
            binary: false,
            link_static: false,
            group: 0,
        }
    }

    #[kani::proof]
    #[kani::stub(read_remapped_header, fixture_header)]
    #[kani::stub(archive_input_format, fixture_members)]
    #[kani::stub(is_module_definition_input, no_definition)]
    #[kani::stub(header_evidence, unexpected_header)]
    #[kani::stub(read_headers, unexpected_parallel_read)]
    #[kani::unwind(10)]
    fn two_archives_choose_the_first_concrete_format_then_bitcode_then_unknown() {
        const FIRST: [&str; 4] = ["e", "b", "c", "w"];
        const SECOND: [&str; 4] = ["E", "B", "C", "W"];
        let first = usize::from(kani::any::<u8>() & 3);
        let second = usize::from(kani::any::<u8>() & 3);
        let inputs = [archive_input(FIRST[first]), archive_input(SECOND[second])];
        let (detected, _) = detect_with_elf_arch(None, &inputs, &[]);
        let expected = if first >= 2 {
            first
        } else if second >= 2 {
            second
        } else {
            first.max(second)
        };
        let actual = match detected {
            Detection::Unknown { path } => {
                assert_eq!(path.unwrap().as_os_str().as_encoded_bytes(), b"e");
                0
            }
            Detection::AmbiguousBitcode { path } => {
                let expected_path = if first == 1 { b"b" } else { b"B" };
                assert_eq!(path.as_os_str().as_encoded_bytes(), expected_path);
                1
            }
            Detection::Recognized(InputFormat::Coff) => 2,
            Detection::Recognized(InputFormat::Wasm) => 3,
            _ => panic!("archive fixtures cannot select this outcome"),
        };
        assert_eq!(actual, expected);
        kani::cover!(first < 2 && second >= 2 && actual == second);
        kani::cover!(first >= 2 && second >= 2 && first != second && actual == first);
        kani::cover!(first == 0 && second == 1 && actual == 1);
    }
}
