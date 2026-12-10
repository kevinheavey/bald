#![cfg(kani)]

#[allow(dead_code, reason = "includes the production detector and functions referenced by Kani stubs")]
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

    fn no_definition(definitions: &[PathBuf], path: &Path) -> bool {
        assert!(definitions.is_empty());
        member_kind(path);
        false
    }

    fn unexpected_header(_: &[u8]) -> HeaderEvidence {
        panic!("an archive envelope reached loose-object classification")
    }

    fn unexpected_parallel_read(
        _: Option<&Path>,
        _: &[Input<'_>],
        _: &[PathBuf],
        _: Option<InputRemap<'_>>,
        _: usize,
    ) -> Vec<Option<std::io::Result<Header>>> {
        panic!("two inputs reached parallel header reading")
    }

    fn file_input(name: &'static str) -> Input<'static> {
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
        let inputs = [file_input(FIRST[first]), file_input(SECOND[second])];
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

    use std::sync::atomic::{AtomicUsize, Ordering};
    static MIXED_HEADER_READS: AtomicUsize = AtomicUsize::new(0);

    fn no_mixed_definition(definitions: &[PathBuf], _: &Path) -> bool {
        assert!(definitions.is_empty());
        false
    }

    fn mixed_header(
        root: Option<&Path>,
        path: &Path,
        remap: Option<InputRemap<'_>>,
        _: usize,
    ) -> std::io::Result<Header> {
        assert!(root.is_none() && remap.is_none());
        MIXED_HEADER_READS.fetch_add(1, Ordering::Relaxed);
        let mut header = [0u8; 64];
        let length = match path.as_os_str().as_encoded_bytes() {
            b"a" => {
                header[..8].copy_from_slice(bald_ar::ARCHIVE_MAGIC);
                8
            }
            b"t" => {
                header[..8].copy_from_slice(bald_ar::THIN_MAGIC);
                8
            }
            b"e" => {
                header[..6].copy_from_slice(b"\x7fELF\x02\x01");
                header[18] = 62;
                20
            }
            b"m" => {
                header[..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
                4
            }
            b"c" => {
                header[..2].copy_from_slice(&[0x64, 0x86]);
                20
            }
            b"w" => {
                header[..4].copy_from_slice(b"\0asm");
                4
            }
            _ => panic!("unexpected file"),
        };
        Ok((header, length))
    }

    fn unexpected_members<'a, const COFF_MACHINE: bool>(
        _: Option<&Path>,
        _: &'a Path,
        _: &mut Metadata<COFF_MACHINE>,
        _: Option<InputRemap<'_>>,
        _: (bool, usize),
    ) -> Detection<'a> {
        panic!("a recognized loose object must decide before archive member lookup");
    }

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::stub(read_remapped_header, mixed_header)]
    #[kani::stub(is_module_definition_input, no_mixed_definition)]
    #[kani::stub(archive_input_format, unexpected_members)]
    #[kani::stub(read_headers, unexpected_parallel_read)]
    fn first_nonbinary_loose_object_selects_the_backend_before_archive_members() {
        const NAMES: [&str; 4] = ["e", "m", "c", "w"];
        const FORMATS: [InputFormat; 4] = [InputFormat::Elf, InputFormat::Macho, InputFormat::Coff, InputFormat::Wasm];
        let first = usize::from(kani::any::<u8>() & 3);
        let second = usize::from(kani::any::<u8>() & 3);
        let binary = kani::any();
        let slot = usize::from(kani::any::<u8>() % 3);
        let archive = file_input(if kani::any() { "a" } else { "t" });
        let mut one = file_input(NAMES[first]);
        one.binary = binary;
        let two = file_input(NAMES[second]);
        let inputs = match slot {
            0 => [archive, one, two],
            1 => [one, archive, two],
            _ => [one, two, archive],
        };
        let expected = FORMATS[if binary { second } else { first }];
        let (detected, arch) = detect_with_elf_arch(None, &inputs, &[]);
        assert!(matches!(detected, Detection::Recognized(fmt) if fmt == expected));
        assert_eq!(arch, (expected == InputFormat::Elf).then_some(ElfArch::X86_64));
        let archive_before_winner = slot == 0 || (slot == 1 && binary);
        assert_eq!(MIXED_HEADER_READS.load(Ordering::Relaxed), 1 + usize::from(archive_before_winner));
        kani::cover!(slot == 0 && binary && first != second && expected == InputFormat::Coff);
        kani::cover!(slot == 1 && binary && first != second && expected == InputFormat::Elf);
        kani::cover!(slot == 2 && !binary && first != second && expected == InputFormat::Wasm);
    }

    fn missing_or_object(
        root: Option<&Path>,
        path: &Path,
        remap: Option<InputRemap<'_>>,
        position: usize,
    ) -> std::io::Result<Header> {
        if matches!(path.as_os_str().as_encoded_bytes(), b"x" | b"y") {
            MIXED_HEADER_READS.fetch_add(1, Ordering::Relaxed);
            Err(std::io::ErrorKind::NotFound.into())
        } else {
            mixed_header(root, path, remap, position)
        }
    }

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::stub(read_remapped_header, missing_or_object)]
    #[kani::stub(is_module_definition_input, no_mixed_definition)]
    #[kani::stub(archive_input_format, unexpected_members)]
    #[kani::stub(read_headers, unexpected_parallel_read)]
    fn auto_lld_defers_a_missing_header_to_the_first_eligible_backend() {
        let slot = usize::from(kani::any::<u8>() % 3);
        let fmt = usize::from(kani::any::<u8>() & 3);
        let (lld, open_target, binary): (bool, bool, bool) = kani::any();
        const NAMES: [&str; 4] = ["e", "c", "m", "w"];
        const FORMATS: [InputFormat; 4] = [InputFormat::Elf, InputFormat::Coff, InputFormat::Macho, InputFormat::Wasm];
        let mut object = file_input(NAMES[fmt]);
        object.binary = binary;
        let x = file_input("x");
        let y = file_input("y");
        let inputs = match slot {
            0 => [object, x, y],
            1 => [x, object, y],
            _ => [x, y, object],
        };
        let (result, arch, _) = detect_with_remap(None, &inputs, &[], None, DetectFlags { lld, open_target });
        let choose = !binary && (slot == 0 || lld && open_target);
        if choose {
            assert!(matches!(result, Detection::Recognized(format) if format == FORMATS[fmt]));
            assert_eq!(arch.is_some(), fmt == 0);
        } else {
            let Detection::Unreadable(error) = result else { panic!("first missing name was lost") };
            assert_eq!(error.path.as_os_str().as_encoded_bytes(), b"x");
        }
        let reads = if choose {
            slot + 1
        } else if lld && open_target {
            2
        } else {
            1
        };
        assert_eq!(MIXED_HEADER_READS.load(Ordering::Relaxed), reads);
        kani::cover!(choose && slot == 2 && fmt == 3, "Wasm owns both earlier missing files");
        kani::cover!(binary && lld && open_target, "a binary payload cannot claim a failed link");
        kani::cover!(!open_target && !choose && !binary, "a fixed target stops on its first missing file");
    }
}
