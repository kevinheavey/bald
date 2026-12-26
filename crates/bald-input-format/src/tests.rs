use super::{
    Detection, ElfArch, HeaderEvidence, InputFormat, Metadata, SERIAL_HEADERS, archive_input_format, coff_archive,
    detect_paths, detect_with_elf_arch, elf_header_arch, elf_header_dense, header_evidence, read_headers,
};
use bald_args_common::{Input, InputKind};
use bald_binary_read::endian::{ByteOrder, Le};
use std::path::PathBuf;

/// Determine the backend once. Archives are skipped while looking for an
/// ordinary object because the same `!<arch>` magic is used by every format;
/// only an archive-only invocation needs the member fallback.
fn detect<'input>(inputs: &'input [Input<'_>], pe_definitions: &[PathBuf]) -> Detection<'input> {
    bald_test_support_par::par(|par| detect_with_elf_arch(par, None, inputs, pe_definitions)).0
}

#[test]
fn dense_metadata_hint_handles_both_widths_and_byte_orders() {
    for class in [1, 2] {
        for order in [1, 2] {
            let mut header = [0u8; 64];
            header[..4].copy_from_slice(&bald_elf_types::ELF_MAGIC);
            header[4] = class;
            header[5] = order;
            let at = if class == 1 { 48 } else { 60 };
            for (count, dense) in [(0u16, false), (8_191, false), (8_192, true), (65_535, true)] {
                let pair = if order == 1 { count.to_le_bytes() } else { count.to_be_bytes() };
                header[at..at + 2].copy_from_slice(&pair);
                assert_eq!(elf_header_dense(&header), dense);
            }
            if class == 2 {
                assert!(!elf_header_dense(&header[..56]));
            }
            header[at..at + 2].fill(0);
            header[if class == 1 { 32 } else { 40 }] = 1;
            assert!(elf_header_dense(&header), "extended count is conservatively dense");
            header[0] = 0;
            assert!(!elf_header_dense(&header));
        }
    }
}

use bald_macho_types as macho;

#[test]
fn elf_arch_hint_respects_byte_order_and_truncated_headers() {
    let mut header = [0u8; 20];
    header[..4].copy_from_slice(&bald_elf_types::ELF_MAGIC);
    header[4] = 2;
    for endian in [1, 2] {
        header[5] = endian;
        let machine =
            if endian == 1 { bald_elf_types::EM_RISCV.to_le_bytes() } else { bald_elf_types::EM_RISCV.to_be_bytes() };
        header[18..20].copy_from_slice(&machine);
        assert_eq!(elf_header_arch(&header), Some(ElfArch::Riscv64));
        for len in 0..20 {
            assert_eq!(elf_header_arch(&header[..len]), None);
        }
    }
    header[5] = 0;
    assert_eq!(elf_header_arch(&header), None);
}

#[test]
fn retains_elf_arch_for_direct_objects_and_archive_only_links() {
    let dir = tempfile::tempdir().unwrap();
    let mut header = [0u8; 20];
    header[..4].copy_from_slice(&bald_elf_types::ELF_MAGIC);
    header[4] = 2;
    header[5] = 1;
    Le::put_at::<u16>(&mut header, 18, bald_elf_types::EM_RISCV);
    for archived in [false, true] {
        let path = dir.path().join(if archived { "only.a" } else { "input.o" });
        let data = if archived { ar_with_member(&header) } else { header.to_vec() };
        std::fs::write(&path, data).unwrap();
        let path_arg = path.display().to_string();
        let args = bald_test_support_par::par(|par| bald_args::parse(par, [path_arg.as_str()].into_iter()))
            .unwrap()
            .continue_value()
            .unwrap();
        let (detection, arch) =
            bald_test_support_par::par(|par| detect_with_elf_arch(par, None, &args.common.inputs, &[]));
        assert!(matches!(detection, Detection::Recognized(InputFormat::Elf)));
        assert_eq!(arch, Some(ElfArch::Riscv64));
    }
}

#[test]
fn binary_payloads_do_not_select_a_backend_or_require_unmapped_paths() {
    let dir = tempfile::tempdir().unwrap();
    let raw = dir.path().join("blob");
    std::fs::write(&raw, macho::MH_MAGIC_64.to_le_bytes()).unwrap();
    let name = raw.to_str().unwrap();
    let args = bald_test_support_par::par(|par| bald_args::parse(par, ["-b", "binary", name].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    assert!(matches!(detect(&args.common.inputs, &[]), Detection::Unknown { path: None }));
    // Include the parallel-header tail: the unreadable logical name may
    // be valid after the loader applies a remap during reproduction.
    let mut inputs = vec![args.common.inputs[0].clone(); 256];
    for input in &mut inputs {
        input.kind = InputKind::File("missing-but-remapped".into());
    }
    assert!(matches!(detect(&inputs, &[]), Detection::Unknown { path: None }));
    let headers = read_headers(None, &inputs[SERIAL_HEADERS..], &[], None);
    assert_eq!(headers.len(), inputs.len() - SERIAL_HEADERS);
    assert!(headers.iter().all(Option::is_none));
    let native = dir.path().join("native.o");
    std::fs::write(&native, bald_elf_types::ELF_MAGIC).unwrap();
    let args = bald_test_support_par::par(|par| bald_args::parse(par, [native.to_str().unwrap()].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    inputs.extend(args.common.inputs);
    assert!(matches!(detect(&inputs, &[]), Detection::Recognized(InputFormat::Elf)));
}

fn ar_with_member(body: &[u8]) -> Vec<u8> {
    let mut archive = bald_ar::ARCHIVE_MAGIC.to_vec();
    let mut header = [b' '; 60];
    header[..4].copy_from_slice(b"x.o/");
    let size = body.len().to_string();
    header[48..48 + size.len()].copy_from_slice(size.as_bytes());
    header[58..].copy_from_slice(b"`\n");
    archive.extend_from_slice(&header);
    archive.extend_from_slice(body);
    if body.len() & 1 != 0 {
        archive.push(b'\n');
    }
    archive
}

#[expect(clippy::wildcard_enum_match_arm)]
fn archived_format(body: &[u8]) -> InputFormat {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("only.a");
    std::fs::write(&path, ar_with_member(body)).unwrap();
    match bald_test_support_par::par(|par| {
        archive_input_format(par, None, &path, &mut Metadata::<false>::default(), None, (false, 0))
    }) {
        Detection::Recognized(format) => format,
        other => panic!("expected recognized archive, got {other:?}"),
    }
}

#[test]
fn recognizes_supported_object_headers() {
    let mut coff_header = [0u8; 20];
    Le::put_at::<u16>(&mut coff_header, 0, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
    assert_eq!(header_evidence(&bald_elf_types::ELF_MAGIC), HeaderEvidence::Recognized(InputFormat::Elf));
    assert_eq!(header_evidence(&macho::MH_MAGIC_64.to_le_bytes()), HeaderEvidence::Recognized(InputFormat::Macho));
    assert_eq!(header_evidence(&coff_header), HeaderEvidence::Recognized(InputFormat::Coff));
    assert_eq!(header_evidence(b"\0asm\x01\0\0\0"), HeaderEvidence::Recognized(InputFormat::Wasm));
    assert_eq!(header_evidence(b"#STUB\r\nname: dep"), HeaderEvidence::WasmStub);
    assert_eq!(header_evidence(b"#STUB is an ordinary comment"), HeaderEvidence::Unknown);
    assert_eq!(header_evidence(b"not an object"), HeaderEvidence::Unknown);
    assert_eq!(header_evidence(&[0; 64]), HeaderEvidence::Unknown);
    assert_eq!(header_evidence(b"BC\xc0\xde"), HeaderEvidence::Bitcode);
}

#[test]
fn archive_only_links_use_their_members_format() {
    let mut coff_header = [0u8; 20];
    Le::put_at::<u16>(&mut coff_header, 0, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
    assert_eq!(archived_format(&bald_elf_types::ELF_MAGIC), InputFormat::Elf);
    assert_eq!(archived_format(&macho::MH_MAGIC_64.to_le_bytes()), InputFormat::Macho);
    assert_eq!(archived_format(&coff_header), InputFormat::Coff);
    assert_eq!(archived_format(b"\0asm\x01\0\0\0"), InputFormat::Wasm);
}

#[test]
fn archive_members_outweigh_a_wasm_stub_marker() {
    let dir = tempfile::tempdir().unwrap();
    let stub = dir.path().join("stub.txt");
    let library = dir.path().join("native.a");
    std::fs::write(&stub, "#STUB\n").unwrap();
    std::fs::write(&library, ar_with_member(&bald_elf_types::ELF_MAGIC)).unwrap();
    let paths = [stub.as_path(), library.as_path()];
    assert_eq!(bald_test_support_par::par(|par| detect_paths(par, paths.into_iter())), Some(InputFormat::Elf));
    let args =
        bald_test_support_par::par(|par| bald_args::parse(par, paths.map(|path| path.to_str().unwrap()).into_iter()))
            .unwrap()
            .continue_value()
            .unwrap();
    assert!(matches!(detect(&args.common.inputs, &[]), Detection::Recognized(InputFormat::Elf)));
}

#[test]
fn import_only_library_is_coff() {
    let names = b"symbol\0fixture.dll\0";
    let mut short_import = vec![0u8; 20 + names.len()];
    Le::put_at::<u16>(&mut short_import, 2, 0xffffu16);
    Le::put_at::<u16>(&mut short_import, 6, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
    Le::put_at(&mut short_import, 12, names.len() as u32);
    Le::put_at::<u16>(&mut short_import, 18, coff_archive::IMPORT_NAME_NAME << 2);
    short_import[20..].copy_from_slice(names);
    assert_eq!(archived_format(&short_import), InputFormat::Coff);
}

#[test]
fn module_definitions_route_to_coff_without_hiding_later_objects() {
    let dir = tempfile::tempdir().unwrap();
    let definition = dir.path().join("exports.DEF");
    std::fs::write(&definition, "EXPORTS forwarded=KERNEL32.Sleep\n").unwrap();
    let def_arg = definition.display().to_string();
    let args = bald_test_support_par::par(|par| bald_args::parse(par, [def_arg.as_str()].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    assert!(matches!(detect(&args.common.inputs, &args.pe.definitions), Detection::Recognized(InputFormat::Coff)));

    let object = dir.path().join("input.obj");
    let mut coff_header = [0u8; 20];
    Le::put_at::<u16>(&mut coff_header, 0, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
    std::fs::write(&object, coff_header).unwrap();
    let object_arg = object.display().to_string();
    let args =
        bald_test_support_par::par(|par| bald_args::parse(par, [def_arg.as_str(), object_arg.as_str()].into_iter()))
            .unwrap()
            .continue_value()
            .unwrap();
    assert!(matches!(detect(&args.common.inputs, &args.pe.definitions), Detection::Recognized(InputFormat::Coff)));
}

#[test]
fn reports_unknown_unreadable_and_ambiguous_inputs_separately() {
    let dir = tempfile::tempdir().unwrap();
    let unknown = dir.path().join("script.ld");
    std::fs::write(&unknown, "SECTIONS {}\n").unwrap();
    let unknown_arg = unknown.display().to_string();
    let args = bald_test_support_par::par(|par| bald_args::parse(par, [unknown_arg.as_str()].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    assert!(matches!(
        detect(&args.common.inputs, &[]),
        Detection::Unknown { path: Some(path) } if path == unknown
    ));

    let bitcode = dir.path().join("input.bc");
    std::fs::write(&bitcode, b"BC\xc0\xde").unwrap();
    let bitcode_arg = bitcode.display().to_string();
    let args = bald_test_support_par::par(|par| bald_args::parse(par, [bitcode_arg.as_str()].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    assert!(matches!(
        detect(&args.common.inputs, &[]),
        Detection::AmbiguousBitcode { path } if path == bitcode
    ));

    let missing = dir.path().join("missing.o");
    let missing_arg = missing.display().to_string();
    let args = bald_test_support_par::par(|par| bald_args::parse(par, [missing_arg.as_str()].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    assert!(matches!(
        detect(&args.common.inputs, &[]),
        Detection::Unreadable(error) if error.path == missing
    ));
}

#[test]
fn a_late_object_settles_the_format_without_reading_the_archives() {
    let dir = tempfile::tempdir().unwrap();
    let archive = dir.path().join("lib.a");
    std::fs::write(&archive, b"!<arch>\n").unwrap();
    let object = dir.path().join("crti.o");
    let mut header = [0u8; 64];
    header[..4].copy_from_slice(&bald_elf_types::ELF_MAGIC);
    header[4] = 2;
    header[5] = 1;
    header[18..20].copy_from_slice(&bald_elf_types::EM_RISCV.to_le_bytes());
    std::fs::write(&object, header).unwrap();
    let args =
        bald_test_support_par::par(|par| bald_args::parse(par, ["x.o"].into_iter())).unwrap().continue_value().unwrap();
    let file = |path: &std::path::Path| {
        let mut input = args.common.inputs[0].clone();
        input.kind = InputKind::NativeFile(path.to_owned());
        input
    };
    let mut inputs: Vec<_> = (0..40).map(|_| file(&archive)).collect();
    inputs.push(file(&dir.path().join("missing.a")));
    inputs.push(file(&dir.path().join("missing.o")));
    inputs.push(file(&object));
    let detect = |inputs: &[Input<'_>], open_target| {
        let flags = super::DetectFlags { lld: true, open_target };
        bald_test_support_par::par(|par| {
            let (found, arch, _) = super::detect_with_remap(par, None, inputs, &[], None, flags);
            (matches!(found, Detection::Recognized(InputFormat::Elf)), matches!(found, Detection::Unreadable(_)), arch)
        })
    };
    assert_eq!(detect(&inputs, true), (true, false, Some(ElfArch::Riscv64)));
    // With a fixed target the first unreadable input is reported.
    assert_eq!(detect(&inputs, false), (false, true, None));
    inputs.pop();
    assert_eq!(detect(&inputs, true), (false, true, None));
}
