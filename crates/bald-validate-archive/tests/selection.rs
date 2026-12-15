#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_archive::{Error, Input, Mode, select, select_with, thin_members};
use std::fs;
use std::path::Path;
use std::process::Command;

fn run(dir: &Path, tool: &str, args: &[&str]) {
    let result = Command::new(tool).args(args).current_dir(dir).output().unwrap();
    assert!(result.status.success(), "{tool} {args:?} {result:?}");
}

fn object(dir: &Path, name: &str, source: &str) -> Vec<u8> {
    fs::write(dir.join("input.s"), source).unwrap();
    run(dir, "as", &["--64", "-o", name, "input.s"]);
    fs::read(dir.join(name)).unwrap()
}

fn archive(dir: &Path, name: &str, members: &[&str]) -> Vec<u8> {
    let mut args = vec!["rcs", name];
    args.extend_from_slice(members);
    run(dir, "ar", &args);
    fs::read(dir.join(name)).unwrap()
}

#[test]
fn entry_demand_then_continue_the_current_pass_before_rescanning() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let first = object(dir, "first.o", ".weak b\nb: ret\n.globl c\nc: ret\n");
    let entry = object(dir, "entry-point-in-an-archive.o", ".globl _start\n_start: .quad b,c\n");
    let last = object(dir, "last.o", ".globl b\nb: .byte 23\n");
    let lib = archive(dir, "lib.a", &["first.o", "entry-point-in-an-archive.o", "last.o"]);
    // Restarting at index zero after loading _start would let the weak b
    // satisfy both demands and incorrectly skip the strong definition.
    assert_eq!(select(&[&lib]).unwrap(), [&entry[..], &last, &first]);
}

#[test]
fn weak_use_only_observes_a_member_pulled_by_strong_demand() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let weak = object(dir, "weak.o", ".globl _start\n.weak f\n_start: .quad f\n");
    let dead = object(dir, "dead.o", ".data\n.quad f\n");
    let f = object(dir, "f.o", ".weak f\nf: ret\n");
    let strong = object(dir, "strong.o", ".globl f\nf: .byte 23\n");
    let lib = archive(dir, "lib.a", &["f.o", "strong.o"]);
    assert_eq!(select(&[&weak, &lib]).unwrap(), [&weak[..]]);
    assert_eq!(select(&[&weak, &dead, &lib]).unwrap(), [&weak[..], &dead, &f]);
    // A passed archive may appear again explicitly. Bald's implicit backward
    // fallback lies outside this contract.
    assert!(matches!(select(&[&weak, &lib, &dead]), Err(Error::Unsupported(_))));
    assert_eq!(select(&[&weak, &lib, &dead, &lib]).unwrap(), [&weak[..], &dead, &f]);
    assert_eq!(select(&[&weak, &lib, &dead, &strong]).unwrap(), [&weak[..], &dead, &strong]);
}

#[test]
fn selected_definitions_conflict_even_if_a_later_gc_would_drop_them() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "entry.o", ".globl _start\n_start: .quad a,b\n");
    let a = object(dir, "a.o", ".globl a,other\na: ret\n.data\nother: .byte 1\n");
    object(dir, "b.o", ".globl b,other\nb: ret\n.data\nother: .byte 2\n");
    let lib = archive(dir, "lib.a", &["a.o", "b.o"]);
    assert!(matches!(select(&[&caller, &lib]), Err(Error::Contradiction(_))));
    let one = object(dir, "one.o", ".globl _start\n_start: .quad a\n");
    assert_eq!(select(&[&one, &lib]).unwrap(), [&one[..], &a]);
}

#[test]
fn index_must_match_even_unused_members_and_offsets_disambiguate_equal_names() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "entry.o", ".globl _start\n_start: .quad b\n");
    object(dir, "a.o", ".globl a\n.hidden a\na: ret\n");
    let b = object(dir, "b.o", ".globl b\nb: ret\n");
    let mut lib = archive(dir, "lib.a", &["a.o", "b.o"]);
    // GNU32 index starts after the magic and the 60-byte header.
    let word = |i| u32::from_be_bytes(lib[i..i + 4].try_into().unwrap()) as usize;
    assert_eq!(word(68), 2);
    let first = word(72);
    let second = word(76);
    assert_eq!(&lib[80..84], b"a\0b\0");
    lib[first..first + 3].copy_from_slice(b"b.o");
    assert_eq!(select(&[&caller, &lib]).unwrap(), [&caller[..], &b]);
    for pos in [71, 75, 79, 80, 82, first + 60] {
        let mut bad = lib.clone();
        bad[pos] ^= 1;
        assert!(matches!(select(&[&caller, &bad]), Err(Error::Unsupported(_))), "offset {pos}");
    }
    // Omit the last member despite an otherwise intact archive index.
    assert!(matches!(select(&[&caller, &lib[..second]]), Err(Error::Unsupported(_))));
    assert!(matches!(select(&[&caller, &lib[..lib.len() - 1]]), Err(Error::Unsupported(_))));
    assert!(matches!(select(&[&caller, b"!<thin>\n"]), Err(Error::Unsupported(_))));
    run(dir, "ar", &["rcS", "no-index.a", "b.o"]);
    let no_index = fs::read(dir.join("no-index.a")).unwrap();
    assert!(matches!(select(&[&caller, &no_index]), Err(Error::Unsupported(_))));
}

fn file(bytes: &[u8]) -> Input<'_> {
    Input { bytes, ..Input::default() }
}

#[test]
fn the_same_arguments_do_not_imply_the_same_winner() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "root.o", ".globl _start\n_start: .quad f\n");
    let early = object(dir, "early.o", ".weak f\nf: .byte 1\n");
    let late = object(dir, "late.o", ".globl f\nf: .byte 2\n");
    let a = archive(dir, "a.a", &["early.o"]);
    let b = archive(dir, "b.a", &["late.o"]);
    let inputs = [file(&a), file(&entry), file(&b)];
    for mode in [Mode::Gnu, Mode::BaldGnu] {
        assert_eq!(select_with(mode, &inputs, None).unwrap(), [&entry[..], &late]);
    }
    assert_eq!(select_with(Mode::BaldLld, &inputs, None).unwrap(), [&entry[..], &early]);
    assert!(matches!(select_with(Mode::Gnu, &inputs[..2], None), Err(Error::Unsupported(_))));
    for mode in [Mode::BaldGnu, Mode::BaldLld] {
        assert_eq!(select_with(mode, &inputs[..2], None).unwrap(), [&entry[..], &early]);
    }
    // A provider loaded by force later still supersedes an extracted weak.
    // Its bytes cannot erase the earlier member's retained contribution.
    let direct = [file(&a), file(&entry), file(&late)];
    assert_eq!(select_with(Mode::BaldLld, &direct, None).unwrap(), [&entry[..], &early, &late]);
    assert_eq!(select_with(Mode::BaldGnu, &direct, None).unwrap(), [&entry[..], &late]);
}

#[test]
fn group_rescans_lazy_back_edges_and_repeated_occurrences() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "root.o", ".globl _start\n_start: .quad a\n");
    let a = object(dir, "a.o", ".globl a\na: .quad b\n");
    let b = object(dir, "b.o", ".globl b\nb: .quad c\n");
    let c = object(dir, "c.o", ".globl c\nc: .quad a\n");
    let first = archive(dir, "c.a", &["c.o"]);
    let second = archive(dir, "b.a", &["b.o"]);
    let third = archive(dir, "a.a", &["a.o"]);
    let inputs = [file(&entry), file(&first), file(&second), file(&third)];
    assert!(matches!(select_with(Mode::Gnu, &inputs, None), Err(Error::Unsupported(_))));
    let mut group = inputs;
    for op in &mut group[1..] {
        op.group = Some(12);
    }
    let repeated = [inputs[0], inputs[1], inputs[2], inputs[3], inputs[2], inputs[1]];
    let gnu = [&entry[..], &a, &b, &c];
    for mode in [Mode::Gnu, Mode::BaldGnu] {
        assert_eq!(select_with(mode, &group, None).unwrap(), gnu);
        assert_eq!(select_with(mode, &repeated, None).unwrap(), gnu);
    }
    assert_eq!(select_with(Mode::BaldGnu, &inputs, None).unwrap(), gnu);
    for args in [&inputs[..], &group, &repeated] {
        assert_eq!(select_with(Mode::BaldLld, args, None).unwrap(), [&entry[..], &c, &b, &a]);
    }
    group[2].group = None;
    assert!(matches!(select_with(Mode::BaldGnu, &group, None), Err(Error::Unsupported(_))));
}

#[test]
fn whole_archives_and_entry_demand_obey_driver_order() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let first = object(dir, "one.o", ".globl one\none: ret\n");
    let second = object(dir, "two.o", ".globl two\ntwo: ret\n");
    let direct = object(dir, "direct.o", ".globl _start\n_start: ret\n");
    let lib = archive(dir, "lib.a", &["one.o", "two.o"]);
    let whole = Input { whole_archive: true, ..file(&lib) };
    for mode in [Mode::Gnu, Mode::BaldGnu, Mode::BaldLld] {
        assert_eq!(select_with(mode, &[whole, file(&direct)], None).unwrap(), [&first[..], &second, &direct]);
        assert!(matches!(select_with(mode, &[whole, whole], None), Err(Error::Contradiction(_))));
        let args = [file(&lib), file(&direct)];
        assert_eq!(select_with(mode, &args, None).unwrap(), [&direct[..]]);
        let expected = if mode == Mode::BaldLld { [&direct[..], &second[..]] } else { [&second[..], &direct[..]] };
        assert_eq!(select_with(mode, &args, Some(b"two")).unwrap(), expected);
    }
}

#[test]
fn lazy_lookup_uses_the_first_provider_already_seen() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "entry.o", ".globl _start\n_start: .quad a\n");
    let first = object(dir, "first.o", ".weak b\nb: .byte 1\n");
    let request = object(dir, "request.o", ".globl a\na: .quad b\n");
    let last = object(dir, "last.o", ".globl b\nb: .byte 2\n");
    let lib = archive(dir, "providers.a", &["first.o", "request.o", "last.o"]);
    let inputs = [file(&entry), file(&lib)];
    assert_eq!(select_with(Mode::BaldLld, &inputs, None).unwrap(), [&entry[..], &first, &request]);
    assert_eq!(select_with(Mode::BaldGnu, &inputs, None).unwrap(), [&entry[..], &request, &last]);
}

#[test]
fn lld_reordered_weak_copies_require_a_prior_winner() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = object(dir, "entry.o", ".globl _start\n_start: .quad trigger\n");
    let winner = object(dir, "winner.o", ".weak common_label\ncommon_label: .byte 1\n");
    let early = object(dir, "early.o", ".globl dep\ndep: ret\n.weak common_label\ncommon_label: .byte 2\n");
    let late = object(dir, "late.o", ".globl trigger\ntrigger: .quad dep\n.weak common_label\ncommon_label: .byte 3\n");
    let lib = archive(dir, "lib.a", &["early.o", "late.o"]);
    // The late member pulls the early one. Neither weak copy can displace
    // winner.o, but without it the first definition changes on reorder.
    let valid = [file(&root), file(&winner), file(&lib)];
    assert_eq!(select_with(Mode::BaldLld, &valid, None).unwrap(), [&root[..], &winner, &early, &late]);
    let ambiguous = [file(&root), file(&lib), file(&winner)];
    assert!(
        matches!(select_with(Mode::BaldLld, &ambiguous, None), Err(Error::Unsupported(s)) if s.contains("overlapping providers"))
    );
}

#[test]
fn thin_index_binds_external_snapshots_without_reading_the_files_again() {
    use std::sync::Arc;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = object(dir, "entry.o", ".globl _start\n_start: .quad a\n");
    let a = object(dir, "a.o", ".globl a\na: nop\n");
    let b = object(dir, "other-object-with-long-name.o", ".globl b\nb: nop\n");
    run(dir, "ar", &["rcsT", "thin.a", "a.o", "other-object-with-long-name.o"]);
    let lib = fs::read(dir.join("thin.a")).unwrap();
    assert_eq!(thin_members(&lib).unwrap(), [b"a.o".as_slice(), b"other-object-with-long-name.o"]);
    assert!(thin_members(&root).unwrap().is_empty());
    let snapshots: [Arc<[u8]>; 2] = [Arc::from(a.as_slice()), Arc::from(b.as_slice())];
    drop(tmp);
    let select = |bytes: &[u8], thin: &[Arc<[u8]>]| {
        let args = [file(&root), Input { thin, ..file(bytes) }];
        select_with(Mode::BaldGnu, &args, None).map(|picked| picked == [&root[..], &a])
    };
    assert!(select(&lib, &snapshots).unwrap());
    assert!(matches!(select(&lib, &[]), Err(Error::Unsupported(_))));
    assert!(matches!(select(&lib, &[snapshots[1].clone(), snapshots[0].clone()]), Err(Error::Unsupported(_))));
    assert!(matches!(select(&lib, &[snapshots[0].clone(), Arc::from(&b[..b.len() - 1])]), Err(Error::Unsupported(_))));
    let mut bad = lib.clone();
    bad[79] ^= 1; // offset of the unused second member in the GNU32 index
    assert!(matches!(select(&bad, &snapshots), Err(Error::Unsupported(_))));
    let mut nested = lib.clone();
    let first = u32::from_be_bytes(lib[72..76].try_into().unwrap()) as usize;
    nested[first..first + 4].copy_from_slice(b"/0:8");
    assert!(matches!(thin_members(&nested), Err(Error::Unsupported(_))));
}

#[test]
fn ambiguous_fallback_orders_are_outside_the_profile() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "root.o", ".globl _start\n_start: .quad a\n");
    let both = object(dir, "both.o", ".globl _start\n_start: .quad a,b\n");
    object(dir, "a.o", ".globl a\na: .quad b\n");
    object(dir, "b.o", ".globl b\nb: .byte 1\n");
    object(dir, "late.o", ".globl b\nb: .byte 2\n");
    let a = archive(dir, "a.a", &["a.o"]);
    let b = archive(dir, "b.a", &["b.o"]);
    let late = archive(dir, "late.a", &["late.o"]);
    // The fallback for a introduces demand for b with both an earlier and
    // a later candidate. A global first-match scan would choose the wrong one.
    let crossing = [file(&b), file(&a), file(&entry), file(&late)];
    let competing = [file(&b), file(&a), file(&both)];
    let interleaved = [file(&b), file(&a), file(&entry)].map(|op| Input { group: Some(1), ..op });
    for args in [&crossing[..], &competing, &interleaved] {
        assert!(matches!(select_with(Mode::BaldGnu, args, None), Err(Error::Unsupported(_))));
    }
    assert!(select_with(Mode::Gnu, &interleaved, None).is_ok());
}

#[test]
fn common_may_pull_a_concrete_definition_in_gnu_mode_only() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "root.o", ".globl _start\n_start: .quad a\n");
    let common = object(dir, "common.o", ".comm a,4,4\n");
    let larger = object(dir, "larger.o", ".comm a,16,16\n");
    object(dir, "weak.o", ".weak a\na: ret\n");
    let strong = object(dir, "strong.o", ".globl a\n.hidden a\na: ret\n");
    let absolute = object(dir, "absolute.o", ".globl a\n.protected a\n.set a,0x33\n");
    let start = archive(dir, "common.a", &["common.o"]);
    let weak = archive(dir, "weak.a", &["larger.o", "weak.o"]);
    let ordinary = archive(dir, "strong.a", &["strong.o"]);
    let abs = archive(dir, "abs.a", &["absolute.o"]);
    for (provider, expected) in [(&ordinary, &strong), (&abs, &absolute)] {
        let inputs = [file(&entry), file(&start), file(&weak), file(provider)];
        for mode in [Mode::Gnu, Mode::BaldGnu] {
            assert_eq!(select_with(mode, &inputs, None).unwrap(), [&entry[..], &common, expected]);
        }
        assert_eq!(select_with(Mode::BaldLld, &inputs, None).unwrap(), [&entry[..], &common]);
    }
    assert_eq!(select(&[&entry, &common, &larger, &weak]).unwrap(), [&entry[..], &common, &larger]);
    assert_eq!(select(&[&entry, &abs, &start]).unwrap(), [&entry[..], &absolute]);
}

#[test]
fn common_from_a_group_member_can_trigger_an_earlier_archive() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "root.o", ".globl _start\n_start: .quad b\n");
    let common = object(dir, "common.o", ".globl b\nb: ret\n.comm a,4,4\n");
    let strong = object(dir, "strong.o", ".globl a\na: ret\n");
    let first = archive(dir, "first.a", &["strong.o"]);
    let second = archive(dir, "second.a", &["common.o"]);
    let mut args = [file(&entry), file(&first), file(&second)];
    assert_eq!(select_with(Mode::BaldGnu, &args, None).unwrap(), [&entry[..], &common]);
    args[1].group = Some(7);
    args[2].group = Some(7);
    assert_eq!(select_with(Mode::BaldGnu, &args, None).unwrap(), [&entry[..], &common, &strong]);
    assert_eq!(select_with(Mode::BaldLld, &args, None).unwrap(), [&entry[..], &common]);
}

#[test]
fn tls_members_are_indexed_but_only_selected_symbols_can_conflict() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let plain = object(dir, "plain.o", ".globl _start\n_start: .quad slot\n");
    let user = object(dir, "user.o", ".globl _start\n_start: mov %fs:slot@tpoff,%edi\n");
    let weak = object(dir, "weak.o", ".globl _start\n.weak slot\n_start: mov %fs:slot@tpoff,%edi\n");
    let slot = object(dir, "tls.o", ".section .tdata,\"awT\",@progbits\n.globl slot\n.hidden slot\nslot: .quad 5\n");
    let other = object(dir, "other.o", ".globl slot\nslot: ret\n");
    let library = archive(dir, "slots.a", &["tls.o", "other.o"]);
    assert_eq!(select(&[&user, &library]).unwrap(), [&user[..], &slot]);
    assert_eq!(select(&[&weak, &library]).unwrap(), [&weak[..]]);
    assert_eq!(select(&[&plain, &other, &library]).unwrap(), [&plain[..], &other]);
    assert!(matches!(select(&[&plain,&library]),Err(Error::Unsupported(reason)) if reason.contains("TLS class")));
}

#[test]
fn comdat_exports_and_their_associations_must_agree_before_coalescing() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "root.o", ".globl _start\n_start: .quad left,right\n");
    let source = |name, body, export| {
        format!(
            r#"
        .globl {name}
        {name}: ret
        .section .text.handler,"axG",@progbits,key,comdat
        .globl handler
        handler: {body}
        .section .rodata.meta,"ao",@progbits,.text.handler
        .globl {export}
        {export}: .quad handler
    "#
        )
    };
    let left = object(dir, "left.o", &source("left", "ret", "anchor"));
    let right = object(dir, "right.o", &source("right", "call extra", "anchor"));
    let extra = object(dir, "extra.o", ".globl extra\nextra: ret\n");
    let lib = archive(dir, "pair.a", &["left.o", "right.o", "extra.o"]);
    let args = [file(&entry), file(&lib)];
    for mode in [Mode::BaldGnu, Mode::BaldLld] {
        // Even the losing handler introduces an archive demand before GC.
        assert_eq!(select_with(mode, &args, None).unwrap(), [&entry[..], &left, &right, &extra]);
    }
    let reverse = object(dir, "reverse.o", ".globl _start\n_start: .quad right,left\n");
    let args = [file(&reverse), file(&lib)];
    assert_eq!(select_with(Mode::BaldLld, &args, None).unwrap(), [&reverse[..], &left, &right, &extra]);
    object(dir, "right.o", &source("right", "ret", "other"));
    let bad = archive(dir, "bad.a", &["left.o", "right.o"]);
    assert!(matches!(select(&[&entry,&bad]),Err(Error::Unsupported(s)) if s.contains("different exports")));
    object(dir, "right.o", &source("right", "ret", "anchor").replace("key", "not_the_same"));
    let conflict = archive(dir, "conflict.a", &["left.o", "right.o"]);
    assert!(matches!(select(&[&entry,&conflict]),Err(Error::Contradiction(s)) if s.contains("duplicate strong")));
}

#[test]
fn rust_metadata_is_never_an_alternate_provider() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "caller.o", ".globl _start\n_start: .quad f\n");
    let provider = object(dir, "café.o", ".globl f\nf: ret\n");
    fs::write(dir.join("lib.rmeta"), b"rust\0\0\0\x08payload").unwrap();
    let mut lib = archive(dir, "lib.rlib", &["lib.rmeta", "café.o"]);
    let inputs = [file(&entry), file(&lib)];
    assert_eq!(select_with(Mode::BaldLld, &inputs, None).unwrap(), [&entry[..], &provider]);
    let whole = [file(&entry), Input { whole_archive: true, ..file(&lib) }];
    assert!(matches!(select_with(Mode::BaldLld, &whole, None), Err(Error::Unsupported(_))));
    // Member names are byte strings, including for non-UTF8 inputs.
    let header = u32::from_be_bytes(lib[72..76].try_into().unwrap()) as usize;
    lib[header] = 0xff;
    assert_eq!(select(&[&entry, &lib]).unwrap(), [&entry[..], &provider]);
    let metadata = lib.windows(9).position(|s| s == b"lib.rmeta").unwrap();
    for at in [metadata, metadata + 60] {
        let mut bad = lib.clone();
        bad[at] ^= 1;
        assert!(matches!(select(&[&entry, &bad]), Err(Error::Unsupported(_))));
    }
    lib[72..76].copy_from_slice(&(metadata as u32).to_be_bytes());
    assert!(matches!(select(&[&entry, &lib]), Err(Error::Unsupported(_))));
    let named = object(dir, "lib.rmeta", ".globl f\nf: .byte 1\n");
    let deceptive = archive(dir, "named.rlib", &["lib.rmeta", "café.o"]);
    assert_eq!(select(&[&entry, &deceptive]).unwrap(), [&entry[..], &named]);
}

#[test]
fn embedded_bitcode_requires_excluded_section_on_native_object() {
    use bald_validate_archive::excluded_metadata;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "caller.o", ".globl _start\n_start: .quad f\n");
    let asm = ".section .llvmbc,\"e\",@progbits\n.byte 0x42,0x43,0xc0,0xde\n.section .llvmcmd,\"e\",@progbits\n";
    let provider = object(dir, "rust.o", &format!(".globl f\nf: ret\n{asm}"));
    let mut obj = bald_validate_elf::parse(&provider).unwrap();
    let bc = obj.sections.iter().position(|s| s.name == b".llvmbc").unwrap();
    let cmd = obj.sections.iter().position(|s| s.name == b".llvmcmd").unwrap();
    assert!(excluded_metadata(&obj, bc) && excluded_metadata(&obj, cmd));
    let good = obj.sections[bc];
    obj.sections[bc].flags |= 2;
    assert!(!excluded_metadata(&obj, bc));
    obj.sections[bc] = good;
    obj.sections[bc].data = b"junk";
    assert!(!excluded_metadata(&obj, bc));
    obj.sections[bc] = good;
    obj.symbols[1].section = bc;
    assert!(!excluded_metadata(&obj, bc));
    for magic in [b"BC\xc0\xde", b"\xde\xc0\x17\x0b"] {
        fs::write(dir.join("bitcode.o"), magic).unwrap();
        let lib = archive(dir, "lib.rlib", &["bitcode.o", "rust.o"]);
        assert!(matches!(select(&[&entry, &lib]), Err(Error::Unsupported(reason)) if reason.contains("bitcode-only")));
    }
}

#[test]
fn plugin_cannot_hide_a_fat_lto_object_in_an_unused_archive_member() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = object(dir, "start.o", ".globl _start\n_start: ret\n");
    fs::write(dir.join("dead.c"), "int dead(void){return 9;}\n").unwrap();
    run(dir, "gcc", &["-ffat-lto-objects", "-flto", "-c", "dead.c", "-o", "dead.o"]);
    let fat = fs::read(dir.join("dead.o")).unwrap();
    let archive = archive(dir, "libdead.a", &["dead.o"]);
    for input in [&fat, &archive] {
        let inputs = [file(&root), Input { native_only: true, ..file(input) }];
        let result = select_with(Mode::BaldGnu, &inputs, None);
        assert!(matches!(result,Err(Error::Unsupported(s)) if s.contains("native-only")));
    }
}

#[test]
fn gnu_unique_objects_in_an_archive_participate_in_extraction() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "start.o", ".globl _start\n_start: ret\n");
    let demand = object(dir, "use.o", ".quad unique\n");
    let provider = object(
        dir,
        "provider.o",
        r#"
.section .bss.unique,"awG",@nobits,unique,comdat
.globl unique
.type unique,@gnu_unique_object
unique: .zero 8
.size unique,8
"#,
    );
    let lib = archive(dir, "lib.a", &["provider.o"]);
    assert_eq!(select(&[&entry, &lib]).unwrap(), [&entry[..]]);
    assert_eq!(select(&[&entry, &demand, &lib]).unwrap(), [&entry[..], &demand, &provider]);
}

#[test]
fn backward_pull_stays_with_its_requester_after_an_independent_member() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = object(dir, "entry.o", ".globl _start\n_start: .quad b,c\n");
    let a = object(dir, "a.o", ".globl a\na: .byte 1\n");
    let b = object(dir, "b.o", ".globl b\nb: .byte 2\n");
    let c = object(dir, "c.o", ".globl c\nc: .quad a\n");
    let lib = archive(dir, "batch.a", &["a.o", "b.o", "c.o"]);
    let inputs = [file(&entry), file(&lib)];
    assert_eq!(select_with(Mode::BaldLld, &inputs, None).unwrap(), [&entry[..], &b, &a, &c]);
    assert_eq!(select_with(Mode::BaldGnu, &inputs, None).unwrap(), [&entry[..], &b, &c, &a]);
}

#[test]
fn every_three_archive_demand_graph() {
    // One owner per symbol, one member per grouped archive. Enumerate all
    // strong/weak assignments on six directed edges and three root uses.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let refs = |from: usize, mask: usize| {
        let mut source = String::new();
        for to in (0..3).filter(|&to| to != from) {
            if mask & (1 << to) == 0 {
                source.push_str(&format!(".weak f{to}\n"));
            }
            source.push_str(&format!(".quad f{to}\n"));
        }
        source
    };
    let roots: [_; 8] =
        std::array::from_fn(|mask| object(dir, "root.o", &format!(".globl _start\n_start:\n{}", refs(3, mask))));
    let members: [Vec<_>; 3] = std::array::from_fn(|i| {
        (0..8)
            .filter(|&mask| mask & (1 << i) == 0)
            .map(|mask| {
                let bytes = object(dir, "m.o", &format!(".globl f{i}\nf{i}:\n{}", refs(i, mask)));
                (mask, bytes, archive(dir, "m.a", &["m.o"]))
            })
            .collect()
    });
    for graph in 0..64 {
        let vertices: [_; 3] = std::array::from_fn(|i| &members[i][(graph >> (2 * i)) & 3]);
        for (root_mask, root) in roots.iter().enumerate() {
            // Reachability is the intersection of every closed superset
            // of the roots. No extraction order or scan is involved.
            let expected = (0..8)
                .filter(|&set| {
                    root_mask & !set == 0
                        && vertices.iter().enumerate().all(|(i, v)| set & (1 << i) == 0 || v.0 & !set == 0)
                })
                .fold(7, |a, b| a & b);
            let mut args = vec![file(root)];
            args.extend(vertices.map(|v| Input { group: Some(1), ..file(&v.2) }));
            for mode in [Mode::Gnu, Mode::BaldGnu, Mode::BaldLld] {
                let actual = select_with(mode, &args, None).unwrap();
                assert_eq!(actual[0], root);
                assert_eq!(actual.len(), 1 + expected.count_ones() as usize);
                for (i, v) in vertices.iter().enumerate() {
                    assert_eq!(
                        actual.contains(&v.1.as_slice()),
                        expected & (1 << i) != 0,
                        "graph {graph}, roots {root_mask}, member {i}"
                    );
                }
            }
        }
    }
}

#[test]
fn eager_dso_only_discharges_plain_function_uses_before_lazy_candidates() {
    use bald_validate_archive::dynamic;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "caller.o", ".globl _start\n_start: call f@PLT\n");
    let private = object(dir, "private.o", ".globl _start\n.hidden f\n_start: call f\n");
    let body = object(dir, "body.o", ".globl f\n.type f,@function\nf: ret\n.size f,.-f\n");
    let lib = archive(dir, "lib.a", &["body.o"]);
    run(dir, "ld.bfd", &["-shared", "--hash-style=both", "-soname", "libf.so", "-o", "libf.so", "body.o"]);
    let dso = fs::read(dir.join("libf.so")).unwrap();
    for mode in [Mode::BaldGnu, Mode::BaldLld] {
        let select = |args: [&[u8]; 3]| {
            let inputs = args.map(|bytes| Input { bytes, ..Input::default() });
            dynamic::select_eager(mode, &inputs, None)
                .map(|s| s.objects.into_iter().map(<[u8]>::to_vec).collect::<Vec<_>>())
        };
        for order in [[&dso[..], &caller, &lib], [&caller, &dso, &lib]] {
            assert_eq!(select(order).unwrap(), std::slice::from_ref(&caller));
        }
        assert_eq!(select([&caller, &lib, &dso]).unwrap(), [caller.clone(), body.clone()]);
        for order in [[&dso[..], &private, &lib], [&private, &dso, &lib]] {
            assert!(matches!(select(order), Err(Error::Unsupported(_))));
        }
        let inputs = [&caller, &dso, &lib].map(|bytes| Input { bytes, ..Input::default() });
        let result = dynamic::select(mode, &inputs, None);
        if mode == Mode::BaldLld {
            // LLD has a live strong demand when it sees the provider, even with --as-needed.
            assert_eq!(result.unwrap().objects, [caller.as_slice()]);
        } else {
            assert!(matches!(result, Err(Error::Unsupported(_))));
        }
        let leading = [&dso, &caller, &lib].map(|bytes| Input { bytes, ..Input::default() });
        assert!(matches!(dynamic::select(mode, &leading, None), Err(Error::Unsupported(_))));
    }
}

#[test]
fn unselected_nondefault_alias_cannot_compete_with_a_dso_export() {
    use bald_validate_archive::dynamic;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "caller.o", ".globl consumer\nconsumer: call f@PLT\n");
    object(dir, "f.o", ".globl f\n.type f,@function\nf: ret\n.size f,.-f\n");
    run(dir, "ld.bfd", &["-shared", "-soname", "libf.so", "-o", "libf.so", "f.o"]);
    let dso = fs::read(dir.join("libf.so")).unwrap();
    run(dir, "ld.bfd", &["-shared", "-soname", "need.so", "-o", "need.so", "caller.o"]);
    let need = fs::read(dir.join("need.so")).unwrap();
    for version in ["@V", "@@V"] {
        let source =
            format!(".globl impl\n.type impl,@function\nimpl: ret\n.size impl,.-impl\n.symver impl,f{version}\n");
        object(dir, "version.o", &source);
        let lib = archive(dir, "archive.a", &["version.o"]);
        for mode in [Mode::BaldGnu, Mode::BaldLld] {
            let inputs = [&caller, &lib, &dso].map(|bytes| Input { bytes, ..Input::default() });
            let selected = dynamic::select_shared(mode, &inputs);
            if version == "@V" {
                assert_eq!(selected.unwrap().objects, [caller.as_slice()]);
                let uses = [&caller, &lib, &need, &dso].map(|bytes| Input { bytes, ..Input::default() });
                assert!(matches!(dynamic::select_shared(mode, &uses), Err(Error::Unsupported(_))));
            } else {
                assert!(matches!(selected, Err(Error::Unsupported(_))));
            }
        }
    }
}

#[test]
fn gnu_unique_tls_comdat_members_satisfy_only_tls_demands() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let plain = object(dir, "plain.o", ".globl _start\n_start: .quad item\n");
    let user = object(dir, "user.o", ".globl _start\n_start: mov %fs:item@tpoff,%eax\n");
    let provider = object(
        dir,
        "provider.o",
        r#"
.section .tdata.item,"awTG",@progbits,item,comdat
.globl item
.type item,@gnu_unique_object
item: .long 1
.size item,4
"#,
    );
    let lib = archive(dir, "lib.a", &["provider.o"]);
    assert_eq!(select(&[&user, &lib]).unwrap(), [&user[..], &provider]);
    assert!(matches!(select(&[&plain, &lib]), Err(Error::Unsupported(reason)) if reason.contains("TLS class")));
}

#[test]
fn lld_default_version_can_precede_a_hidden_fallback() {
    use bald_validate_archive::dynamic;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "start.o", ".globl _start\n_start: call f@PLT\n");
    object(dir, "f.o", ".globl f\n.type f,@function\nf: ret\n.size f,.-f\n");
    let body = object(dir, "private.o", ".globl f\n.hidden f\n.type f,@function\nf: ret\n.size f,.-f\n");
    let lib = archive(dir, "lib.a", &["private.o"]);
    fs::write(dir.join("f.map"), "ABI { global: f; };").unwrap();
    run(dir, "ld.bfd", &["-shared", "--version-script=f.map", "-soname", "libf.so", "-o", "libf.so", "f.o"]);
    let dso = fs::read(dir.join("libf.so")).unwrap();
    let inputs = [&caller, &dso, &lib].map(|bytes| Input { bytes, ..Input::default() });
    assert_eq!(dynamic::select(Mode::BaldLld, &inputs, None).unwrap().objects, [caller.as_slice()]);
    let earlier = [&caller, &lib, &dso].map(|bytes| Input { bytes, ..Input::default() });
    assert_eq!(dynamic::select(Mode::BaldLld, &earlier, None).unwrap().objects, [caller.as_slice(), &body]);
    let hidden = object(dir, "hidden.o", ".globl _start\n.hidden f\n_start: call f\n");
    let inputs = [&hidden, &dso, &lib].map(|bytes| Input { bytes, ..Input::default() });
    assert!(matches!(dynamic::select(Mode::BaldLld, &inputs, None), Err(Error::Unsupported(_))));
}

#[test]
fn late_archive_member_can_import_without_a_regular_competitor() {
    use bald_validate_archive::dynamic;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let caller = object(dir, "start.o", ".globl _start\n_start: call helper\n");
    let helper = object(dir, "helper.o", ".globl helper\nhelper: call f@PLT\n");
    let lib = archive(dir, "lib.a", &["helper.o"]);
    object(dir, "f.o", ".globl f\n.type f,@function\nf: ret\n.size f,.-f\n");
    let fallback = archive(dir, "other.a", &["f.o"]);
    run(dir, "ld.bfd", &["-shared", "-soname", "libf.so", "-o", "libf.so", "f.o"]);
    let dso = fs::read(dir.join("libf.so")).unwrap();
    let inputs = [&caller, &dso, &lib].map(|bytes| Input { bytes, ..Input::default() });
    let result = dynamic::select(Mode::BaldLld, &inputs, None).unwrap();
    assert_eq!(result.objects, [caller.as_slice(), &helper]);
    let conflict = [&caller, &dso, &lib, &fallback].map(|bytes| Input { bytes, ..Input::default() });
    assert!(matches!(dynamic::select(Mode::BaldLld, &conflict, None), Err(Error::Unsupported(_))));
}

#[test]
fn lld_reads_unindexed_thin_members_in_physical_order() {
    use std::sync::Arc;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = object(dir, "entry.o", ".globl _start\n_start: .quad a\n");
    let a = object(dir, "first.o", ".weak a\na: nop\n");
    let b = object(dir, "second.o", ".weak a\na: ret\n");
    run(dir, "ar", &["rcST", "no-index.a", "first.o", "second.o"]);
    let lib = fs::read(dir.join("no-index.a")).unwrap();
    let thin = [Arc::from(a.as_slice()), Arc::from(b.as_slice())];
    let args = [file(&root), Input { thin: &thin, ..file(&lib) }];
    assert!(select_with(Mode::BaldGnu, &args, None).is_err());
    assert_eq!(select_with(Mode::BaldLld, &args, None).unwrap(), [&root[..], &a]);
    let bad = [thin[0].clone(), Arc::from(&b[..b.len() - 1])];
    let args = [file(&root), Input { thin: &bad, ..file(&lib) }];
    assert!(select_with(Mode::BaldLld, &args, None).is_err());
}
