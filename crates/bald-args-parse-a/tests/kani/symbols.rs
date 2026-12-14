// Register this proof in the library only. Two integration tests also include driver.rs.
use super::driver::{State, separate_symbols_or_rpath};
use bald_args_state::ParseState;
use std::path::Path;

// Model three filesystem outcomes by the first byte of a one-byte path.
// Keep the real routing and hash update around the file probe.
#[expect(dead_code, reason = "Kani stub")]
fn file(path: &Path) -> bool {
    path.as_os_str().as_encoded_bytes()[0] != b'd'
}

#[expect(dead_code, reason = "Kani stub")]
fn archive(root: Option<&Path>, path: &str, hash: &mut u64) -> bool {
    assert!(root.is_none());
    let found = path.as_bytes()[0] == b'a';
    *hash = hash.rotate_left(13) ^ u64::from(found);
    found
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(std::path::Path::is_file, file)]
#[kani::stub(bald_args_script::r_is_archive, archive)]
fn separate_symbol_operands_follow_the_dialect_and_file_kind() {
    let (lld, gold, short, earlier): (bool, bool, bool, bool) = kani::any();
    kani::assume(!gold || lld);
    let first: u8 = kani::any();
    let value = match first {
        b'a' => "a",
        b'd' => "d",
        _ => "f",
    };
    let bytes = value.as_bytes();
    let first = bytes[0];
    let mut storage = std::mem::ManuallyDrop::new(ParseState::default());
    let s = &mut *storage;
    s.set_lld(lld, Vec::new());
    s.common.gold = gold;
    s.common.gold_or_mold = gold;
    let old = kani::any::<u64>();
    s.common.aux_hash = old;
    s.input.inputs = Vec::with_capacity(2);
    if earlier {
        s.input.push_file("p");
    }
    s.input.binary_format = kani::any();
    s.common.args.rpath = Vec::with_capacity(1);
    s.elf_link.args.just_symbols = Vec::with_capacity(2);
    s.elf_link.args.just_symbol_positions = Vec::with_capacity(2);
    let route = |s: &mut ParseState<'_>, arg: &str, path: &str| {
        separate_symbols_or_rpath(
            arg,
            path.to_owned(),
            &mut State {
                input: &mut s.input,
                formats: &mut s.script.input_format_events,
                common: &mut s.common,
                macho: &mut s.macho,
                elf_link: &mut s.elf_link,
                elf_dynamic: &mut s.elf_dynamic,
            },
        );
    };
    route(s, if short { "-R" } else { "--just-symbols" }, value);

    let is_file = first != b'd';
    let input = !lld && first == b'a';
    let symbols = if !lld {
        first == b'f'
    } else if !short {
        true
    } else {
        gold && is_file
    };
    let rpath = !input && !symbols;
    assert!(s.elf_link.args.just_symbols.len() == usize::from(symbols));
    assert!(s.elf_link.args.just_symbol_positions.len() == usize::from(symbols));
    assert!(s.common.args.rpath.len() == usize::from(rpath));
    let prior = usize::from(earlier);
    assert!(s.input.inputs.len() == prior + usize::from(input));
    if earlier {
        assert!(s.input.inputs[0].kind.file_path() == Some("p"));
    }
    if symbols {
        assert!(s.elf_link.args.just_symbols[0] == value);
        assert!(s.elf_link.args.just_symbol_positions[0] == prior);
    } else if input {
        let added = &s.input.inputs[prior];
        assert!(added.kind.file_path() == Some(value) && added.direct && !added.binary);
    } else {
        assert!(s.common.args.rpath[0] == value);
    }
    let expected = if !lld || gold && short {
        let hash = old.rotate_left(13) ^ bald_args_values::fnv1a(bytes) ^ u64::from(is_file);
        if !lld && is_file { hash.rotate_left(13) ^ u64::from(input) } else { hash }
    } else {
        old
    };
    assert!(s.common.aux_hash == expected);
    // An archive contributes an input position. A previous symbols file
    // or search directory does not. The next explicit file exercises both.
    route(s, "--just-symbols", "f");
    let at = usize::from(symbols);
    assert!(s.elf_link.args.just_symbols.len() == at + 1);
    assert!(s.elf_link.args.just_symbol_positions.len() == at + 1);
    assert!(s.elf_link.args.just_symbols[at] == "f");
    assert!(s.elf_link.args.just_symbol_positions[at] == prior + usize::from(input));
    if symbols {
        assert!(s.elf_link.args.just_symbols[0] == value && s.elf_link.args.just_symbol_positions[0] == prior);
    }
    let next =
        if lld { expected } else { (expected.rotate_left(13) ^ bald_args_values::fnv1a(b"f") ^ 1).rotate_left(13) };
    assert!(s.common.aux_hash == next);
    kani::cover!(earlier && input, "explicit symbols file follows a plain input and a GNU archive");
    kani::cover!(gold && short && symbols && earlier, "Gold file records its position");
    kani::cover!(gold && short && rpath, "Gold directory becomes a search path");
    kani::cover!(lld && !gold && short && is_file && rpath, "LLD treats a file as a search path");
    kani::cover!(lld && !short && !is_file && symbols, "explicit LLD symbols operand");
    kani::cover!(input && s.input.binary_format, "GNU extracts an archive even in binary mode");
    kani::cover!(!lld && short && symbols, "GNU file becomes a symbols input");
}
