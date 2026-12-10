#![cfg(kani)]

use bald_input_selection::find;
use bald_input_selection::wasm::{Mode, Search};

fn select(code: u8) -> Search {
    match code {
        0 => Search::OutputDefault,
        1 => Search::Static,
        _ => Search::Dynamic,
    }
}

#[kani::proof]
fn captured_inputs_survive_each_subsequent_control() {
    let search: u8 = kani::any();
    let whole: bool = kani::any();
    let lazy: bool = kani::any();
    let mut mode = Mode::default();
    assert_eq!(mode.search, Search::OutputDefault);
    assert!(!mode.whole && !mode.lazy());
    mode.search = select(search);
    mode.whole = whole;
    if lazy {
        assert!(mode.start_lib());
    }
    let captured = mode;
    let control: u8 = kani::any();
    kani::assume(control < 6);
    match control {
        0 => mode.search = Search::Static,
        1 => mode.search = Search::Dynamic,
        2 => mode.whole = true,
        3 => mode.whole = false,
        4 => assert_eq!(mode.start_lib(), !lazy),
        _ => assert_eq!(mode.end_lib(), lazy),
    }
    let pic: bool = kani::any();
    let original_static = search == 1 || (search == 0 && !pic);
    assert_eq!(captured.search.static_only(pic), original_static);
    assert_eq!(captured.whole, whole);
    assert_eq!(captured.lazy(), lazy);
    assert_eq!(mode.search.static_only(pic), control == 0 || (control > 1 && original_static));
    assert_eq!(mode.whole, control == 2 || (control != 3 && whole));
    assert_eq!(mode.lazy(), control == 4 || (control != 5 && lazy));
    kani::cover!(pic && search == 0 && control == 0 && lazy);
}

#[kani::proof]
#[kani::unwind(10)]
fn first_existing_candidate_and_miss_prefix() {
    let exists: [bool; 6] = kani::any();
    let exact: bool = kani::any();
    let static_only: bool = kani::any();
    let mut visited = [0usize; 6];
    let mut n = 0;
    let actual = find(&[0usize, 1], if exact { ":custom" } else { "x" }, static_only, |dir, filename| {
        let kind = match filename {
            "libx.so" => 0,
            "libx.a" => 1,
            "custom" => 2,
            _ => unreachable!(),
        };
        let index = 3 * dir + kind;
        visited[n] = index;
        n += 1;
        exists[index].then_some(index)
    });
    let mut expected = None;
    let mut count = 0;
    for (index, present) in exists.into_iter().enumerate() {
        let kind = index % 3;
        if (kind == 2) != exact || (kind == 0 && static_only) {
            continue;
        }
        assert_eq!(visited[count], index);
        count += 1;
        if present {
            expected = Some(index);
            break;
        }
    }
    assert_eq!((n, actual), (count, expected));
    kani::cover!(actual == Some(1) && exists[3] && !static_only);
    kani::cover!(actual == Some(5) && exact);
}

#[cfg(unix)]
mod unix_paths {
    use bald_input_selection::wasm::candidate_path;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    // Expected prefixes come from llvm::sys::path::append in POSIX style.
    // Compare bytes because Path equality normalizes repeated separators.
    fn check(dir: &str, leading_slashes: usize, prefix: &[u8]) {
        let byte = kani::any::<u8>();
        kani::assume(byte.is_ascii_lowercase());
        let bytes = [b'/', b'/', b'/', byte];
        let name = std::str::from_utf8(&bytes[3 - leading_slashes..]).unwrap();
        let path = candidate_path(Path::new(dir), name);
        let result = path.as_os_str().as_bytes();
        assert_eq!(result.len(), prefix.len() + 1);
        for (at, wanted) in prefix.iter().enumerate() {
            assert_eq!(result[at], *wanted);
        }
        assert_eq!(result[prefix.len()], byte);
    }

    // Isolate the PathBuf allocations for each shape in its own solver run.
    macro_rules! path_case {
        ($name:ident, $dir:literal, $slashes:literal, $prefix:literal) => {
            #[kani::proof]
            #[kani::unwind(8)]
            fn $name() {
                check($dir, $slashes, $prefix);
            }
        };
    }

    path_case!(empty_directory, "", 3, b"///");
    path_case!(relative_name, "d", 0, b"d/");
    path_case!(rooted_name, "d", 1, b"d/");
    path_case!(multiple_leading_slashes, "d", 3, b"d///");
    path_case!(trailing_directory_slash, "d/", 3, b"d/");
    path_case!(absolute_directory, "/d", 1, b"/d/");
    path_case!(absolute_directory_with_trailing_slash, "/d/", 3, b"/d/");
}

#[kani::proof]
#[kani::unwind(24)]
fn wasm_operand_consumption_preserves_the_unclaimed_suffix() {
    use bald_input_selection::wasm::{OperandError, operand};

    let tokens = ["", "--", "-Bdynamic", "--start-lib", "a=b", "λ.o"];
    let choices: [u8; 3] = kani::any();
    let argv = choices.map(|i| tokens[usize::from(i) % tokens.len()]);
    let available = usize::from(kani::any::<u8>() & 3);
    let mut rest = argv[..available].iter().copied();
    let inline = kani::any::<bool>().then_some(argv[2]);
    let separate: bool = kani::any();
    let spelling = if separate { "--library" } else { "--initial-memory" };
    let actual = operand(spelling, inline, &mut rest);
    if let Some(value) = inline {
        assert!(actual.is_ok_and(|v| std::ptr::eq(v, value)));
    } else if !separate {
        assert!(matches!(actual, Err(OperandError::JoinedOnly)));
    } else if available == 0 {
        assert!(matches!(actual, Err(OperandError::Missing)));
    } else {
        assert!(actual.is_ok_and(|v| std::ptr::eq(v, argv[0])));
    }
    let consumed = usize::from(inline.is_none() && separate && available != 0);
    assert_eq!(rest.len(), available - consumed);
    for expected in &argv[consumed..available] {
        assert!(std::ptr::eq(rest.next().unwrap(), *expected));
    }
    kani::cover!(consumed == 1 && argv[0] == "--");
    kani::cover!(available == 3 && inline == Some("") && consumed == 0);
}

#[kani::proof]
#[kani::unwind(12)]
fn library_names_preserve_operand_bytes_in_every_probe() {
    let bytes: [u8; 4] = kani::any();
    let name = bytes.utf8_chunks().next().unwrap().valid();
    let exact = name.as_bytes().first() == Some(&b':');
    let static_only: bool = kani::any();
    let shared_exists: bool = kani::any();
    let position = usize::from(kani::any::<u8>());
    let mut count = 0;
    let result = find([()], name, static_only, |(), candidate| {
        count += 1;
        let archive = static_only || count == 2;
        let suffix = if archive { b".a".as_slice() } else { b".so" };
        let actual = candidate.as_bytes().get(position);
        if exact {
            assert_eq!(candidate.len(), name.len() - 1);
            assert_eq!(actual, name.as_bytes().get(position + 1));
        } else {
            assert_eq!(candidate.len(), 3 + name.len() + suffix.len());
            let expected = if position < 3 {
                b"lib".get(position)
            } else if position < 3 + name.len() {
                name.as_bytes().get(position - 3)
            } else {
                suffix.get(position - 3 - name.len())
            };
            assert_eq!(actual, expected);
        }
        (exact || archive || shared_exists).then_some(count)
    });
    let probes = if exact || static_only || shared_exists { 1 } else { 2 };
    assert_eq!((count, result), (probes, Some(probes)));
    kani::cover!(name == "::x");
    kani::cover!(name.len() == 4 && !name.is_ascii() && count == 2);
    kani::cover!(name == ":");
}
