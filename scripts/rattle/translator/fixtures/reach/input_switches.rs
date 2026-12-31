//! Use the real Wasm command-line and path helpers in the full application
//! capture. The standalone library check exercises only the name search.
use bald_input_selection::elf_candidate_path;
use bald_input_selection::wasm::{BinaryProbeScope, Mode, OperandError, Search, candidate_path, operand};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

fn operands() {
    for arg in ["-l", "-L", "--library", "-library", "-z", "--threads", "--entry", "--lto-O", "--output"] {
        let mut rest = ["--", "last"].into_iter();
        assert!(matches!(operand(arg, None, &mut rest), Ok("--")));
        assert_eq!(rest.next(), Some("last"));
        assert!(matches!(operand(arg, None, &mut rest), Err(OperandError::Missing)));
    }
    for arg in ["--unknown", "entry", "--l", "-output", "--"] {
        let mut rest = ["-v"].into_iter();
        assert!(matches!(operand(arg, None, &mut rest), Err(OperandError::JoinedOnly)));
        assert!(matches!(operand(arg, Some(""), &mut rest), Ok("")));
        assert!(matches!(operand(arg, Some("-r"), &mut rest), Ok("-r")));
        assert_eq!(rest.next(), Some("-v"));
    }
}

fn modes() {
    let mut mode = Mode::default();
    assert!(!mode.lazy() && !mode.whole && !mode.end_lib());
    assert!(mode.start_lib() && !mode.start_lib() && mode.lazy());
    let saved = mode;
    mode.whole = true;
    assert!(mode.end_lib() && !mode.end_lib() && !mode.lazy());
    assert!(saved.lazy() && !saved.whole && mode.whole);
    for pic in [true, false] {
        assert_eq!(saved.search.static_only(pic), !pic);
        mode.search = Search::Static;
        assert!(mode.search.static_only(pic));
        mode.search = Search::Dynamic;
        assert!(!mode.search.static_only(pic));
    }
}

fn scopes() {
    for arg in ["-b", "--format", "-format", "-bbinary", "--format=binary", "-format=binary"] {
        let mut scope = BinaryProbeScope::default();
        let mut inputs = vec![1u8, 2];
        let mut rest = ["binary", "other"].into_iter();
        scope.rejected_option(arg, &mut rest, &mut inputs);
        let separate = arg == "-b" || arg == "--format" || arg == "-format";
        assert_eq!(rest.next(), Some(if separate { "other" } else { "binary" }));
        inputs.push(3);
        scope.rejected_option("-unrelated", &mut rest, &mut inputs);
        inputs.push(4);
        assert_eq!(inputs.len(), 4);
        scope.rejected_option("-bbinary", &mut rest, &mut inputs);
        assert_eq!(inputs.as_slice(), &[1u8, 2]);
        inputs.push(5);
        scope.rejected_option("-belf", &mut rest, &mut inputs);
        inputs.push(6);
        scope.finish(&mut inputs);
        assert_eq!(inputs.as_slice(), &[1u8, 2, 6]);
        scope.rejected_option("-bbinary", &mut rest, &mut inputs);
        inputs.push(7);
        scope.finish(&mut inputs);
        scope.finish(&mut inputs);
        assert_eq!(inputs.as_slice(), &[1u8, 2, 6]);
    }
}

fn paths() {
    for (dir, name, text, native) in [
        ("", "/lib", "/lib", "//lib"),
        ("here", "lib/x", "here/lib/x", "here/lib/x"),
        ("here", "/lib", "here/lib", "here//lib"),
        ("here/", "///o", "here/o", "here/////o"),
        ("here", "", "here/", "here/"),
        ("/", "/lib", "/lib", "///lib"),
    ] {
        let dir = Path::new(dir);
        assert_eq!(candidate_path(dir, name).as_os_str().as_bytes(), text.as_bytes());
        assert_eq!(elf_candidate_path(dir, OsStr::new(name)).as_os_str().as_bytes(), native.as_bytes());
    }
    let dir = Path::new(OsStr::from_bytes(b"d\xff/"));
    assert_eq!(candidate_path(dir, "/x").as_os_str().as_bytes(), b"d\xff/x");
    assert_eq!(elf_candidate_path(dir, OsStr::from_bytes(b"/\xfe")).as_os_str().as_bytes(), b"d\xff///\xfe");
}

pub fn run() {
    operands();
    modes();
    scopes();
    paths();
    println!("wasm operands=14 formats=6 paths=14");
}
