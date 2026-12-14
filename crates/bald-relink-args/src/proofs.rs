use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};

// One rustc temporary name and one ordinary name. Only the former can
// have a stable name and be replaced by a content key.
#[expect(dead_code, reason = "Kani stub")]
fn stable_name(name: &str) -> Cow<'_, str> {
    if TEMPORARY.load(Relaxed) && name == "t" { Cow::Owned("s".into()) } else { Cow::Borrowed(name) }
}

static TEMPORARY: AtomicBool = AtomicBool::new(false);
static READABLE: AtomicBool = AtomicBool::new(false);
static HASHED: AtomicBool = AtomicBool::new(false);
static READ: AtomicBool = AtomicBool::new(false);
static BYTE: AtomicU8 = AtomicU8::new(0);

#[expect(dead_code, reason = "Kani stub")]
fn read<P: AsRef<Path>>(path: P) -> std::io::Result<Vec<u8>> {
    assert!(path.as_ref().as_os_str().as_encoded_bytes() == b"t");
    assert!(!READ.swap(true, Relaxed));
    if READABLE.load(Relaxed) { Ok(vec![BYTE.load(Relaxed)]) } else { Err(std::io::ErrorKind::NotFound.into()) }
}

#[expect(dead_code, reason = "Kani stub")]
fn content(hash: &mut u64, bytes: &[u8]) {
    assert!(READ.load(Relaxed) && READABLE.load(Relaxed));
    assert!(!HASHED.swap(true, Relaxed));
    assert!(bytes == [BYTE.load(Relaxed)]);
    super::hash_byte(hash, bytes[0]);
}

// The spelling of the rendered key is immaterial to dependency notes.
#[expect(dead_code, reason = "Kani stub")]
fn key(_: std::fmt::Arguments<'_>) -> String {
    assert!(HASHED.load(Relaxed));
    "#".into()
}

// Each path in this fixture is one ordinary ASCII component.
#[expect(dead_code, reason = "Kani stub")]
fn equal(a: &PathBuf, b: &PathBuf) -> bool {
    a.as_os_str() == b.as_os_str()
}

// Unroll the fixed width option comparison without raising the bound
// for every loop in allocation and path handling.
#[expect(dead_code, reason = "Kani stub")]
fn prefix(a: &[u8], b: &[u8]) -> bool {
    assert!(a.len() == 7 && b.len() == 7);
    let same = |i: usize| a[i].eq_ignore_ascii_case(&b[i]);
    same(0) && same(1) && same(2) && same(3) && same(4) && same(5) && same(6)
}

#[kani::proof]
#[kani::stub(<[u8]>::eq_ignore_ascii_case, prefix)]
#[kani::stub(<std::path::PathBuf as std::prelude::v1::PartialEq<std::path::PathBuf>>::eq, equal)]
#[kani::unwind(3)]
#[kani::stub(bald_input_name::stable_input_name, stable_name)]
#[kani::stub(std::fs::read, read)]
#[kani::stub(super::hash_bytes, content)]
#[kani::stub(std::fmt::format, key)]
fn only_successfully_hashed_natvis_paths_omit_their_notes() {
    let temporary: bool = kani::any();
    let readable: bool = kani::any();
    let arg = "/NATVIS:t";
    TEMPORARY.store(temporary, Relaxed);
    READABLE.store(readable, Relaxed);
    BYTE.store(kani::any(), Relaxed);
    let same: bool = kani::any();
    let paths = [PathBuf::from(if same { &arg[8..] } else { "p" })];
    let direct: bool = kani::any();
    // An earlier argument may already have recorded an unrelated digest.
    let earlier: bool = kani::any();
    let mut hashed = Vec::with_capacity(2);
    if earlier {
        hashed.push(PathBuf::from("q"));
    }
    let key = super::normalize_natvis(arg, direct, &mut hashed);
    let by_content = !direct && temporary && readable;
    assert!(READ.load(Relaxed) == (!direct && temporary));
    assert!(key.as_deref() == by_content.then_some("#"));
    assert!(HASHED.load(Relaxed) == by_content);
    assert!(hashed.len() == usize::from(earlier) + usize::from(by_content));
    if earlier {
        assert!(hashed[0].as_os_str().as_encoded_bytes() == b"q");
    }
    if by_content {
        assert!(hashed[usize::from(earlier)].as_os_str().as_encoded_bytes() == b"t");
    }
    let noted = super::noted(&paths, &hashed).next().is_some();
    assert!(noted == !(same && by_content));
    kani::cover!(earlier && same && by_content, "second content key suppresses its own note");
    kani::cover!(by_content && !same, "other dependency retained");
    kani::cover!(by_content && same, "readable temporary path replaced by a content key");
    kani::cover!(!direct && temporary && !readable && same, "unreadable temporary still noted");
    kani::cover!(direct && temporary && readable, "direct input bypasses option normalization");
    kani::cover!(!direct && !temporary, "ordinary file keeps its note");
}
