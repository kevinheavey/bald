//! Paths, files and their errors.
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ffi::{OsStr, OsString};
use std::io::{self, ErrorKind};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Component, Path, PathBuf};

fn parts(p: &Path) -> String {
    let mut out = String::new();
    for part in p.components() {
        match part {
            Component::RootDir => out.push('R'),
            Component::CurDir => out.push('C'),
            Component::ParentDir => out.push('P'),
            Component::Normal(name) => out.push_str(&format!("<{}>", name.to_str().unwrap())),
            Component::Prefix(_) => out.push('?'),
        }
    }
    out
}

#[test]
fn paths_compare_by_component() {
    assert_eq!(Path::new("a//b/."), Path::new("a/b"));
    assert_ne!(Path::new("./a"), Path::new("a"));
    assert_eq!(Some(PathBuf::from("a/")), Some(Path::new("a").to_path_buf()));
    let mut set = BTreeSet::new();
    for text in ["a.b", "a/c", "a//c", "a"] {
        set.insert(PathBuf::from(text));
    }
    let shown: Vec<String> = set.iter().map(|p| p.display().to_string()).collect();
    assert_eq!(shown, ["a", "a/c", "a.b"]);
    let mut list = vec![PathBuf::from("b.c"), PathBuf::from("b/c")];
    list.sort();
    assert_eq!(list[0].as_os_str(), "b/c");
    assert_ne!(OsStr::new("a//b"), OsStr::new("a/b"));
}

#[test]
fn paths_come_apart() {
    assert_eq!(parts(Path::new("./a/./b/../c/")), "C<a><b>P<c>");
    assert_eq!(parts(Path::new("//a")), "R<a>");
    let p = Path::new("/usr/lib/libx.so.6");
    assert_eq!(p.parent().and_then(Path::file_name), Some(OsStr::new("lib")));
    assert_eq!(p.extension().unwrap(), "6");
    assert_eq!(p.with_extension("a").file_stem().unwrap().to_string_lossy(), "libx.so");
    assert_eq!(p.strip_prefix("/usr").unwrap(), Path::new("lib/libx.so.6"));
    assert_eq!(p.strip_prefix("/us").unwrap_err().to_string(), "prefix not found");
    assert!(p.starts_with("/usr/lib") && !p.starts_with("/usr/li") && p.ends_with("lib/libx.so.6"));
    let up: Vec<_> = p.ancestors().skip(1).map(|p| p.to_string_lossy().into_owned()).collect();
    assert_eq!(up, ["/usr/lib", "/usr", "/"]);
    assert_eq!(format!("{:?} {}", p, p.join("../y").display()), "\"/usr/lib/libx.so.6\" /usr/lib/libx.so.6/../y");
    let mut q = PathBuf::from("a");
    q.push("b");
    q.push("");
    assert_eq!(q.as_os_str().len(), 4);
    assert!(q.pop() && q.pop() && !q.pop());
}

#[test]
fn names_outside_utf_8() {
    let name = OsString::from_vec(b"x\xff.o".to_vec());
    assert_eq!(name.to_str(), None);
    assert_eq!(name.to_string_lossy(), "x\u{fffd}.o");
    assert_eq!(Path::new(&name).extension().map(OsStrExt::as_bytes), Some(b"o".as_slice()));
    assert_eq!(OsStr::from_bytes(b"ab").to_os_string().into_string().unwrap(), "ab");
}

fn rooted<'p>(root: Option<&Path>, path: &'p Path) -> Cow<'p, Path> {
    match root {
        Some(root) if path.has_root() => Cow::Owned(root.join(path.strip_prefix("/").unwrap())),
        _ => Cow::Borrowed(path),
    }
}

fn hex(bytes: &[u8]) -> Cow<'_, [u8]> {
    if bytes.contains(&0) { bytes.iter().map(|b| b + 1).collect::<Vec<u8>>().into() } else { bytes.into() }
}

#[test]
fn borrowed_or_owned() {
    let root = Path::new("/r");
    let moved = rooted(Some(root), Path::new("/a"));
    assert!(matches!(moved, Cow::Owned(_)));
    assert_eq!(moved, Path::new("/r/a"));
    assert!(matches!(rooted(None, root), Cow::Borrowed(_)));
    assert_eq!(rooted(None, root).into_owned(), PathBuf::from("/r"));
    assert_eq!(hex(b"a").as_ref(), b"a");
    assert_eq!(&*hex(b"a\0"), b"b\x01");
    assert_eq!(hex(b"a\0")[1..].len(), 1);
}

fn told<T>(result: io::Result<T>) -> String {
    match &result {
        Ok(_) => "ok".into(),
        Err(error) if error.kind() == ErrorKind::NotFound => format!("missing: {error}"),
        Err(error) => format!("{:?}: {error}", error.kind()),
    }
}

#[test]
fn files() -> io::Result<()> {
    let root = std::env::temp_dir().join(format!("rust-to-blood-{}", std::process::id()));
    let (file, deep) = (root.join("f"), root.join("d/e"));
    std::fs::create_dir_all(&deep)?;
    std::fs::create_dir_all(&deep)?;
    std::fs::write(&file, "text")?;
    std::fs::write(root.join("bad"), [0xff])?;
    assert_eq!(std::fs::read_to_string(&file)?, "text");
    assert_eq!(std::fs::read(root.join("bad"))?, [0xff]);
    assert_eq!(std::fs::metadata(&file)?.len(), 4);
    assert!(file.is_file() && !file.is_dir() && deep.is_dir() && deep.exists());
    let mut names: Vec<_> =
        std::fs::read_dir(&root)?.map(|entry| entry.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    assert_eq!(names, ["bad", "d", "f"]);
    let folders = std::fs::read_dir(&root)?.flatten().filter(|entry| entry.path().is_dir()).count();
    assert_eq!(folders, 1);

    assert_eq!(told(std::fs::read(root.join("n"))), "missing: No such file or directory (os error 2)");
    assert_eq!(told(std::fs::read(&root)), "IsADirectory: Is a directory (os error 21)");
    let text = "InvalidData: stream did not contain valid UTF-8";
    assert_eq!(told(std::fs::read_to_string(root.join("bad"))), text);
    assert_eq!(told(std::fs::create_dir(&deep)), "AlreadyExists: File exists (os error 17)");
    assert_eq!(told(std::fs::create_dir_all(&file)), "AlreadyExists: File exists (os error 17)");
    assert_eq!(told(std::fs::create_dir_all(file.join("g"))), "NotADirectory: Not a directory (os error 20)");
    assert_eq!(told(std::fs::read_dir(&file)), "NotADirectory: Not a directory (os error 20)");
    assert_eq!(told(std::fs::remove_file(&root)), "IsADirectory: Is a directory (os error 21)");
    assert_eq!(told(std::fs::remove_dir_all(&file)), "NotADirectory: Not a directory (os error 20)");
    std::fs::remove_file(&file)?;
    std::fs::remove_dir_all(&root)?;
    assert_eq!(told(std::fs::remove_dir_all(&root)), "missing: No such file or directory (os error 2)");
    assert_eq!(told::<()>(Err(io::Error::other("why"))), "Other: why");
    assert_eq!(told::<()>(Err(ErrorKind::NotFound.into())), "missing: entity not found");
    Ok(())
}

#[test]
fn variables_and_codes() {
    assert_eq!(std::env::var("RUST_TO_BLOOD_UNSET").ok(), None);
    assert!(std::env::var("RUST_TO_BLOOD_UNSET").is_err());
    assert!(std::env::var_os("RUST_TO_BLOOD_UNSET").is_none());
    assert_eq!(std::env::var("PATH").ok(), std::env::var_os("PATH").and_then(|path| path.into_string().ok()));
    assert!(std::env::var("PATH").is_ok_and(|path| !path.is_empty()));
    let error = io::Error::from_raw_os_error(13);
    assert_eq!(error.kind(), ErrorKind::PermissionDenied);
    assert_eq!(error.raw_os_error(), Some(13));
    assert_eq!(io::Error::other("why").raw_os_error(), None);
    assert_eq!(error.to_string(), "Permission denied (os error 13)");
}
