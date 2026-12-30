//! Processes, open files, and temporary files that go when they are dropped.
//! Every test writes only below a directory it made itself.
use std::fs::File;
use std::io::{ErrorKind, Read as _, Seek as _, SeekFrom, Write as _};
use std::os::unix::fs::{FileExt as _, PermissionsExt as _};
use std::os::unix::process::ExitStatusExt as _;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

/// A shell's answer, with the values it was given.
pub fn shell(script: &str, value: &str) -> std::io::Result<Output> {
    Command::new("sh").args(["-c", script, "sh"]).arg(value).env("RS_VALUE", value).output()
}

/// The last `n` bytes of a file, or `None` if it is shorter.
pub fn tail(mut file: &File, n: usize) -> Option<Vec<u8>> {
    let size = file.metadata().ok()?.len();
    file.seek(SeekFrom::Start(size.checked_sub(n as u64)?)).ok()?;
    let mut bytes = Vec::new();
    file.take(n as u64).read_to_end(&mut bytes).ok()?;
    Some(bytes)
}

#[derive(Debug)]
pub struct Witness(pub u8);

impl std::fmt::Display for Witness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "witness {}", self.0)
    }
}

impl std::error::Error for Witness {}

/// Owns a file and a directory, which go in this order.
pub struct Kept {
    pub file: tempfile::NamedTempFile,
    pub directory: tempfile::TempDir,
}

impl Kept {
    pub fn new() -> std::io::Result<Self> {
        let directory = tempfile::TempDir::new()?;
        Ok(Self { file: tempfile::NamedTempFile::new_in(directory.path())?, directory })
    }

    /// Keeps the directory, and the file goes.
    pub fn directory(self) -> tempfile::TempDir {
        self.directory
    }
}

/// `None` after the first directory exists: it goes although nothing gets it.
pub fn both(place: &std::path::Path, second: Option<u8>) -> Option<(PathBuf, u8)> {
    fn keep(directory: tempfile::TempDir, second: u8) -> (PathBuf, u8) {
        (directory.path().to_owned(), second)
    }
    Some(keep(tempfile::tempdir_in(place).unwrap(), second?))
}

/// The file exists when the second operand fails, in a struct as in a call.
pub fn struct_or_none(place: &std::path::Path, name: &str) -> std::io::Result<Kept> {
    let directory = tempfile::tempdir_in(place)?;
    let file = tempfile::NamedTempFile::new_in(place)?;
    Ok(Kept { file, directory: { std::fs::read(name)?; directory } })
}

pub fn attempt(place: &std::path::Path, name: &str) -> std::io::Result<()> {
    struct_or_none(place, name)?;
    Ok(())
}

/// How many entries a directory has.
pub fn count(place: &std::path::Path) -> usize {
    let mut n = 0;
    for entry in std::fs::read_dir(place).unwrap() {
        entry.unwrap();
        n += 1;
    }
    n
}

/// Leaves by the way that `how` names, and tells what was there at each step.
pub fn ways_out(place: &std::path::Path, how: u8, seen: &mut Vec<usize>) -> Option<u8> {
    let first = tempfile::tempdir_in(place).ok()?;
    let mut last = 0;
    'outer: for i in 0..3u8 {
        let second = if i == 0 { tempfile::tempdir_in(place).ok()? } else { tempfile::tempdir_in(first.path()).ok()? };
        seen.push(count(place));
        for j in 0..3u8 {
            let _third = tempfile::NamedTempFile::new_in(second.path()).ok()?;
            seen.push(count(second.path()));
            match (how, i, j) {
                (1, 1, 1) => break 'outer,
                (2, _, 1) => continue 'outer,
                (3, 1, 0) => return Some(j),
                (4, 1, 2) => None?,
                _ => last = i * 3 + j,
            }
        }
        seen.push(count(second.path()));
    }
    seen.push(count(first.path()));
    let Some(end) = (how != 5).then_some(last) else { return None };
    Some(end)
}

/// A block's value is made before its variables go, and those before what is left of the statement.
#[allow(path_statements)]
pub fn blocks(place: &std::path::Path) -> Vec<usize> {
    let mut seen = Vec::new();
    let kept = {
        let _gone = tempfile::tempdir_in(place).unwrap();
        let kept = tempfile::tempdir_in(place).unwrap();
        seen.push(count(place));
        kept
    };
    seen.push(count(place));
    let sizes: Vec<usize> = (0..3)
        .map(|i| {
            let d = tempfile::tempdir_in(kept.path()).unwrap();
            if i == 1 {
                return count(d.path());
            }
            let _e = tempfile::tempdir_in(d.path()).unwrap();
            count(kept.path()) + count(d.path()) * 10
        })
        .collect();
    seen.extend(sizes);
    seen.push(count(kept.path()));
    let other = kept;
    let kept = tempfile::tempdir_in(other.path()).unwrap();
    seen.push(count(other.path()));
    drop(kept);
    seen.push(count(other.path()));
    let shadow = tempfile::tempdir_in(place).unwrap();
    let shadow = shadow.path().to_owned();
    seen.push(count(place) + count(&shadow));
    let _ = other;
    other;
    seen.push(count(place));
    seen
}

/// Makes a directory and a file in it, and returns early if asked to.
pub fn dropped(early: bool) -> (PathBuf, PathBuf) {
    let directory = tempfile::tempdir().unwrap();
    let inside = directory.path().join("inside");
    std::fs::write(&inside, "x").unwrap();
    if early {
        return (directory.path().to_owned(), inside);
    }
    let file = tempfile::NamedTempFile::new_in(directory.path()).unwrap();
    (directory.path().to_owned(), file.path().to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_process_keeps_its_streams_and_code_apart() {
        let done = shell("printf '%s' \"$1\"; printf '%s' \"$RS_VALUE\" >&2; exit 3", "a 'b' $c\n").unwrap();
        assert_eq!(done.stdout, b"a 'b' $c\n");
        assert_eq!(done.stderr, b"a 'b' $c\n");
        assert_eq!(done.status.code(), Some(3));
        assert!(!done.status.success());
        assert_eq!(done.status.to_string(), "exit status: 3");
        assert!(shell("exit 0", "").unwrap().status.success());
    }

    #[test]
    fn output_becomes_an_array_or_comes_back() {
        let bytes = || shell("printf abcd", "").unwrap().stdout;
        assert_eq!(<[u8; 4]>::try_from(bytes()).unwrap(), *b"abcd");
        let long: Result<[u8; 3], Vec<u8>> = bytes().try_into();
        assert_eq!(long.unwrap_err(), b"abcd");
        assert!(<[u8; 5]>::try_from(bytes()).is_err());
        let output = shell("printf 'a b'", "").unwrap();
        let mut text = String::from_utf8(output.stdout).unwrap();
        std::fmt::Write::write_fmt(&mut text, format_args!(" {}", 1)).unwrap();
        assert_eq!(text, "a b 1");
        let words: Vec<String> = [text, "c".to_owned()].into();
        let [first, second]: [String; 2] = words.clone().try_into().unwrap();
        assert_eq!((first.as_str(), second.as_str()), ("a b 1", "c"));
        let few: Result<[String; 3], Vec<String>> = words.try_into();
        assert_eq!(few.unwrap_err(), ["a b 1", "c"]);
    }

    #[test]
    fn output_need_not_be_text() {
        assert_eq!(shell("printf '\\377\\000\\376'", "").unwrap().stdout, [255, 0, 254]);
    }

    #[test]
    fn both_streams_may_be_longer_than_a_pipe() {
        let done = shell("head -c 300000 /dev/zero >&2; head -c 200000 /dev/zero", "").unwrap();
        assert_eq!((done.stdout.len(), done.stderr.len()), (200_000, 300_000));
    }

    #[test]
    fn a_signal_is_no_code() {
        let status = shell("kill -9 $$", "").unwrap().status;
        assert_eq!((status.code(), status.signal(), status.success()), (None, Some(9), false));
    }

    #[test]
    fn a_missing_program_is_an_error() {
        let e = Command::new("/no/such/program").output().unwrap_err();
        assert_eq!((e.kind(), e.raw_os_error()), (ErrorKind::NotFound, Some(2)));
    }

    #[test]
    fn a_process_gets_its_directory_and_environment() {
        let d = tempfile::tempdir().unwrap();
        let here = d.path().canonicalize().unwrap();
        let mut c = Command::new("/bin/sh");
        c.args(["-c", "pwd -P; printf %s \"$KEPT-${GONE-none}\""]).current_dir(&here).stderr(Stdio::null());
        c.env("GONE", "x").env("KEPT", "y").env_remove("GONE");
        let text = String::from_utf8(c.output().unwrap().stdout).unwrap();
        assert_eq!(text, format!("{}\ny-none", here.display()));
    }

    #[test]
    fn a_file_moves_its_cursor_and_can_shrink_and_grow() {
        let d = tempfile::tempdir().unwrap();
        let held = tempfile::NamedTempFile::new_in(d.path()).unwrap();
        let (p, mut f) = (held.path().to_owned(), held.as_file());
        f.write_all(b"0123456789").unwrap();
        assert_eq!(tail(f, 3).unwrap(), b"789");
        assert_eq!(tail(f, 0).unwrap(), b"");
        assert_eq!(tail(f, 11), None);
        f.write_all_at(b"ab", 12).unwrap();
        assert_eq!(f.stream_position().unwrap(), 10);
        assert_eq!(std::fs::read(&p).unwrap(), b"0123456789\0\0ab");
        f.set_len(4).unwrap();
        let mut two = [0; 2];
        f.read_exact_at(&mut two, 2).unwrap();
        assert_eq!(&two, b"23");
        assert_eq!(f.read_exact_at(&mut two, 3).unwrap_err().kind(), ErrorKind::UnexpectedEof);
        assert_eq!(File::create_new(&p).unwrap_err().kind(), ErrorKind::AlreadyExists);
        assert_eq!(File::open(d.path().join("none")).unwrap_err().kind(), ErrorKind::NotFound);
    }

    #[test]
    fn links_names_and_modes() {
        let d = tempfile::tempdir().unwrap();
        let (a, b, link) = (d.path().join("a"), d.path().join("b"), d.path().join("link"));
        std::fs::write(&a, "a").unwrap();
        std::fs::write(&b, "b").unwrap();
        std::fs::rename(&a, &b).unwrap();
        assert_eq!((a.exists(), std::fs::read(&b).unwrap()), (false, b"a".to_vec()));
        std::os::unix::fs::symlink("b", &link).unwrap();
        assert_eq!(link.canonicalize().unwrap(), b.canonicalize().unwrap());
        assert_eq!(std::os::unix::fs::symlink("b", &link).unwrap_err().kind(), ErrorKind::AlreadyExists);
        assert_eq!(d.path().join("link/").canonicalize().unwrap_err().raw_os_error(), Some(20));
        let around = d.path().join("..").join(d.path().file_name().unwrap()).join("./link");
        assert_eq!(around.canonicalize().unwrap(), b.canonicalize().unwrap());
        assert_eq!(a.canonicalize().unwrap_err().kind(), ErrorKind::NotFound);
        let private = tempfile::NamedTempFile::new_in(d.path()).unwrap();
        assert_eq!(private.path().metadata().unwrap().permissions().mode() & 0o7777, 0o600);
    }

    #[test]
    fn dropping_deletes() {
        for early in [false, true] {
            let (directory, file) = dropped(early);
            assert!(!directory.exists() && !file.exists());
        }
        let file = tempfile::NamedTempFile::new().unwrap();
        let path = file.path().to_owned();
        assert!(path.is_file());
        drop(file);
        assert!(!path.exists());
    }

    #[test]
    fn what_moves_is_dropped_by_its_new_owner() {
        let kept = Kept::new().unwrap();
        let (file, directory) = (kept.file.path().to_owned(), kept.directory.path().to_owned());
        assert!(file.exists());
        let moved = kept;
        assert!(file.exists());
        let left = moved.directory();
        assert!(!file.exists() && directory.exists());
        left.close().unwrap();
        assert!(!directory.exists());
    }

    #[test]
    fn a_loop_drops_at_each_turn_and_each_way_out() {
        let outer = tempfile::tempdir().unwrap();
        let entries = || {
            let mut n = 0;
            for entry in std::fs::read_dir(outer.path()).unwrap() {
                entry.unwrap();
                n += 1;
            }
            n
        };
        for i in 0..5 {
            assert_eq!(entries(), 0);
            let _a = tempfile::tempdir_in(outer.path()).unwrap();
            if i == 1 {
                continue;
            }
            let _b = tempfile::tempdir_in(outer.path()).unwrap();
            assert_eq!(entries(), 2);
            if i == 3 {
                break;
            }
        }
        assert_eq!(entries(), 0);
        assert_eq!(both(outer.path(), None), None);
        assert_eq!(entries(), 0);
        let (gone, seven) = both(outer.path(), Some(7)).unwrap();
        assert_eq!((gone.exists(), seven, entries()), (false, 7, 0));
        assert!(attempt(outer.path(), "/no/such/file").is_err());
        assert!(attempt(outer.path(), "/dev/null").is_ok());
        assert_eq!(entries(), 0);
        let _ = tempfile::tempdir_in(outer.path()).unwrap();
        tempfile::tempdir_in(outer.path()).unwrap();
        assert_eq!(entries(), 0);
        let there = tempfile::tempdir_in(outer.path()).unwrap().path().exists();
        assert_eq!((there, entries()), (true, 0));
    }

    #[test]
    fn every_way_out_of_a_block_drops_what_it_had() {
        let outer = tempfile::tempdir().unwrap();
        let mut told = Vec::new();
        for how in 0..6 {
            let mut seen = Vec::new();
            let end = ways_out(outer.path(), how, &mut seen);
            told.push((end, seen.iter().sum::<usize>(), seen.len()));
            assert_eq!(count(outer.path()), 0, "{how}");
        }
        let expected = [
            (Some(8), 13, 16),
            (Some(3), 8, 9),
            (Some(6), 10, 10),
            (Some(0), 7, 7),
            (None, 9, 9),
            (None, 13, 16),
        ];
        assert_eq!(told, expected);
        assert_eq!(blocks(outer.path()), [2, 1, 11, 0, 11, 0, 1, 0, 2, 1]);
        assert_eq!(count(outer.path()), 0);
    }

    #[test]
    fn a_file_closes_when_it_is_dropped() {
        let d = tempfile::tempdir().unwrap();
        let p = d.path().join("f");
        // An open file keeps its lock, and the next turn would wait for it.
        for i in 0..3u8 {
            let mut f = File::create(&p).unwrap();
            f.lock().unwrap();
            f.write_all(&[i]).unwrap();
        }
        File::open(&p).unwrap().lock().unwrap();
        File::open(&p).unwrap().lock().unwrap();
        assert_eq!(std::fs::read(&p).unwrap(), [2]);
    }

    #[test]
    fn an_error_keeps_its_cause() {
        let e = std::io::Error::new(ErrorKind::PermissionDenied, Witness(42));
        assert_eq!((e.kind(), e.raw_os_error(), e.to_string()), (ErrorKind::PermissionDenied, None, "witness 42".into()));
        assert_eq!(e.get_ref().unwrap().downcast_ref::<Witness>().unwrap().0, 42);
        assert!(e.get_ref().unwrap().downcast_ref::<std::num::ParseIntError>().is_none());
        assert!(std::io::Error::from_raw_os_error(2).get_ref().is_none());
        assert_eq!(format!("{e:?}"), "Custom { kind: PermissionDenied, error: Witness(42) }");
        assert_eq!(std::io::Error::other("text").to_string(), "text");
        assert_eq!(std::io::Error::other(u8::try_from(300).unwrap_err()).kind(), ErrorKind::Other);
    }

    #[test]
    fn a_search_path_may_have_empty_parts() {
        let parts: Vec<PathBuf> = std::env::split_paths("/a::/b:").collect();
        assert_eq!(parts, ["/a", "", "/b", ""].map(PathBuf::from));
        assert_eq!(std::env::split_paths("").count(), 1);
        assert_eq!(std::env::join_paths(&parts).unwrap(), "/a::/b:");
        assert!(std::env::join_paths(["a:b"]).is_err());
    }
}

#[test]
fn a_file_without_a_name() {
    use std::io::{Read, Seek, SeekFrom, Write};
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(b"some bytes").unwrap();
    file.seek(SeekFrom::Start(5)).unwrap();
    let mut rest = Vec::new();
    file.read_to_end(&mut rest).unwrap();
    assert_eq!((rest.as_slice(), file.metadata().unwrap().len()), (&b"bytes"[..], 10));
}
