//! Writers with a buffer, second handles of a file, and parts drained from a list.
#![cfg(test)]

use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::Path;

fn lines(out: &mut BufWriter<File>, count: usize) -> io::Result<()> {
    for i in 0..count {
        writeln!(out, "line {i}")?;
    }
    Ok(())
}

fn records(file: &mut File, records: &[&[u8]]) -> io::Result<()> {
    let mut out = BufWriter::with_capacity(8, file);
    for record in records {
        out.write_all(&(record.len() as u32).to_le_bytes())?;
        out.write_all(record)?;
    }
    out.flush()
}

fn generic<W: Write>(mut to: W, text: &str) -> io::Result<()> {
    to.write_all(text.as_bytes())?;
    write!(to, "!")
}

fn size(path: &Path) -> u64 {
    fs::metadata(path).unwrap().len()
}

#[test]
fn held_back() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    let mut out = BufWriter::with_capacity(8, File::create(&path).unwrap());
    let mut sizes = Vec::new();
    for text in ["abc", "defgh", "i", "0123456789", "j", "klmnopq", "r", "01234567", ""] {
        out.write_all(text.as_bytes()).unwrap();
        sizes.push(size(&path));
    }
    assert_eq!(sizes, [0, 0, 8, 19, 19, 19, 27, 36, 36]);
    out.flush().unwrap();
    assert_eq!(fs::read(&path).unwrap(), b"abcdefghi0123456789jklmnopqr01234567");
    out.write_all(b"end").unwrap();
    drop(out);
    assert_eq!(size(&path), 39);
}

#[test]
fn dropped() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    {
        let mut out = BufWriter::new(File::create(&path).unwrap());
        lines(&mut out, 1000).unwrap();
        assert_eq!(size(&path) / 8192, 0);
        assert!(out.write_all(&[b'x'; 9000]).is_ok());
        lines(&mut out, 1).unwrap();
        assert_eq!(size(&path), 8890 + 9000);
    }
    assert_eq!(size(&path), 8890 + 9000 + 7);
    generic(BufWriter::new(File::create(&path).unwrap()), "text").unwrap();
    assert_eq!(fs::read_to_string(&path).unwrap(), "text!");
    let maybe = (size(&path) == 5).then(|| BufWriter::new(File::create(&path).unwrap()));
    if let Some(mut out) = maybe {
        out.write_all(b"one").unwrap();
        assert_eq!(size(&path), 0);
    }
    assert_eq!(size(&path), 3);
}

#[test]
fn to_a_lent_file() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    let mut file = File::options().read(true).write(true).create(true).truncate(true).open(&path).unwrap();
    records(&mut file, &[b"ab", b"", b"0123456789"]).unwrap();
    {
        let mut out = BufWriter::new(&file);
        out.write_all(b"tail").unwrap();
    }
    file.write_all(b".").unwrap();
    file.seek(SeekFrom::Start(0)).unwrap();
    let mut all = Vec::new();
    file.read_to_end(&mut all).unwrap();
    assert_eq!(all, b"\x02\0\0\0ab\0\0\0\0\x0a\0\0\00123456789tail.");
}

#[test]
fn refused_by_the_file() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    fs::write(&path, "kept").unwrap();
    let mut out = BufWriter::with_capacity(4, File::open(&path).unwrap());
    out.write_all(b"abc").unwrap();
    assert_eq!(out.write_all(b"de").unwrap_err().raw_os_error(), Some(9));
    assert_eq!(out.flush().unwrap_err().raw_os_error(), Some(9));
    drop(out);
    assert_eq!(fs::read(&path).unwrap(), b"kept");
}

#[test]
fn streams() {
    let mut out = BufWriter::new(io::stdout());
    writeln!(out, "to the output").unwrap();
    out.flush().unwrap();
    let mut errors = BufWriter::new(io::stderr().lock());
    writeln!(errors, "to the errors").unwrap();
}

fn report(path: Option<&Path>, lines: &[&str]) -> io::Result<()> {
    let mut out: Box<dyn Write> = match path {
        Some(path) => Box::new(BufWriter::new(fs::OpenOptions::new().append(true).open(path)?)),
        None => Box::new(io::stderr().lock()),
    };
    for line in lines {
        if line.is_empty() {
            return Ok(());
        }
        writeln!(out, "- {line}")?;
        out.write_all(b".")?;
    }
    out.flush().map_err(Into::into)
}

#[test]
fn either_in_a_box() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    assert!(report(Some(&path), &["x"]).is_err());
    fs::write(&path, "first\n").unwrap();
    report(Some(&path), &["x", "y"]).unwrap();
    report(Some(&path), &["z", "", "never"]).unwrap();
    report(None, &["to the errors", ""]).unwrap();
    assert_eq!(fs::read_to_string(&path).unwrap(), "first\n- x\n.- y\n.- z\n.");
    let mut out: Box<dyn Write> = Box::new(io::stdout());
    out.write_all(b"to the output\n").unwrap();
    drop(out);
}

#[test]
fn second_handles() {
    let mut first = tempfile::tempfile().unwrap();
    let mut second = first.try_clone().unwrap();
    second.write_all(b"abc").unwrap();
    first.write_all(b"def").unwrap();
    assert_eq!(second.stream_position().unwrap(), 6);
    drop(first);
    second.rewind().unwrap();
    let mut text = String::new();
    second.read_to_string(&mut text).unwrap();
    assert_eq!(text, "abcdef");
}

#[test]
fn drained() {
    let mut all: Vec<String> = (0..8).map(|i| i.to_string()).collect();
    let part: Vec<String> = all.drain(2..5).collect();
    assert_eq!((part.join(""), all.join("")), ("234".to_owned(), "01567".to_owned()));
    let part: Vec<String> = all.drain(..1).collect();
    assert_eq!((part.join(""), all.join("")), ("0".to_owned(), "1567".to_owned()));
    let part: Vec<String> = all.drain(4..).collect();
    assert_eq!((part.len(), all.len()), (0, 4));
}
