//! Preserve the Rust 1.100 Take<StreamingDecoder> read schedule. An
//! application can see different bytes and cursors after a late read
//! error if a reader decodes ahead to satisfy a different buffer size.
use super::{
    Command, Edits, Package, Path, Resolver, Result, Value, digest_bytes, emit, ensure, fs, json, span, write,
};
use anyhow::Context;
use std::{collections::BTreeSet, ops::Range};

const HELPER: &str = include_str!("read.rs.in");
const STREAMING: &str = "b2f1084f57256ca8ee5cd5782e52f4d541d19c52801429846121c0ef0f34b8cb";
const RUSTC: &str = "0ef1bc386059596dada8fb65b50425aab2ea637a";
const SOURCE: &str = "read_to_end";
const REPLACEMENT: &str = "__zstd_read";
const _: () = assert!(SOURCE.len() == REPLACEMENT.len());

#[derive(Ord, PartialOrd, Eq, PartialEq, Debug)]
struct Call {
    byte: usize,
    start: usize,
    dest: usize,
    end: usize,
    decoder: String,
}

impl Call {
    fn range(&self) -> Range<usize> {
        self.byte..self.byte + SOURCE.len()
    }
}

fn calls(src: &Path, provider: &Path, records: &str, phase: &str) -> Result<BTreeSet<Call>> {
    let mut seen = BTreeSet::new();
    for row in records.lines().filter(|s| s.starts_with("codec_append")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["codec_append", state, a, b, from, buf, to, definition, decoder, error] = fields.as_slice() else {
            anyhow::bail!("expected an unexpanded bounded decoder call");
        };
        let (target, offset) = definition.rsplit_once(':').context("missing decoder definition")?;
        ensure!(
            Path::new(target).canonicalize()? == provider.canonicalize()?
                && fs::read_to_string(provider)?
                    .get(offset.parse::<usize>()?..)
                    .is_some_and(|s| s.starts_with("pub struct StreamingDecoder<")),
            "different decoder definition {definition}"
        );
        let (file, name) = span(src, a, b)?;
        let (base, prefix) = span(src, from, a)?;
        let (dest, suffix) = span(src, buf, to)?;
        ensure!(
            *state == phase
                && file == src.join("lib.rs")
                && base == file
                && dest == file
                && name.len() == SOURCE.len()
                && name.end < suffix.start
                && !decoder.is_empty()
                && *error == "std::io::Error",
            "unexpected bounded decoder call"
        );
        let call = Call {
            byte: name.start,
            start: prefix.start,
            dest: suffix.start,
            end: suffix.end,
            decoder: (*decoder).to_owned(),
        };
        ensure!(seen.insert(call), "duplicate bounded decoder location");
    }
    Ok(seen)
}

fn eligible(dep: &Package) -> bool {
    dep.external && dep.package_id == "registry+https://github.com/rust-lang/crates.io-index#ruzstd@0.8.3"
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Option<Value>> {
    // The Cargo edge only selects inspection. Require the typed operation
    // and the concrete holder, source, decoder and output in both modes.
    let Some(dep) = p.deps.iter().filter_map(|k| r.reference_graph().get(k)).find(|d| eligible(d)) else {
        return Ok(None);
    };
    let path = src.join("lib.rs");
    if !path.is_file() || !fs::read_to_string(&path)?.contains(SOURCE) {
        return Ok(None);
    }
    let decoder = dep.src.join("decoding/streaming_decoder.rs");
    let inspect = |test, phase: &str| calls(src, &decoder, &r.codec(id, p, src, test)?, phase);
    let original = inspect(false, "original")?;
    if original.is_empty() {
        return Ok(None);
    }
    let version = Command::new("rustc").arg("-Vv").output()?;
    ensure!(
        version.status.success()
            && String::from_utf8(version.stdout)?.lines().any(|s| s.strip_prefix("commit-hash: ") == Some(RUSTC)),
        "review the standard Take and default_read_to_end bodies for this Rust release"
    );
    ensure!(
        dep.features.iter().any(|f| f == "std")
            && digest_bytes(&fs::read(&decoder)?) == STREAMING
            && p.target_env.as_deref() == Some("gnu")
            && matches!(p.edition.as_str(), "2021" | "2024")
            && inspect(true, "original")? == original,
        "review bounded decoder, target or conditional read sites"
    );
    let input = fs::read_to_string(&path)?;
    for name in [
        REPLACEMENT,
        "__ZstdAppend",
        "__ZstdTail",
        "__codec_append",
        "__codec_space",
        "__codec_room",
        "__codec_ceiling",
    ] {
        ensure!(!input.contains(name), "reserved Zstd reader identifier {name}");
    }
    // Change exactly the method identifier. The extension still receives
    // &mut self by auto-borrow, so evaluation, drop scope and locations of
    // receiver, size, destination and surrounding error handling stay put.
    let mut edits = Edits::new();
    let file = edits.entry(path).or_default();
    for c in &original {
        ensure!(input.get(c.range()).context("read span")? == SOURCE, "unexpected decoder method spelling");
        file.push((c.range(), REPLACEMENT.to_owned(), "bounded read"));
    }
    let n = input.len();
    file.push((n..n, format!("\n{HELPER}"), "bounded read schedule"));
    let temp = tempfile::tempdir()?;
    let base = temp.path().join("src");
    emit::copy(src, &base)?;
    let forward = || Ok::<_, anyhow::Error>([r.forward(id, p, src, false)?, r.forward(id, p, src, true)?]);
    let before = forward()?;
    let changes = write(src, edits)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(inspect(test, "projected")? == original, "bounded decoder argument or target changed");
    }
    let (tracked, skipped) = crate::script::check_read_locations(&base, src, &before, &forward()?)?;
    Ok(Some(json!({
        "rule":"bounded Zstd reads","classification":"experimental","edits":changes,
        "rustc_commit":RUSTC,"decoder_sha256":STREAMING,"helper_sha256":digest_bytes(HELPER.as_bytes()),
        "validated":["library","test"],"tracked_references":tracked,"unread":skipped,
        "limit":"Pinned Rust 1.100 default Read::read_buf and Take on Linux x86-64. Runtime comparisons cover read sizes, retained prefixes and errors. Allocation failure is untested."
    })))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evidence_requires_the_same_decoder_method_and_file() -> Result<()> {
        let files = tempfile::tempdir()?;
        let path = files.path();
        let source = path.join("lib.rs");
        let definition = path.join("streaming_decoder.rs");
        fs::write(&source, "dec.take(5).read_to_end(&mut out)")?;
        fs::write(&definition, "pub struct StreamingDecoder<T>(T);")?;
        let s = source.display();
        let d = definition.display();
        let row =
            format!("codec_append\toriginal\t{s}:12\t{s}:23\t{s}:0\t{s}:24\t{s}:33\t{d}:0\tdecoder\tstd::io::Error");
        let collect = |r: &str| calls(path, &definition, r, "original");
        let expected = collect(&row)?;
        assert_eq!(expected.len(), 1);
        assert_eq!(expected.first().unwrap().range(), 12..23);
        assert_eq!(calls(path, &definition, &row.replace("original", "projected"), "projected")?, expected);
        for changed in [
            "codec_append_expanded".into(),
            row.replace("original", "projected"),
            row.replace("std::io::Error", "other::Error"),
            row.replace(&format!("{d}:0"), &format!("{d}:1")),
            row.replace(&format!("{d}:0"), &format!("{s}:0")),
            row.replace(&format!("{s}:23"), &format!("{s}:24")),
            row.replace(&format!("{s}:24"), &format!("{d}:24")),
            format!("{row}\n{row}"),
        ] {
            assert!(collect(&changed).is_err(), "{changed}");
        }
        Ok(())
    }

    #[test]
    fn standard_take_sizes_short_reads_retries_errors_and_unwind() -> Result<()> {
        // Test the exact appended code in Rust. Individual I/O events are
        // observable, including buffers offered again after Interrupted.
        let cases = r#"
use std::io::{self, Read};
use std::panic::{catch_unwind, AssertUnwindSafe};

struct Steps {
    index: usize,
    end: u8,
    requests: Vec<usize>,
}

impl Read for Steps {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        self.requests.push(out.len());
        self.index += 1;
        let count = match self.index {
            1 | 4 => return Err(io::ErrorKind::Interrupted.into()),
            2 | 6 => 1,
            3 => 7,
            5 => out.len(),
            _ => match self.end {
                0 => 0,
                1 => return Err(io::ErrorKind::UnexpectedEof.into()),
                _ => panic!("read"),
            },
        }.min(out.len());
        out[..count].fill(self.index as u8);
        Ok(count)
    }
}

fn run(native: bool, cap: usize, start: usize, limit: u64, end: u8)
    -> (Option<Result<usize,io::ErrorKind>>, Vec<usize>, Vec<u8>, usize, u64)
{
    let mut stream = Steps { index: 0, end, requests: vec![] }.take(limit);
    let mut out = Vec::with_capacity(cap);
    out.resize(start, 0x55);
    let result = catch_unwind(AssertUnwindSafe(|| {
        if native { stream.read_to_end(&mut out) } else { stream.__zstd_read(&mut out) }
    })).ok().map(|r|r.map_err(|e|e.kind()));
    let limit = stream.limit();
    let cap = out.capacity();
    (result, stream.into_inner().requests, out, cap, limit)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for start in [0, 1, 8, 129] {
        for spare in [0, 1, 31, 32, 33, 39, 40, 41, 8191, 8192, 8193, 20000] {
            for limit in [0, 1, 7, 8, 9, 31, 32, 33, 8192, 8200, u64::MAX] {
                for end in 0..3 {
                    let test = |native| run(native, start + spare, start, limit, end);
                    let expected = test(true);
                    assert_eq!(test(false), expected, "{start} {spare} {limit} {end}");
                    if limit == u64::MAX {
                        match end {
                            0 => assert!(matches!(expected.0, Some(Ok(_)))),
                            1 => assert_eq!(expected.0, Some(Err(io::ErrorKind::UnexpectedEof))),
                            _ => assert!(expected.0.is_none()),
                        }
                    }
                }
            }
        }
    }
}
"#;
        let folder = tempfile::tempdir()?;
        let source = folder.path().join("test.rs");
        let app = folder.path().join("test");
        fs::write(&source, format!("{HELPER}\n{cases}"))?;
        ensure!(
            Command::new("rustc").args(["-O", "--edition=2024"]).arg(source).arg("-o").arg(&app).status()?.success()
        );
        ensure!(Command::new(app).status()?.success());
        Ok(())
    }
}
