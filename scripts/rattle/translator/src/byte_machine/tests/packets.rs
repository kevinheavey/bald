//! A different alphabet and a two-tag prefix path. This never supplies
//! a dependency or a scanner to the selected byte-string package.
use super::*;

const PACKETS: &str = r#"
#[inline]
pub fn recover<T:AsRef<[u8]>>(packet:T)->(char,usize) {
    match field(packet) {
        (Some(letter), n) => (letter,n),
        (None, width) => ('?',width),
    }
}

mod tags {
    pub fn pair(_: &[u8])->usize {2}
}

pub struct Fields<'data>{unread:&'data [u8]}
pub fn fields(data:&[u8])->Fields<'_> {Fields{unread:data}}

impl<'data> Iterator for Fields<'data> {
    type Item=char;
    #[inline]
    fn next(&mut self)->Option<char> {
        let (value,advance) = recover(self.unread);
        if advance == 0 {return None;}
        self.unread = &self.unread[advance..];
        Some(value)
    }
    #[inline]
    fn count(mut self)->usize {
        let mut units = 0;
        loop {
            match self.unread {
                [a,b,..] if *a<=127 && *b<=127 => {
                    let pair_len = tags::pair(self.unread);
                    units += pair_len;
                    self.unread = &self.unread[pair_len..];
                }
                _=>(),
            }
            let (_tag,n)=field(self.unread);
            if n == 0 {return units;} else {
                units+=1;
                self.unread=&self.unread[n..];
            }
        }
    }
}
"#;

#[test]
fn bind_typed_iteration_and_keep_the_fast_scan() -> Result<()> {
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let tmp = tempfile::tempdir()?;
    let try_code = |code: &str| -> Result<_> {
        let p = input(tmp.path(), code)?;
        let rows = r.discover("octets", &p, &p.src)?;
        check(&p.src, "octets", &p, &r, &rows)?.context("missing packet decoder")
    };
    let code = packet_reader() + PACKETS;
    let plan = try_code(&code)?;
    let reader = plan.reader.as_ref().context("missing reader")?;
    assert!(reader.stream.is_some());
    let generated = plan.module("octets", true)?;
    assert!(generated.contains("tags::pair(self.unread)"));
    assert!(generated.contains("('?',width)"));
    assert!(generated.contains("Consumes before.unread.now result after.unread.now"));
    assert_eq!(plan.names["advance"], "n");
    assert_eq!(plan.names["next_size"], "advance");
    for changed in [
        code.replace("units+=1;", "units+=2;"),
        code.replace("self.unread[advance..]", "self.unread[1..]"),
        code.replace("let pair_len = tags::pair(self.unread);", "let pair_len=2;"),
    ] {
        let p = try_code(&changed)?;
        assert!(p.reader.unwrap().stream.is_none());
    }
    let changed = code.replace(
        "mod tags {",
        r#"
        mod variants {
           pub mod test {pub fn pair(_: &[u8])->usize {0}}
        }
        #[cfg(test)] use variants::test as tags;
        #[cfg(not(test))] mod tags {
    "#,
    );
    let Err(e) = try_code(&changed) else { anyhow::bail!("accepted a test-only change to the scanner") };
    ensure!(e.to_string().contains("changed iterator"), "{e:#}");
    Ok(())
}

#[test]
#[ignore = "strict stock verdict over a renamed, non-UTF8 protocol and a false count"]
fn strict_packet_count() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let p = input(tmp.path(), &(packet_reader() + PACKETS))?;
    let (label, edits) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    let report = edits.iter().find(|e| e["rule"] == "byte_machine").context("missing packet contract")?;
    ensure!(report["iterator_progress"] == true, "missing iterator proof");
    let driver = tmp.path().join("main.rs");
    fs::write(
        &driver,
        r#"
fn compare(bytes:&[u8])->usize {
    let mut iter=octets::fields(bytes);
    let mut seen=0;
    while iter.next().is_some() {
        seen+=1;
    }
    let n=octets::fields(bytes).count();
    assert_eq!(n,seen);
    assert_eq!(n==0,bytes.is_empty());
    assert!(n<=bytes.len());
    n
}
fn main(){
    let mut total=compare(&[]);
    for hi in 0..256u32 {
        total+=compare(&[hi as u8]);
        for lo in 0..256u32 {
            total+=compare(&[hi as u8,lo as u8]);
            total+=compare(&[1,2,hi as u8,lo as u8,3,4,254]);
        }
    }
    println!("{total}");
}
"#,
    )?;
    crate::compare::run_units(&root, &[("octets".into(), &p, &label)], &driver, Default::default(), tmp.path(), &r)?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing iterator client")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict iterator verdict"
    );
    eprintln!("strict packet verdict {client}");
    let log = reject_edit(&root, &label, "src/rattle_byte_machine.rt", "units+=1;", "units+=2;")?;
    ensure!(
        log.contains("/proofs/ByteStream.antt:")
            && log.contains("k.units.is")
            && log.lines().any(|s| s == "found 1 error"),
        "wrong double increment failure: {log}"
    );
    Ok(())
}
