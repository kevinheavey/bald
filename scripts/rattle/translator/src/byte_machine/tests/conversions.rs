use super::*;

const VIEWS: &str = r#"
mod guard { pub trait OnlyBytes {} }
impl guard::OnlyBytes for [u8] {}
impl<const N:usize> guard::OnlyBytes for [u8;N] {}
pub trait Input:guard::OnlyBytes {
    fn raw(&self)->&[u8];
    fn read(&self)->Option<&str> {
        core::str::from_utf8(self.raw()).ok().map(|_|unsafe {
            core::str::from_utf8_unchecked(self.raw())
        })
    }
}
impl Input for [u8] { fn raw(&self)->&[u8]{self} }
impl<const N:usize> Input for [u8;N] { fn raw(&self)->&[u8]{self} }
"#;

#[test]
fn merging_getters_requires_closed_identity_implementations() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let calls = |code: &str, test: bool| -> Result<(usize, usize)> {
        let p = input(dir.path(), code)?;
        let rows = r.discover_mode("codes", &p, &p.src, test)?;
        let count = |kind: &str| rows.lines().filter(|l| l.starts_with(&format!("byte_conversion\t{kind}\t"))).count();
        Ok((count("identity"), count("cast")))
    };
    assert_eq!(calls(VIEWS, false)?, (2, 1));
    for other in [
        VIEWS.replace("mod guard", "pub mod guard"),
        format!("{VIEWS}\npub use guard::OnlyBytes;"),
        format!("{VIEWS}\nimpl guard::OnlyBytes for Vec<u8>{{}}"),
        VIEWS.replacen("{self}", "{&self[..]}", 1),
        VIEWS.replace("{self}", "{ let _ = self.len(); self }"),
        VIEWS.replace("{self}", "{b\"a different slice\"}"),
    ] {
        assert_eq!(calls(&other, false)?, (0, 1), "{other}");
    }
    let extra = format!("{VIEWS}\n#[cfg(test)] impl guard::OnlyBytes for Vec<u8>{{}}");
    assert_eq!(calls(&extra, false)?, (2, 1));
    assert_eq!(calls(&extra, true)?, (0, 1));
    assert_eq!(
        calls(
            &format!(
                "mod text {{pub unsafe fn from_utf8_unchecked(_: &[u8])->&str {{\"\"}}}}\n{}",
                VIEWS.replace("core::str::from_utf8_unchecked", "text::from_utf8_unchecked")
            ),
            false
        )?,
        (2, 0)
    );
    Ok(())
}

#[test]
fn hidden_owners_come_from_the_active_signatures() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let code = VIEWS.replace(
        "fn read(&self)",
        r#"
        #[cfg(test)]
        fn tail(&self, _:Packet, _: std::borrow::Cow<'_,std::ffi::OsStr>, _: String) {}
        fn read(&self)"#,
    ) + "\npub struct Packet(Option<Box<[u8]>>, Option<Box<Packet>>);";
    let p = input(dir.path(), &code)?;
    for test in [false, true] {
        let rows = r.discover_mode("codes", &p, &p.src, test)?;
        let hidden = rows.lines().find(|l| l.starts_with("byte_conversion\tcast\t")).context("missing conversion")?;
        assert_eq!(hidden.rsplit_once('\t').unwrap().1, if test { "boxed,os,string" } else { "" });
    }
    Ok(())
}

const TRANSFER: &str = r#"
mod permit { pub trait Owner {} }
impl permit::Owner for Vec<u8> {}
pub trait Bytes {
    fn text(&self) -> std::borrow::Cow<'_,str>;
}
impl Bytes for [u8] {
    fn text(&self) -> std::borrow::Cow<'_,str> {String::from_utf8_lossy(self)}
}
pub trait Buffer: permit::Owner {
    fn storage(&self) -> &Vec<u8>;
    fn consume(self) -> Vec<u8> where Self: Sized;
    fn drain(&mut self) -> std::vec::Drain<'_,u8>;
    unsafe fn assume_text(self) -> String where Self: Sized {
        String::from_utf8_unchecked(self.consume())
    }
    fn into_text(self) -> String where Self: Sized {
        match self.storage().text() {
            std::borrow::Cow::Borrowed(_) => unsafe {self.assume_text()},
            std::borrow::Cow::Owned(s) => s,
        }
    }
}
impl Buffer for Vec<u8> {
    fn storage(&self)-> &Vec<u8> {self}
    fn consume(self)->Vec<u8>{self}
    fn drain(&mut self)->std::vec::Drain<'_,u8>{self.drain(..)}
}
"#;

#[test]
fn vector_transfers_keep_the_selected_owner_and_constructor() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let calls = |code: &str, test: bool| -> Result<Vec<String>> {
        let p = input(dir.path(), code)?;
        let rows = r.discover_mode("buffers", &p, &p.src, test)?;
        let mut roles = vec![];
        for row in rows.lines().filter_map(|s| s.strip_prefix("byte_transfer\t")) {
            let (kind, rest) = row.split_once('\t').context("missing transfer call")?;
            if kind == "cast" {
                ensure!(rest.ends_with("\tgap,string"), "wrong owner types");
            }
            roles.push(kind.to_owned());
        }
        roles.sort();
        Ok(roles)
    };
    let all = ["borrow", "cast", "lossy", "move", "string"];
    assert_eq!(calls(TRANSFER, false)?, all);
    assert_eq!(calls(TRANSFER, true)?, all);
    assert!(calls(&TRANSFER.replace("mod permit", "pub mod permit"), false)?.is_empty());
    let extra = format!("{TRANSFER}\n#[cfg(test)] impl permit::Owner for Vec<u16> {{}}");
    assert_eq!(calls(&extra, false)?, all);
    assert!(calls(&extra, true)?.is_empty());
    let local =
        TRANSFER.replace("String::from_utf8_unchecked(self.consume())", "Fake::from_utf8_unchecked(self.consume())");
    let local =
        format!("{local}\nstruct Fake;impl Fake {{ fn from_utf8_unchecked(_:Vec<u8>)->String{{String::new()}} }}");
    assert_eq!(calls(&local, false)?, ["borrow", "lossy", "move", "string"]);
    Ok(())
}
