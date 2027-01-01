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
