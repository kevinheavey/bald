use super::*;
use crate::graph::Graph;
mod transfer;

fn project(p: &Package, r: &Resolver<'_>, source: &str) -> Result<Option<String>> {
    let Some(groups) = Conditions::collect(&syn::parse_file(source)?) else { return Ok(None) };
    let active = Conditions::resolve([&groups].into_iter(), "records", p, r)?;
    groups.project(source, &active)
}

#[test]
fn selected_declarations_use_both_compiler_modes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let mut p = Package {
        src: tmp.path().join("src"),
        edition: "2021".into(),
        features: vec!["reading".into()],
        ..Package::default()
    };
    fs::create_dir_all(&p.src)?;
    let code = r#"
#[cfg(all(unix,feature="reading"))]
use std::vec::Vec;
#[cfg(not(unix))]
use other::List;
pub trait Source {
    #[cfg(feature="reading")]
    #[cfg(any(unix,feature="alternate"))]
    fn bytes(&self)->Vec<u8>;
    #[cfg(feature="alternate")]
    fn other(&self);
}
#[cfg(all(test, feature="reading"))]
mod checks {
    #[cfg(feature="reading")]
    fn run() {}
    #[cfg(not(feature="reading"))]
    fn absent() {}
}
"#;
    let active = project(&p, &r, code)?.context("cannot select byte declarations")?;
    assert_eq!(active.lines().count(), code.lines().count());
    assert!(active.contains("use std::vec::Vec") && active.contains("fn bytes"));
    assert!(!active.contains("use other") && !active.contains("fn other") && !active.contains("fn absent"));
    assert_eq!(active.matches("#[cfg(").count(), 1);
    assert!(active.contains("#[cfg(test)]\nmod checks") && active.contains("fn run"));
    p.features = vec!["alternate".into()];
    let other = project(&p, &r, code)?.context("cannot change byte configuration")?;
    assert!(!other.contains("cfg(") && !other.contains("fn bytes") && other.contains("fn other"));
    assert!(!other.contains("fn run") && !other.contains("fn absent") && !other.contains("mod checks"));
    for unsupported in [
        "#[cfg(not(test))] fn ordinary() {}",
        "#[cfg_attr(test, inline)] fn marked() {}",
        "struct Flag { #[cfg(unix)] a:u8 }",
        "fn runtime() -> bool {cfg!(unix)}",
    ] {
        assert!(project(&p, &r, unsupported)?.is_none(), "{unsupported}");
    }
    Ok(())
}

#[test]
fn ungated_methods_are_unchanged_and_malformed_records_fail_closed() -> Result<()> {
    let text = "pub trait Storage { fn move_out(self)->Vec<u8> where Self:Sized; }";
    let ast = syn::parse_file(text)?;
    let groups = Conditions::collect(&ast).context("missing declarations")?;
    let active =
        Conditions::resolve([&groups].into_iter(), "storage", &Package::default(), &Resolver::new(&Graph::new())?)?;
    assert_eq!(groups.project(text, &active)?.as_deref(), Some(text));
    assert!(calls::file_pair(Path::new("."), "byte_transfer\tborrow\towner\n").is_err());
    Ok(())
}

#[test]
fn shared_default_requires_both_compiler_observations_and_a_single_array_impl() -> Result<()> {
    let code = r#"
pub trait View {
    fn bytes(&self) -> &[u8];
    unsafe fn text(&self) -> &str { core::str::from_utf8_unchecked(self.bytes()) }
}
impl View for [u8] {
    fn bytes(&self) -> &[u8] { self }
    unsafe fn text(&self) -> &str { core::str::from_utf8_unchecked(self.bytes()) }
}
impl<const LEN: usize> View for [u8; LEN] {
    fn bytes(&self) -> &[u8] { self }
}
"#;
    let site = |s: &str| format!("input.rs:{}", code.find(s).unwrap());
    let method = site("text(");
    let cast = format!(
        "byte_conversion\tcast\tinput\t{method}\t{}\t-\tcore::str::from_utf8_unchecked\tcore\t\n",
        site("core::str")
    );
    let raw = code.find("self.bytes").unwrap() + "self.".len();
    let view = format!(
        "byte_conversion\tidentity\tinput\t{method}\tinput.rs:{raw}\t{}\tView::bytes\tsealed\t\n",
        site("bytes(")
    );
    let records = format!("{view}{cast}");
    let select = |code: &str, facts: &str| -> Result<Option<borrowed::Shape>> {
        let ast = syn::parse_file(code)?;
        let input = Input { file: Path::new("input.rs"), ast: &ast, code };
        let [syn::Item::Trait(tr), syn::Item::Impl(i), ..] = ast.items.as_slice() else { unreachable!() };
        let [syn::ImplItem::Fn(read), syn::ImplItem::Fn(raw)] = i.items.as_slice() else { unreachable!() };
        Ok(borrowed::selected(&input, tr, raw, &read.sig.ident, facts, "input"))
    };
    let chosen = select(code, &records)?.context("missing borrowed selection")?;
    let (goals, _) = chosen.proof("text")?;
    assert_eq!(goals.matches("-goal").count(), 6);
    assert!(goals.contains("input-impl-BaldBorrowedText-a-for-a-u8-LEN-"));
    for facts in [
        cast,
        view.clone(),
        records.clone() + &view,
        records.replace("\tcore\t", "\tlocal\t"),
        records.replace(&format!("input.rs:{raw}"), "input.rs:0"),
        records.replace(&site("bytes("), "input.rs:0"),
    ] {
        assert!(select(code, &facts)?.is_none());
    }
    let (first, last) = code.split_once("impl<const").unwrap();
    for changed in [
        first.to_owned(),
        format!("{code}\nimpl<const{last}"),
        code.replace("[u8; LEN]", "[u8; 4]"),
        code.replace("[u8; LEN] {", "[u8; LEN] { unsafe fn text(&self)->&str { \"other\" }"),
    ] {
        assert!(select(&changed, &records)?.is_none());
    }
    Ok(())
}
