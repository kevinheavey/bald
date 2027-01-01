use super::*;

// Select complete source items from Cargo. The scanner stays the one
// for the host architecture, including all of its optimized intrinsics.
pub(super) fn validation(tmp: &Path) -> Result<Package> {
    let p = locked(tmp)?;
    let package = locked_package()?;
    let mut module = fs::read_to_string(p.src.join("utf8.rs"))?;
    let text = fs::read_to_string(package.src.join("utf8.rs"))?;
    let mut count = 0;
    module.push_str("use crate::ascii;\n");
    for item in syn::parse_file(&text)?.items {
        let part = match &item {
            Item::Struct(s) => s.ident == "Utf8Error",
            Item::Impl(i) => {
                i.trait_.is_none() && matches!(&*i.self_ty, syn::Type::Path(t) if t.path.is_ident("Utf8Error"))
            }
            Item::Fn(f) => f.sig.ident == "validate" || f.sig.ident == "is_leading_or_invalid_utf8_byte",
            _ => false,
        };
        if part {
            count += 1;
            module.push_str(&text[item.span().byte_range()]);
            module.push('\n');
        }
    }
    ensure!(count == 4, "locked validation routines changed");
    fs::write(p.src.join("utf8.rs"), module)?;
    fs::write(
        p.src.join("lib.rs"),
        "mod ascii;\nmod utf8;\npub use utf8::{decode, decode_lossy, decode_step, validate, Utf8Error};\n",
    )?;
    let ascii = fs::read_to_string(package.src.join("ascii.rs"))?;
    let test = syn::parse_file(&ascii)?
        .items
        .into_iter()
        .find_map(|item| match item {
            Item::Mod(m) if m.ident == "tests" => Some(m.span().byte_range().start),
            _ => None,
        })
        .context("missing scan tests")?;
    fs::write(p.src.join("ascii.rs"), &ascii[..test])?;
    Ok(p)
}

#[test]
#[ignore = "checks the selected loops, calls and error recovery with rustc"]
fn selected_validator() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = validation(tmp.path())?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let check = || -> Result<Plan> {
        let rows = r.discover_mode("octets", &p, &p.src, false)?;
        super::super::check(&p.src, "octets", &p, &r, &rows)?.context("missing decoder")
    };
    let plan = check()?;
    ensure!(plan.language.is_some(), "missing validation contracts");
    ensure!(plan.prefix.is_some(), "missing cfg-selected prefix dispatch");
    let module = plan.module("octets", true)?;
    assert_eq!(module.matches("ensures { elim result [ Ok _ ↦ IsUtf8").count(), 3);
    assert_eq!(module.matches("IsError slice.now e.valid_up_to e.error_len").count(), 3);
    assert!(module.contains("IsError (take (rejected_at + 1) slice.now) result.valid_up_to result.error_len"));
    assert!(module.contains("slice.len().min(rejected_at.saturating_add(1))"));
    assert!(module.contains("Some(1usize.max(i - valid_up_to))"));
    assert_eq!(module.matches(".get_unchecked(").count(), 2);
    assert!(module.contains("Cuts slice.now rejected_at → IsError (take (rejected_at + 1) slice.now)"));
    assert!(module.contains("ascii::first_non_ascii_byte(&slice[i..])"));
    let path = p.src.join("utf8.rs");
    let text = fs::read_to_string(&path)?;
    for (from, to) in [
        ("valid_up_to += backup;", "valid_up_to += backup + 1;"),
        ("cmp::max(1, i - valid_up_to)", "cmp::max(2, i - valid_up_to)"),
        ("0b1100_0000) !=", "0b0100_0000) !="),
        ("if state == ACCEPT\n                && b <= 0x7F", "if state == ACCEPT\n                && b <= 0xFF"),
    ] {
        ensure!(text.contains(from), "stale validation mutation {from}");
        fs::write(&path, text.replace(from, to))?;
        ensure!(check()?.language.is_none(), "gave contracts to modified recovery or skip");
    }
    for shadow in [
        "pub use core::cmp::max; pub fn min(a:usize,_:usize)->usize{a}",
        "pub use core::cmp::min; pub fn max(a:usize,_:usize)->usize{a}",
        "pub use core::cmp::{min, min as max};",
    ] {
        fs::write(
            &path,
            format!(
                "mod limits {{ {shadow} }}\n{}",
                text.replace("cmp::min(slice.len(),", "limits::min(slice.len(),")
                    .replace("cmp::max(1, i - valid_up_to)", "limits::max(1, i - valid_up_to)")
            ),
        )?;
        assert!(check().err().context("accepted a shadow comparator")?.to_string().contains("wrong validator target"));
    }
    Ok(())
}

#[test]
#[ignore = "re-resolve the selected prefix implementation under both cfg modes"]
fn prefix_dispatch() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = validation(tmp.path())?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let file = p.src.join("ascii.rs");
    let original = fs::read_to_string(&file)?;
    let check = |text: &str| -> Result<Plan> {
        fs::write(&file, text)?;
        let rows = r.discover_mode("octets", &p, &p.src, false)?;
        super::super::check(&p.src, "octets", &p, &r, &rows)?.context("missing validation plan")
    };
    let renamed = original.replace("first_non_ascii_byte_sse2", "scan_selected");
    let plan = check(&renamed)?;
    let projected = tmp.path().join("selected");
    emit::copy(&p.src, &projected)?;
    plan.project(&p.src, &projected, "octets")?;
    let child = projected.join("ascii/rattle_byte_scan.rs");
    let src = fs::read_to_string(&child)?;
    assert!(src.contains("scan_selected(slice)") && !src.contains("fallback"));
    assert!(fs::read_to_string(projected.join("ascii.rs"))?.contains("fn scan_selected("));
    for changed in ["scan_selected(slice) + 1", "scan_selected(&slice[1..])", "{ let _ = slice; scan_selected(slice) }"]
    {
        let negative = renamed.replacen("scan_selected(slice)", changed, 1);
        assert_ne!(negative, renamed);
        let plan = check(&negative)?;
        ensure!(plan.language.is_some() && plan.prefix.is_none(), "incorrect prefix contract on {changed}");
    }
    let split = renamed.replacen("#[cfg(any(miri, not(target_arch = \"x86_64\")))]", "#[cfg(test)]", 1).replacen(
        "#[cfg(all(not(miri), target_arch = \"x86_64\"))]",
        "#[cfg(not(test))]",
        1,
    );
    let err = check(&split).err().context("lost a differing test implementation")?;
    ensure!(err.to_string().contains("different prefix dispatch"), "wrong diagnostic {err}");
    Ok(())
}

const CONSUMER: &str = r#"
mod sealed { pub trait Input {} }
impl sealed::Input for [u8] {}
impl<const N:usize> sealed::Input for [u8;N] {}
pub trait Decode:sealed::Input {
    fn octets(&self)->&[u8];
    fn checked(&self)->Result<&str, Utf8Error> {
        validate(self.octets()).map(|_|unsafe {
            core::str::from_utf8_unchecked(self.octets())
        })
    }
}
impl Decode for [u8] { fn octets(&self)->&[u8]{self} }
impl<const N:usize> Decode for [u8;N] { fn octets(&self)->&[u8]{self} }
"#;

#[test]
#[ignore = "stock proof must reject advancing one byte beyond the optimized scan"]
fn reject_wrong_advance() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = validation(tmp.path())?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let (label, _) = emit::generate(&root, "octets", &p, &BTreeMap::new(), &r)?;
    let log = reject_edit(
        &root,
        &label,
        "src/utf8/rattle_byte_machine.rt",
        "i += ascii::first_non_ascii_byte(&slice[i..]);",
        "i += ascii::first_non_ascii_byte(&slice[i..]) + 1;",
    )?;
    // The optimized scan has separate raw memory and prefix goals.
    // Their diagnostics do not suffice for this negative control.
    ensure!(
        log.contains("/proofs/ByteSkip.antt:")
            && log.contains("run k.i.is")
            && log.contains("k.first_non_ascii_byte.result + 1"),
        "missing failure in skip proof: {log}"
    );
    Ok(())
}

#[test]
#[ignore = "uses the locked validator, a separate sealed consumer and both rustc configurations"]
fn validate_exact_view() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let p = validation(tmp.path())?;
    let g = graph::Graph::new();
    let r = Resolver::new(&g)?;
    let lib = p.src.join("lib.rs");
    let original = fs::read_to_string(&lib)?;
    let select = |input: &str| -> Result<Plan> {
        fs::write(&lib, format!("{original}\n{input}"))?;
        let rows = r.discover_mode("octets", &p, &p.src, false)?;
        super::super::check(&p.src, "octets", &p, &r, &rows)?.context("missing decoder")
    };
    let positive = select(CONSUMER)?;
    assert_eq!(positive.casts.as_ref().context("missed checked map")?.summary(), ["Decode-checked"]);
    let method = positive.module("octets", true)?;
    assert!(method.contains("ensures { result ≡ self.now.valid_up_to }"));
    assert!(method.contains("ensures { result ≡ self.now.error_len }"));
    let projected = tmp.path().join("projected");
    emit::copy(&p.src, &projected)?;
    positive.edits(&p.src)?.write(&projected)?;
    let checked = fs::read_to_string(projected.join("lib.rs"))?;
    assert_eq!(checked.matches("self.octets()").count(), 1);
    assert!(checked.contains("validate(__view)"));
    assert!(checked.contains("from_utf8_unchecked(__view)"));
    let path = p.src.join("utf8.rs");
    let text = fs::read_to_string(&path)?;
    let renamed = text.replace("pub fn error_len(", "pub fn width(");
    fs::write(&path, &renamed)?;
    let method = select(CONSUMER)?.module("octets", true)?;
    assert!(method.contains("pub fn width(&self) -> Option<usize> ensures { result ≡ self.now.error_len }"));
    let wrong = renamed.replace("        self.error_len\n", "        self.error_len.map(|n| n + 1)\n");
    ensure!(wrong != renamed, "stale error getter");
    fs::write(&path, &wrong)?;
    let method = select(CONSUMER)?.module("octets", true)?;
    assert!(!method.contains("ensures { result ≡ self.now.error_len }"));
    assert!(method.contains("ensures { result ≡ self.now.valid_up_to }"));
    fs::write(&path, text)?;
    for negative in [
        CONSUMER.replace("mod sealed", "pub mod sealed"),
        CONSUMER.replace("{self}", "{&self[..]}"),
        CONSUMER.replace("validate(self", "let __view = self; validate(self"),
        CONSUMER.replace("validate(self", "let _ = self.octets(); validate(self"),
        CONSUMER.replace("core::str::from_utf8_unchecked(self.octets())", "core::str::from_utf8_unchecked(b\"ok\")"),
        CONSUMER.replace("validate(self.octets())", "core::str::from_utf8(self.octets()).map_err(|_| unreachable!())"),
    ] {
        let p = select(&negative)?;
        ensure!(
            p.casts.as_ref().is_none_or(|c| c.summary().is_empty()) && p.language.is_some(),
            "unexpected conversion match on {negative}"
        );
    }
    let extra = format!("{CONSUMER}\n#[cfg(test)] impl sealed::Input for Vec<u8> {{}}");
    let err = select(&extra).err().context("accepted an open seal in test mode")?;
    assert!(
        err.to_string().contains("alternate build") || err.to_string().contains("differ by configuration"),
        "{err}"
    );
    Ok(())
}
