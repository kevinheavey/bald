use super::*;

// Select complete source items from Cargo. The scanner stays the one
// for the host architecture, including all of its optimized intrinsics.
fn validation(tmp: &Path) -> Result<Package> {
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
    let module = plan.module("octets", true)?;
    assert_eq!(module.matches("ensures { elim result [ Ok _ ↦ IsUtf8").count(), 3);
    assert_eq!(module.matches(".get_unchecked(").count(), 2);
    assert!(module.contains("Cuts slice.now rejected_at → ValidTo slice.now result.valid_up_to"));
    assert!(module.contains("ascii::first_non_ascii_byte(&slice[i..])"));
    let path = p.src.join("utf8.rs");
    let text = fs::read_to_string(&path)?;
    for (from, to) in [
        ("valid_up_to += backup;", "valid_up_to += backup + 1;"),
        ("0b1100_0000) !=", "0b0100_0000) !="),
        ("if state == ACCEPT\n                && b <= 0x7F", "if state == ACCEPT\n                && b <= 0xFF"),
    ] {
        ensure!(text.contains(from), "stale validation mutation {from}");
        fs::write(&path, text.replace(from, to))?;
        ensure!(check()?.language.is_none(), "gave contracts to modified recovery or skip");
    }
    let shadow = "mod limits { pub use core::cmp::max; pub fn min(a:usize,_:usize)->usize{a} }";
    fs::write(
        &path,
        format!(
            "{shadow}\n{}",
            text.replace("cmp::min(slice.len(),", "limits::min(slice.len(),")
                .replace("cmp::max(1, i - valid_up_to)", "limits::max(1, i - valid_up_to)")
        ),
    )?;
    assert!(check().err().context("accepted a shadow comparator")?.to_string().contains("wrong validator target"));
    Ok(())
}
