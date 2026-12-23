#![cfg(target_os = "linux")]
//! Archive members that need each other.
use bald_test_support_host_tools::asm_links::AsmLinks;

/// An object that defines `strong`, defines `weak` as its own name, and needs `needs`.
fn member(t: &AsmLinks, name: &str, strong: &[&str], weak: &[&str], needs: &[&str]) -> String {
    let mut text = String::from(".text\n");
    for symbol in strong {
        text += &format!(".globl {symbol}\n{symbol}: .byte 0\n");
    }
    for symbol in weak {
        text += &format!(".weak {symbol}\n{symbol}: .ascii \"{name:<4}\"\n");
    }
    for symbol in needs {
        text += &format!(".quad {symbol}\n");
    }
    t.obj(name, &text)
}

/// lld keeps the first weak definition that it reads. It reads a member's
/// references depth first, so of members that need each other the one that
/// something else needs comes first, wherever it is in the archive. Where only
/// the entry asks for a member, all of them load after the last input.
#[test]
fn of_members_that_need_each_other_the_first_read_gives_the_weak_definition() {
    let Some(t) = AsmLinks::with_tools(&["clang", "ar", "nm", "readelf", "llvm-objcopy"]) else { return };
    let start = member(&t, "main", &["_start"], &[], &["s4"]);
    let members = [
        member(&t, "m3", &["s3"], &["w", "v"], &["s4", "s0"]),
        member(&t, "m0", &["s0"], &["v", "u"], &["s2"]),
        member(&t, "m2", &["s2"], &["u"], &["s3"]),
        member(&t, "m4", &["s4"], &["w"], &["s3"]),
    ];
    let mut members: Vec<_> = members.iter().map(String::as_str).collect();
    let archive = t.archive("cycle.a", &members);
    members.push(&start);
    let whole = t.archive("whole.a", &members);
    let [lld, bald] = t.lld_pair(bald_test_support_lld::Flavor::LdLld);
    let linkers = [(&lld, vec![]), (&bald, vec![]), (&bald, vec!["--why-extract=why"])];
    let inputs = [vec![start.as_str(), &archive], vec!["-m", "elf_x86_64", &whole]];
    for ((linker, args), inputs) in linkers.iter().flat_map(|linker| inputs.iter().map(move |inputs| (linker, inputs)))
    {
        t.link_ok(linker, &[&inputs[..], &["-z", "notext"], args].concat());
        let (base, text) = (t.symbol_value("_start"), t.dump(".text"));
        let kept = ["w", "v", "u"].map(|name| {
            let at = (t.symbol_value(name) - base) as usize;
            String::from_utf8_lossy(&text[at..at + 4]).trim().to_owned()
        });
        assert_eq!(kept, ["m4", "m3", "m0"], "{linker:?} {args:?} {inputs:?}");
    }
}

/// `p` and `q` need each other, and only `z` could load them, for `n`. By then
/// a chain of members has loaded `d`, which defines `n` too. Bald loaded all
/// three and reported `n` as a duplicate.
#[test]
fn members_that_only_need_each_other_are_not_loaded() {
    let Some(t) = AsmLinks::with_tools(&["clang", "ar", "nm", "readelf"]) else { return };
    let start = member(&t, "main", &["_start"], &[], &["sa", "sz"]);
    let members = [
        member(&t, "p", &["n", "sp"], &[], &["sq"]),
        member(&t, "q", &["sq"], &[], &["sp"]),
        member(&t, "d", &["n", "sd"], &[], &[]),
        member(&t, "a", &["sa"], &[], &["sb"]),
        member(&t, "b", &["sb"], &[], &["sc"]),
        member(&t, "c", &["sc"], &[], &["sd"]),
        member(&t, "z", &["sz"], &[], &["n"]),
    ];
    let archive = t.archive("phantom.a", &members.iter().map(String::as_str).collect::<Vec<_>>());
    for linker in t.lld_pair(bald_test_support_lld::Flavor::LdLld) {
        t.link_ok(&linker, &[&start, &archive, "-z", "notext"]);
        assert!(t.has_symbol("sd") && !t.has_symbol("sp") && !t.has_symbol("sq"), "{linker:?}");
    }
}
