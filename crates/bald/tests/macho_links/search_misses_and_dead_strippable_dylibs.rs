use crate::support::{Ld64Pairs, MACOS13, command_string};
use bald_test_support_macho::image::{LC_LOAD_DYLIB, LC_LOAD_WEAK_DYLIB};
use bald_test_support_macho::tbd::Tbd;

const TARGETS: &str = "[ arm64-macos, x86_64-macos, arm64-maccatalyst, x86_64-maccatalyst ]";
const LC_REEXPORT_DYLIB: u32 = 0x8000_001f;
const LC_LAZY_LOAD_DYLIB: u32 = 0x8000_0023;

#[test]
fn dependency_info_records_library_and_framework_search_misses() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c("arm64", "int main(void){return 0;}", &[]);
    std::fs::create_dir(t.path("missing")).unwrap();
    let symbols = "dyld_stub_binder, __tlv_bootstrap";
    Tbd::new("/usr/lib/libf.dylib", symbols).targets(TARGETS).write(t.path("real/libf.tbd"));
    Tbd::new("/usr/lib/Good.framework/Good", symbols).targets(TARGETS).write(t.path("real/Good.framework/Good.tbd"));
    let flags = ["-Lmissing", "-Lreal", "-lf", "-Fmissing", "-Freal", "-framework", "Good", "-dependency_info", "dep"];
    for reference in [false, true] {
        t.link(reference, &[&obj], &flags);
        let data = std::fs::read(t.path("dep")).unwrap();
        let mut records = Vec::new();
        let mut at = 0;
        while at < data.len() {
            let end = at + 1 + data[at + 1..].iter().position(|&b| b == 0).unwrap();
            records.push((data[at], String::from_utf8_lossy(&data[at + 1..end]).into_owned()));
            at = end + 1;
        }
        // Paths join with the host's separator.
        let misses: Vec<String> =
            records.iter().filter(|(kind, _)| *kind == 0x11).map(|(_, p)| p.replace('\\', "/")).collect();
        for miss in ["missing/libf.tbd", "missing/Good.framework/Good.tbd"] {
            assert!(misses.iter().any(|m| m == miss), "reference={reference}: {misses:?}");
        }
        // Dylibs search in parallel: bald lists each miss once, sorted, as
        // ld64.lld's set does, so the ledger is the same every run.
        if !reference {
            assert!(misses.is_sorted() && misses.windows(2).all(|pair| pair[0] != pair[1]), "{misses:?}");
        }
        for kind in [0x10, 0x40] {
            assert!(records.iter().any(|(k, _)| *k == kind), "reference={reference}: {records:?}");
        }
    }
}

#[test]
fn an_unused_dead_strippable_dylib_is_dropped_unless_needed() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let provider = t.c("arm64", "int provided(void){return 7;}", &[]);
    let library = t.path("libdead.dylib");
    let flags = ["-dylib", "-install_name", "/usr/lib/libdead.dylib", "-mark_dead_strippable_dylib"];
    std::fs::copy(t.link_as(true, "arm64", MACOS13, &[&provider], &flags, true), &library).unwrap();
    for (used, needed) in [(false, false), (true, false), (false, true)] {
        let call = if used { "provided()" } else { "0" };
        let main = t.c("arm64", &format!("int provided(void); int main(void){{return {call};}}"), &[]);
        for reference in [false, true] {
            let inputs = if needed { vec![main.as_path()] } else { vec![main.as_path(), library.as_path()] };
            let flags = if needed { vec!["-needed_library", library.to_str().unwrap()] } else { vec![] };
            let image = t.link(reference, &inputs, &flags);
            let loads: Vec<String> = [LC_LOAD_DYLIB, LC_LOAD_WEAK_DYLIB, LC_REEXPORT_DYLIB, LC_LAZY_LOAD_DYLIB]
                .into_iter()
                .flat_map(|cmd| image.commands(cmd).into_iter().map(command_string).collect::<Vec<_>>())
                .collect();
            let loaded = loads.iter().any(|l| l == "/usr/lib/libdead.dylib");
            assert_eq!(loaded, used || needed, "used={used} needed={needed} reference={reference}: {loads:?}");
        }
    }
}
