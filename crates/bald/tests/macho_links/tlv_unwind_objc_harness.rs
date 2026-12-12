#![cfg(any(target_os = "linux", windows))]
use crate::differential_harness::{ENTRY, HOST, ld64_fixture, link, tbd_exporting_s};
use crate::support::macos11_compiler;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_macho::macho::objdump;
use std::path::Path;

const MH_BINDS_TO_WEAK: u32 = 0x10000;

/// Whether the image asks dyld to coalesce `_s`: `MH_BINDS_TO_WEAK`, or a classic
/// weak-bind entry for it.
fn weak_bound(image: &Path) -> (bool, bool) {
    let bytes = std::fs::read(image).unwrap();
    let flag = Le::get_at::<u32>(&bytes, 24) & MH_BINDS_TO_WEAK != 0;
    let weak_binds = objdump(&["--macho", "--weak-bind"], image);
    (flag, weak_binds.lines().any(|line| line.trim_end().ends_with(" _s")))
}

/// ld64.lld 23 resolves the reference to one provider and takes weakness from
/// that provider only: under `-flat_namespace` the first (strong) export, so the
/// import is a plain flat-lookup bind; with `-bundle_loader` the host's strong
/// definition, so a plain main-executable bind. Neither image gets a weak-bind
/// entry (chained fixups: a weak-lookup import) or `MH_BINDS_TO_WEAK`. dyld's
/// weak lookup searches only images with weak definitions, so it skips the
/// strong provider (the first dylib, the host) and binds `_s` to the other
/// dylib's weak copy: the program reads a different variable than ld64.lld's
/// image does.
#[test]
fn ld64_flat_or_bundle_loader_import_takes_weakness_only_from_its_provider() {
    let Some((t, reference, system)) = ld64_fixture() else { return };
    let strong = tbd_exporting_s(&t, "strong", false);
    let weak = tbd_exporting_s(&t, "weak", true);
    let bald = bald_executable();
    let mut wrong = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let cc = macos11_compiler(&t, arch);
        let main = cc(&format!("main-{arch}.c"), "extern int s[];\nint main(void) { return s[0]; }\n", &["-O1"]);
        let plugin = cc(&format!("plugin-{arch}.c"), ENTRY, &["-O1"]);
        let host_o = cc(&format!("host-{arch}.c"), HOST, &["-O1"]);
        let host = t.path(&format!("host-{arch}"));
        link(&reference, arch, "11.0", &host, &[&host_o, &system], &[], "lld host");
        let host_arg = host.to_str().unwrap();
        for fixups in [&[][..], &["-fixup_chains"][..]] {
            let cases: [(&str, Vec<&Path>, Vec<&str>); 2] = [
                ("-flat_namespace exe", vec![&main, &strong, &weak, &system], vec!["-flat_namespace"]),
                ("-bundle_loader bundle", vec![&plugin, &weak, &system], vec!["-bundle", "-bundle_loader", host_arg]),
            ];
            for (label, inputs, mut extra) in cases {
                extra.extend_from_slice(fixups);
                let label = format!("{arch} {label} {}", fixups.join(" "));
                let mut seen = Vec::new();
                for (who, linker) in [("lld", &reference), ("bald", &bald)] {
                    let out = t.path(&format!("{}.{who}", label.replace([' ', '-'], "_")));
                    link(linker, arch, "11.0", &out, &inputs, &extra, &format!("{who} {label}"));
                    seen.push(weak_bound(&out));
                }
                assert_eq!(seen[0], (false, false), "ld64.lld 23 {label} now weak-binds _s");
                if seen[1] != seen[0] {
                    wrong.push(format!("{label}: MH_BINDS_TO_WEAK={} weak-bind _s={}", seen[1].0, seen[1].1));
                }
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "bald weak-binds an import whose provider exports it strongly, because another dylib exports it weak:\n{}",
        wrong.join("\n")
    );
}
