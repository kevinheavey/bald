use crate::support::{assemble_for, provider_library, provider_link};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_pseudo_state::View;
use bald_pe_incr_state::state::State;
use bald_test_support_pe::pe::{P, has, read_at_rva, tools};
use std::process::Command;
#[test]
fn absolute_providers_rebind_unchanged_consumers_and_restore_auto_imports() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-dlltool"));
    for (target, machine, dll_machine, base, pointer, width) in [
        ("x86_64-w64-windows-gnu", "x64", "i386:x86-64", "values", ".quad", 8usize),
        ("i686-w64-windows-gnu", "x86", "i386", "_values", ".long", 4),
        ("aarch64-pc-windows-msvc", "arm64", "arm64", "values", ".quad", 8),
    ] {
        let runtime = if machine == "x86" { "__pei386_runtime_relocator" } else { "_pei386_runtime_relocator" };
        for derived in [false, true] {
            let t = P::new();
            provider_library(&t, dll_machine, "values DATA\n");
            let compile = |name, source: String| assemble_for(&t, target, name, &source);
            let source = if derived { "alias" } else { base };
            compile(
                "consumer",
                format!(
                    ".text\n.globl entry,{runtime}\nentry:\n{runtime}: ret\n.data\n.globl pointer\npointer: {pointer} {source}+12\n"
                ),
            );
            compile("unchanged", ".data\n.zero 65536\n".into());
            let link = |fresh: bool| {
                let prefix = if fresh { "fresh" } else { "warm" };
                if fresh {
                    let _ = std::fs::remove_file(t.path("fresh.cache"));
                    let _ = std::fs::remove_file(t.path("fresh.cache.pe-incr"));
                }
                let mut command =
                    provider_link(&t, prefix, machine, &["consumer.obj", "definition.obj", "unchanged.obj"]);
                if derived {
                    command.arg(format!("/alternatename:alias={base}"));
                }
                let output = command.output().unwrap();
                assert!(
                    output.status.success(),
                    "{target} derived={derived}: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                String::from_utf8(output.stderr).unwrap()
            };
            for (generation, value) in
                [None, Some(99u32), Some(99u32), Some(0), Some(u32::MAX - 12), None, Some(103), None]
                    .into_iter()
                    .enumerate()
            {
                let absolute = value.map_or_else(String::new, |value| format!(".globl {base}\n.set {base},{value}\n"));
                let fixed = ".globl independent\n.set independent,13\n";
                let definition =
                    if generation % 2 == 0 { format!("{fixed}{absolute}") } else { format!("{absolute}{fixed}") };
                compile("definition", format!(".data\n.long {generation}\n{definition}"));
                let log = link(false);
                assert!(
                    generation == 0 || log.contains("patch-link:"),
                    "{target} derived={derived} generation={generation}: {log}"
                );
                link(true);
                let bytes = std::fs::read(t.path("warm.cache.pe-incr")).unwrap();
                let state = State::decode(&bytes).unwrap();
                let view = View::parse(state.pseudo.as_deref().unwrap()).unwrap();
                assert_eq!(view.table.used, u32::from(value.is_none()), "{target} generation={generation}");
                if let Some(value) = value {
                    assert_eq!(state.resolve(base.as_bytes()), Some(Resolved::Absolute(u64::from(value))));
                    assert_eq!(state.resolve(source.as_bytes()), state.resolve(base.as_bytes()));
                }
                let Some(Resolved::Defined { rva, .. }) = state.resolve(b"pointer") else {
                    panic!("missing consumer");
                };
                let actual = read_at_rva(&t.path("warm.exe"), rva, width);
                if let Some(value) = value {
                    let expected = (u64::from(value) + 12).to_le_bytes();
                    assert_eq!(actual, &expected[..width]);
                }
                let fresh_bytes = std::fs::read(t.path("fresh.cache.pe-incr")).unwrap();
                let fresh_state = State::decode(&fresh_bytes).unwrap();
                let output =
                    Command::new("llvm-readobj").arg("--coff-imports").arg(t.path("warm.exe")).output().unwrap();
                let fresh =
                    Command::new("llvm-readobj").arg("--coff-imports").arg(t.path("fresh.exe")).output().unwrap();
                for name in ["provider.dll", "Symbol: values"] {
                    assert_eq!(
                        String::from_utf8_lossy(&output.stdout).contains(name),
                        String::from_utf8_lossy(&fresh.stdout).contains(name)
                    );
                }
                for (prefix, selected, imports) in [("warm", &state, &output), ("fresh", &fresh_state, &fresh)] {
                    let expected = if let Some(value) = value {
                        u64::from(value) + 12
                    } else {
                        let text = String::from_utf8_lossy(&imports.stdout);
                        let iat = text
                            .lines()
                            .find_map(|line| line.trim().strip_prefix("ImportAddressTableRVA:"))
                            .map(str::trim)
                            .and_then(|hex| u64::from_str_radix(hex.trim_start_matches("0x"), 16).ok())
                            .expect("missing loader IAT");
                        assert_eq!(selected.resolve(format!("__imp_{base}").as_bytes()), Some(Resolved::Address(iat)));
                        assert_eq!(selected.resolve(source.as_bytes()), Some(Resolved::Address(iat)));
                        selected.image_base + iat + 12
                    };
                    let Some(Resolved::Defined { rva, .. }) = selected.resolve(b"pointer") else {
                        panic!("missing {prefix} pointer");
                    };
                    assert_eq!(
                        read_at_rva(&t.path(&format!("{prefix}.exe")), rva, width),
                        &expected.to_le_bytes()[..width],
                        "{target} derived={derived} generation={generation} {prefix}: consumer does not name its selected binding"
                    );
                }
                // A successful null link must retain the exact image bytes.
                let before = std::fs::read(t.path("warm.exe")).unwrap();
                link(false);
                assert_eq!(std::fs::read(t.path("warm.exe")).unwrap(), before);
            }
        }
    }
}
