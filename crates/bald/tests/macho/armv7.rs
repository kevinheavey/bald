use bald_test_support_macho::macho::{Md, objdump};

#[test]
fn armv7_links_thumb_code_imports_and_partial_objects() {
    let Some(t) = Md::with_tools() else { return };
    let source = r#"
extern int ext_data;
extern int ext_fn(int);
static int local_fn(int x) { return x + 3; }
int *data_ptr = &ext_data;
int main(void) { return local_fn(ext_fn(ext_data)); }
"#;
    let input = t.cc_for("armv7-apple-ios", "input.c", source);
    let stub = t.path("libSystem.tbd");
    std::fs::write(&stub, "--- !tapi-tbd-v1\narchs: [ armv7 ]\nplatform: ios\ninstall-name: /usr/lib/libSystem.B.dylib\nexports:\n  - archs: [ armv7 ]\n    symbols: [ _ext_fn, _ext_data ]\n...\n").unwrap();
    let base = ["-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"];
    let exe = t.link_to_ok("app", &[&input, &stub], &base);
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(&bytes[..8], &[0xce, 0xfa, 0xed, 0xfe, 12, 0, 0, 0]);
    let disassembly = objdump(&["--macho", "--disassemble"], &exe);
    assert!(disassembly.contains("blx") && disassembly.contains("_ext_fn"), "{disassembly}");
    assert!(disassembly.contains("_local_fn") && disassembly.contains("movw"), "{disassembly}");
    let binds = objdump(&["--macho", "--bind"], &exe);
    assert!(binds.contains("_ext_fn") && binds.contains("_ext_data"), "{binds}");
    for (name, mode, filetype) in [("bundle", "-bundle", 8u32), ("lib.dylib", "-dylib", 6)] {
        let out =
            t.link_to_ok(name, &[&input, &stub], &[mode, "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"]);
        let b = std::fs::read(out).unwrap();
        assert_eq!(u32::from_le_bytes(b[12..16].try_into().unwrap()), filetype);
    }
    let partial =
        t.link_to_ok("partial.o", &[&input], &["-r", "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"]);
    let roundtrip = t.link_to_ok("roundtrip", &[&partial, &stub], &base);
    let binds = objdump(&["--macho", "--bind"], &roundtrip);
    assert!(binds.contains("_ext_fn") && binds.contains("_ext_data"), "{binds}");
    let disassembly = objdump(&["--macho", "--disassemble"], &roundtrip);
    assert!(disassembly.contains("blx") && disassembly.contains("_local_fn"), "{disassembly}");
}

#[test]
fn armv7_scattered_thumb_branch_keeps_its_addend() {
    let Some(t) = Md::with_tools() else { return };
    let source = ".syntax unified\n.thumb\n.globl _foo\n.thumb_func _foo\n_foo:\n nop\n nop\n nop\n.globl _caller\n.thumb_func _caller\n_caller:\n bl _foo+2\n bx lr\n";
    let input = t.cc_for("armv7-apple-ios", "branch.s", source);
    let flags = ["-static", "-e", "_caller", "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"];
    let output = t.link_to_ok("branch", &[&input], &flags);
    let disassembly = objdump(&["--macho", "--disassemble", "--no-symbolic-operands"], &output);
    let mut lines = disassembly.lines();
    lines.find(|line| line.trim() == "_foo:").unwrap();
    let address = lines.next().unwrap().trim().split(':').next().unwrap();
    let address = u64::from_str_radix(address, 16).unwrap();
    let branch = lines.find(|line| line.contains("\tbl\t")).unwrap();
    let target = branch.split("0x").last().unwrap().split_whitespace().next().unwrap();
    assert_eq!(u64::from_str_radix(target, 16).unwrap(), address + 2, "{disassembly}");
}

#[test]
fn armv7_static_thumb_entry_retains_low_bit() {
    let Some(t) = Md::with_tools() else { return };
    let input = t.cc_for("armv7-apple-ios", "static.c", "int main(void) { return 42; }");
    let exe = t.link_to_ok(
        "static",
        &[&input],
        &["-static", "-e", "_main", "-arch", "armv7", "-platform_version", "ios", "12.0", "17.0"],
    );
    let header = objdump(&["--macho", "--all-headers"], &exe);
    assert!(header.contains("ARM_THREAD_STATE"), "{header}");
    let bytes = std::fs::read(exe).unwrap();
    let mut at = 28;
    for _ in 0..u32::from_le_bytes(bytes[16..20].try_into().unwrap()) {
        let cmd = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        let size = u32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap()) as usize;
        if cmd == 5 {
            let pc = u32::from_le_bytes(bytes[at + 76..at + 80].try_into().unwrap());
            assert_eq!(pc & 1, 1, "Thumb entry PC must have bit 0 set");
            return;
        }
        at += size;
    }
    panic!("missing LC_UNIXTHREAD");
}
