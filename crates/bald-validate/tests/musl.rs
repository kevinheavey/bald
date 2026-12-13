//! Exercise the real compiler invocation, including the compiler's temporary
//! object and the SDK's own start files and archive group.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::replay;
use bald_validate_elf::parse;
use std::env;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::process::Command;

#[test]
#[ignore = "requires musl-gcc, Bald and the link_snapshot example"]
fn compiler_driven_static_musl() {
    let source = "#include <stdio.h>\nint main(void) { puts(\"Hello from musl\"); }\n";
    check(source, b"Hello from musl\n", b"Hello from musl\0", b"puts");
}

#[test]
#[ignore = "requires musl-gcc, Bald and the link_snapshot example"]
fn static_printf_with_mixed_mergeable_constants() {
    let source = r#"#include <stdio.h>
int main(int argc, char **argv) {
    printf("number %d %s %.2f\n", argc, "from musl", 1.25);
}
"#;
    check(source, b"number 1 from musl 1.25\n", b"number %d %s %.2f\n\0", b"printf");
}

fn check(source: &str, expected: &[u8], literal: &[u8], callee: &[u8]) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let tool = dir.join("ld.bfd");
    symlink(fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap(), &tool).unwrap();
    let snapshot = fs::canonicalize(env::var_os("BALD_INTERNAL_TEST_SNAPSHOT").unwrap()).unwrap();
    let shim = dir.join("shim");
    fs::create_dir(&shim).unwrap();
    let ld = shim.join("ld.bfd");
    fs::write(&ld, "#!/bin/sh\nexec \"$SNAPSHOT\" run frozen \"$DRIVER\" \"$@\" >pin\n").unwrap();
    fs::set_permissions(&ld, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(dir.join("main.c"), source).unwrap();
    let cc = env::var_os("BALD_INTERNAL_TEST_MUSL_CC").unwrap_or_else(|| "musl-gcc".into());
    let status = Command::new(cc)
        .current_dir(dir)
        .env("SNAPSHOT", snapshot)
        .env("DRIVER", tool)
        .arg("-B")
        .arg(&shim)
        .args(["-static", "-O2", "-fuse-ld=bfd", "-Wl,--no-incremental,--no-fork", "main.c", "-o", "app"])
        .status()
        .unwrap();
    assert!(status.success());
    let result = Command::new(dir.join("app")).output().unwrap();
    assert!(result.status.success());
    assert_eq!(result.stdout, expected);

    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    let saved = replay(&dir.join("frozen"), pin.trim()).unwrap();
    assert!(saved.invocation.gcc_plugin.is_some());
    assert_eq!(saved.image, fs::read(dir.join("app")).unwrap());
    let coverage = validate_invocation(&saved.invocation, &saved.image).unwrap();
    assert!(coverage.fields > 0 && coverage.frames > 0);
    let out = parse(&saved.image).unwrap();
    let address = |name: &[u8]| out.symbols.iter().find(|s| s.name == name).unwrap().value;
    let offset = |va| {
        let s = out.sections.iter().find(|s| s.flags & 2 != 0 && (s.addr..s.addr + s.size).contains(&va)).unwrap();
        (s.offset + va - s.addr) as usize
    };
    let reject = |image: &[u8], reason: &str| {
        let e = validate_invocation(&saved.invocation, image).unwrap_err();
        assert!(matches!(&e, Error::Contradiction(s) if s.contains(reason)), "{e}");
    };
    // These are semantic checks after replay, independent of the manifest digest.
    if callee == b"printf" {
        let rodata = out.sections.iter().find(|s| s.name == b".rodata").unwrap();
        let value = 1.25_f64.to_le_bytes();
        let index = rodata.data.as_chunks::<8>().0.iter().position(|slot| *slot == value).unwrap();
        let mut bad = saved.image.clone();
        bad[rodata.offset as usize + 8 * index] ^= 1;
        reject(&bad, "missing aligned constant");
    }
    let at = saved.image.windows(literal.len()).position(|s| s == literal).unwrap();
    for index in [at, offset(address(callee)), offset(out.entry)] {
        let mut bad = saved.image.clone();
        bad[index] ^= 1;
        reject(&bad, "");
    }

    // Redirect a real call to another valid function. All recorded symbols
    // and section extents still agree with the good link.
    let main = out.symbols.iter().find(|s| s.name == b"main").unwrap();
    let start = offset(main.value);
    let code = &saved.image[start..start + main.size as usize];
    let call = code
        .windows(5)
        .enumerate()
        .find(|(i, ins)| {
            let disp = i32::from_le_bytes(ins[1..].try_into().unwrap());
            ins[0] == 0xe8 && (main.value + *i as u64 + 5).wrapping_add_signed(i64::from(disp)) == address(callee)
        })
        .unwrap()
        .0;
    let mut bad = saved.image.clone();
    let disp = i32::try_from(i128::from(out.entry) - i128::from(main.value) - call as i128 - 5).unwrap();
    bad[start + call + 1..start + call + 5].copy_from_slice(&disp.to_le_bytes());
    reject(&bad, "expected target");

    let got = out.sections.iter().find(|s| s.name == b".got").unwrap();
    let mut bad = saved.image.clone();
    bad[got.offset as usize] ^= 1;
    reject(&bad, "expected target");
}
