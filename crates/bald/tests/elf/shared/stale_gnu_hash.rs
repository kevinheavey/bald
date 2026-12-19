//! A shared library whose symbol names were edited after linking keeps the
//! old names' `.gnu.hash`. GNU ld and LLD read `.dynsym` and bind the new
//! names; Go's cmd/go `TestBadSymbol` builds such a library.

use super::*;

/// Checks that a name the table misses still binds, in both personalities.
#[test]
fn edited_library_name_binds_despite_its_stale_gnu_hash() {
    let Some(t) = TestDir::x86_64_quiet() else { return };
    let assemble = |name: &str, source: &str| {
        let object = t.path(&format!("{name}.o"));
        checked(Command::new("as").arg(t.write(&format!("{name}.s"), source)).arg("-o").arg(&object));
        object
    };
    let definition =
        assemble("def", ".data\n.globl stale_a\n.type stale_a,@object\nstale_a: .long 1\n.size stale_a,4\n");
    let reference = assemble("ref", ".text\n.globl f\nf: movq stale_b@GOTPCREL(%rip), %rax\nret\n");
    let lib = t.path("libstale.so");
    checked(
        Command::new(personality_linker(&t, false))
            .args(["-shared", "--hash-style=gnu", "-soname", "libstale.so"])
            .arg(&definition)
            .arg("-o")
            .arg(&lib),
    );
    // Rename in place, as Go's test does: the table still hashes stale_a.
    let mut bytes = std::fs::read(&lib).unwrap();
    for at in 0..bytes.len().saturating_sub(6) {
        if bytes[at..].starts_with(b"stale_a") {
            bytes[at + 6] = b'b';
        }
    }
    std::fs::write(&lib, bytes).unwrap();
    for lld in [false, true] {
        let linker = personality_linker(&t, lld);
        let out = t.path(if lld { "lld.so" } else { "gnu.so" });
        checked(
            Command::new(&linker).args(["-shared", "--no-undefined"]).arg(&reference).arg(&lib).arg("-o").arg(&out),
        );
        let dynamic = readelf_stdout(&["-dW"], &out);
        assert!(dynamic.contains("[libstale.so]"), "{dynamic}");
    }
}
