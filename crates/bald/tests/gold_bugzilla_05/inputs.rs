//! Input validation and dynamic-section contents: truncated objects, the
//! SysV hash table and `LD_RUN_PATH`.

use super::*;

/// Gold PR 13288 (and its duplicate PR 13290, a crash on another truncated
/// object): with whole-file mapping gold did not check that a section lies
/// inside the file, so a truncated object was silently accepted. A section
/// (code, or relocations) running past the end of the file must be reported
/// as a clean error.
#[test]
fn pr_13288_section_past_end_of_file_is_rejected() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let obj = f.gcc("foo.c", "int foo(void) { return 42; }\n", &[]);
    let bytes = std::fs::read(&obj).unwrap();
    let u64_at = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    let shoff = u64_at(0x28) as usize;
    let shnum = u16::from_le_bytes([bytes[0x3c], bytes[0x3d]]) as usize;
    let shstr = u16::from_le_bytes([bytes[0x3e], bytes[0x3f]]) as usize;
    let name_of = |index: usize| {
        let names = u64_at(shoff + shstr * 64 + 24) as usize;
        let start = names + u32::from_le_bytes(bytes[shoff + index * 64..][..4].try_into().unwrap()) as usize;
        let end = start + bytes[start..].iter().position(|&b| b == 0).unwrap();
        String::from_utf8_lossy(&bytes[start..end]).into_owned()
    };
    for victim in [".text", ".rela.eh_frame"] {
        let index = (1..shnum).find(|&i| name_of(i) == victim).unwrap_or_else(|| panic!("no {victim}"));
        let mut broken = bytes.clone();
        let size_at = shoff + index * 64 + 32;
        // A whole number of RELA entries, so only the file bound is wrong.
        let size = u64_at(size_at) + 24 * 0x100;
        broken[size_at..size_at + 8].copy_from_slice(&size.to_le_bytes());
        let name = format!("truncated{}.o", victim.replace('.', "_"));
        std::fs::write(f.path(&name), &broken).unwrap();
        let text = rejected(&f.gold(&["-r", &name, "-o", "relinked.o"]), victim);
        assert!(text.contains(&name), "{victim}: {text}");
    }
}

/// The SysV ELF hash function.
fn elf_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 0;
    for &c in name {
        h = (h << 4).wrapping_add(u32::from(c));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

/// Gold PR 13597: with `--hash-style=both`, gold sorted `.dynsym` for the
/// GNU hash table after building the SysV one, so SysV lookups of `f`,
/// `_end` and others failed. Every dynamic symbol must be found through
/// the `.hash` chains.
#[test]
fn pr_13597_sysv_hash_valid_with_hash_style_both() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let mut src = String::new();
    for i in 0..40 {
        src.push_str(&format!("int f{i}(void) {{ return {i}; }}\nint v{i} = {i};\n"));
    }
    f.gcc_pic("test.c", &src);
    f.gold_ok(&["-shared", "--hash-style=both", "test.o", "-o", "libtest.so"]);
    let words: Vec<u32> =
        f.section_bytes("libtest.so", ".hash").chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect();
    let dynsym = f.section_bytes("libtest.so", ".dynsym");
    let dynstr = f.section_bytes("libtest.so", ".dynstr");
    let (nbucket, nchain) = (words[0] as usize, words[1] as usize);
    let (buckets, chains) = (&words[2..2 + nbucket], &words[2 + nbucket..2 + nbucket + nchain]);
    let count = dynsym.len() / 24;
    assert_eq!(nchain, count, "nchain must equal the .dynsym count");
    let name = |index: usize| {
        let start = u32::from_le_bytes(dynsym[index * 24..][..4].try_into().unwrap()) as usize;
        let end = start + dynstr[start..].iter().position(|&b| b == 0).unwrap();
        &dynstr[start..end]
    };
    let mut missing = Vec::new();
    for index in 1..count {
        let wanted = name(index);
        let mut at = buckets[elf_hash(wanted) as usize % nbucket] as usize;
        let mut steps = 0;
        while at != 0 && name(at) != wanted && steps <= count {
            at = chains[at] as usize;
            steps += 1;
        }
        if at != index {
            missing.push(String::from_utf8_lossy(wanted).into_owned());
        }
    }
    assert!(missing.is_empty(), "not found through .hash: {missing:?}");
    assert!(f.section("libtest.so", ".gnu.hash").is_some(), "--hash-style=both must also emit .gnu.hash");
}

/// Gold PR 13764: gold ignores `LD_RUN_PATH`, which GNU ld uses as the
/// output's run path when no `-rpath` is given (MPFR's configure relies on
/// it). Gold never adopted it, and neither did ld.lld, whose rules Bald
/// follows as `ld` and `ld.gold`: only the `ld.bfd` name gets the run path.
#[test]
fn pr_13764_ld_honours_ld_run_path() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc_pic("m.c", "int main(void) { return 0; }\n");
    for linker in ["ld", "ld.gold"] {
        let out = f
            .command(f.bald_plain(linker))
            .env("LD_RUN_PATH", "/opt/run-path")
            .args(["-shared", "m.o", "-o", "m.so"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{linker}: {}", stderr(&out));
        assert!(!f.readelf(&["-d"], "m.so").contains("/opt/run-path"), "{linker} took LD_RUN_PATH");
    }
    {
        let linker = "ld.bfd";
        let out = f
            .command(f.bald_plain(linker))
            .env("LD_RUN_PATH", "/opt/run-path")
            .args(["-shared", "m.o", "-o", "m.so"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{linker}: {}", stderr(&out));
        let dynamic = f.readelf(&["-d"], "m.so");
        assert!(dynamic.contains("path: [/opt/run-path]"), "{linker}: no run path from LD_RUN_PATH\n{dynamic}");
    }
}
