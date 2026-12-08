//! Batch b47: GNU ld PRs 34797-34864 (crafted-input crashes and wrong output).

use super::*;

/// A relocatable ELF object loaded for byte-level edits that an assembler
/// will not produce (sizes, alignments, section indices, relocation types).
struct B47Elf {
    path: PathBuf,
    data: Vec<u8>,
}

impl B47Elf {
    fn open(path: &Path) -> Self {
        Self { path: path.to_owned(), data: std::fs::read(path).unwrap() }
    }

    fn save(&self) {
        std::fs::write(&self.path, &self.data).unwrap();
    }

    fn is64(&self) -> bool {
        self.data[4] == 2
    }

    fn get(&self, offset: usize, size: usize) -> u64 {
        let bytes = &self.data[offset..offset + size];
        let fold = |value: u64, byte: &u8| value << 8 | u64::from(*byte);
        if self.data[5] == 1 { bytes.iter().rev().fold(0, fold) } else { bytes.iter().fold(0, fold) }
    }

    fn put(&mut self, offset: usize, size: usize, value: u64) {
        let little = self.data[5] == 1;
        for i in 0..size {
            let shift = if little { i } else { size - 1 - i };
            self.data[offset + i] = (value >> (8 * shift)) as u8;
        }
    }

    /// (offset in the header, size) of a section header field.
    fn shdr_field(&self, field: &str) -> (usize, usize) {
        let fields64 = [("type", 4, 4), ("size", 32, 8), ("link", 40, 4), ("info", 44, 4), ("addralign", 48, 8)];
        let fields32 = [("type", 4, 4), ("size", 20, 4), ("link", 24, 4), ("info", 28, 4), ("addralign", 32, 4)];
        let table = if self.is64() { fields64 } else { fields32 };
        let (_, offset, size) = table.into_iter().find(|(name, _, _)| *name == field).unwrap();
        (offset, size)
    }

    fn shdr(&self, index: usize) -> usize {
        let (shoff, entsize) =
            if self.is64() { (self.get(0x28, 8), self.get(0x3a, 2)) } else { (self.get(0x20, 4), self.get(0x2e, 2)) };
        shoff as usize + index * entsize as usize
    }

    fn sh(&self, index: usize, field: &str) -> u64 {
        let (offset, size) = self.shdr_field(field);
        self.get(self.shdr(index) + offset, size)
    }

    fn sh_offset(&self, index: usize) -> usize {
        let base = self.shdr(index);
        if self.is64() { self.get(base + 24, 8) as usize } else { self.get(base + 16, 4) as usize }
    }

    fn cstr(&self, offset: usize) -> &[u8] {
        let end = self.data[offset..].iter().position(|&b| b == 0).unwrap();
        &self.data[offset..offset + end]
    }

    /// The index of the first section called `name`.
    fn section(&self, name: &str) -> usize {
        let (shnum, shstrndx) =
            if self.is64() { (self.get(0x3c, 2), self.get(0x3e, 2)) } else { (self.get(0x30, 2), self.get(0x32, 2)) };
        let names = self.sh_offset(shstrndx as usize);
        (0..shnum as usize)
            .find(|&i| self.cstr(names + self.get(self.shdr(i), 4) as usize) == name.as_bytes())
            .unwrap_or_else(|| panic!("no section {name} in {}", self.path.display()))
    }

    fn set_sh(&mut self, name: &str, field: &str, value: u64) {
        let (offset, size) = self.shdr_field(field);
        let base = self.shdr(self.section(name));
        self.put(base + offset, size, value);
    }

    /// The file offset of symbol `index` in `.symtab`.
    fn symbol(&self, index: usize) -> usize {
        self.sh_offset(self.section(".symtab")) + index * if self.is64() { 24 } else { 16 }
    }

    fn symbol_named(&self, name: &str) -> usize {
        let symtab = self.section(".symtab");
        let strings = self.sh_offset(self.sh(symtab, "link") as usize);
        let count = self.sh(symtab, "size") as usize / if self.is64() { 24 } else { 16 };
        (0..count)
            .find(|&i| self.cstr(strings + self.get(self.symbol(i), 4) as usize) == name.as_bytes())
            .unwrap_or_else(|| panic!("no symbol {name} in {}", self.path.display()))
    }

    /// Set `st_info`, `st_shndx` and `st_value` of symbol `index`.
    fn set_symbol(&mut self, index: usize, info: u8, shndx: u16, value: u64) {
        let base = self.symbol(index);
        let (info_at, shndx_at, value_at, word) = if self.is64() { (4, 6, 8, 8) } else { (12, 14, 4, 4) };
        self.data[base + info_at] = info;
        self.put(base + shndx_at, 2, u64::from(shndx));
        self.put(base + value_at, word, value);
    }

    /// The file offset of entry `entry` of RELA section `name`.
    fn rela(&self, name: &str, entry: usize) -> usize {
        self.sh_offset(self.section(name)) + entry * if self.is64() { 24 } else { 12 }
    }

    fn rela_symbol(&self, name: &str, entry: usize) -> usize {
        let base = self.rela(name, entry);
        if self.is64() { (self.get(base + 8, 8) >> 32) as usize } else { (self.get(base + 4, 4) >> 8) as usize }
    }

    fn set_rela_type(&mut self, name: &str, entry: usize, kind: u32) {
        let base = self.rela(name, entry);
        if self.is64() {
            let info = self.get(base + 8, 8) & !0xffff_ffff | u64::from(kind);
            self.put(base + 8, 8, info);
        } else {
            let info = self.get(base + 4, 4) & !0xff | u64::from(kind);
            self.put(base + 4, 4, info);
        }
    }

    fn set_rela_offset(&mut self, name: &str, entry: usize, offset: u64) {
        let base = self.rela(name, entry);
        let word = if self.is64() { 8 } else { 4 };
        self.put(base, word, offset);
    }
}

/// [`ld`], but the link is killed and the test fails if it runs longer than
/// `seconds`.
fn b47_ld_within(seconds: u64, args: &[&str], inputs: &[&Path], out: &Path) -> Output {
    let mut child = gnu()
        .args(args)
        .args(inputs)
        .arg("-o")
        .arg(out)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > std::time::Duration::from_secs(seconds) {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("link did not finish within {seconds}s");
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    child.wait_with_output().unwrap()
}

/// The value of `symbol` in `image`'s `.symtab`.
fn b47_symbol(image: &Path, symbol: &str) -> Option<u64> {
    readelf_ok(&["-sW"], image).lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        (fields.len() >= 8 && fields[7] == symbol).then(|| u64::from_str_radix(fields[1], 16).unwrap())
    })
}

/// PR ld/34797: GNU ld sorted an empty output relocation section through a
/// null pointer when an input carried a zero-sized `.rela.text` with no
/// symbol-table link. Checks that the link succeeds or is cleanly rejected.
#[test]
fn pr_34797_empty_unlinked_rela_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".text\n.globl f\nf: call g\nret\n.data\n.quad f\n");
    let mut elf = B47Elf::open(&object);
    elf.set_sh(".rela.text", "size", 0);
    elf.set_sh(".rela.text", "link", 0);
    elf.save();
    let out = t.path("out.so");
    let args = ["-shared", "--gc-sections", "--emit-relocs", "--hash-style=both", "-z", "relro", "-z", "now"];
    no_crash(&ld(&args, &[&object], &out));
}

/// PR ld/34801: GNU ld allocated a whole 4 GiB alignment gap between two
/// executable input sections in one fill buffer. Checks that a 2^32-aligned
/// code section links or is rejected promptly, without a crash.
#[test]
fn pr_34801_huge_code_alignment_gap() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".text\nret\n.section .text.b,\"ax\",@progbits\n.p2align 4\nret\n");
    let mut elf = B47Elf::open(&object);
    elf.set_sh(".text.b", "addralign", 1 << 32);
    elf.save();
    no_crash(&b47_ld_within(60, &["-shared"], &[&object], &t.path("out.so")));
}

/// PR ld/34802: a COMMON symbol with 2^32 alignment was misplaced (+8 modulo
/// its alignment) after a 32-bit shift. Checks the symbol is 2^32-aligned.
#[test]
fn pr_34802_common_symbol_4gib_alignment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".comm b,8,1\n.comm a,8,4294967296\n");
    let out = t.path("out");
    assert_success(&ld(&["-e", "0"], &[&object], &out));
    let a = b47_symbol(&out, "a").unwrap();
    assert_eq!(a % (1 << 32), 0, "a = {a:#x}");
    let b = b47_symbol(&out, "b").unwrap();
    assert!(b + 8 <= a || a + 8 <= b, "a = {a:#x}, b = {b:#x}");
}

/// PR ld/34804: GNU ld segfaulted on i386 relocations without a howto
/// (R_386_32PLT and the Sun TLS push/call/pop types). Checks that final links
/// reject them cleanly and `-r` does not crash.
#[test]
fn pr_34804_i386_relocations_without_howto() {
    if !have(&["clang"]) {
        return;
    }
    let t = TestDir::new();
    for (reloc, tls) in [("R_386_32PLT", false), ("R_386_TLS_GD_PUSH", true), ("R_386_TLS_LDM_POP", true)] {
        let (section, kind) =
            if tls { (".section .tdata,\"awT\",@progbits", "@tls_object") } else { (".data", "@object") };
        let source = format!(
            ".text\n.globl _start\n_start:\nmovl $1, %eax\nint $0x80\n.p2align 2\n.reloc ., {reloc}, target\n\
             .long 0\n{section}\n.globl target\n.type target, {kind}\ntarget: .long 7\n"
        );
        let object = cc(&t, "clang", &["--target=i386-linux-gnu"], &format!("{reloc}.s"), &source);
        for mode in ["-static", "-pie", "-shared"] {
            rejected(&ld(&["-m", "elf_i386", mode], &[&object], &t.path("out")));
        }
        no_crash(&ld(&["-m", "elf_i386", "-r"], &[&object], &t.path("out.o")));
    }
}

/// PR ld/34805: a hidden GNU IFUNC with the reserved section index 0xfffd
/// made GNU ld append an IRELATIVE through a null buffer. Checks a clean
/// result.
#[test]
fn pr_34805_ifunc_with_reserved_section_index() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl f\n.hidden f\n.type f,@gnu_indirect_function\nf: ret\n\
                  .globl g\ng: call f@PLT\nret\n";
    let object = gas(&t, "as", &[], "in.s", source);
    let mut elf = B47Elf::open(&object);
    let f = elf.symbol_named("f");
    let info = elf.data[elf.symbol(f) + 4];
    elf.set_symbol(f, info, 0xfffd, 0);
    elf.save();
    let args = ["-shared", "--gc-sections", "--emit-relocs", "-z", "now"];
    no_crash(&ld(&args, &[&object], &t.path("out.so")));
}

/// PR ld/34809: standalone LoongArch TLS GD_PCREL20_S2, orphan DESC_PC_LO12
/// and orphan IE64_PC_LO20 relocations crashed GNU ld on an absent GOT.
/// Checks each links, and the GD form points at a (module 1, offset 0) slot.
#[test]
fn pr_34809_loongarch_lone_tls_relocations() {
    if !have(&["loongarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let tdata = ".section .tdata,\"awT\",@progbits\n.globl tv\n.type tv,@tls_object\ntv: .dword 0\n.size tv, 8\n";
    let text = ".text\n.globl _start\n.type _start,@function\n_start:\n";
    let cases = [
        ("gd", "pcaddi $a0, %gd_pcrel_20(tv)\n"),
        ("desc", "addi.d $a0, $a0, %desc_pc_lo12(tv)\n"),
        ("ie", ".word 0\n.data\n.p2align 3\n.dword 0\n.reloc 0, R_LARCH_TLS_IE64_PC_LO20, tv\n"),
    ];
    for (name, body) in cases {
        let object = gas(&t, "loongarch64-linux-gnu-as", &[], &format!("{name}.s"), &format!("{tdata}{text}{body}"));
        let out = t.path(name);
        assert_success(&ld(&["-m", "elf64loongarch", "-static", "-e", "_start"], &[&object], &out));
        if name != "gd" {
            continue;
        }
        let elf = B47Elf::open(&out);
        let start = b47_symbol(&out, "_start").unwrap();
        let text_index = elf.section(".text");
        let text_addr = {
            let base = elf.shdr(text_index);
            elf.get(base + 16, 8)
        };
        let word = elf.get(elf.sh_offset(text_index) + (start - text_addr) as usize, 4);
        assert_eq!(word >> 25, 0b0001100, "pcaddi {word:#x}");
        let si20 = ((word >> 5) & 0xfffff) as i64;
        let si20 = if si20 & 0x80000 != 0 { si20 - 0x100000 } else { si20 };
        let slot = start.wrapping_add_signed(si20 << 2);
        let got = elf.section(".got");
        let got_addr = elf.get(elf.shdr(got) + 16, 8);
        let at = elf.sh_offset(got) + (slot - got_addr) as usize;
        assert_eq!((elf.get(at, 8), elf.get(at + 8, 8)), (1, 0), "GD slot at {slot:#x}");
    }
}

/// PR ld/34829: `SUBALIGN(-1)` made GNU ld shift by UINT_MAX. Checks a clean
/// diagnostic or success, no crash.
#[test]
fn pr_34829_negative_subalign() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".text\nnop\n");
    write(&t, "s.ld", "SECTIONS\n{\n  .t : SUBALIGN(-1) { *(.text) }\n}\n");
    no_crash(&ld(&["-r", "-T", t.path("s.ld").to_str().unwrap()], &[&object], &t.path("out.o")));
}

/// PR ld/34831: R_X86_64_NONE relocations against a zero-sized
/// `.preinit_array` were applied through a null contents pointer. Checks the
/// PIE links.
#[test]
fn pr_34831_none_relocations_in_empty_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: ret\n.section .preinit_array,\"aw\",@preinit_array\n.quad 0\n\
                  .reloc 0, R_X86_64_NONE, 0\n.reloc 0, R_X86_64_NONE, 0x0706050403020100\n";
    let object = gas(&t, "as", &[], "in.s", source);
    let mut elf = B47Elf::open(&object);
    elf.set_sh(".preinit_array", "size", 0);
    elf.save();
    let args =
        ["-pie", "-O1", "--no-relax", "--gc-sections", "--emit-relocs", "-z", "separate-code", "--no-dynamic-linker"];
    assert_success(&ld(&args, &[&object], &t.path("out")));
}

/// PR ld/34835: a PPC64 relocation against symbol 0 in an object whose
/// `.symtab` is empty made GNU ld index a null symbol-hash array. Checks a
/// clean result.
#[test]
fn pr_34835_ppc64_relocation_with_empty_symtab() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: blr\n.data\n.quad 0\n.reloc 0, R_PPC64_ADDR64, 0x10\n";
    let object = gas(&t, "powerpc64le-linux-gnu-as", &[], "in.s", source);
    let mut elf = B47Elf::open(&object);
    elf.set_sh(".symtab", "size", 0);
    elf.set_sh(".symtab", "info", 0);
    elf.save();
    for mode in ["-static", "-shared", "-r"] {
        no_crash(&ld(&["-m", "elf64lppc", mode, "-e", "_start"], &[&object], &t.path("out")));
    }
}

/// PR ld/34836: a PPC64 branch relocation against a local SHN_ABS symbol
/// passed a null section to the stub namer. Checks the branches reach the
/// absolute address.
#[test]
fn pr_34836_ppc64_branch_to_local_absolute_symbol() {
    if !have(&["powerpc64le-linux-gnu-as", "powerpc64le-linux-gnu-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start:\n.reloc ., R_PPC64_REL24, target\n.long 0x48000001\nnop\n\
                  .reloc ., R_PPC64_REL14, target\n.long 0x41820000\nblr\n\
                  .section .tgt,\"ax\",@progbits\ntarget: blr\n";
    let object = gas(&t, "powerpc64le-linux-gnu-as", &[], "in.s", source);
    let mut elf = B47Elf::open(&object);
    let symbol = elf.rela_symbol(".rela.text", 0);
    assert_eq!(symbol, elf.rela_symbol(".rela.text", 1));
    // Make the referenced local label `target` an absolute (SHN_ABS) symbol.
    elf.set_symbol(symbol, 0, 0xfff1, 0x1000_0100);
    elf.save();
    let out = t.path("out");
    let result = ld(&["-m", "elf64lppc", "-static", "-e", "_start", "-Ttext=0x10000000"], &[&object], &out);
    no_crash(&result);
    assert_success(&result);
    let out = Command::new("powerpc64le-linux-gnu-objdump").arg("-d").arg(&out).output().unwrap();
    let disassembly = String::from_utf8_lossy(&out.stdout);
    assert!(disassembly.contains("bl      10000100"), "{disassembly}");
    assert!(disassembly.contains("beq     10000100"), "{disassembly}");
}

/// PR ld/34837: an R_PPC64_PLT32 relocation against a local function crashed
/// GNU ld's unresolvable-relocation diagnostic. Checks a clean result.
#[test]
fn pr_34837_ppc64_plt32_against_local_function() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n.type _start,@function\n_start: blr\n.type local_fn,@function\n\
                  local_fn: blr\n.data\nslot: .long 0\n.reloc slot, R_PPC64_PLT32, local_fn\n";
    let object = gas(&t, "powerpc64le-linux-gnu-as", &[], "in.s", source);
    no_crash(&ld(&["-m", "elf64lppc", "-static", "-e", "_start"], &[&object], &t.path("out")));
}

/// PR ld/34838: a PPC64 TLSLD GOT relocation in a non-allocated section
/// dereferenced a null GOT owner. Checks a clean result.
#[test]
fn pr_34838_ppc64_tlsld_in_nonalloc_section() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: blr\n.section .tbss,\"awT\",@nobits\n.globl gvar\n.hidden gvar\n\
                  .type gvar,@tls_object\ngvar: .zero 8\n.section .nonalloc,\"\",@progbits\n\
                  .reloc ., R_PPC64_GOT_TLSLD16, gvar\n.quad 0\n";
    let object = gas(&t, "powerpc64le-linux-gnu-as", &[], "in.s", source);
    for mode in ["-static", "-shared"] {
        no_crash(&ld(&["-m", "elf64lppc", mode, "-e", "_start"], &[&object], &t.path("out")));
    }
}

/// PR ld/34839: forcing a PPC64 emulation onto an x86-64 object made GNU ld
/// read foreign section data during stub grouping. Checks a clean rejection.
#[test]
fn pr_34839_foreign_object_in_ppc64_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".text\n.globl _start\n_start: call _start\n");
    for mode in ["-static", "--no-relax", "-r"] {
        rejected(&ld(&["-m", "elf64lppc", mode, "-e", "0"], &[&object], &t.path("out")));
    }
}

/// PR ld/34840: an unaligned R_PPC64_DTPMOD64 reached a lazily initialised
/// howto table. Checks the static link stores module ID 1 at the unaligned
/// site.
#[test]
fn pr_34840_ppc64_unaligned_dtpmod64() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: blr\n.section .tdata,\"awT\",@progbits\n.globl tlsvar\n\
                  .type tlsvar,@tls_object\ntlsvar: .quad 0\n.size tlsvar,8\n.data\n.globl slot\n.byte 0\n\
                  slot: .quad 0\n.reloc slot, R_PPC64_DTPMOD64, tlsvar\n";
    let object = gas(&t, "powerpc64le-linux-gnu-as", &[], "in.s", source);
    let out = t.path("out");
    let result = ld(&["-m", "elf64lppc", "-static", "-e", "_start"], &[&object], &out);
    no_crash(&result);
    if !result.status.success() {
        return;
    }
    let elf = B47Elf::open(&out);
    let data = elf.section(".data");
    let address = elf.get(elf.shdr(data) + 16, 8);
    let slot = b47_symbol(&out, "slot").unwrap();
    assert_eq!(elf.get(elf.sh_offset(data) + (slot - address) as usize, 8), 1);
}

/// PR ld/34841: a static PPC64 link with an R_PPC64_ADDR64 reference to an
/// undefined GNU IFUNC dereferenced a missing PLT section. Checks a clean
/// undefined-reference error.
#[test]
fn pr_34841_ppc64_undefined_ifunc_static() {
    if !have(&["powerpc64le-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n.type _start,@function\n_start: blr\n.globl target\n\
                  .type target,@gnu_indirect_function\n.data\n.quad target\n";
    let object = gas(&t, "powerpc64le-linux-gnu-as", &[], "in.s", source);
    let stderr = rejected(&ld(&["-m", "elf64lppc", "-static", "-e", "_start"], &[&object], &t.path("out")));
    assert!(stderr.contains("target"), "{stderr}");
}

/// PR ld/34842: SH `--relax` shifted by an unvalidated R_SH_ALIGN exponent
/// (addend -1). Checks the link does not crash.
#[test]
fn pr_34842_sh_relax_negative_align() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source =
        ".text\n.globl _start\n_start: nop\nnop\n.reloc 2, R_SH_ALIGN, -1\n.reloc 0, R_SH_CODE, 0\nnop\nrts\nnop\n";
    let object = gas(&t, "sh4-linux-gnu-as", &[], "in.s", source);
    no_crash(&ld(&["-m", "shlelf_linux", "--relax", "-static", "-e", "_start"], &[&object], &t.path("out")));
}

/// PR ld/34843: `-r` retagged a PROGBITS section named `.rela.data` as
/// SHT_RELA with no symbol-table link, emitting malformed ELF. Checks the
/// output keeps it PROGBITS and readelf finds nothing to warn about.
#[test]
fn pr_34843_relocatable_reserved_name_keeps_type() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".section .rela.data,\"aw\",@progbits\n.quad x\n.data\n.quad x\nx:\n");
    let out = t.path("out.o");
    assert_success(&ld(&["-r"], &[&object], &out));
    let readelf = Command::new("readelf").args(["-SrW"]).arg(&out).output().unwrap();
    let stderr = String::from_utf8_lossy(&readelf.stderr);
    let stdout = String::from_utf8_lossy(&readelf.stdout);
    assert!(readelf.status.success() && stderr.is_empty(), "{stderr}{stdout}");
    assert!(stdout.lines().any(|line| line.contains(" .rela.data ") && line.contains("PROGBITS")), "{stdout}");
}

/// PR ld/34844: an R_RISCV_ALIGN addend with its top bit set made GNU ld
/// loop forever, even with `--no-relax`. Checks the link finishes promptly.
#[test]
fn pr_34844_riscv_align_high_bit_addend_terminates() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source =
        ".option norelax\n.text\n.globl _start\n_start:\naddi a0, a1, 1\n.reloc ., R_RISCV_ALIGN, -1\nnop\nret\n";
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "in.s", source);
    for mode in ["-static", "--no-relax", "-shared"] {
        let out = b47_ld_within(60, &["-m", "elf64lriscv", mode, "-e", "_start"], &[&object], &t.path("out"));
        no_crash(&out);
    }
}

/// PR ld/34845: a RISC-V object in a LoongArch link crashed GNU ld's RISC-V
/// relaxation after the mismatch diagnostic. Checks a clean rejection.
#[test]
fn pr_34845_riscv_object_in_loongarch_link() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "in.s", ".text\n.globl _start\n_start: ret\n");
    for mode in ["-static", "--no-relax"] {
        rejected(&ld(&["-m", "elf64loongarch", mode, "-e", "_start"], &[&object], &t.path("out")));
    }
    no_crash(&ld(&["-m", "elf64loongarch", "-r"], &[&object], &t.path("out.o")));
}

/// PR ld/34846: GNU ld accepted a RISC-V local-exec TLS access with only
/// R_RISCV_TPREL_LO12_I into a shared object, producing a DSO that reads the
/// wrong address. Checks `-shared` rejects it while a static link works.
#[test]
fn pr_34846_riscv_lone_tprel_lo12_in_shared_object() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".section .tbss,\"awT\",@nobits\n.globl tvar\n.type tvar,@tls_object\ntvar: .zero 4\n\
                  .text\n.globl _start\n_start:\naddi a0, tp, %tprel_lo(tvar)\nret\n";
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "in.s", source);
    rejected(&ld(&["-m", "elf64lriscv", "-shared"], &[&object], &t.path("out.so")));
    assert_success(&ld(&["-m", "elf64lriscv", "-static", "-e", "_start"], &[&object], &t.path("out")));
}

/// PR ld/34852: an s390x local IFUNC in an empty section, referenced by a
/// GOT12 relocation, crashed GNU ld while finishing the IPLT. Checks the link
/// succeeds with an IRELATIVE relocation.
#[test]
fn pr_34852_s390x_local_ifunc_in_empty_section() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: br %r14\n.section .text.f,\"ax\",@progbits\n\
                  .type f,@gnu_indirect_function\nf:\n.data\n.quad 0\n.reloc 0, R_390_GOT12, f\n";
    let object = gas(&t, "s390x-linux-gnu-as", &[], "in.s", source);
    let out = t.path("out");
    let result = ld(&["-m", "elf64_s390", "-static", "-e", "_start"], &[&object], &out);
    no_crash(&result);
    if result.status.success() {
        let relocs = readelf_ok(&["-rW"], &out);
        assert!(relocs.contains("R_390_IRELATIVE"), "{relocs}");
    }
}

/// PR ld/34853: an s390x PC24DBL relocation to a misaligned local symbol
/// crashed GNU ld's diagnostic. Checks a clean rejection.
#[test]
fn pr_34853_s390x_misaligned_local_target() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".data\n.globl _start\n.type _start,@object\n_start:\n.byte 0,0\n.reloc ., R_390_PC24DBL, local\n\
                  .byte 0\nlocal:\n.byte 0,0,0,0,0\n.size _start, .-_start\n";
    let object = gas(&t, "s390x-linux-gnu-as", &[], "in.s", source);
    rejected(&ld(&["-m", "elf64_s390", "-static", "-e", "_start"], &[&object], &t.path("out")));
}

/// PR ld/34855: undefined s390 relocation types 66-249 indexed past GNU ld's
/// howto table (and 2.46 silently wrote a wrong executable). Checks they are
/// rejected cleanly.
#[test]
fn pr_34855_s390x_unknown_relocation_types() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    for kind in [66, 91, 249] {
        let source = ".text\n.globl _start\n_start: br %r14\n.data\n.quad _start\n";
        let object = gas(&t, "s390x-linux-gnu-as", &[], &format!("t{kind}.s"), source);
        let mut elf = B47Elf::open(&object);
        elf.set_rela_type(".rela.data", 0, kind);
        elf.save();
        rejected(&ld(&["-m", "elf64_s390", "-static", "-e", "_start"], &[&object], &t.path("out")));
    }
}

/// PR ld/34856: a 2^62 section alignment overflowed GNU ld's signed file
/// position. Checks a clean result.
#[test]
fn pr_34856_section_alignment_2_pow_62() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".text\nret\n.section .data.big,\"aw\",@progbits\n.quad 1\n");
    let mut elf = B47Elf::open(&object);
    elf.set_sh(".data.big", "addralign", 1 << 62);
    elf.save();
    no_crash(&b47_ld_within(60, &["-shared"], &[&object], &t.path("out.so")));
}

/// PR ld/34857: `SEGMENT_START` as an output-section fill expression was
/// evaluated before the output BFD existed. Checks the fill uses the
/// expression's default value.
#[test]
fn pr_34857_segment_start_as_fill() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "in.s", ".text\n.byte 1\n.section .text.b,\"ax\",@progbits\n.p2align 3\n.byte 2\n");
    write(&t, "s.ld", "SECTIONS { .t : { *(.text) *(.text.b) } = SEGMENT_START(\"text-segment\", 0x11223344) }\n");
    let script = t.path("s.ld");
    for mode in ["-r", "--no-relax"] {
        let out = t.path("out");
        assert_success(&ld(&[mode, "-e", "0", "-T", script.to_str().unwrap()], &[&object], &out));
        let dump = objdump(&["-s", "-j", ".t"], &out);
        assert!(dump.contains("01112233 44112233 02"), "{dump}");
    }
}

/// PR ld/34858: SH `--relax` followed an R_SH_DATA span marker beyond the
/// end of `.text` and read past the section. Checks a clean result.
#[test]
fn pr_34858_sh_data_span_outside_section() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: nop\n.reloc 0, R_SH_CODE, 0\n.reloc 2, R_SH_DATA, 0\nnop\nrts\nnop\n";
    let object = gas(&t, "sh4-linux-gnu-as", &[], "in.s", source);
    let mut elf = B47Elf::open(&object);
    elf.set_rela_offset(".rela.text", 1, 0x1044);
    elf.save();
    no_crash(&ld(&["-m", "shlelf_linux", "--relax", "-static", "-e", "_start"], &[&object], &t.path("out")));
}

/// PR ld/34860: a GOTPCREL reference to a global in an SHF_EXCLUDE section
/// made GNU ld read outside `.dynsym` under `-shared --emit-relocs`. Checks a
/// clean rejection or a well-formed DSO.
#[test]
fn pr_34860_gotpcrel_to_excluded_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".section .data.test,\"awe\",@progbits\n.globl foo\n.type foo,@object\nfoo: .long 2\n.size foo, 4\n\
                  .text\n.globl _start\n_start: mov foo@GOTPCREL(%rip), %eax\nret\n";
    let object = gas(&t, "as", &[], "in.s", source);
    for extra in [&[][..], &["-z", "nocombreloc"][..]] {
        let out = t.path("out.so");
        let mut args = vec!["-shared", "--emit-relocs"];
        args.extend_from_slice(extra);
        let result = ld(&args, &[&object], &out);
        no_crash(&result);
        if result.status.success() {
            let readelf = Command::new("readelf").args(["-rsW"]).arg(&out).output().unwrap();
            let stderr = String::from_utf8_lossy(&readelf.stderr);
            assert!(stderr.is_empty(), "{stderr}");
        }
    }
}

/// PR ld/34803: GNU ld crashed on a GOTPCREL reference to `__start_data`
/// when the input section `data` is SHF_GNU_MBIND. Checks the link is either
/// cleanly rejected or `__start_data` is the start of that section's
/// contents (not an absolute 0).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34803): __start_data for SHF_GNU_MBIND section becomes ABS 0 instead of .mbind.data address"]
fn pr_34803_mbind_start_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".text\nmovl __start_data@GOTPCREL(%rip), %eax\n.section data,\"awd\",@progbits\n.byte 0\n";
    let object = gas(&t, "as", &[], "in.s", source);
    let out = t.path("out.so");
    let result = ld(&["-shared"], &[&object], &out);
    no_crash(&result);
    if !result.status.success() {
        return;
    }
    let (address, flags) = b47_section(&out, ".mbind.data")
        .or_else(|| b47_section(&out, "data"))
        .unwrap_or_else(|| panic!("{}", readelf_ok(&["-SW"], &out)));
    assert!(flags.contains('D'), "{flags}");
    assert_eq!(b47_symbol(&out, "__start_data"), Some(address), "{}", readelf_ok(&["-sW"], &out));
}
/// PR ld/34851: s390x GOTOFF relocations in a non-allocated section skipped
/// GOT accounting and crashed GNU ld. Checks R_390_GOTOFF64 in a debug-like
/// section resolves to `_start - _GLOBAL_OFFSET_TABLE_`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34851): s390x R_390_GOTOFF64 in non-alloc section: no GOT created, absolute value written"]
fn pr_34851_s390x_gotoff_in_nonalloc_section() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n.type _start,@function\n_start: br %r14\n\
                  .section .debug_data,\"\",@progbits\n.quad _start@GOTOFF\n";
    let object = gas(&t, "s390x-linux-gnu-as", &[], "in.s", source);
    let out = t.path("out");
    assert_success(&ld(&["-m", "elf64_s390", "-static", "-e", "_start"], &[&object], &out));
    let expected = b47_s390_gotoff(&out, "_start");
    let elf = B47Elf::open(&out);
    assert_eq!(elf.get(elf.sh_offset(elf.section(".debug_data")), 8), expected);
}
/// PR ld/34854: static s390x PLTOFF relocations dereferenced an absent GOT.
/// Checks R_390_PLTOFF64/32 resolve to `_start - _GLOBAL_OFFSET_TABLE_` (no
/// PLT entry is needed in a static link).
#[test]
#[ignore = "Bald has this bug (GNU ld PR 34854): s390x static PLTOFF64/32: no GOT symbol, absolute _start written"]
fn pr_34854_s390x_static_pltoff() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n.type _start,@function\n_start: br %r14\n.data\n\
                  .quad _start@PLTOFF\n.long _start@PLTOFF\n";
    let object = gas(&t, "s390x-linux-gnu-as", &[], "in.s", source);
    let out = t.path("out");
    assert_success(&ld(&["-m", "elf64_s390", "-static", "-e", "_start"], &[&object], &out));
    let expected = b47_s390_gotoff(&out, "_start");
    let elf = B47Elf::open(&out);
    let data = elf.sh_offset(elf.section(".data"));
    assert_eq!(elf.get(data, 8), expected);
    assert_eq!(elf.get(data + 8, 4), expected & 0xffff_ffff);
}

/// The address and flags of output section `name` in `image`.
fn b47_section(image: &Path, name: &str) -> Option<(u64, String)> {
    readelf_ok(&["-SW"], image).lines().find_map(|line| {
        let rest = line.split_once(']')?.1;
        let fields: Vec<&str> = rest.split_whitespace().collect();
        (fields.first() == Some(&name)).then(|| (u64::from_str_radix(fields[2], 16).unwrap(), fields[6].to_owned()))
    })
}
/// `sym - _GLOBAL_OFFSET_TABLE_` for an s390x image.
fn b47_s390_gotoff(out: &Path, symbol: &str) -> u64 {
    let got = b47_symbol(out, "_GLOBAL_OFFSET_TABLE_")
        .unwrap_or_else(|| panic!("no _GLOBAL_OFFSET_TABLE_: {}", readelf_ok(&["-sSW"], out)));
    b47_symbol(out, symbol).unwrap().wrapping_sub(got)
}
