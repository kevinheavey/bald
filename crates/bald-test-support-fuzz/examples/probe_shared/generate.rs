//! Assembly emitted in stable source order, including the random draw order for seed replay.
use super::Format;
use bald_test_support_fuzz::Rng;
use std::collections::{BTreeMap, BTreeSet};

pub struct Object {
    pub source: String,
    pub code: Vec<&'static str>,
}

fn names(prefix: &str, count: usize) -> Vec<String> {
    (0..count).map(|i| format!("{prefix}{i}")).collect()
}
fn data(rng: &mut Rng, size: usize, bss: bool) -> String {
    if bss {
        return format!(" .zero {size}\n");
    }
    let bytes = (0..size).map(|_| rng.below(256).to_string()).collect::<Vec<_>>();
    format!(" .byte {}\n", bytes.join(","))
}

pub fn sources(rng: &mut Rng, n: usize, format: Format, arch: &str) -> Vec<Object> {
    let elf = format == Format::Elf;
    let pe = format == Format::Pe;
    let macho = format == Format::Macho;
    let prefix = if macho { "_" } else { "" };
    let globals = names(&format!("{prefix}g"), if elf { rng.int(5, 25) } else { rng.int(3, 15) });
    let weak = names(&format!("{prefix}w"), if elf { rng.int(2, 8) } else { rng.int(0, 5) });
    let comdats = names(
        "c",
        if elf {
            rng.int(1, 5)
        } else if pe {
            rng.int(0, 4)
        } else {
            0
        },
    );
    let common = names(&format!("{prefix}m"), rng.int(0, if elf { 5 } else { 4 }));
    let mut defs: Vec<_> = globals.iter().map(|_| rng.below(n)).collect();
    let mut weak_defs: Vec<Vec<_>> =
        weak.iter().map(|_| (0..n).filter(|_| rng.chance(if macho { 0.5 } else { 0.4 })).collect()).collect();
    if macho {
        for d in &mut weak_defs {
            if d.is_empty() {
                d.push(rng.below(n));
            }
        }
    }
    let selection: Vec<_> = if pe {
        comdats.iter().map(|_| rng.choice(&["discard", "discard", "same_size", "largest"])).collect()
    } else {
        vec![]
    };
    let mut defined = BTreeSet::new();
    let mut sizes = BTreeMap::new();
    let mut result = vec![];
    for o in 0..n {
        let mut src = String::new();
        let mut targets = vec![];
        if !macho {
            src.push_str(".text\n");
        }
        if pe && o == 0 {
            src.push_str(".globl start\nstart: ret\n");
        }
        for s in 0..rng.int(1, 4) {
            let kind = rng.below(4);
            let bss = kind == 3;
            match format {
                Format::Elf => {
                    let (name, flags) = [
                        ("data", r#""aw",@progbits"#),
                        ("rodata", r#""a",@progbits"#),
                        ("text", r#""ax",@progbits"#),
                        ("bss", r#""aw",@nobits"#),
                    ][kind];
                    let power = if kind == 2 { rng.choice(&[0, 2, 4]) } else { rng.choice(&[0, 1, 2, 3, 4, 5, 12]) };
                    src += &format!(".section .{name}.o{o}s{s},{flags}\n.p2align {power}\n");
                }
                Format::Pe => {
                    let (name, flags) = [("data", "dw"), ("rdata", "dr"), ("text", "xr"), ("bss", "bw")][kind];
                    let suffix = rng.choice(&["", "$a", "$b", "$zz", "$m1"]);
                    src += &format!(".section .{name}{suffix},\"{flags}\"\n.p2align {}\n", rng.below(5));
                }
                Format::Macho => {
                    if !bss {
                        let section = [
                            format!("__DATA,__d{s}"),
                            format!("__TEXT,__c{s}"),
                            "__TEXT,__text,regular,pure_instructions".into(),
                        ][kind]
                            .clone();
                        src += &format!(".section {section}\n.p2align {}\n", rng.below(5));
                    }
                }
            }
            for k in 0..rng.int(1, if elf { 4 } else { 3 }) {
                let local = if macho { "_q" } else { "l" };
                let name = format!("{local}{o}_{s}_{k}");
                let size = rng.int(1, if elf { 40 } else { 30 });
                sizes.insert(name.clone(), size);
                if macho && bss {
                    src += &format!(".zerofill __DATA,__bss{s},{name},{size},{}\n", rng.below(5));
                } else {
                    src += &format!("{name}:\n{}", data(rng, size, bss));
                    if elf {
                        let kind_name = if kind == 2 { "function" } else { "object" };
                        src += &format!(" .size {name}, {size}\n .type {name}, @{kind_name}\n");
                    }
                }
                targets.push(name);
            }
            if macho && bss {
                continue;
            }
            let selected: Vec<_> =
                (0..globals.len()).filter(|&i| defs[i] == o && rng.chance(if elf { 0.6 } else { 0.5 })).collect();
            for i in selected {
                let name = &globals[i];
                src += &format!(".globl {name}\n");
                if elf {
                    let vis = rng.choice(&["", "", "", ".hidden", ".protected"]);
                    if !vis.is_empty() {
                        src += &format!("{vis} {name}");
                    }
                    src.push('\n');
                }
                let size = rng.int(1, if elf { 24 } else { 20 });
                sizes.insert(name.clone(), size);
                src += &format!("{name}:\n{}", data(rng, size, bss));
                if elf {
                    src += &format!(" .size {name}, {size}\n");
                }
                defs[i] = n;
            }
        }
        for (i, name) in globals.iter().enumerate() {
            if defs[i] == o {
                sizes.insert(name.clone(), 8);
                let value = loop {
                    let v = rng.bits(41);
                    if v <= 1 << 40 {
                        break v;
                    }
                };
                src += &format!(".data\n.globl {name}\n{name}: .quad {value}\n");
                if elf {
                    src += &format!(" .size {name}, 8\n");
                }
                defs[i] = n;
            }
        }
        targets.extend_from_slice(&globals);
        for (name, objects) in weak.iter().zip(&weak_defs) {
            sizes.insert(name.clone(), 4);
            if elf {
                src += &format!(".weak {name}\n");
            }
            if objects.contains(&o) {
                src += ".data\n";
                if pe {
                    src += &format!(".weak {name}\n");
                }
                if macho {
                    src += &format!(".globl {name}\n.weak_definition {name}\n");
                }
                src += &format!("{name}: .long {o}\n");
                if elf {
                    src += &format!(" .size {name}, 4\n");
                }
            }
            if !pe || objects.iter().any(|&d| d != 0) {
                targets.push(name.clone());
            }
        }
        for (i, name) in comdats.iter().enumerate() {
            sizes.entry(name.clone()).or_insert(8);
            if rng.chance(0.5) || (o == n - 1 && !defined.contains(name)) {
                defined.insert(name);
                if pe {
                    let sel = selection[i];
                    src += &format!(
                        ".section .data${name},\"dw\",{sel},{name}\n.globl {name}\n{name}: .quad {}\n",
                        name.len()
                    );
                    if sel == "largest" && rng.choice(&[8, 16]) == 16 {
                        src += " .quad 9\n";
                    }
                } else {
                    src += &format!(
                        ".section .data.{name},\"awG\",@progbits,{name},comdat\n.globl {name}\n.weak {name}\n{name}: .quad {}\n .size {name}, 8\n",
                        name.len()
                    );
                }
            }
        }
        targets.extend_from_slice(&comdats);
        for name in &common {
            if rng.chance(0.4) || (o == n - 1 && !sizes.contains_key(name)) {
                let size = rng.choice(&[4, 8, 16, 64]);
                let align = if elf { rng.choice(&[4, 8, 16]) } else { rng.choice(&[2, 3, 4]) };
                sizes.entry(name.clone()).and_modify(|s| *s = (*s).min(size)).or_insert(size);
                src += &format!(".comm {name},{size},{align}\n");
            }
        }
        targets.extend_from_slice(&common);
        targets.extend(names(&format!("{prefix}probe"), n));
        let mut strings = vec![];
        if !pe && rng.chance(0.7) {
            src += if elf { ".section .rodata.str1.1,\"aMS\",@progbits,1\n" } else { ".cstring\n" };
            for k in 0..rng.int(1, 4) {
                let label = format!("Ls{o}_{k}");
                let label = if elf { format!(".{label}") } else { label };
                let value = ["abc", "bc", "hello", "lo", "xyz", "c", "hellohello"][rng.below(if elf { 7 } else { 6 })];
                src += &format!("{label}: .asciz \"{value}\"\n");
                strings.push((label, value.len()));
            }
        }
        match format {
            Format::Pe => src += &format!(".section .data$probe{o},\"dw\"\n"),
            Format::Elf => src += &format!(".section .data.probe{o},\"aw\",@progbits\n"),
            Format::Macho => src += ".data\n",
        }
        let probe = format!("{prefix}probe{o}");
        src += &format!(".p2align 3\n.globl {probe}\n{probe}:\n");
        let word = if elf && matches!(arch, "riscv32" | "i386" | "arm") { ".long" } else { ".quad" };
        for _ in 0..rng.int(5, if elf { 25 } else { 20 }) {
            if !strings.is_empty() && rng.chance(0.2) {
                let (name, len) = rng.pick(&strings);
                src += &format!(" {word} {name}+{}\n", rng.int(0, *len));
            } else {
                let name = rng.pick(&targets);
                let size = sizes.get(name).copied().unwrap_or_default();
                let offset = if size > 0 && rng.chance(0.4) { rng.below(size) } else { 0 };
                src += &format!(" {word} {name}+{offset}\n");
            }
        }
        src += &format!(".globl {probe}_end\n{probe}_end:\n");
        if macho {
            src += " .quad 0\n";
            if rng.chance(0.5) {
                src += ".subsections_via_symbols\n";
            }
        }
        let mut code = vec![];
        if elf {
            src += ".weak wundef0\n";
            if arch == "x86_64" {
                src += &format!(".section .text.cprobe{o},\"ax\",@progbits\n.globl cprobe{o}\ncprobe{o}:\n");
                targets.push("wundef0".into());
                for _ in 0..rng.int(3, 12) {
                    let name = rng.pick(&targets);
                    let name = if name.starts_with("probe") { "probe0" } else { name.as_str() };
                    let kind = rng.choice(&["lea", "got", "abs"]);
                    src += &match kind {
                        "lea" => format!(" lea {name}(%rip), %rax\n"),
                        "got" => format!(" mov {name}@GOTPCREL(%rip), %rax\n"),
                        _ => format!(" movabs ${name}, %rax\n"),
                    };
                    code.push(kind);
                }
                src += &format!(".globl cprobe{o}_end\ncprobe{o}_end:\n");
            }
            if arch == "arm" {
                src = src.replace('@', "%");
            }
        }
        result.push(Object { source: src, code });
    }
    result
}

#[test]
fn assembly_matches_recorded_python_seeds() {
    use sha2::{Digest, Sha256};
    // Concatenated assembly sources in object order for seeds 0 through 29.
    for (format, digest) in [
        (Format::Elf, "87a3bb8c84dd9104cddccdf010311e95e00757ba2799b21b502520ae0fdd10b2"),
        (Format::Pe, "541c754a20c8906d2618b21962721df82cca0c56b3aa7fbe035c3697abf6e396"),
        (Format::Macho, "eab4213a252a70c25ddbbfb83bedc4905a9bc657086fc00381d4876112d8bdbe"),
    ] {
        let mut hash = Sha256::new();
        for seed in 0..30 {
            let mut rng = Rng::new(seed);
            let n = rng.int(1, 5);
            for obj in sources(&mut rng, n, format, "x86_64") {
                hash.update(obj.source);
            }
        }
        assert_eq!(crate::probe_cli::hex(&hash.finalize()), digest);
    }
}
