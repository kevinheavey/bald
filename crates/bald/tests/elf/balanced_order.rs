#![cfg(not(windows))]
use bald_test_support_base::elf_core::{TestDir, output_ok, run};
use bald_test_support_base::elf_tools::{read_at_va, sym_addr};
use bald_test_support_elf::elf_cache::assert_verdict;
use bald_test_support_elf::elf_harness::{assert_success, touch_future};
use bald_test_support_verdict::Verdict;
use std::path::Path;
use std::process::Command;

/// `llvm-profdata merge input -o output`.
fn profdata_merge(input: &Path, output: &Path) {
    output_ok(Command::new("llvm-profdata").arg("merge").arg(input).arg("-o").arg(output), "llvm-profdata merge");
}

fn python_check(script: &str, args: &[&Path], what: &str) -> String {
    let out = output_ok(bald_test_support_python::command().arg("-c").arg(script).args(args), what);
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn llvm_temporal_profiles_order_startup_and_invalidate_cached_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "startup.s",
        r#"
.section .text.cold_a,"ax"
.globl cold_a
cold_a: ret
.section .text.hot_a,"ax"
.globl hot_a
hot_a: ret
.section .text.cold_b,"ax"
.globl cold_b
cold_b: ret
.section .text.hot_b,"ax"
.globl hot_b
hot_b: ret
.section .text._start,"ax"
.globl _start
_start: call hot_a
call hot_b
xor %edi,%edi
mov $60,%eax
syscall
"#,
    );
    let profile = t.path("temporal.txt");
    let indexed = t.path("temporal.profdata");
    let order = t.path("order.txt");
    for names in ["hot_a, hot_b", "hot_b, hot_a"] {
        std::fs::write(
            &profile,
            format!(":ir\n:temporal_prof_traces\n1\n1\n1\n{names}\n\nhot_a\n0\n1\n1\n\nhot_b\n0\n1\n1\n"),
        )
        .unwrap();
        profdata_merge(&profile, &indexed);
        touch_future(&indexed);
        for input in [&profile, &indexed] {
            let exe = t.link_ok(&[
                "--no-fork",
                "--bp-startup-sort=function",
                "--irpgo-profile",
                input.to_str().unwrap(),
                "--print-symbol-order",
                order.to_str().unwrap(),
            ]);
            assert_eq!(run(&exe).status.code(), Some(0));
            assert_eq!(
                std::fs::read_to_string(&order).unwrap().lines().collect::<Vec<_>>(),
                names.split(", ").collect::<Vec<_>>()
            );
        }
    }
    let (_, missing) = t.link(&["--bp-startup-sort=function"]);
    assert!(!missing.status.success());
    let truncated = std::fs::read(&indexed).unwrap()[..63].to_vec();
    std::fs::write(&indexed, truncated).unwrap();
    let (_, bad) = t.link(&["--bp-startup-sort=function", "--irpgo-profile", indexed.to_str().unwrap()]);
    assert!(!bad.status.success());
}

#[test]
fn compression_order_groups_similar_data_and_is_deterministic() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source =
        String::from(".section .text._start,\"ax\"\n.globl _start\n_start: xor %edi,%edi\nmov $60,%eax\nsyscall\n");
    for i in 0..64 {
        source += &format!(
            ".section .rodata.chunk_{i},\"a\"\n.globl chunk_{i}\n.type chunk_{i},@object\nchunk_{i}:\n.rept 16\n.byte "
        );
        let mut state = ((i % 16) as u32 + 1) * 12345;
        let bytes: Vec<_> = (0..256)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                (state & 255).to_string()
            })
            .collect();
        source += &bytes.join(",");
        source += "\n.endr\n";
    }
    t.add_source("data.s", &source);
    let plain = t.path("plain");
    t.link_ok(&["--bp-compression-sort=none", "-o", plain.to_str().unwrap()]);
    let sorted = t.path("sorted");
    t.link_ok(&["--bp-compression-sort=data", "--threads=1", "-o", sorted.to_str().unwrap()]);
    let parallel = t.link_ok(&["--bp-compression-sort=data", "--threads=4"]);
    assert_eq!(std::fs::read(&sorted).unwrap(), std::fs::read(&parallel).unwrap());
    let by_name = t.link_ok(&["--bp-compression-sort-section=.rodata.chunk_*", "--threads=4"]);
    assert_eq!(std::fs::read(&sorted).unwrap(), std::fs::read(&by_name).unwrap());
    assert_eq!(run(&sorted).status.code(), Some(0));
    let check = python_check(
        r"
import gzip, struct, sys
def rodata(path):
    b = open(path, 'rb').read()
    off = struct.unpack_from('<Q', b, 40)[0]
    count, names = struct.unpack_from('<HH', b, 60)
    s = [struct.unpack_from('<IIQQQQIIQQ', b, off+i*64) for i in range(count)]
    n = b[s[names][4]:s[names][4]+s[names][5]]
    section = next(x for x in s if n[x[0]:].split(b'\0')[0] == b'.rodata')
    return b[section[4]:section[4]+section[5]]
a, b = map(rodata, sys.argv[1:])
assert len(a) == len(b)
assert sorted(a[i:i+4096] for i in range(0,len(a),4096)) == sorted(b[i:i+4096] for i in range(0,len(b),4096))
x,y = len(gzip.compress(a)),len(gzip.compress(b))
print('compressed rodata:', x, '->', y)
assert y < x/2, (x,y)
",
        &[&plain, &sorted],
        "rodata compression check",
    );
    eprintln!("{check}");
}

#[test]
fn changed_compression_inputs_are_reordered_on_warm_relink() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::from(".text\n.globl _start\n_start: xor %edi,%edi\nmov $60,%eax\nsyscall\n");
    for (i, byte) in [17, 34, 17, 34].iter().enumerate() {
        source += &format!(".section .rodata.part{i},\"a\"\n.globl part{i}\npart{i}: .fill 256,1,{byte}\n");
    }
    t.add_source("parts.s", &source);
    let options = ["--no-fork", "--stats", "--bp-compression-sort=data"];
    let (exe, first) = t.link(&options);
    assert_success(&first);
    let before = std::fs::read(&exe).unwrap();
    assert_verdict(&t.link(&options).1, Verdict::Null);
    let object = t.path("parts.o");
    let mut bytes = std::fs::read(&object).unwrap();
    let offset = bytes.windows(256).position(|s| s == [17; 256]).unwrap();
    bytes[offset..offset + 256].fill(34);
    std::fs::write(&object, bytes).unwrap();
    touch_future(&object);
    assert_verdict(&t.link(&options).1, Verdict::Full);
    let after = std::fs::read(&exe).unwrap();
    assert_ne!(before, after);
    assert_eq!(run(&exe).status.code(), Some(0));
    let fresh = t.path("fresh");
    t.link_ok(&["--bp-compression-sort=data", "-o", fresh.to_str().unwrap()]);
    assert_eq!(after, std::fs::read(fresh).unwrap());
    for option in ["--reverse-sections", "--shuffle-sections=1"] {
        let (image, output) = t.link(&["--bp-compression-sort=data", option]);
        assert_success(&output);
        for (index, byte) in [34, 34, 17, 34].into_iter().enumerate() {
            assert_eq!(read_at_va(&image, sym_addr(&image, &format!("part{index}")), 256), vec![byte; 256]);
        }
    }
}

#[test]
fn scripted_profiles_respect_wildcards_commands_sorts_and_link_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "scripted.s",
        r#"
.text
.globl _start
_start: call a_hot
call b_hot
xor %edi,%edi
mov $60,%eax
syscall
.section .init,"ax"
.globl init_piece
init_piece: ret
.section .work.a.cold,"ax"
.globl a_cold
a_cold: ret
.section .work.a.hot,"ax"
.p2align 4
.globl a_hot
a_hot: ret
.section .work.b.cold,"ax"
.globl b_cold
b_cold: ret
.section .work.b.hot,"ax"
.p2align 3
.globl b_hot
b_hot: ret
.section .work.sorted.b,"ax"
.globl sort_b
sort_b: ret
.section .work.sorted.a,"ax"
.globl sort_a
sort_a: ret
.section .table.a.cold,"ao",@progbits,.work.a.cold
.quad a_cold
.section .table.a.hot,"ao",@progbits,.work.a.hot
.quad a_hot
.section .table.b.cold,"ao",@progbits,.work.b.cold
.quad b_cold
.section .table.b.hot,"ao",@progbits,.work.b.hot
.quad b_hot
"#,
    );
    let profile = t.write("scripted.profile", ":ir\n:temporal_prof_traces\n1\n1\n1\nb_hot,b_cold,a_hot,a_cold,sort_b,sort_a\n\nb_hot\n0\n1\n1\nb_cold\n0\n1\n1\na_hot\n0\n1\n1\na_cold\n0\n1\n1\nsort_b\n0\n1\n1\nsort_a\n0\n1\n1\n");
    let body = r"
.optimized : {
    begin = .;
    *(.init .work.a.*)
    marker = .; BYTE(0xcc)
    FILL(0xabababab) . = ALIGN(32); boundary = .;
    *(.work.b.*)
    after_b = .; QUAD(a_hot)
    *(SORT_BY_NAME(.work.sorted.*))
    end = .;
}
.table : { table_begin = .; *(.table.*) table_end = .; }
";
    let script = t.path("order.ld");
    let report = t.path("script-order.txt");
    for insert in [false, true] {
        let text = if insert {
            format!("SECTIONS {{ {body} }} INSERT AFTER .text;")
        } else {
            format!("SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} {body} }}")
        };
        std::fs::write(&script, text).unwrap();
        let exe = t.link_ok(&[
            "--no-fork",
            "--bp-startup-sort=function",
            "--print-symbol-order",
            report.to_str().unwrap(),
            "--irpgo-profile",
            profile.to_str().unwrap(),
            "-T",
            script.to_str().unwrap(),
        ]);
        assert_eq!(run(&exe).status.code(), Some(0));
        assert_eq!(
            std::fs::read_to_string(&report).unwrap().lines().collect::<Vec<_>>(),
            ["a_hot", "a_cold", "b_hot", "b_cold", "sort_a", "sort_b"]
        );
        python_check(
            r"
import struct, subprocess, sys
p = sys.argv[1]
s = {line.split()[2]:int(line.split()[0],16) for line in subprocess.check_output(['nm','-n',p],text=True).splitlines() if len(line.split())==3}
assert s['begin'] == s['init_piece'] < s['a_hot'] < s['a_cold'] < s['marker'] < s['boundary']
assert s['boundary'] == s['b_hot'] < s['b_cold'] < s['after_b'] < s['sort_a'] < s['sort_b'] < s['end']
assert s['boundary'] % 32 == 0
b = open(p,'rb').read()
off = struct.unpack_from('<Q',b,40)[0]
n = struct.unpack_from('<H',b,60)[0]
headers = [struct.unpack_from('<IIQQQQIIQQ',b,off+i*64) for i in range(n)]
def data(addr,size):
    h = next(h for h in headers if h[3] <= addr and addr+size <= h[3]+h[5] and h[1]!=8)
    at = h[4]+addr-h[3]
    return b[at:at+size]
assert data(s['marker'],1) == b'\xcc'
assert data(s['marker']+1,s['boundary']-s['marker']-1) == b'\xab'*(s['boundary']-s['marker']-1)
assert struct.unpack('<Q',data(s['after_b'],8))[0] == s['a_hot']
assert list(struct.unpack('<4Q',data(s['table_begin'],32))) == [s[x] for x in ['a_hot','a_cold','b_hot','b_cold']]
assert s['table_end']-s['table_begin'] == 32
",
            &[&exe],
            &format!("layout check, insert={insert}"),
        );
    }
}

#[test]
fn raw_temporal_profiles_match_llvm_profdata_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "raw-target.s",
        r#"
.section .text.hot_a,"ax"
.globl hot_a
hot_a: ret
.section .text.hot_b,"ax"
.globl hot_b
hot_b: ret
.text
.globl _start
_start: call hot_a
call hot_b
xor %edi,%edi
mov $60,%eax
syscall
"#,
    );
    let src = t.write(
        "collect.c",
        r#"
__attribute__((noinline)) void hot_a(void) { __asm__ volatile("" ::: "memory"); }
__attribute__((noinline)) void hot_b(void) { __asm__ volatile("" ::: "memory"); }
int main(int argc, char **argv) {
    void (*volatile first)(void) = argc > 1 ? hot_b : hot_a;
    first();
    hot_a(); hot_b();
    return 0;
}
"#,
    );
    let collector = t.path("collector");
    let raw = t.path("input.profraw");
    let merged = t.path("input.profdata");
    let order = t.path("raw-order.txt");
    for compressed in [true, false] {
        let mut cc = Command::new("clang");
        cc.args(["-fprofile-generate", "-mllvm", "-pgo-temporal-instrumentation"]);
        if !compressed {
            cc.args(["-mllvm", "-enable-name-compression=false"]);
        }
        output_ok(cc.arg(&src).arg("-o").arg(&collector), "clang");
        for reverse in [false, true] {
            let mut collect = Command::new(&collector);
            collect.env("LLVM_PROFILE_FILE", &raw);
            if reverse {
                collect.arg("reverse");
            }
            assert!(collect.status().unwrap().success());
            for concatenated in [false, true] {
                if concatenated {
                    let mut bytes = std::fs::read(&raw).unwrap();
                    bytes.extend_from_within(..);
                    std::fs::write(&raw, bytes).unwrap();
                }
                profdata_merge(&raw, &merged);
                let mut orders = Vec::new();
                for profile in [&raw, &merged] {
                    let exe = t.link_ok(&[
                        "--no-fork",
                        "--bp-startup-sort=function",
                        "--irpgo-profile",
                        profile.to_str().unwrap(),
                        "--print-symbol-order",
                        order.to_str().unwrap(),
                    ]);
                    assert_eq!(run(&exe).status.code(), Some(0));
                    orders.push(std::fs::read_to_string(&order).unwrap());
                }
                assert_eq!(
                    orders[0], orders[1],
                    "compressed={compressed}, reverse={reverse}, concatenated={concatenated}"
                );
                let expected = if reverse { "hot_b\nhot_a\n" } else { "hot_a\nhot_b\n" };
                assert_eq!(orders[0], expected);
            }
        }
    }
}

#[test]
fn incomplete_profile_diagnostic_reaches_the_command_line() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("empty.s", ".text\n.globl _start\n_start: ret\n");
    let path = t.path("incomplete.profraw");
    for debug in [false, true] {
        // LLVM raw format 9 with a timestamp but no function records/names.
        let mut bytes = vec![0u8; 120];
        for (offset, value) in [
            (0, 0xff6c70726f667281u64),
            (8, 9 | (1 << 63) | if debug { 1 << 59 } else { 0 }),
            (40, 1),
            (104, 1),
            (112, 1),
        ] {
            bytes[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
        }
        std::fs::write(&path, bytes).unwrap();
        let (exe, output) = t.link(&["--bp-startup-sort=function", "--irpgo-profile", path.to_str().unwrap()]);
        assert!(!output.status.success());
        assert!(!exe.exists(), "an incomplete profile must not produce an unoptimized output");
        let error = String::from_utf8_lossy(&output.stderr);
        for expected in ["incomplete.profraw", "llvm-profdata merge --binary-file=", "--debug-info=", "--irpgo-profile"]
        {
            assert!(error.contains(expected), "missing {expected}: {error}");
        }
    }
}

#[test]
fn compression_section_priorities_match_input_names_before_merging() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "groups.s",
        r#"
.section .text._start,"ax"
.globl _start
_start: xor %edi,%edi
mov $60,%eax
syscall
.section .rodata.other,"a"
.globl other
other: .byte 1
.section .rodata.a,"a"
.globl item_a
item_a: .byte 2
.section .rodata.b,"a"
.globl item_b
item_b: .byte 3
.section .rodata.c,"a"
.globl item_c
item_c: .byte 4
"#,
    );
    // All four inputs end up in .rodata. The unmatched input stays after
    // the groups, even though it came first in the object.
    for flavor in ["ld.lld", "ld.bfd"] {
        for (rule, expected) in [
            ("--bp-compression-sort-section=.rodata.b=9", ["item_a", "item_b", "item_c", "other"]),
            ("--bp-compression-sort-section=.rodata.b=0x10=1", ["item_a", "item_c", "item_b", "other"]),
            ("--bp-compression-sort-section=.rodata.b=1=2", ["item_b", "item_a", "item_c", "other"]),
        ] {
            let exe = t.link_ok(&[
                "-flavor",
                flavor,
                rule,
                "--bp-compression-sort-section=.rodata.c=05",
                "--bp-compression-sort-section=.rodata.[ab]=0b10",
            ]);
            let addresses = expected.map(|name| sym_addr(&exe, name));
            assert!(addresses.is_sorted(), "{flavor} {rule} {addresses:?}");
            assert_eq!(run(&exe).status.code(), Some(0));
        }
    }
}

#[test]
fn compression_section_conflicts_and_invalid_priorities_fail_early() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("tiny.s", ".text\n.globl _start\n_start: ret\n");
    for (option, expected) in [
        ("--bp-compression-sort-section=*=+1", "layout_priority"),
        ("--bp-compression-sort-section=*==4294967296", "match_priority"),
        ("--bp-compression-sort-section=*=1=2=3", "too many"),
    ] {
        let (_, result) = t.link(&["-flavor", "ld.lld", option]);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success() && error.contains(expected), "{option}: {error}");
    }
    let (_, result) = t.link(&[
        "-flavor",
        "ld.lld",
        "--bp-compression-sort-section=.text*",
        "--no-call-graph-profile-sort",
        "--call-graph-ordering-file=missing",
    ]);
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success() && error.contains("incompatible with --call-graph-ordering-file"), "{error}");
}

#[test]
fn startup_only_patches_fixed_size_code_and_reloads_the_profile() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("fixed.s", ".section .text.a,\"ax\"\n.globl a\na: ret\n.section .text.b,\"ax\"\n.globl b\nb: ret\n.text\n.globl _start\n_start: mov $17,%edi\nmov $60,%eax\nsyscall\n");
    let trace = |order| format!(":ir\n:temporal_prof_traces\n1\n1\n1\n{order}\n\na\n0\n1\n1\n\nb\n0\n1\n1\n");
    let profile = t.write("trace", trace("b, a"));
    let options = ["--no-fork", "--stats", "--bp-startup-sort=function", "--irpgo-profile", profile.to_str().unwrap()];
    let exe = t.link_ok(&options);
    assert!(sym_addr(&exe, "b") < sym_addr(&exe, "a"));
    assert_verdict(&t.link(&options).1, Verdict::Null);
    let object = t.path("fixed.o");
    let mut bytes = std::fs::read(&object).unwrap();
    let offset = bytes.windows(5).position(|s| s == [0xbf, 17, 0, 0, 0]).unwrap();
    bytes[offset + 1] = 42;
    std::fs::write(&object, bytes).unwrap();
    touch_future(&object);
    assert_verdict(&t.link(&options).1, Verdict::Patch);
    assert_eq!(run(&exe).status.code(), Some(42));
    let fresh = t.path("fresh");
    t.link_ok(&[options[2], options[3], options[4], "-o", fresh.to_str().unwrap()]);
    assert_eq!(std::fs::read(&exe).unwrap(), std::fs::read(fresh).unwrap());
    std::fs::write(&profile, trace("a, b")).unwrap();
    touch_future(&profile);
    assert_verdict(&t.link(&options).1, Verdict::Full);
    assert!(sym_addr(&exe, "a") < sym_addr(&exe, "b"));
}

#[test]
fn data_compression_can_patch_code_without_repartitioning() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("edit.s", ".text\n.globl _start\n_start: mov $17,%edi\nmov $60,%eax\nsyscall\n.section .rodata.sample,\"a\"\n.globl datum\ndatum: .long 100\n");
    for option in ["--bp-compression-sort=data", "--bp-compression-sort-section=.rodata.*"] {
        let opts = ["--no-fork", "--stats", option];
        let exe = t.link_ok(&opts);
        let object = t.path("edit.o");
        let mut bytes = std::fs::read(&object).unwrap();
        let offset = bytes.windows(5).position(|s| s == [0xbf, 17, 0, 0, 0] || s == [0xbf, 42, 0, 0, 0]).unwrap();
        bytes[offset + 1] ^= 17 ^ 42;
        let status = i32::from(bytes[offset + 1]);
        std::fs::write(&object, bytes).unwrap();
        touch_future(&object);
        assert_verdict(&t.link(&opts).1, Verdict::Patch);
        assert_eq!(run(&exe).status.code(), Some(status));
    }
}
