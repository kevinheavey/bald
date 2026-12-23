//! 32-bit ARM's `.ARM.exidx` when code order and code folding change it.

use bald_test_support_base::cross::Cross;

fn setup() -> Option<Cross> {
    Cross::glibc::<false>(
        "arm-linux-gnueabihf-",
        &["qemu-arm-static", "qemu-arm"],
        "/usr/arm-linux-gnueabihf",
        "skipping: no arm-linux-gnueabihf toolchain, sysroot or qemu-arm",
    )
}

/// `code` in `section`, saving `registers`; `more` follows, before `.fnend`.
fn functions(unwind: &str) -> Vec<u64> {
    (unwind.lines())
        .filter_map(|line| u64::from_str_radix(line.strip_prefix("0x")?.split([':', ' ']).next()?, 16).ok())
        .collect()
}

fn function(name: &str, section: &str, registers: &str, more: &str) -> String {
    format!(
        "\t.section {section}\n\t.globl {name}\n\t.type {name}, %function\n{name}:\n\t.fnstart\n\
         \t.save {{{registers}}}\n\tpush {{r4, lr}}\n\tpop {{r4, pc}}\n{more}\t.fnend\n"
    )
}

const START: &str = "\t.syntax unified\n\t.arm\n\t.globl _start, __aeabi_unwind_cpp_pr0, personality\n\
     \t.text\n_start:\n__aeabi_unwind_cpp_pr0:\npersonality:\n\tbx lr\n";

/// `.init` and `.text` unwind alike, with undescribed code between them. The
/// table was sized as if `.text` came first, one entry short, and the link
/// failed with an internal error (".ARM.exidx outgrew its reservation").
#[test]
fn a_function_in_init_leaves_room_for_undescribed_code_after_it() {
    let Some(t) = setup() else { return };
    let init = function("early", ".init,\"ax\",%progbits", "r4, lr", "");
    let text = function("late", ".text", "r4, lr", "");
    t.write("o.s", &format!("{START}{init}{text}"));
    t.tool("as", &["o.s", "-o", "o.o"]);
    for flags in [&[][..], &["--no-merge-exidx-entries"], &["--section-start=.init=0x80000"]] {
        t.bald_ok(&[&["--no-fork", "-o", "image", "o.o"][..], flags].concat());
        let table = t.readelf(&["-u"], "image");
        let described = |name: &str, unwind: &str| {
            let line = table.lines().find(|line| line.starts_with("0x") && line.contains(&format!("<{name}>")));
            assert!(line.is_some_and(|line| line.contains(unwind)), "{flags:?}: {name}: {table}");
        };
        described("early", "0x80a8b0b0");
        described("late", "0x80a8b0b0");
        let start = t.symbol("image", "_start").unwrap();
        assert!(table.lines().any(|line| line.starts_with(&format!("{start:#x} ")) && line.contains("cantunwind")));
    }
}

/// Folding compared the code and `.eh_frame`, never `.ARM.exidx`: functions
/// with equal code that restore other registers, or catch other types, became
/// one, and an exception through the folded one unwound with the wrong table.
#[test]
fn folding_keeps_functions_that_unwind_differently_apart() {
    let Some(t) = setup() else { return };
    let table = |word| format!("\t.personality personality\n\t.handlerdata\n\t.word {word}\n");
    let functions = [
        ("same1", "r4, lr", String::new()),
        ("same2", "r4, lr", String::new()),
        ("registers", "r4, r5, r6, lr", String::new()),
        ("handler1", "r4, lr", table(1)),
        ("handler2", "r4, lr", table(2)),
    ];
    let mut source = format!("{START}\t.word same1, same2, registers, handler1, handler2, bare\n");
    for (name, registers, more) in &functions {
        let section = format!(".text.{name},\"ax\",%progbits");
        let more = if more.is_empty() { String::new() } else { format!("{more}\t.section {section}\n") };
        source += &function(name, &section, registers, &more);
    }
    source += "\t.section .text.bare,\"ax\",%progbits\n\t.globl bare\n\t.type bare, %function\n\
               bare:\n\tpush {r4, lr}\n\tpop {r4, pc}\n";
    t.write("o.s", &source);
    t.tool("as", &["o.s", "-o", "o.o"]);
    t.bald_ok(&["--no-fork", "--icf=all", "-o", "image", "o.o"]);
    let address = |name| t.symbol("image", name).unwrap();
    assert_eq!(address("same1"), address("same2"));
    let mut apart = ["same1", "registers", "handler1", "handler2", "bare"].map(address).to_vec();
    apart.sort_unstable();
    apart.dedup();
    assert_eq!(apart.len(), 5, "{}", t.readelf(&["-s", "-u"], "image"));
}

/// Code without unwind information, more than 1 GiB from the table (tightly
/// coupled memory at 0, external memory at 0x80000000 and flash between), got
/// a CANTUNWIND entry its PREL31 field cannot hold, and the link failed. GNU
/// ld ends the described code before it instead.
#[test]
fn undescribed_code_beyond_the_reach_of_the_table_needs_no_entry() {
    let Some(t) = setup() else { return };
    let flash = function("flash", ".flash,\"ax\",%progbits", "r4, lr", "");
    let bare = |name| format!("\t.section .{name},\"ax\",%progbits\n{name}:\n\tbx lr\n");
    t.write("o.s", &format!("{START}{flash}{}{}", bare("itcm"), bare("sdram")));
    t.tool("as", &["o.s", "-o", "o.o"]);
    t.write(
        "o.ld",
        "SECTIONS { .itcm 0x400 : { *(.itcm) } .text 0x50000000 : { *(.text) }\n\
         .ARM.exidx : { *(.ARM.exidx*) } .flash : { *(.flash) } .sdram 0x98000000 : { *(.sdram) } }\n",
    );
    for flag in ["--merge-exidx-entries", "--no-merge-exidx-entries"] {
        t.bald_ok(&["--no-fork", "-T", "o.ld", flag, "-o", "image", "o.o"]);
        let table = t.readelf(&["-u"], "image");
        let entries: Vec<_> = table.lines().filter(|line| line.starts_with("0x")).collect();
        let last = entries.last().unwrap();
        assert!(last.contains("<flash+0x8>") && last.contains("cantunwind"), "{table}");
        assert!(entries[entries.len() - 2].contains("<flash>: 0x80a8b0b0"), "{table}");
    }
}

/// The same for code exactly 1 GiB below the table: the first row reaches the
/// described function there, but later rows do not reach the short
/// undescribed code after it.
#[test]
fn undescribed_code_at_the_edge_of_the_reach_of_the_table_links() {
    let Some(t) = setup() else { return };
    let low = function("low", ".low,\"ax\",%progbits", "r4, lr", "");
    let near = function("near", ".text", "r4, r5, lr", "");
    let bare: String = (0..3).map(|i| format!("\t.section .bare{i},\"ax\",%progbits\n\tbx lr\n")).collect();
    t.write("o.s", &format!("{START}{low}{near}{bare}"));
    t.tool("as", &["o.s", "-o", "o.o"]);
    for table in [0x5000_0000_u32, 0x5000_0004, 0x5000_0008] {
        t.write(
            "o.ld",
            &format!(
                "SECTIONS {{ .low 0x10000008 : {{ *(.low) *(.bare*) }}\n\
                 .ARM.exidx {table:#x} : {{ *(.ARM.exidx*) }} .text 0x50001000 : {{ *(.text) }} }}\n"
            ),
        );
        t.bald_ok(&["--no-fork", "-T", "o.ld", "--no-merge-exidx-entries", "-o", "image", "o.o"]);
        let functions = functions(&t.readelf(&["-u"], "image"));
        assert!(functions.is_sorted(), "{functions:x?}");
        let near = functions.iter().position(|&f| f == 0x5000_1004).expect("near");
        assert!(functions[0] == 0x1000_0008 && functions[1..near].iter().all(|&f| f < 0x1000_0040), "{functions:x?}");
    }
}

/// A later row reaches a described function the table's first row does not,
/// and the terminating entry still follows that function. Undescribed code
/// before it does not take the description of the function below.
#[test]
fn the_terminating_entry_follows_code_only_a_later_row_reaches() {
    let Some(t) = setup() else { return };
    let near = function("near", ".text", "r4, r5, lr", "");
    let far = function("far", ".far,\"ax\",%progbits", "r4, lr", "");
    let gap = "\t.section .gap,\"ax\",%progbits\n\tnop\n\tbx lr\n";
    let past = "\t.section .past,\"ax\",%progbits\n\tbx lr\n";
    t.write("o.s", &format!("{START}{near}{far}{gap}{past}"));
    t.tool("as", &["o.s", "-o", "o.o"]);
    t.write(
        "o.ld",
        "SECTIONS { .text 0x50001000 : { *(.text) } .far 0x60000000 : { *(.gap) *(.far) } .past 0x70000000 : { *(.past) }\n\
         .ARM.exidx 0x20000000 : { *(.ARM.exidx*) } }\n",
    );
    t.bald_ok(&["--no-fork", "-T", "o.ld", "-o", "image", "o.o"]);
    let unwind = t.readelf(&["-u"], "image");
    let rows: Vec<_> = (unwind.lines())
        .filter_map(|line| line.strip_prefix("0x")?.split_once(' '))
        .filter_map(|(address, rest)| Some((u64::from_str_radix(address.trim_end_matches(':'), 16).ok()?, rest)))
        .collect();
    assert!(rows.is_sorted_by_key(|row| row.0), "{unwind}");
    assert!(rows.last().is_some_and(|row| row.0 == 0x6000_0010 && row.1.contains("cantunwind")), "{unwind}");
    let gap = rows.iter().rfind(|row| row.0 <= 0x6000_0000);
    assert!(gap.is_some_and(|row| row.0 > 0x5000_1000 && row.1.contains("cantunwind")), "{unwind}");
}
