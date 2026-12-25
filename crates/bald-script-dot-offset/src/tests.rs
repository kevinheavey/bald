//! Expectations checked against GNU ld 2.42: `b` follows `. = e;` in
//! `.test 0x3000 : { *(.t1) . = e; *(.t2) }`, at 0x3000 + e for an offset.
//! Location symbols (`outside`, `rel_sym`, `x_align`) are the exception:
//! GNU ld reads them as numbers there (PR 32867); Bald, like ld.lld 18,
//! reads them as addresses, which here moves `.` backwards, an error.
use super::{eval_assignment, is_offset};
use bald_script_env::{BaseEnv, SectionRef};
use bald_script_sections::{Command, SecCommand, Sections};

struct Env {
    sane: bool,
}

impl BaseEnv for Env {
    fn lld(&self) -> bool {
        true
    }
    fn dot(&self) -> u64 {
        0x3001
    }
    fn symbol(&self, name: &[u8]) -> Option<u64> {
        Some(if name == b"abs_sym" { 0x500 } else { 0x1000 })
    }
    /// Object symbols: `a_start` and `a_end` in `.a`, `absobj` absolute.
    fn symbol_section(&self, name: &[u8]) -> Option<SectionRef> {
        matches!(name, b"a_start" | b"a_end").then(|| ".a".into())
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        None
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn max_page_size(&self) -> u64 {
        0x1000
    }
    fn common_page_size(&self) -> u64 {
        0x1000
    }
    fn sane_expr(&self) -> bool {
        self.sane
    }
}

fn script(dot: &str) -> Sections {
    let source = format!(
        "abs_sym = 0x500;\nSECTIONS {{\n .a 0x1000 : {{ *(.a) a_dot = .; in_num = 0x10; in_abs = ABSOLUTE(.);\n \
         in_sym = a_start + 4; in_diff = a_end - a_start; }}\n outside = .;\n rel_sym = ADDR(.a) + 4;\n \
         x_sum = a_start + 4;\n x_bare = a_start;\n x_addr = ADDR(.a);\n x_align = ALIGN(0x100);\n \
         .test 0x3000 : {{ *(.t1) . = {dot}; *(.t2) }}\n}}\n"
    );
    bald_script_parse::parse(&source).unwrap().sections.unwrap()
}

fn offset(dot: &str, sane: bool) -> bool {
    let script = script(dot);
    let expr = script
        .commands()
        .iter()
        .find_map(|command| match command {
            Command::Output(os) if os.name == ".test" => {
                os.body.iter().filter_map(SecCommand::assign).find(|a| a.is_dot()).map(|a| a.expr.clone())
            }
            Command::Output(_) | Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => None,
        })
        .unwrap();
    is_offset(&expr, &Env { sane }, &script, &".test".into())
}

#[test]
fn numbers_are_offsets() {
    for dot in [
        "16",
        "0x1010",
        "abs_sym",
        "abs_sym + 0x10",
        "absobj",
        // A number less a location symbol is a length (GNU ld PR 32867).
        "0x4000 - outside",
        "abs_sym - outside",
        "a_end - a_start",
        "a_dot - a_start",
        "ADDR(.a) - ADDR(.a) + 0x20",
        ". - ADDR(.test) + 0x10",
        "SIZEOF(.a)",
        "SIZEOF(.a) + ALIGNOF(.a)",
        "MAX(16, 32)",
        "abs_sym > 4 ? 0x20 : 0x30",
        "abs_sym > 4 ? 0x20 : a_dot",
        "-(-0x20)",
        "DEFINED(abs_sym) * 0x30",
        "abs_sym == 0x500",
        "x_sum",
        "in_abs",
        "2 * abs_sym - abs_sym",
    ] {
        assert!(offset(dot, false), "`. = {dot}` is an offset");
    }
}

#[test]
fn addresses_stay_addresses() {
    for dot in [
        "ABSOLUTE(0x3100)",
        "ABSOLUTE(abs_sym)",
        "ABSOLUTE(.) + 0x10",
        "a_dot",
        "a_dot + 0x2000",
        "ADDR(.a) + 0x2100",
        "LOADADDR(.a) + 0x2100",
        ". + 0x10",
        "ALIGN(0x100)",
        "ALIGN(., 0x100)",
        "MAX(., 0x3100)",
        "abs_sym < 4 ? 0x20 : a_dot",
        "a_end - outside",
        "x_bare",
        "x_addr",
        "in_num",
        "in_sym",
        "in_sym + 0x2000",
        "in_diff",
        // Lengths added to an address, which GNU ld inflates by another one.
        ". + (outside - ADDR(.a))",
        "(a_end - outside) + .",
        ". + (outside - ADDR(.a)) * 2 + 4",
        ". + MAX(outside - ADDR(.a), 4)",
        ". - (0 - (outside - a_start))",
        ". + (rel_sym - ADDR(.a))",
        ". + in_diff",
        "ADDR(.test) + in_diff",
        // LLD refuses one alone: it lies behind `.`.
        "outside - ADDR(.a)",
        "outside - ADDR(.a) + 4",
        "SEGMENT_START(\"text-segment\", 0x20)",
        // Location symbols (GNU ld PR 32867).
        "outside",
        "outside + 0x10",
        "rel_sym",
        "rel_sym + 0x2000",
        "x_align",
    ] {
        assert!(!offset(dot, false), "`. = {dot}` is an address");
    }
}

/// `LD_FEATURE("SANE_EXPR")` keeps numbers outside sections numbers, so a
/// symbol plus a number there stays in the symbol's section. `outside`, a
/// location symbol, is an address (GNU ld PR 32867).
#[test]
fn sane_expressions_keep_sections_outside() {
    assert!(!offset("x_sum", true));
    assert!(!offset("rel_sym", true));
    assert!(!offset("outside", true));
    assert!(offset("abs_sym", true));
}

/// ld.lld's own name reads a number as ld.lld does wherever ld.lld accepts
/// it, from `.` on, and as GNU ld's offset where ld.lld fails. Other names
/// with LLD semantics always read an offset.
#[test]
fn lld_reads_a_number_behind_dot_as_an_offset() {
    struct Placed;
    impl BaseEnv for Placed {
        fn lld(&self) -> bool {
            true
        }
        fn dot(&self) -> u64 {
            0x3010
        }
        fn symbol(&self, _: &[u8]) -> Option<u64> {
            None
        }
        fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
            Some((0x3000, 0x10))
        }
        fn headers_size(&self) -> u64 {
            0
        }
        fn max_page_size(&self) -> u64 {
            0x1000
        }
        fn common_page_size(&self) -> u64 {
            0x1000
        }
    }
    for (number, own_name) in [(0x20, 0x3020), (0x300f, 0x600f), (0x3010, 0x3010), (0x3011, 0x3011)] {
        for (dot_addresses, want) in [(true, own_name), (false, 0x3000 + number)] {
            let mut script = Sections::default();
            script.dot_addresses = dot_addresses;
            let expr = bald_script_expr::Expr::Num(number);
            let value = eval_assignment(&expr, &Placed, Some(&".test".into()), true, &script).unwrap().0;
            assert_eq!(value, want, "`. = {number:#x}`, {dot_addresses}");
        }
    }
}
