// Direct comparisons with production entry points, including names that
// cannot be represented in a text manifest and unrepresentable slot sizes.
use bald_elf_types::Arch;
use bald_script_sort_kind::SortKind;
use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let names: &[&[u8]] = &[
        b".text",
        b".text.",
        b".textual",
        b".text.\xff",
        b".init",
        b".fini",
        b".plt",
        b".iplt",
        b".data.rel.ro.zz",
        b".data.zz",
        b".rodata.1",
        b".lrodata",
        b".ldata",
        b".gnu.linkonce.tb.a",
        b".gnu.linkonce.d.rel.ro.local",
        b".gnu.linkonce.armexidx.x",
        b".gnu.linkonce.s.foo",
        b".tbss",
        b".tcommon",
        b"LARGE_COMMON",
        b".note.gnu",
        b".ARM.exidxfar",
        b".ARM.extab",
        b".hash",
        b".gnu.hash",
        b".dynsym",
        b".gnu.version_r",
        b".relr.auth.dyn",
        b".init_array.42",
        b".fini_array",
        b".preinit_array.3",
        b".debug_line",
        b".got.plt",
        b".gcc_except_table.X",
        b".sbss",
        b".bss.rel.ro",
        b".debug_frame",
        b".ctors",
    ];
    for &name in names {
        let mapped = bald_layout_default_names::output_name(name);
        for &flags in &[0, 2, 3, 6, 7, 1027, 0x10000002, 0x10000003] {
            for &kind in &[1, 8] {
                let rank = bald_layout_script_order::rank::section_rank(name, flags, kind);
                write!(out, "0 {flags} {kind} {rank} {}", name.len())?;
                for b in name.iter().chain(mapped) {
                    write!(out, " {b}")?;
                }
                writeln!(out)?;
            }
        }
    }
    for i in 0..64 {
        let n = 1_u64 << i;
        for size in [n - 1, n, n + 1, n.saturating_sub(32), n.saturating_sub(31)] {
            writeln!(out, "1 {size} {}", bald_incremental_slots::incremental_slot_of(size))?;
        }
    }
    for (i, &a) in names.iter().enumerate() {
        let b = names[(i * 3 + 4) % names.len()];
        let x = 1 << (i % 4);
        let y = 1 << ((i + 2) % 6);
        for (k, kind) in [
            SortKind::None,
            SortKind::ByName,
            SortKind::ByAlignment,
            SortKind::ByAlignmentThenName,
            SortKind::ByNameThenAlignment,
            SortKind::ByNameReverse,
        ]
        .into_iter()
        .enumerate()
        {
            let le = !bald_layout_script_input_order::compare_sections(kind, (a, x), (b, y)).is_gt();
            write!(out, "2 {k} {} {x} {y} {}", u8::from(le), a.len())?;
            for byte in a.iter().chain(b) {
                write!(out, " {byte}")?;
            }
            writeln!(out)?;
        }
    }
    for lld in [false, true] {
        for len in 0..64 {
            let mut code = vec![0; len];
            bald_elf_code_fill::code_fill_for(Arch::X86_64, lld, &mut code, 1);
            write!(out, "3 {} {len}", u8::from(lld))?;
            for b in code {
                write!(out, " {b}")?;
            }
            writeln!(out)?;
        }
    }
    out.flush()
}
