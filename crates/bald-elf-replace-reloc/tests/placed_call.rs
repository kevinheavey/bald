#![cfg(kani)]
use bald_elf_replace_elf::{Rela, Symbol};
use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_replace_spans::cursor::Cursor;
use bald_elf_types::{R_X86_64_64, R_X86_64_PC32, STB_GLOBAL, STB_WEAK};
use bald_input_types::InputSymbolId;
use bald_resolve_binding::{DefinitionPolicy, select};
use bald_resolve_types::Global;

// Wire fixtures are independent of the linker's encoders. The second
// provider has a different string table, so equal name offsets can name
// different symbols in different files.
const NAMES: [&[u8]; 3] = [b"\0a\0b\0", b"\0a\0b\0", b"\0b\0a\0"];

fn row(name: u8, binding: u8, section: u8, offset: u8) -> [u8; 24] {
    let mut bytes = [0; 24];
    bytes[0] = name;
    bytes[4] = binding << 4;
    bytes[6] = section;
    bytes[8] = offset;
    bytes
}

fn relocation(index: u8, kind: u8, offset: u8, addend: i64) -> [u8; 24] {
    let mut bytes = [0; 24];
    bytes[0] = offset;
    bytes[8] = kind;
    bytes[12] = index;
    bytes[16..].copy_from_slice(&addend.to_le_bytes());
    bytes
}

#[allow(dead_code, reason = "named only by kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("successful link built a diagnostic")
}

#[allow(dead_code, reason = "named only by kani::stub")]
fn unexpected_full(_: &Cursor, _: u64, _: u64) -> String {
    panic!("the three contributions must fit in 64 bytes")
}

#[kani::proof]
#[kani::stub(Cursor::full, unexpected_full)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(5)]
fn bind_place_and_relocate_two_names() {
    // The base is 8-byte aligned, with 64 bytes available for all three inputs.
    let base = kani::any::<u64>() & !7;
    kani::assume(base <= u64::MAX - 64);
    let sizes = [16u8, (kani::any::<u8>() & 15) + 1, (kani::any::<u8>() & 15) + 1];
    let narrow_align = |bits: u8| 1u8 << (bits & 3);
    let aligns = [1u8, narrow_align(kani::any()), narrow_align(kani::any())];
    let offsets: [u8; 2] = kani::any();
    kani::assume(offsets[0] < sizes[1] && offsets[1] < sizes[2]);
    let orders = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [2, 0, 1], [1, 2, 0], [2, 1, 0]];
    let order = orders[kani::any_where(|i: &usize| *i < 6)];
    let mut area = Cursor::new(base, 0, 64).unwrap();
    let mut placed = [0; 3];
    let mut expected = [0u8; 3];
    let mut end = 0u8;
    for file in order {
        let align = aligns[file];
        expected[file] = end.div_ceil(align) * align;
        end = expected[file] + sizes[file];
        placed[file] = area.take(u64::from(sizes[file]), u64::from(align)).ok().unwrap();
        assert_eq!(placed[file], base + u64::from(expected[file]));
    }
    assert_eq!(area.next(), base + u64::from(end));

    // Each provider defines both names. The selected definition has a
    // different symbol-table index in each file.
    let left_strong: bool = kani::any();
    let binding = |strong| if strong { STB_GLOBAL } else { STB_WEAK };
    let providers = [
        [row(3, binding(!left_strong), 1, 0), row(1, binding(left_strong), 1, offsets[0])],
        [row(3, binding(!left_strong), 1, offsets[1]), row(1, binding(left_strong), 1, 0)],
    ];
    let mut globals = [Global::undefined(b"a"), Global::undefined(b"b")];
    let group = |file: usize, name: u32| match &NAMES[file][name as usize..name as usize + 2] {
        b"a\0" => 0,
        b"b\0" => 1,
        _ => unreachable!(),
    };
    for (provider, rows) in providers.iter().enumerate() {
        for (index, bytes) in rows.iter().enumerate() {
            let symbol = Symbol::read(bytes, 0).unwrap();
            assert!(symbol.in_section());
            let source = InputSymbolId::from_usize_unchecked(provider + 1, index + 1);
            let policy = DefinitionPolicy { lld_duplicates: false, allow_multiple_def: false };
            assert!(
                select(
                    &mut globals[group(provider + 1, symbol.name)],
                    source,
                    symbol.binding(),
                    policy,
                    false,
                    |_| false,
                    |_| {}
                )
                .is_none()
            );
        }
    }

    let flip: bool = kani::any();
    let caller = if flip {
        [row(3, STB_GLOBAL, 0, 0), row(1, STB_GLOBAL, 0, 0)]
    } else {
        [row(1, STB_GLOBAL, 0, 0), row(3, STB_GLOBAL, 0, 0)]
    };
    let callee = if flip { 2 } else { 1 };
    let addend: i64 = kani::any();
    let mut original: [u8; 16] = kani::any();
    original[0] = 0xe8;
    let mut bytes = original;
    let context = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
    let mut write = |input: [u8; 24], kind: u32| {
        let rela = Rela::read(&input, 0).unwrap();
        assert_eq!(rela.kind, kind);
        let reference = Symbol::read(&caller[rela.sym as usize - 1], 0).unwrap();
        let origin = globals[group(0, reference.name)].def.section().unwrap();
        let file = origin.file.index();
        let symbol = Symbol::read(&providers[file - 1][origin.sym.index() - 1], 0).unwrap();
        let target = Target { address: placed[file] + symbol.value, ..Default::default() };
        assert!(matches!(
            apply(&mut bytes, placed[0], true, (kind, rela.offset, rela.addend), &target, &context),
            Ok(None)
        ));
    };
    write(relocation(callee, 2, 1, -4), R_X86_64_PC32);
    write(relocation(3 - callee, 1, 8, addend), R_X86_64_64);
    let winner = if left_strong { 1 } else { 2 };
    let destination = i32::from(expected[winner]) + i32::from(offsets[winner - 1]);
    let displacement = destination - i32::from(expected[0]) - 5;
    let pointer = (i128::from(base) + i128::from(expected[3 - winner]) + i128::from(addend)) as u64;
    let mut oracle = original;
    oracle[1..5].copy_from_slice(&displacement.to_le_bytes());
    oracle[8..16].copy_from_slice(&pointer.to_le_bytes());
    let byte = kani::any_where(|i: &usize| *i < 16);
    assert_eq!(bytes[byte], oracle[byte]);
    kani::cover!(left_strong && flip && displacement < 0, "backward call through permuted caller slots");
    kani::cover!(!left_strong && !flip && displacement > 0, "forward call through displaced weak definition");
}
