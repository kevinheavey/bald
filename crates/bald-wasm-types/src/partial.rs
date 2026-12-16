use crate as bald_wasm_types;
use crate::table_type::{INDIRECT, TableType};
type Result<T> = std::result::Result<T, ()>;
// This fixture contains only the abstract funcref type. No concrete type
// index can be remapped and both type maps must remain empty.
mod bald_wasm_value_types {
    pub(super) fn remap_value(ty: u32, map: &[u32]) -> super::Result<u32> {
        assert!(ty == 0x70 && map.is_empty());
        Ok(ty)
    }
}
use bald_wasm_binary::Ref;
use bald_wasm_instructions::{Kind, Operand};

mod examples {
    pub(super) fn table(minimum: u64) -> super::TableType {
        super::TableType { minimum, maximum: None, wide: false, element: 0x70 }
    }
}

// Only the ABI symbol and one explicit table can index the checked map.
const MAP_SLOTS: usize = 2;
include!("../../bald-wasm-tables/src/tables/storage.rs");
macro_rules! vec {
    () => {
        Vec { rows: [const { None }; 3], used: 0 }
    };
}
#[derive(Clone)]
pub(super) struct Import<'a> {
    name: &'a str,
    module: &'a str,
    ty: u32,
}
struct Symbol<'a> {
    name: &'a str,
    kind: u8,
    flags: u32,
    index: u32,
}
impl Symbol<'_> {
    fn undefined(&self) -> bool {
        self.flags & 0x10 != 0
    }
}
pub(super) mod bald_wasm_import_names {
    pub(in super::super) struct ImportNames<'a>(std::marker::PhantomData<&'a str>);
    impl<'a> ImportNames<'a> {
        pub(super) fn get(&self, _: &str) -> Option<&(u8, u8, &'a str, Option<&'a str>, u8)> {
            unreachable!("no renamed imports")
        }
    }
}
// Feed the actual pinning predicate decoded operands. The instruction
// decoder and the symbol section codec are outside this proof.
mod bald_wasm_instructions {

    #[derive(Clone, Copy, PartialEq)]
    pub(super) enum Kind {
        Type,
        TableUse,
    }
    #[derive(Clone, Copy)]
    pub(super) struct Operand {
        pub(super) kind: Kind,
        pub(super) index: u32,
        pub(super) start: usize,
        pub(super) end: usize,
    }

    pub(super) fn scan_table_uses(
        operands: &[Operand],
        mut emit: impl FnMut(Operand) -> super::Result<()>,
    ) -> super::Result<()> {
        for &operand in operands {
            emit(operand)?;
        }
        Ok(())
    }
}
struct Reloc {
    kind: u8,
}
struct Chunk<'a> {
    discarded: bool,
    bytes: &'a [Operand],
    relocs: &'a [Reloc],
}
pub(super) struct Object<'a> {
    tables: &'a [Import<'a>],
    symbols: &'a [Symbol<'a>],
    table_types: &'a [TableType],
    code: &'a [Chunk<'a>],
}
impl Object<'_> {
    fn relocs<'a>(&self, chunk: &Chunk<'a>) -> &'a [Reloc] {
        chunk.relocs
    }
}
include!("../../bald-wasm-tables/src/keeps.rs");
include!("../../bald-wasm-tables/src/pins.rs");
include!("../../bald-wasm-tables/src/layout.rs");

mod bald_wasm_tables {
    pub(super) mod tables {
        pub(in super::super) use super::super::keeps_indirect;
    }
}

// Only the ABI symbol has an entry in the partial plan's canonical
// map. The second object contributes no table symbol.
struct Canonical(Ref);
impl Canonical {
    fn get(&self, name: &str) -> Option<&Ref> {
        (name == INDIRECT).then_some(&self.0)
    }
}
struct Resolution {
    canonical: Canonical,
}
struct Extra(u32);
impl Extra {
    fn entry(&mut self, r: Ref) -> &mut Self {
        assert!(r == (0, 0));
        self
    }
    fn or_default(&mut self) -> &mut u32 {
        &mut self.0
    }
}

// At most two objects, symbols, chunks, operands or map slots per loop.
// The runner gives memcmp its own bound for the 25-byte ABI name.
#[kani::proof]
#[kani::unwind(3)]
fn partial_table_marker_preserves_unrelocated_calls_at_zero() {
    let legacy: bool = kani::any();
    let discarded: bool = kani::any();
    let already_marked: bool = kani::any();
    let short: bool = legacy && kani::any();
    let other: u32 = kani::any::<u32>() & 0x60;
    let flags = 0x10 | other | if already_marked { 0x80 } else { 0 };
    let abi = Symbol { name: INDIRECT, kind: 5, flags, index: 0 };
    let explicit = Symbol { name: "a", kind: 5, flags: 0, index: 1 };
    let imports = [Import { name: INDIRECT, module: "env", ty: 0 }];
    let types = [examples::table(0), examples::table(1)];
    let objects = [
        Object { tables: &imports[..1], symbols: std::slice::from_ref(&abi), table_types: &types[..1], code: &[] },
        Object {
            tables: &imports[..usize::from(legacy)],
            symbols: &[],
            table_types: &types[..usize::from(legacy)],
            code: &[],
        },
    ];
    let live = [(0, &objects[0]), (1, &objects[1])];
    let resolution = Resolution { canonical: Canonical((0, 0)) };
    let need_table = true;
    let mut extra_flags = Extra(flags & 0xe0);
    include!("../../bald-wasm-partial-plan/src/implicit.rs");

    // No forced undefined option. Carry the ordinary emitted flags
    // into the final object's decoded symbol.
    let mut symbols = [abi, explicit];
    symbols[0].flags |= extra_flags.0;
    let operands = [
        Operand { kind: Kind::Type, start: 2, end: 7, index: kani::any() },
        Operand { kind: Kind::TableUse, start: 7, end: if short { 8 } else { 12 }, index: 0 },
    ];
    // A prior discarded call or a live relocated call cannot settle the
    // decision for the rest of the function bodies.
    let prefix: bool = kani::any();
    let skipped: bool = kani::any();
    let mut first = operands;
    first[1].end = 12;
    let code = [
        Chunk { discarded: skipped, bytes: &first, relocs: &[Reloc { kind: 6 }] },
        Chunk { discarded, bytes: &operands, relocs: &[Reloc { kind: 6 }] },
    ];
    let code = &code[usize::from(!prefix)..];
    let partial = Object { tables: &imports[..1], symbols: &symbols, table_types: &types, code };
    let refs = [(0, 0), (0, 1)];
    let Ok(layout) = Tables::layout(&[partial], &refs, &[vec![]], None, Some((false, examples::table(0)))) else {
        panic!("valid table layout rejected")
    };
    let pin = short && !discarded;
    let expected = u32::from(!pin);
    assert!(layout.indirect == Some(expected));
    assert!(imports[0].ty == 0);
    assert!(layout.imports.is_empty() && layout.definitions.len() == 2);
    assert!(layout.values.get(&refs[0]) == Some(&expected));
    assert!(layout.values.get(&refs[1]) == Some(&(1 - expected)));
    assert!(layout.definitions[expected as usize].minimum == 0);
    assert!(layout.definitions[(1 - expected) as usize].minimum == 1);
    assert!(symbols[0].flags == (flags | if legacy { 0x80 } else { 0 }));
    kani::cover!(pin && prefix && !skipped, "implicit call after a relocated call");
    kani::cover!(pin && prefix && skipped, "implicit call after a discarded chunk");
    kani::cover!(pin && !already_marked, "legacy call needs a new marker");
    kani::cover!(pin && already_marked, "prior no-strip flag preserved");
    kani::cover!(short && discarded, "discarded call cannot pin");
    kani::cover!(!legacy && already_marked, "marked relocated call does not pin");
    kani::cover!(!legacy && !already_marked, "no marker on purely modern inputs");
}
