use super::{Bindings, Symbol};
use bald_elf_replace_elf::Rela;
use bald_elf_replace_plan::Pinned;
use bald_elf_replace_reloc::{Context, apply};
use bald_elf_types::{R_X86_64_64, STB_LOCAL, STB_WEAK};
struct Table<T>(Option<T>);
impl<T> super::Names<T> for Table<T> {
    fn named(&self, name: &[u8]) -> Option<&T> {
        if name == b"x" { self.0.as_ref() } else { None }
    }
}

/// An object has a local reference and a weak external reference. The
/// latter can bind to a newly placed definition, an unchanged image
/// definition, or zero. A relocation selects either symbol by its ELF index.
#[kani::proof]
#[kani::unwind(16)]
fn symbol_bindings_reach_the_serialized_pointer() {
    let (new_address, old_address, section, offset, addend): (u64, u64, u64, u16, i64) = kani::any();
    kani::assume(section <= u64::MAX - u64::from(offset));
    let (changed, in_image, external): (bool, bool, bool) = kani::any();
    let pins = Table(changed.then_some(Pinned {
        address: new_address,
        size: 1,
        function: false,
        weak: false,
        visibility: Some(0),
        shared: false,
        room: 1,
    }));
    let globals = Table(in_image.then_some(Symbol { value: old_address, shndx: 1, info: 0x11, ..Symbol::default() }));
    struct NoImports;
    impl super::slots::ImportNames for NoImports {
        fn get(&self, _: &[u8]) -> Option<super::slots::LinkedImport<'_>> {
            None
        }
        fn preemptible(&self, _: &[u8]) -> Option<super::slots::LinkedImport<'_>> {
            None
        }
    }
    let names = Bindings { changed: &pins, globals: &globals, imports: &NoImports };
    let other_name: bool = kani::any();
    let mut targets = [None; 3];
    for (index, binding) in [(1, STB_LOCAL), (2, STB_WEAK)] {
        let mut row = [0; 24];
        row[0] = if other_name { 3 } else { 1 };
        row[4] = binding << 4;
        if binding == STB_LOCAL {
            row[6] = 1;
            row[8..16].copy_from_slice(&u64::from(offset).to_le_bytes());
        }
        let symbol = Symbol::read(&row, 0).unwrap();
        // Each spelling in this bounded string table is a single byte.
        let strings = b"\0x\0y\0";
        let at = symbol.name as usize;
        assert!(strings[at + 1] == 0);
        let name = &strings[at..at + 1];
        targets[index] = Some(names.target(symbol, name, &[None, Some(section)], &|| false).unwrap());
    }
    let mut relocation = [0; 24];
    relocation[0] = 1;
    relocation[8..12].copy_from_slice(&R_X86_64_64.to_le_bytes());
    relocation[12] = if external { 2 } else { 1 };
    relocation[16..].copy_from_slice(&addend.to_le_bytes());
    let field = Rela::read(&relocation, 0).unwrap();
    let ((kind, at, add), target) = field.resolve(&targets).unwrap();
    assert!(kind == R_X86_64_64);
    let input: [u8; 10] = kani::any();
    let mut output = input;
    let context = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
    assert!(apply(&mut output, 0, false, (R_X86_64_64, at, add), &target, &context).unwrap().is_none());
    let address = if !external {
        section + u64::from(offset)
    } else if changed && !other_name {
        new_address
    } else if in_image && !other_name {
        old_address
    } else {
        0
    };
    assert!(output[1..9] == address.wrapping_add_signed(addend).to_le_bytes());
    assert!([output[0], output[9]] == [input[0], input[9]]);
    assert!(target.weak_undefined == (external && (other_name || !changed && !in_image)));
    kani::cover!(
        external && !other_name && changed && in_image && old_address != new_address,
        "replaced definition overrides stale address"
    );
    kani::cover!(external && !changed && !in_image, "unresolved weak symbol contributes zero");
    kani::cover!(!external && changed && offset != 0, "local definition ignores competing name");
}
