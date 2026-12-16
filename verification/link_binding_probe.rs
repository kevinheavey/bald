//! Differential probe for the ordinary projection of select. Compiled
//! against both the production Cargo artifact and the mutation controls.
use std::cell::Cell;

use bald_elf_types::{STB_GLOBAL, STB_GNU_UNIQUE, STB_WEAK};
use bald_input_types::{FileId, InputSymbolId, SymbolId};
use bald_resolve_types::{
    Definition, Global, RANK_COMMON, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference, UniqueState,
};
use binder::{DefinitionPolicy, Displaced, select};

fn main() {
    assert_eq!([STB_GLOBAL, STB_WEAK, STB_GNU_UNIQUE], [1, 2, 10]);
    assert_eq!([RANK_UNDEF, RANK_WEAK, RANK_COMMON, RANK_STRONG], [0, 1, 2, 3]);
    assert_eq!(UniqueState::NONE.encode(), 0);
    assert_eq!(UniqueState::SELECTED.encode(), 1);
    assert!(!UniqueState::NONE.is_lost() && !UniqueState::SELECTED.is_lost());

    let old = InputSymbolId::new(FileId::from_u32(13), SymbolId::from_u32(17));
    let source = InputSymbolId::new(FileId::from_u32(19), SymbolId::from_u32(23));
    for rank in [RANK_UNDEF, RANK_WEAK, RANK_STRONG] {
        for flags in 0..64u8 {
            let mut global = Global::undefined(b"ordinary");
            assert_eq!(global.rank, RANK_UNDEF);
            assert!(matches!(global.def, Definition::WeakUndef));
            assert!(global.unique == UniqueState::NONE);
            if rank != RANK_UNDEF {
                global.rank = rank;
                global.def = Definition::Section(old);
            }
            if rank == RANK_UNDEF && flags & 32 != 0 {
                global.set_strong_ref(Some(StrongReference::File(old.file)));
            }
            let prior = global.def.section();
            let policy = DefinitionPolicy { lld_duplicates: flags & 2 != 0, allow_multiple_def: flags & 4 != 0 };
            let queried = Cell::new(false);
            let mut displaced = false;
            let collision = select(
                &mut global,
                source,
                if flags & 1 == 0 { STB_GLOBAL } else { STB_WEAK },
                policy,
                flags & 8 != 0,
                |symbol| {
                    assert_eq!(Some(symbol), prior);
                    assert!(!queried.replace(true));
                    flags & 16 != 0
                },
                |event| {
                    let expected = match rank {
                        RANK_UNDEF if flags & 32 != 0 => Displaced::Demand(old.file),
                        RANK_WEAK => Displaced::WeakDefinition(old.file),
                        _ => panic!("unexpected displacement"),
                    };
                    assert_eq!(event, expected);
                    assert!(!displaced);
                    displaced = true;
                },
            );
            let incoming = global.def.section() == Some(source);
            assert!(incoming || global.def.section() == prior);
            let diagnostic = collision.map_or(0, |c| 1 + u8::from(c.previous_unique));
            println!(
                "{} {} {} {} {} {diagnostic}",
                u8::from(incoming),
                global.rank,
                global.unique.encode(),
                u8::from(displaced),
                u8::from(queried.get()),
            );
        }
    }
}
