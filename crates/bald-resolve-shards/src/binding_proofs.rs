//! Base and induction step for one ordinary, default-visible static ELF name.
use crate::{ResolvePolicy, ShardGlobalId, definition, observe_reference};
use bald_elf_types::{STB_GLOBAL, STB_WEAK, STT_NOTYPE};
use bald_input_types::{FileId, InputSymbolId, SymbolId};
use bald_resolve_shard_state::undefined::{Declaration, UndefinedTypes};
use bald_resolve_types::{
    Definition, Global, LostCopy, RANK_STRONG, RANK_UNDEF, RANK_WEAK, StrongReference, TLS_PLAIN_REFERENCE, UniqueState,
};

fn symbol() -> InputSymbolId {
    InputSymbolId::new(FileId::from_u32(kani::any()), SymbolId::from_u32(kani::any()))
}

fn reference_file() -> FileId {
    // Global::set_strong_ref reserves three values in its u32 encoding.
    FileId::from_u32(kani::any_where(|&file| file <= u32::MAX - 3))
}

#[derive(Default)]
struct Prefix {
    first_weak: Option<InputSymbolId>,
    first_strong: Option<InputSymbolId>,
    first_demand: Option<FileId>,
    saw_reference: bool,
}

impl Prefix {
    fn winner(&self) -> Option<InputSymbolId> {
        self.first_strong.or(self.first_weak)
    }

    fn rank(&self) -> u8 {
        if self.first_strong.is_some() {
            RANK_STRONG
        } else if self.first_weak.is_some() {
            RANK_WEAK
        } else {
            RANK_UNDEF
        }
    }

    fn check(&self, global: &Global<'_>) {
        assert_eq!(global.rank, self.rank());
        assert_eq!(global.def.section(), self.winner());
        assert_eq!(global.strong_ref(), self.first_demand.map(StrongReference::File));
        assert_eq!(global.tls, if self.saw_reference { TLS_PLAIN_REFERENCE } else { 0 });
        assert_eq!(global.undef_type, STT_NOTYPE);
        assert_eq!(global.visibility, 0);
        assert!(!global.version_alias && !global.variant_cc);
        assert!(global.lost_copy == LostCopy::None && global.unique == UniqueState::NONE);
        assert_eq!(global.value(), Some(0)); // No address assignment before layout.
        assert_eq!(global.is_unbound_weak(), self.winner().is_none() && self.first_demand.is_none());
        if self.winner().is_none() {
            assert!(matches!(global.def, Definition::WeakUndef));
        }
    }
}

#[kani::proof]
fn ordinary_binding_base() {
    Prefix::default().check(&Global::undefined(b"target"));
}

#[kani::proof]
fn ordinary_binding_step() {
    // Summarize an arbitrary prefix by the first occurrence of each kind.
    let first_demand = kani::any::<bool>().then(reference_file);
    let mut prefix = Prefix {
        first_weak: kani::any::<bool>().then(symbol),
        first_strong: kani::any::<bool>().then(symbol),
        first_demand,
        saw_reference: first_demand.is_some() || kani::any(),
    };
    let mut global = Global::undefined(b"target");
    global.rank = prefix.rank();
    if prefix.saw_reference {
        global.tls = TLS_PLAIN_REFERENCE;
    }
    if let Some(winner) = prefix.winner() {
        global.def = Definition::Section(winner);
    }
    global.set_strong_ref(prefix.first_demand.map(StrongReference::File));

    let weak: bool = kani::any();
    if kani::any() {
        let source = symbol();
        let policy = ResolvePolicy {
            relocatable: false,
            allow_multiple_def: kani::any(),
            duplicate_warnings: None,
            lld_duplicates: kani::any(),
            demangle: false,
        };
        // Direct input objects arrive in load order. The displaced-history
        // callback records archive/DSO metadata and only borrows the old global.
        let collision = definition::select(
            &mut global,
            source,
            if weak { STB_WEAK } else { STB_GLOBAL },
            &policy,
            false,
            |_| false,
            |_| {},
        );
        assert_eq!(collision.is_some(), !weak && prefix.first_strong.is_some() && !policy.allow_multiple_def);
        if let Some(collision) = collision {
            assert!(!collision.previous_unique);
        }
        if weak {
            prefix.first_weak.get_or_insert(source);
        } else {
            prefix.first_strong.get_or_insert(source);
        }
    } else {
        let file = reference_file();
        let mut tls_touched = Vec::new();
        observe_reference(
            false,
            &mut UndefinedTypes::default(),
            ShardGlobalId::from_u32(kani::any()),
            &mut global,
            Declaration { file, weak, symbol_type: STT_NOTYPE },
            &mut tls_touched,
        );
        assert!(tls_touched.is_empty());
        prefix.saw_reference = true;
        if !weak {
            prefix.first_demand.get_or_insert(file);
        }
    }
    prefix.check(&global);
}
