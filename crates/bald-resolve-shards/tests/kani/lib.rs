use super::{
    AtomicSketches, Definition, Global, InputSymbolId, KEYED, NSHARDS, Occ, OccName, shard_of_hash, shard_offsets,
};
use bald_elf_types::{STB_GLOBAL, STB_WEAK};
use bald_input_types::GsymMeta;
use bald_resolve_binding::{DefinitionPolicy, select};

// Three distinct one-byte names. Names 0 and 2 collide on the route,
// with distinct confirmations. No wrapping, sketch or archive key.
#[kani::proof]
#[kani::unwind(17)]
fn ordinary_shards_preserve_file_order_and_winner() {
    let wanted = kani::any::<u8>() % 3;
    let names: [[u8; 2]; 3] = kani::any();
    let weak: [[bool; 2]; 3] = kani::any();
    // The unkeyed table assigns a unique local number per distinct name
    // within each shard. Exercise either numbering of the colliding pair.
    let reverse: bool = kani::any();
    let local = |name: u8| if name == 1 { 0 } else { u32::from(name / 2) ^ u32::from(reverse) };
    let mut winner = Global::undefined(b"x");
    let mut first_weak = None;
    let mut first_strong = None;
    let mut strong_count = 0;
    let mut duplicates = 0;
    let mut displaced = false;
    let mut collision = false;
    for f in 0..3 {
        let names = names[f].map(|v| v % 3);
        let meta = names.map(|name| GsymMeta { len: 1, flags: 0, h: u64::from(name & 1), c: u64::from(name) });
        let metas = &meta;
        let sketches: Option<&AtomicSketches> = None;
        let fg = 1;
        let slots = &mut [0; 2];
        let keys = ();
        let key_of = |_, _, _| 0;
        let mut storage = [(); 2].map(|_| std::mem::MaybeUninit::new(Occ::original(0, 0, 0, false)));
        let (rows, offsets, mask) = original_rows!(metas, sketches, fg, slots, key_of, keys, &mut storage);
        // SAFETY: every slot initially contains a valid sentinel. Checking
        // the expected symbol index below detects any unwritten slot.
        let rows = unsafe { bald_parallel_write::assume_init_prefix(rows, 2) };
        assert_eq!(offsets[0], 0);
        assert_eq!(offsets[2], 2);
        collision |= names == [2, 0] || names == [0, 2];
        for shard in 0..2 {
            let mut pos = offsets[shard] as usize;
            let end = offsets[shard + 1] as usize;
            assert_eq!(mask & (1 << shard) != 0, pos < end);
            for (i, &name) in names.iter().enumerate() {
                if usize::from(name & 1) == shard {
                    assert!(pos < end);
                    let row = &rows[pos];
                    assert_eq!(row.sym as usize, i + 1);
                    assert!(!row.keyed());
                    let OccName::Original { confirm, len } = row.name() else { panic!() };
                    assert_eq!(len, 1);
                    assert_eq!(confirm, u64::from(name));
                    row.set_local(local(confirm as u8));
                    pos += 1;
                }
            }
            assert_eq!(pos, end);
        }
        let shard = usize::from(wanted & 1);
        for pos in offsets[shard]..offsets[shard + 1] {
            let row = &rows[pos as usize];
            if row.local() == local(wanted) {
                let sym = row.sym as usize;
                let source = InputSymbolId::from_usize_unchecked(f, sym);
                let binding = if weak[f][sym - 1] { STB_WEAK } else { STB_GLOBAL };
                let policy = DefinitionPolicy { lld_duplicates: false, allow_multiple_def: false };
                let conflict = select(&mut winner, source, binding, policy, false, |_| false, |_| {});
                duplicates += usize::from(conflict.is_some());
            }
        }
        // A direct command-order walk over the original inputs.
        for (i, &name) in names.iter().enumerate() {
            if name == wanted {
                let id = InputSymbolId::from_usize_unchecked(f, i + 1);
                if weak[f][i] {
                    first_weak.get_or_insert(id);
                } else {
                    displaced |= first_weak.is_some() && first_strong.is_none();
                    first_strong.get_or_insert(id);
                    strong_count += 1usize;
                }
            }
        }
        let actual = match winner.def {
            Definition::WeakUndef => None,
            Definition::Section(id) => Some(id),
            _ => panic!(),
        };
        assert!(actual == first_strong.or(first_weak));
        assert_eq!(duplicates, strong_count.saturating_sub(1));
    }
    kani::cover!(collision && wanted == 0 && displaced && duplicates > 0, "shared route, weak, strong, duplicate");
    kani::cover!(wanted == 1 && first_weak.is_some() && first_strong.is_none(), "only weak on the other route");
}

mod initialization {
    include!("initialization.rs");
}
