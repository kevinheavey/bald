//! Replay the lost-callee history after input decoding. A re-placed entry
//! records its use of a weak f10, which calls f19. The following edit drops
//! f18's call to f19. A stale displacement must not survive the move.
//! Supply the section facts and keys directly, including a broken old chain.
use super::{Object, Uses, record_uses, retained_uses};
use bald_elf_replace_elf::{Rela, Symbol};
use bald_elf_replace_reach::input::edge;
use bald_elf_replace_reloc::{Context, Target, apply};
use bald_elf_replace_spans::cursor::Cursor;
use bald_elf_types::{R_X86_64_PLT32, STB_GLOBAL, STB_WEAK};
use bald_input_types::InputSymbolId;
use bald_resolve_binding::{DefinitionPolicy, select};
use bald_resolve_types::Global;

const ENTRY: u32 = 1;
#[cfg(not(kani))]
const WEAK: u32 = 2;
const CHANGED: u32 = 3;
const CALL: u64 = 0x201010;
const ORIGINAL: u64 = 0x20101a;

fn history(
    calls: bool,
    superseded: bool,
    replaced_again: bool,
    backward: bool,
    prefix: u8,
    changed_first: bool,
    held: impl FnOnce(bool) -> bool,
) -> bool {
    // First edit. The re-placed entry still names f18. In the regression
    // it also calls the weak f10, which is at the end of the recorded path.
    // The changed object may already have a record naming f10. It must
    // neither supply a retained use nor hide the entry that follows it.
    let mut records = [
        Object { key: "b".into(), owner: CHANGED, used: vec![b"f10".to_vec()], ..Object::default() },
        Object { key: "e".into(), ..Object::default() },
    ];
    let objects = if changed_first { &mut records[..] } else { &mut records[1..] };
    // The negative control uses an unrelated leaf f11 instead of f10.
    let other = if calls { *b"f10" } else { *b"f11" };
    let names = vec![b"f18".to_vec(), other.to_vec()];
    record_uses(objects, vec![("e".into(), names, ENTRY)]);
    assert!(objects.last().unwrap().owner == ENTRY);
    // Second edit. The changed f18 drops its only call to f19. If the
    // entry changes again it retains only f18. Look up the two sets by
    // linear search instead of hashing their contents.
    let changed = |key: &str| key == "b" || (key == "e" && replaced_again);
    // Only f10 is queried for rescue. Consume the production iterator
    // once, as settle does when building its retained-name set.
    let retained_f10 = retained_uses(objects.iter(), changed).any(|name| name == b"f10");
    let current = |name: &[u8]| replaced_again && name == b"f18";
    let retained = |name: &[u8]| {
        assert!(name == b"f10");
        retained_f10
    };
    let uses = Uses { current, retained };
    // A competing strong definition of f10 has no edge to f19. Resolve
    // before consulting the retained caller's contribution.
    let mut winner = Global::undefined(b"f10");
    for (id, binding) in [(0, STB_WEAK), (1, if superseded { STB_GLOBAL } else { STB_WEAK })] {
        let policy = DefinitionPolicy { lld_duplicates: false, allow_multiple_def: false };
        let row = InputSymbolId::from_usize_unchecked(id, 1);
        assert!(select(&mut winner, row, binding, policy, false, |_| false, |_| {}).is_none());
    }
    let prevailing = winner.def.section().unwrap().file.index() == 0;
    assert!(prevailing != superseded);
    let registered = prevailing && uses.wanted(b"f10", || false);
    let weak_live = held(registered && uses.holds(b"f10"));
    // Follow the remaining caller's relocation using the static GC edge
    // walker, then relocate precisely that field in the retained body.
    let row = Rela { kind: R_X86_64_PLT32, sym: 1, offset: 1, addend: -4 };
    let symbols = [Symbol::default(), Symbol { info: STB_GLOBAL << 4, ..Symbol::default() }];
    let mut reached = None;
    if weak_live {
        edge(row, &symbols, |_| None, |i| (i == 1).then_some(CHANGED), &mut |owner| reached = Some(owner)).unwrap();
    }
    let live = reached == Some(CHANGED);
    assert!(live == (calls && !replaced_again && !superseded));
    if live {
        let mut bytes = [0xe8, 5, 0, 0, 0, 0xc3];
        let destination = |code: &[u8]| {
            let disp = i32::from_le_bytes(code[1..5].try_into().unwrap());
            i128::from(CALL) + 5 + i128::from(disp)
        };
        assert!(destination(&bytes) == i128::from(ORIGINAL));
        let base = if backward { 0x100000 } else { 0x254000 };
        let mut area = Cursor::new(base, u64::from(prefix), 288).unwrap();
        let target = Target { address: area.take(8, 16).ok().unwrap(), ..Target::default() };
        let context = Context { pie: false, shared: false, relax: false, lld: false, thread_pointer: None };
        let result = apply(&mut bytes, CALL, true, (row.kind, row.offset, row.addend), &target, &context);
        assert!(matches!(result, Ok(None)));
        let fresh = i128::from(base) + (i128::from(prefix) + 15) / 16 * 16;
        assert!(destination(&bytes) == fresh && fresh != i128::from(ORIGINAL));
        assert!(bytes[0] == 0xe8 && bytes[5] == 0xc3);
    }
    live
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_full(_: &Cursor, _: u64, _: u64) -> String {
    panic!("one aligned contribution fits")
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(Cursor::full, unexpected_full)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(4)]
fn a_relaid_entry_keeps_the_weak_call_to_the_moved_callee() {
    // The historical recorded parent no longer holds. The native test checks
    // the actual mapped chain and that the rescue verdict propagates.
    let (calls, strong, again, backward, prefix, changed_first) = kani::any();
    let live = history(calls, strong, again, backward, prefix, changed_first, |rescue| rescue);
    kani::cover!(live && !backward && prefix == 0, "observed move to 0x254000");
    kani::cover!(live && changed_first, "entry follows a changed object");
    kani::cover!(live && backward && prefix == 255, "backward displacement");
    kani::cover!(!live && calls && strong && !again, "prevailing strong caller");
    kani::cover!(!live && calls && !strong && again, "entry itself stops calling");
}

#[cfg(not(kani))]
#[test]
fn the_replaced_root_breaks_the_old_chain() {
    use bald_elf_replace_reach::{Reach, write};
    use bald_gc_edges::parent::ParentWord;
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("out");
    let parents = [ParentWord::ROOT, ParentWord::section(0), ParentWord::section(0), ParentWord::section(2)];
    write(&cache, [1; 16], &[ENTRY, WEAK, CHANGED], &[0, 1, 2, 4], &parents);
    let reach = Reach::read(&cache, &[1; 16]).unwrap();
    let moved = |owner| owner == CHANGED || owner == ENTRY;
    assert!(reach.holds(WEAK, 0, &|_| false));
    assert!(!reach.holds(WEAK, 0, &moved));
    for bits in 0..32 {
        let bit = |mask: i32| bits & mask != 0;
        for prefix in [0, 1, 15, 16, 255] {
            history(bit(1), bit(2), bit(4), bit(8), prefix, bit(16), |rescue| {
                let recovered = |owner, section| owner == WEAK && section == 0 && rescue;
                let mut noted = Vec::new();
                let live = reach.holds_rescued(WEAK, 0, (&moved, &recovered), &mut noted);
                assert_eq!(live, reach.holds_rescued(WEAK, 0, (&moved, &|_, _| !rescue), &mut noted));
                live
            });
        }
    }
}
