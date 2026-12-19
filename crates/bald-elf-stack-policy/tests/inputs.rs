use bald_elf_abi::Shdr;
use bald_elf_stack_policy::gnu;
use bald_elf_types::{SHF_EXECINSTR, SHT_NOTE, SHT_PROGBITS, SHT_STRTAB};
use bald_input_relocations::RelaTables;
use bald_input_storage::LinkStorage;
use bald_input_types::{ComdatGroup, NAME_SHARDS, ObjectFile};

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Default, PartialEq)]
enum Note {
    #[default]
    Missing,
    Plain,
    Executable,
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Default, PartialEq)]
enum Source {
    #[default]
    Object,
    JustSymbols,
    Common,
    ComdatHolder,
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Default)]
struct Input {
    note: Note,
    source: Source,
    metadata_only: bool,
}

fn header(kind: u32, flags: u64) -> Shdr {
    Shdr {
        sh_name: 0,
        sh_type: kind,
        sh_flags: flags,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    }
}

fn file<'a>(storage: &'a LinkStorage, sections: &'a [Shdr; 1], name: &'a str, input: Input) -> ObjectFile<'a> {
    let mut f = ObjectFile {
        name,
        storage,
        sections,
        data: &[],
        cache_record: None,
        e_machine: if input.source == Source::ComdatHolder { 0 } else { 62 },
        elf32: false,
        big_endian: false,
        e_flags: 0,
        origin: Default::default(),
        name_flags: Default::default(),
        section_features: Default::default(),
        common_storage: std::num::NonZeroU32::new(u32::from(input.source == Source::Common)),
        has_deplibs: false,
        attributes_section: None,
        shstrtab: &[],
        symbols: &[],
        strtab: &[],
        shndx_ext: &[],
        first_global: 0,
        relas: RelaTables::empty(),
        lazy_relas: &[],
        alloc_rela_count: 0,
        comdat_groups: if input.source == Source::ComdatHolder {
            &[ComdatGroup { confirm: 0, members: &[], sig_len: 0, shard: 0, comdat: true }]
        } else {
            &[]
        },
        comdat_order: &[],
        comdat_offsets: &[0; NAME_SHARDS + 1],
        comdat_bytes: &[],
        gsym_meta: &[],
        sec_name_lens: &[],
        sec_class: &[],
        copied_bytes: 0,
        section_sizes: Default::default(),
        merge_bytes: 0,
        versioned_globals: false,
        symbol_features: Default::default(),
        has_merge_symbol: false,
        may_have_link_order: false,
        unknown_alloc_type: false,
        nonalloc_relocations: false,
        link_order_sections: &[],
        version_codes: &[],
        place_hints: &[],
        decompressed: None,
    };
    if input.source == Source::JustSymbols {
        f.section_features = f.section_features.with_just_symbols();
    }
    if input.note != Note::Missing && !input.metadata_only {
        f.section_features.observe(&sections[0], b".note.GNU-stack\0");
    }
    f
}

fn check(
    inputs: [Input; 3],
    count: usize,
    machine: u16,
    size: u64,
    notes_only: bool,
) -> (bool, bool, Option<&'static str>) {
    let storage = LinkStorage::new();
    #[cfg(kani)]
    let storage = std::mem::ManuallyDrop::new(storage);
    let sections = inputs.map(|i| {
        [header(
            if i.metadata_only {
                SHT_STRTAB
            } else if i.note == Note::Missing {
                SHT_PROGBITS
            } else {
                SHT_NOTE
            },
            if i.note == Note::Executable { SHF_EXECINSTR } else { 0 },
        )]
    });
    let names = ["first.o", "second.o", "third.o"];
    // Keep each ObjectFile in its own place. Kani 0.68 misreads the COMMON
    // owner in this proof when the objects are built with array::map / each_ref.
    let first = file(&storage, &sections[0], names[0], inputs[0]);
    let second = file(&storage, &sections[1], names[1], inputs[1]);
    let third = file(&storage, &sections[2], names[2], inputs[2]);
    let files = [&first, &second, &third];
    let actual = gnu(&files[..count], machine, size, notes_only);

    // Describe the result from the admitted set, independently of the production
    // forward scan. A missing-note warning names the last qualifying input.
    let admitted = |i: usize| i < count && inputs[i].source == Source::Object && !inputs[i].metadata_only;
    let header = size != 0 || (0..3).any(|i| admitted(i) && inputs[i].note != Note::Missing);
    let explicit = (0..3).any(|i| admitted(i) && inputs[i].note == Note::Executable);
    let default_exec = !matches!(machine, 21 | 50 | 76 | 93 | 113 | 144 | 183 | 188 | 191 | 195 | 243 | 256 | 258);
    let missing = (0..3)
        .rev()
        .find(|&i| admitted(i) && inputs[i].note == Note::Missing)
        .filter(|_| header && !explicit && default_exec && !notes_only)
        .map(|i| names[i]);
    assert_eq!(actual.header(), header);
    assert_eq!(actual.exec(), explicit || missing.is_some());
    assert_eq!(actual.missing(), missing);
    (header, explicit, missing)
}

// LinkStorage owns an empty archive lookup table. Its hash seed is incidental
// to the stack policy, which never looks up or inserts an archive member.
#[cfg(kani)]
struct FixtureKeys<T>(std::marker::PhantomData<T>);

#[cfg(kani)]
#[allow(dead_code, reason = "used by the Kani entropy stub")]
impl<T: 'static> FixtureKeys<T> {
    fn read<F, R>(_: &'static std::thread::LocalKey<T>, read: F) -> R
    where
        F: FnOnce(&T) -> R,
    {
        let seed = std::cell::Cell::new((0u64, 0u64));
        let key = (&seed as &dyn std::any::Any).downcast_ref::<T>().expect("unexpected thread-local key type");
        read(key)
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::thread::LocalKey::<std::cell::Cell<(u64, u64)>>::with, FixtureKeys::<std::cell::Cell<(u64, u64)>>::read)]
#[kani::unwind(17)]
fn input_admission_controls_the_stack_header_and_warning_origin() {
    let inputs: [Input; 3] = kani::any();
    let count = usize::from(kani::any::<u8>() & 3);
    let size = kani::any();
    let notes_only = kani::any();
    let (header, explicit, missing) = check(inputs, count, kani::any(), size, notes_only);
    kani::cover!(explicit && notes_only, "an executable note survives notes-only mode");
    kani::cover!(count == 3 && missing == Some("third.o"), "third missing contributor is reported");
    kani::cover!(explicit && inputs[0].source == Source::Common, "a regular request follows excluded COMMON");
    kani::cover!(
        !header
            && count == 3
            && inputs[0].source == Source::Common
            && inputs[0].note == Note::Executable
            && !inputs[0].metadata_only,
        "an executable COMMON note is excluded"
    );
    kani::cover!(header && count == 0, "stack size alone requests a header");
}

#[test]
fn two_missing_notes_name_the_last_contributor() {
    let missing = Input::default();
    let plain = Input { note: Note::Plain, ..missing };
    assert_eq!(check([missing, plain, missing], 3, 62, 0, false), (true, false, Some("third.o")));
    assert_eq!(check([missing, plain, missing], 3, 183, 0, false), (true, false, None));
}

#[test]
fn input_prefixes_agree_for_each_stack_policy() {
    let mut cases = Vec::new();
    for source in [Source::Object, Source::JustSymbols, Source::Common, Source::ComdatHolder] {
        for note in [Note::Missing, Note::Plain, Note::Executable] {
            for metadata_only in [false, true] {
                cases.push(Input { source, note, metadata_only });
            }
        }
    }
    for &a in &cases {
        for &b in &cases {
            for &c in &cases {
                for count in 0..=3 {
                    for machine in [62, 183] {
                        for size in [0, u64::MAX] {
                            for notes_only in [false, true] {
                                check([a, b, c], count, machine, size, notes_only);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn every_machine_selects_the_expected_missing_note_default() {
    let inputs = [Input::default(), Input { note: Note::Plain, ..Input::default() }, Input::default()];
    for machine in 0..=u16::MAX {
        check(inputs, 3, machine, 0, false);
    }
}

#[test]
fn common_storage_with_an_executable_note_cannot_request_a_header() {
    let regular = Input::default();
    let metadata = Input { source: Source::Common, note: Note::Plain, metadata_only: true };
    let executable = Input { source: Source::Common, note: Note::Executable, metadata_only: false };
    assert_eq!(check([regular, metadata, executable], 3, u16::MAX, 0, false), (false, false, None));
}
