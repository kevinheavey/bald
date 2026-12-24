use bald_elf_replace_arrays as arrays;
use bald_elf_replace_copies::{Incumbent, LinkOrder, ObjectIndex, Told};
use bald_elf_replace_eh::Selected;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan_definitions::Definitions;
use bald_elf_replace_refused::{Movement, Refused};
use bald_elf_replace_reloc::Target;
use bald_elf_replace_spans::{Spans, cursor::Cursor};
use bald_elf_types::{SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, STB_GNU_UNIQUE, STB_WEAK, STT_GNU_IFUNC};
use bald_par::ParIteratorExt;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::{FxHashMap, FxHashSet};
pub type Pinned = bald_elf_replace_copies::entry::Pinned;
/// Where a changed object is in the image now.
#[derive(Default)]
pub struct Old {
    /// Exact reachability when the complete static input graph was available.
    pub gc_live: Option<Vec<bool>>,
    pub gnu_calls: Vec<(u32, u64, u64)>,
    /// The globals whose addresses its placed code took, as the cache has their names.
    pub addressed: Vec<(u32, u64, u64)>,
    /// Its loaded sections: address, size, executable.
    pub ranges: Vec<(u64, u64, bool)>,
    pub globals: FxHashMap<Vec<u8>, Pinned>,
    /// Local image names owned by the previous placement.
    pub locals: Vec<Vec<u8>>,
    /// Its local symbols that none of its ranges hold, by name and address:
    /// those of constants merged with other objects' and of empty sections.
    pub outside: Vec<(Vec<u8>, u64)>,
    /// Its .debug_info/.debug_aranges contributions: (section, offset, size).
    pub debug: Vec<(Vec<u8>, u64, u64)>,
    /// Unchanged objects' existing sections; patches only add sections to them.
    pub present: Option<FxHashMap<usize, u64>>,
    /// `present` names every zero-filled section of it that the image has. Without
    /// this the image may hold one it does not name, which a patch must not add again.
    pub zeroed: bool,
    /// Zero-filled TLS ranges in the template, possibly sharing other sections' addresses.
    pub tls: Vec<(u64, u64)>,
    /// Where it has entries in an initializer array that a priority, or a
    /// section name the cache does not show, may have ordered.
    pub prioritized: Vec<u64>,
    /// Its thread-local sections' shape (`bald_input_fingerprint::tls_shape`)
    /// and its accesses through the loader (`bald_elf_replace_tls::uses`), as recorded.
    pub tls_shape: Option<u64>,
    pub tls_uses: Option<u64>,
    /// The accesses themselves, where the cache has them (`bald_elf_replace_tls::used`).
    pub tls_read: Option<Vec<bald_elf_replace_tls::Used>>,
    /// Its loaded note sections' hash, likewise.
    pub notes: Option<u64>,
    /// For an object laid out again though nothing in it changed: where each of its sections is, by index. One whose
    /// place in the image is its meaning is written there again.
    pub was: Option<FxHashMap<usize, u64>>,
    /// The loaded ranges of its sections that other sections were folded
    /// into: they are not among `ranges`, and stay as they are.
    pub held: Vec<(u64, u64)>,
    /// For an unchanged object: its sections that were folded into
    /// another's, each with that one's address. They stay folded.
    pub folded: FxHashMap<usize, u64>,
    /// For an unchanged object: its sections the link's relaxation made shorter than a patch lays them out.
    pub shrunk: Vec<usize>,
    /// For an object laid out whole: the signatures of its COMDAT groups whose kept copy is an unchanged, earlier
    /// object's (`bald_elf_replace_winners::settle`); none until that is asked.
    pub beaten: Option<FxHashSet<Vec<u8>>>,
    /// The names of `beaten` groups whose copy here comes before the image's
    /// and is the same (`bald_elf_replace_state::Object::ahead`).
    pub ahead: Vec<Vec<u8>>,
    /// The keys of the objects that have those (`bald_elf_replace_state::Object::behind`).
    pub behind: Vec<Vec<u8>>,
    /// For an unchanged object: the signatures of its COMDAT groups the link
    /// left out and keeps now, their kept copies' objects having dropped them.
    pub takes: FxHashSet<Vec<u8>>,
}
impl Old {
    /// The loaded ranges a patch rewrites: an unchanged object's stay.
    pub fn replaced(&self) -> &[(u64, u64, bool)] {
        if self.present.is_some() { &[] } else { &self.ranges }
    }
}
/// Where a changed object's initializer sections of `kind` go (`bald_elf_replace_own::array_slots`).
type Kept<'a> = (&'a dyn Fn(usize) -> bool, bool);
fn slots(image: &Image<'_>, object: &Object<'_>, old: &Old, kind: u32, kept: Kept<'_>) -> Vec<(u64, usize)> {
    bald_elf_replace_own::array_slots(&image.elf, object, (old.replaced(), &old.prioritized), kind, kept)
}
/// The ranges a patch rewrites of `objects`; with `code`, only code.
pub fn replaced<const CODE: bool>(objects: &[(&Object<'_>, &Old)]) -> Spans {
    Spans::new(
        (objects.iter())
            .flat_map(|(_, old)| old.replaced())
            .filter(|&&(_, _, executable)| executable || !CODE)
            .map(|&(start, size, _)| (start, size)),
    )
}
pub struct Areas {
    pub code: Cursor,
    pub rodata: Cursor,
    pub data: Cursor,
    /// Room the loader protects once it has relocated it; none has no end.
    pub relro: Cursor,
    /// Where that room starts: the full link's own slots end there.
    pub room: u64,
}
/// Binding of a weak reference after its archive membership was recomputed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WeakBinding {
    Defined,
    Undefined,
}

pub struct Options<'a> {
    pub name_keys: &'a bald_input_name::NameHashKeys,
    pub hidden_call_targets: &'a bald_elf_replace_state::calls::Session,
    pub fixed_local: &'a FxHashSet<&'a [u8]>,
    pub call_all_fixed: bool,
    pub gc: bool,
    pub relax: bool,
    pub lld: bool,
    /// When the patch rebuilds the dynamic symbol table for the names the changed objects define more or fewer: the
    /// ones it adds, which section GC keeps as it keeps every export.
    pub exports: Option<&'a FxHashSet<Vec<u8>>>,
    /// An object's sections are in the image in the order it has them: the
    /// link neither sorts nor shuffles them.
    pub several: bool,
    /// Imports the patch adds to the image, as it numbers them.
    pub imports: Vec<(Vec<u8>, bald_elf_replace_image::Import)>,
    /// Globals the changed objects may stop defining: nothing else uses them.
    pub unused: &'a FxHashSet<Vec<u8>>,
    /// The output is a shared library: its default-visibility exports may be defined by whatever is loaded before it.
    /// With the names the patch newly exports, as it numbers them.
    pub shared: Option<Vec<(Vec<u8>, bald_elf_replace_image::Import)>>,
    /// Names at addresses folding made other sections' too whose
    /// definitions are known to differ from what is there: they move.
    pub unfold: &'a FxHashSet<Vec<u8>>,
    pub order: &'a (dyn Fn(ObjectIndex) -> Option<LinkOrder> + Sync),
    /// Each object's place in the full link's order, as the cache records
    /// it: comparable only with another such place.
    pub recorded_order: &'a (dyn Fn(ObjectIndex) -> Option<u64> + Sync),
    pub promotions: &'a [Vec<u8>],
    /// Set to lay the thread-local template out afresh: each object's place in the link's order, for those that have
    /// thread-local data. Every object of the link that has or reads such data is among `objects`.
    pub template: Option<Vec<Option<u64>>>,
    /// The ends of the text, data and BSS ranges that the image exports, in
    /// order: whatever reads them misses code or data placed past them.
    pub exported_bounds: &'a [Vec<u8>],
    /// Some input refers to a function other than by its entry: a function
    /// that moves leaves no jump, and its users are laid out again.
    pub interior: bool,
}
/// The names of the bounds of the data and BSS ranges; the last three are a
/// RISC-V link's.
pub const DATA_BOUNDS: [&[u8]; 9] = [
    b"__data_start",
    b"_edata",
    b"edata",
    b"__bss_start",
    b"_end",
    b"end",
    b"__DATA_BEGIN__",
    b"__SDATA_BEGIN__",
    b"__BSS_END__",
];
/// Those of [`DATA_BOUNDS`] that end a range. A patch only adds data past the
/// image's, so the names of the starts stay right.
pub const DATA_ENDS: [&[u8]; 6] = [b"_edata", b"edata", b"__bss_start", b"_end", b"end", b"__BSS_END__"];
/// The names of the end of the text.
pub const TEXT_ENDS: [&[u8]; 3] = [b"_etext", b"etext", b"__etext"];
pub struct UnwindSection {
    pub index: usize,
    pub selected: Option<Selected>,
}

impl Laid {
    #[inline]
    pub fn selected_frames(&self) -> Option<&Selected> {
        self.eh.as_ref()?.selected.as_ref()
    }
}

/// One changed object's layout.
pub struct Laid {
    pub live: Vec<bool>,
    pub address: Vec<Option<u64>>,
    /// Each symbol's resolution, for the symbols live relocations use.
    pub targets: Vec<Option<Target>>,
    /// A present section may have no selected records.
    pub eh: Option<UnwindSection>,
    /// Sections at an address folding made other sections' too, taken to be what they were: nothing is written there,
    /// and the patch holds only if their bytes, relocated, are the image's.
    pub verify: Vec<usize>,
}
/// A GOT slot a patch adds, and what it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Address(u64),
    Absolute(u64),
    Import(u32),
    /// A thread-local import's offset from the thread pointer.
    ThreadImport(u32),
}
pub struct Plan {
    pub gnu_calls: Vec<Vec<(u32, u64, u64)>>,
    pub gnu_called: Vec<(Vec<u8>, bool)>,
    /// A pinned name changed objects: later edits must prove storage ownership.
    pub shared_ownership: bool,
    pub objects: Vec<Laid>,
    /// The arrays of initializers the patch lays out again.
    pub arrays: Vec<arrays::Relaid>,
    /// `jmp rel32`s at pinned addresses whose functions moved: (at, to).
    pub thunks: Vec<(u64, u64)>,
    /// `jmp *slot(%rip)` stubs for direct calls to imports: (at, slot).
    pub stubs: Vec<(u64, u64)>,
    pub slots: Vec<(u64, Slot)>,
    /// How many of `stubs` and `slots` each object and those before it
    /// have: each object's are its own, and go when it is laid out again.
    pub owned: Vec<(usize, usize)>,
    /// The old loaded ranges no section uses any more.
    pub freed: Vec<(u64, u64, bool)>,
    /// The names each object defines, for the next patch's pinning.
    pub defined: Vec<FxHashMap<Vec<u8>, Pinned>>,
    /// Pinned data the patch moves, which no thunk forwards: each name,
    /// with the address and room it had. Whatever refers to one must be
    /// laid out again.
    pub moved: Vec<(Vec<u8>, u64, u64)>,
    /// A changed object's thread-local data does not go where it was: the
    /// plan is unfinished, and the template needs laying out afresh.
    pub retemplate: bool,
    /// The template the plan laid out afresh, and each thread-local
    /// section's address in it, by object and section.
    pub template: Option<bald_elf_replace_tls::Rebuilt>,
    thread_local: FxHashMap<(usize, usize), u64>,
    /// The image's slots for exported thread-locals that the objects read.
    pub thread_slots: FxHashSet<u64>,
    /// A shared library's own slots that a template laid out afresh refills.
    pub thread_own: Vec<bald_elf_replace_tls::Own>,
    /// Each object's accesses to thread-locals through the loader
    /// (`bald_elf_replace_tls::uses`, and the accesses it is of).
    pub thread_uses: Vec<(u64, Vec<bald_elf_replace_tls::Used>)>,
    pub globals: FxHashMap<Vec<u8>, bald_elf_replace_elf::Symbol>,
    /// A shared library's exports that its own references bind to through
    /// the loader, the ones the patch adds among them.
    pub preemptible: FxHashMap<Vec<u8>, bald_elf_replace_image::Import>,
    pub imports: FxHashMap<Vec<u8>, bald_elf_replace_image::Import>,
}
/// Lay out `objects` (each with where it is now) in `areas`.
pub fn plan(
    par: &bald_par::Par,
    image: &Image<'_>,
    objects: &[(&Object<'_>, &Old)],
    areas: &mut Areas,
    options: &Options,
    initializers: Option<&arrays::Source<'_>>,
) -> Result<Plan, Refused> {
    // Patches recognize only exact .eh_frame, unlike full links.
    for (object, old) in objects {
        if old.present.is_none() {
            bald_elf_replace_notes::check_uncopied(&object.elf, old.notes)?;
            if old.globals.keys().any(|n| n.contains(&b'@'))
                || object
                    .symbols
                    .iter()
                    .enumerate()
                    .any(|(i, s)| s.in_section() && object.symbol_name(i).contains(&b'@'))
            {
                return Err("versioned definitions need a full binding rebuild".into());
            }
            // One the image had nothing loaded of (a unit that went and is
            // back) is new to it: its notes took no part.
            let loaded = !(old.ranges.is_empty() && old.tls.is_empty() && old.held.is_empty());
            image.check_metadata(&object.elf, old.notes.filter(|_| loaded))?;
        }
        if let Some(i) = (0..object.elf.sections.len()).find(|&i| {
            let name = object.section_name(i);
            name.starts_with(b".eh_frame") && name != b".eh_frame" && object.allocated(i)
        }) {
            return Err(format!(
                "{} holds unwind records a patch does not read",
                String::from_utf8_lossy(object.section_name(i))
            )
            .into());
        }
    }
    let names = bald_elf_replace_copies::names_of(objects.iter().map(|(object, _)| *object));
    // Multiple providers require a full link: the image does not record the winner.
    let mut image_globals = FxHashMap::default();
    for (name, symbol) in image.globals(par, &names) {
        let symbol = symbol.ok_or_else(|| format!("{} has several definitions", String::from_utf8_lossy(&name)))?;
        image_globals.insert(name, symbol);
    }
    for (object, old) in objects {
        let owned = |name: &[u8]| old.globals.get(name).map(|pin| pin.weak);
        bald_elf_replace_object::identity::visibility(object, &image_globals, &owned)?;
    }
    image_globals.retain(|name, _| !options.unused.contains(name));
    let mut imports = image.imports(par, &names);
    imports.extend(options.imports.iter().cloned());
    let owned = Spans::new((objects.iter()).flat_map(|(_, old)| &old.ranges).map(|&(start, size, _)| (start, size)));
    let in_old = |address: u64| owned.contains(address);
    // Start with the image's winners, independent of adoption order.
    let mut kept_groups: FxHashMap<&[u8], ObjectIndex> = FxHashMap::default();
    for (k, (object, old)) in objects.iter().enumerate().filter(|(_, (_, old))| !old.takes.is_empty()) {
        let taken = object.groups.iter().filter(|group| group.comdat && old.takes.contains(group.signature));
        kept_groups.extend(taken.map(|group| (group.signature, ObjectIndex(k))));
    }
    let told: Vec<Vec<Told<'_>>> = objects.iter().map(|(object, _)| Told::of(object)).collect();
    // Adopt competing owners and users together. Identical leaf copies
    // keep using the old address without opening the other inputs.
    let mut competing = Vec::new();
    let absolute = image.machine.map_or(0, |machine| machine.kinds().symbolic);
    let address = |name: &[u8]| {
        let symbol = image.globals(par, &std::iter::once(name).collect()).remove(name).flatten()?;
        (symbol.in_section() && symbol.kind() != STT_GNU_IFUNC).then_some(symbol.value)
    };
    let other = |name: &[u8]| image_globals.get(name).filter(|symbol| !in_old(symbol.value)).copied();
    for (k, (object, old)) in objects.iter().enumerate() {
        let candidate = |signature: &[u8], told: &Told<'_>| {
            if old.was.is_some()
                || old.present.is_some()
                || old.beaten.as_ref().is_some_and(|beaten| beaten.contains(signature))
                || told.elsewhere(other).is_none()
            {
                return;
            }
            for (name, section, symbol) in &told.0 {
                if let Some(other) = image_globals.get(*name)
                    // GCC gives an inline variable's and a local static's copies
                    // STB_GNU_UNIQUE, which competes as a weak copy does, and a
                    // link makes a hidden one's STB_LOCAL.
                    && matches!(other.binding(), STB_WEAK | STB_GNU_UNIQUE | bald_elf_types::STB_LOCAL)
                    && !in_old(other.value)
                    && !bald_elf_replace_copies::identical_resolved(
                        par,
                        object,
                        *section,
                        symbol,
                        other,
                        &image.elf,
                        (absolute, &address),
                    )
                {
                    competing.push(name.to_vec());
                }
            }
        };
        bald_elf_replace_copies::record_groups(
            object,
            &old.globals,
            &told[k],
            ObjectIndex(k),
            &mut kept_groups,
            candidate,
        );
    }
    if !competing.is_empty() {
        return Err(Refused::Moves(Movement::Addresses(competing)));
    }
    // Whether an object the patch leaves alone holds a group's copy.
    let elsewhere = |k: usize, group: usize| {
        told[k][group].goes((objects[k].0, group), &objects[k].1.globals, &objects[k].1.beaten, other)
    };
    let edited = |&(_, (_, old)): &(usize, &(&Object<'_>, &Old))| old.was.is_none() && old.present.is_none();
    let edited = objects.iter().enumerate().filter(edited).map(|(k, (object, _))| (ObjectIndex(k), *object));
    bald_elf_replace_copies::first_copies(
        edited,
        &|k, group| elsewhere(k.0, group),
        (options.order, options.recorded_order),
        &mut kept_groups,
    )?;
    let mut discarded_sections: Vec<Vec<bool>> = Vec::new();
    for (k, (object, old)) in objects.iter().enumerate() {
        let mut discarded = vec![false; object.elf.sections.len()];
        // What the image lacks of an unchanged object's grouped sections
        // that have bytes, the full link dropped: another object's copy
        // of the group won. It drops them again.
        let dropped = |i: usize| {
            let section = object.elf.sections[i];
            // A merged section is in the image otherwise, and what is in no
            // group is live again by what reaches it, which has not changed.
            let grouped = object.group_of[i].is_some() && section.flags & bald_elf_types::SHF_MERGE == 0;
            let loaded = grouped && section.flags & bald_elf_types::SHF_ALLOC != 0 && section.kind != SHT_NOBITS;
            let taken = || object.group_of[i].is_some_and(|group| old.takes.contains(object.groups[group].signature));
            let was =
                (old.was.as_ref()).filter(|_| loaded && section.size != 0 && !object.ignored_by_patch(i) && !taken());
            was.is_some_and(|was| !was.contains_key(&i))
        };
        for (at, group) in object.groups.iter().enumerate() {
            if !group.comdat {
                continue;
            }
            // A signature folded into another object's twin is this object's
            // still: the fold record names it at the twin's address.
            let elsewhere = elsewhere(k, at);
            let lost = group.members.iter().any(|&member| dropped(member));
            if lost || elsewhere || *kept_groups.entry(group.signature).or_insert(ObjectIndex(k)) != ObjectIndex(k) {
                for &member in &group.members {
                    discarded[member] = true;
                }
            }
        }
        for (i, discarded) in discarded.iter_mut().enumerate() {
            *discarded |= dropped(i) || old.gc_live.as_ref().is_some_and(|live| !live[i]);
        }
        discarded_sections.push(discarded);
    }
    // What a changed object had in a section ordered by place must have
    // its place there again.
    for ((object, old), discarded) in
        objects.iter().zip(&discarded_sections).filter(|((_, old), _)| old.present.is_none())
    {
        let kept: Kept<'_> = (&|i: usize| !discarded[i], options.several);
        let removed = |section: &bald_elf_replace_elf::Section| {
            match &old.was {
                // An unchanged object's go where they are, but for those of
                // a group whose copy is another object's now.
                Some(was) => (was.iter()).any(|(&i, &at)| {
                    discarded[i] && object.elf.sections.get(i).is_some_and(|s| section.meets(at, s.size))
                }),
                None => {
                    slots(image, object, old, section.kind, kept).is_empty()
                        && old.replaced().iter().any(|&(at, size, _)| section.meets(at, size))
                }
            }
        };
        for (i, section) in image.elf.sections.iter().enumerate() {
            // One that is not loaded has no address: `.symtab`'s size would
            // be taken for the end of a range from 0. `arrays` lays its out again.
            if section.flags & bald_elf_types::SHF_ALLOC == 0 || arrays::SECTIONS.contains(&section.kind) {
                continue;
            }
            let name = image.elf.section_name(i).unwrap_or_default();
            if bald_elf_replace_elf::custom::by_place(name, section) && removed(section) {
                return Err(format!(
                    "a removed contribution belongs to an ordered output section, {}",
                    String::from_utf8_lossy(name)
                )
                .into());
            }
        }
    }
    let defines: Vec<FxHashSet<&[u8]>> = objects
        .iter()
        .zip(&discarded_sections)
        .map(|((object, _), discarded)| {
            (object.symbols.iter().enumerate())
                .filter(move |(_, symbol)| {
                    symbol.binding() != bald_elf_types::STB_LOCAL
                        && symbol.in_section()
                        && !discarded.get(symbol.shndx as usize).copied().unwrap_or(true)
                })
                .map(move |(i, _)| object.symbol_name(i))
                .collect()
        })
        .collect();
    // A name keeps its address whichever changed object defines it now.
    let mut pinned: FxHashMap<Vec<u8>, Pinned> = FxHashMap::default();
    let mut owner: FxHashMap<&[u8], ObjectIndex> = FxHashMap::default();
    for (k, (_, old)) in objects.iter().enumerate() {
        for (name, &at) in &old.globals {
            pinned.entry(name.clone()).or_insert(at);
            owner.entry(name.as_slice()).or_insert(ObjectIndex(k));
        }
    }
    pinned.retain(|name, _| !options.unused.contains(name));
    for name in options.promotions {
        let original = owner.get_mut(name.as_slice()).ok_or("missing original weak definition")?;
        if !pinned.get(name).is_some_and(|p| p.weak && !p.shared) || !defines[original.0].contains(name.as_slice()) {
            return Err("the original weak function is no longer independently placed".into());
        }
        *original = ObjectIndex(bald_elf_replace_copies::strong_owner(
            par,
            name,
            objects.iter().map(|(object, old)| (*object, old.present.is_none() && old.folded.is_empty())),
        )?);
        if !defines[original.0].contains(name.as_slice()) {
            return Err("the strong function would be discarded".into());
        }
        pinned.remove(name);
    }
    let made: FxHashSet<&[u8]> = defines.iter().flatten().copied().collect();
    let competing = options.gc && made.len() < defines.iter().map(FxHashSet::len).sum::<usize>();
    // Which object had each name before: an election fills in the owner of
    // a name its old one no longer defines, but that name changed hands.
    let had = competing.then(|| owner.clone());
    if competing {
        bald_elf_replace_copies::elect(objects.iter().map(|p| p.0), &defines, &mut owner, options.order)?;
    }
    for name in pinned.keys() {
        if !made.contains(name.as_slice()) && !options.unused.contains(name) {
            return Err(format!("a changed object no longer defines {}", String::from_utf8_lossy(name)).into());
        }
    }
    let mut plan = Plan {
        shared_ownership: false,
        gnu_calls: Vec::new(),
        gnu_called: Vec::new(),
        objects: Vec::new(),
        arrays: Vec::new(),
        thunks: Vec::new(),
        stubs: Vec::new(),
        slots: Vec::new(),
        owned: Vec::new(),
        freed: Vec::new(),
        defined: Vec::new(),
        moved: Vec::new(),
        retemplate: false,
        template: None,
        thread_local: FxHashMap::default(),
        thread_slots: FxHashSet::default(),
        thread_own: Vec::new(),
        thread_uses: Vec::new(),
        globals: FxHashMap::default(),
        preemptible: FxHashMap::default(),
        imports: FxHashMap::default(),
    };
    let mut definitions = Vec::with_capacity(objects.len());
    let mut claimed = FxHashSet::default();
    for (k, ((object, _), discarded)) in objects.iter().zip(&discarded_sections).enumerate() {
        // A name the object that had it still defines stays that object's.
        let elsewhere = |name: &[u8]| {
            owner
                .get(name)
                .filter(|o| o.0 != k && defines[o.0].contains(name))
                .map_or(Incumbent::Absent, |o| Incumbent::of(objects[o.0].1.globals.get(name)))
        };
        // Folded sections keep the address of their twin.
        let old = objects[k].1;
        let present = old.present.as_ref().or(Some(&old.folded).filter(|folded| !folded.is_empty()));
        definitions.push(bald_elf_replace_plan_definitions::definitions_of(
            par,
            (object, present),
            discarded,
            &pinned,
            &elsewhere,
            &mut claimed,
            (&image_globals, &imports, &image.elf),
            (&in_old, (absolute, &address)),
        )?);
    }
    let lives = liveness(par, objects, discarded_sections, &definitions, options, image)?;
    let owners = objects.iter().zip(&lives).map(|(&(object, old), (live, _))| {
        arrays::Owner::new(object, (old.replaced(), &old.prioritized), [&old.was, &old.present], live)
    });
    plan.arrays = arrays::relay(par, image, owners.collect(), initializers)?;
    let mut reused = bald_elf_replace_spans::Taken::default();
    if let Some(order) = &options.template {
        template(image, objects, order, &lives, areas, &mut plan, options.lld)?;
    }
    // A section rustc moved to another codegen unit may stay where it was
    // while the unit it left is laid out again too: that unit's places are
    // held free of its pinned names (`bald_elf_replace_own::places`), and
    // every claim is `reused`.
    let released = bald_elf_replace_spans::holding(
        (objects.iter()).flat_map(|(_, old)| old.replaced()).map(|&(start, size, _)| (start, size)),
    );
    for (((object, old), definitions), (live, eh)) in objects.iter().zip(definitions).zip(lives) {
        let laid = lay_out(
            par,
            (object, old),
            &pinned,
            definitions,
            live,
            eh,
            areas,
            &mut plan,
            &mut reused,
            (image, options, &released),
        )?;
        plan.objects.push(laid);
    }
    if plan.retemplate {
        return Ok(plan);
    }
    let had = had.as_ref().unwrap_or(&owner);
    plan.shared_ownership = plan.defined.iter().enumerate().any(|(k, names)| {
        names.keys().any(|name| had.get(name.as_slice()).is_some_and(|&before| before != ObjectIndex(k)))
    });
    let reused = reused.holds();
    for (_, old) in objects {
        for &(start, size, executable) in old.replaced() {
            if !reused(start, size) && !arrays::holds(&plan.arrays, start) {
                if executable && bald_elf_replace_notes::runs_into(&image.elf, start) {
                    return Err("the code before a moved function runs on into it".into());
                }
                plan.freed.push((start, size, executable));
            }
        }
    }
    if let Some(added) = &options.shared {
        plan.preemptible = image.preemptible(par, &names);
        plan.preemptible.extend(added.iter().cloned());
    }
    (plan.globals, plan.imports) = (image_globals, imports);
    Ok(plan)
}
/// Lay the thread-local template out afresh, in the room the full link
/// left for relocated data or else the data segment: the objects' live
/// thread-local sections in the link's order.
fn template(
    image: &Image<'_>,
    objects: &[(&Object<'_>, &Old)],
    order: &[Option<u64>],
    lives: &[Live],
    areas: &mut Areas,
    plan: &mut Plan,
    lld: bool,
) -> Result<(), String> {
    if image.tls.is_none() {
        return Err("the image has no thread-local segment to lay out again".into());
    }
    let mut sections = Vec::new();
    for (k, (object, _)) in objects.iter().enumerate() {
        for (i, section) in object.elf.sections.iter().enumerate() {
            if section.flags & SHF_TLS == 0 || !lives[k].0[i] || object.ignored_by_patch(i) {
                continue;
            }
            let zeroed = section.kind == SHT_NOBITS;
            let name = object.section_name(i);
            if !name.starts_with(if zeroed { b".tbss" } else { b".tdata" }) {
                return Err("thread-local data in a section of its own name needs a full link".into());
            }
            let place =
                order.get(k).copied().flatten().ok_or("a thread-local object's place in the link is unknown")?;
            sections.push(((place, i), k, (zeroed, section.size, section.align)));
        }
    }
    sections.sort_unstable_by_key(|&(key, ..)| key);
    let shapes: Vec<(bool, u64, u64)> = sections.iter().map(|&(_, _, shape)| shape).collect();
    // The last thread-local gone, a full link has no such segment.
    if shapes.is_empty() {
        return Err("the last thread-local data goes, and its segment with it".into());
    }
    let (offsets, laid) = bald_elf_replace_tls::Rebuilt::lay_out(&shapes);
    let start = Cursor::reserve_template(&mut areas.relro, &mut areas.data, laid.initialized, laid.align)?;
    for (&((_, i), k, _), offset) in sections.iter().zip(offsets) {
        plan.thread_local.insert((k, i), start + offset);
    }
    plan.template = Some(laid.placed(start, lld));
    Ok(())
}
/// An object's live sections, and its unwind records for them.
type Live = (Vec<bool>, Option<Selected>);
/// Live sections, including definitions used by other changed objects' live sections.
fn liveness(
    par: &bald_par::Par,
    objects: &[(&Object<'_>, &Old)],
    discarded: Vec<Vec<bool>>,
    definitions: &[Definitions],
    options: &Options,
    image: &Image<'_>,
) -> Result<Vec<Live>, String> {
    let pic = image.pie;
    // The complete static GC proof already followed the relocations, and
    // admits only unwind records without additional reachability edges.
    if objects.iter().all(|(_, old)| old.gc_live.is_some() && old.present.is_none()) {
        return par
            .into_iter(discarded)
            .zip(objects)
            .map_par(|par, (mut live, &(object, _))| {
                for (i, kept) in live.iter_mut().enumerate() {
                    *kept = !*kept && !object.ignored_by_patch(i);
                }
                let eh = object
                    .elf
                    .find(b".eh_frame")
                    .map(|index| {
                        bald_elf_replace_live::select(
                            par,
                            object,
                            index,
                            &|section| live.get(section) == Some(&true),
                            pic,
                        )
                    })
                    .transpose()?;
                Ok((live, eh))
            })
            .collect();
    }
    let mut roots: Vec<Vec<usize>> = Vec::with_capacity(objects.len());
    let mut definers = FxHashMap::default();
    for (k, (object, old)) in objects.iter().enumerate() {
        let mut exported = vec![false; object.elf.sections.len()];
        for (name, &(section, _, _, _)) in &definitions[k].defined {
            exported[section] |= options.exports.is_some_and(|added| added.contains(name));
            definers.entry(name.as_slice()).or_insert((k, section));
        }
        // A group an unchanged object takes over is kept for its names, which
        // objects the patch leaves alone use.
        let taken = |i: usize| {
            object.group_of[i].is_some_and(|group| old.takes.contains(object.groups[group].signature))
                && old.present.as_ref().is_some_and(|present| !present.contains_key(&i))
        };
        roots.push(
            (0..object.elf.sections.len())
                .filter(|&i| !object.ignored_by_patch(i) && !discarded[k][i])
                .filter(|&i| old.present.is_none() || taken(i))
                .filter(|&i| {
                    old.gc_live.is_some()
                        || !options.gc
                        || !definitions[k].pinned_in[i].is_empty()
                        || exported[i]
                        || object.intrinsic_gc_root(i)
                })
                .collect(),
        );
    }
    let uses = |k: usize, section: usize, ask: bald_elf_replace_settle::Ask<'_>| {
        let object = objects[k].0;
        for rela in object.applied_relocations_of(par, section, image.tls_calls) {
            let index = rela.sym as usize;
            if object.symbols.get(index).is_none_or(|symbol| symbol.binding() == bald_elf_types::STB_LOCAL) {
                continue;
            }
            if let Some(&(j, at)) = definers.get(object.symbol_name(index))
                && j != k
                && !(objects[j].1.present.as_ref()).is_some_and(|p| p.contains_key(&at))
            {
                ask(j, at);
            }
        }
    };
    bald_elf_replace_settle::settle(
        par,
        roots,
        &bald_elf_replace_settle::Kept {
            keep: &|par, k, roots| {
                let (object, old) = objects[k];
                let present = |section: usize| old.present.as_ref().is_some_and(|p| p.contains_key(&section));
                // A global this object's definition of lost to another's keeps that other.
                let follows = |at: usize| {
                    let symbol = object.symbols[at];
                    let local = symbol.binding() == bald_elf_types::STB_LOCAL || !symbol.in_section();
                    local || definitions[k].defined.contains_key(object.symbol_name(at))
                };
                bald_elf_replace_live::with_unwind(
                    par,
                    object,
                    (&discarded[k], &present),
                    roots.to_vec(),
                    &follows,
                    pic,
                )
            },
            sections: &|k| objects[k].0.elf.sections.len(),
            has: &|live: &Live, section| live.0[section],
            uses: &uses,
            whole: &|_, _, _| {},
        },
    )
}
#[allow(clippy::too_many_arguments)]
fn lay_out(
    par: &bald_par::Par,
    (object, old): (&Object<'_>, &Old),
    pinned: &FxHashMap<Vec<u8>, Pinned>,
    definitions: Definitions,
    mut live: Vec<bool>,
    eh: Option<Selected>,
    areas: &mut Areas,
    plan: &mut Plan,
    reused: &mut bald_elf_replace_spans::Taken,
    (image, options, released): (&Image<'_>, &Options<'_>, &dyn Fn(u64, u64) -> bool),
) -> Result<Laid, String> {
    let sections = object.elf.sections.len();
    let eh_section = object.elf.find(b".eh_frame");
    let Definitions { pinned_in, defined } = definitions;
    if pinned_in
        .iter()
        .any(|pins| bald_elf_replace_object::aliases::conflict(pins.iter().map(|&(value, pin)| (value, pin.address))))
    {
        return Err("new aliases had distinct addresses in the image".into());
    }
    let identity = bald_elf_replace_object::identity::Proof::new(object, image.tls_calls);
    let k = plan.objects.len();
    if old.present.is_none() && plan.template.is_none() {
        let owned = (old.ranges.as_slice(), old.tls.as_slice());
        plan.retemplate |= bald_elf_replace_tls::same_template(object, &live, owned, image, old.tls_shape).is_err();
    }
    // Pinned sections that still fit need no inventory of unnamed places.
    let mut own = std::cell::LazyCell::new(|| {
        bald_elf_replace_own::places(&image.elf, old.replaced(), old.globals.values().map(|pin| pin.address))
    });
    // An initializer section that is laid out is one the link has: each
    // goes where the object's had its place among the others'.
    let kinds = [bald_elf_types::SHT_INIT_ARRAY, bald_elf_types::SHT_FINI_ARRAY, bald_elf_types::SHT_PREINIT_ARRAY];
    let arrays: Vec<(u64, usize)> =
        kinds.iter().flat_map(|&kind| slots(image, object, old, kind, (&|i| live[i], options.several))).collect();
    let mut address = vec![None; sections];
    let owns = bald_elf_replace_spans::holding(old.ranges.iter().map(|&(at, size, _)| (at, size)));
    let mut verify = Vec::new();
    let mut moved = vec![false; sections];
    let mut left: FxHashSet<(usize, u64)> = FxHashSet::default();
    // Where the names are that move with what they name.
    let movable: FxHashSet<u64> = options.unfold.iter().filter_map(|name| Some(pinned.get(name)?.address)).collect();
    for i in 0..sections {
        // What an unchanged object has in the image stays as it is.
        if let Some(&at) = old.present.as_ref().and_then(|p| p.get(&i)) {
            address[i] = Some(arrays::now(&plan.arrays, at));
            live[i] = false;
            continue;
        }
        // So does what the link folded into another object's section,
        // while it is still what is there: what it refers to may have moved.
        let unfolded = |i: usize| defined.iter().any(|(name, &(at, ..))| at == i && options.unfold.contains(name));
        if let Some(&at) = old.folded.get(&i).filter(|_| !unfolded(i)) {
            (address[i], live[i]) = (Some(at), true);
            verify.push(i);
            continue;
        }
        if !live[i] || object.ignored_by_patch(i) {
            live[i] &= !object.ignored_by_patch(i);
            continue;
        }
        let section = object.elf.sections[i];
        if section.flags & SHF_TLS != 0 {
            if old.present.is_some() {
                return Err("an unchanged object's thread-local data would be added".into());
            }
            let pins: Vec<(u64, u64, u64)> = (pinned_in[i].iter()).map(|&(v, p)| (v, p.address, p.room)).collect();
            let owned: Vec<(u64, u64, bool)> =
                (old.ranges.iter().copied()).chain(old.tls.iter().map(|&(at, size)| (at, size, false))).collect();
            // In the template laid out afresh, or where it was; and if it
            // has no place there, the template is to be laid out afresh.
            let placed = plan.thread_local.get(&(k, i)).copied().filter(|_| plan.template.is_some());
            let placed = placed.or_else(|| bald_elf_replace_tls::place(par, object, i, &owned, &pins, image).ok());
            plan.retemplate |= placed.is_none();
            address[i] = Some(placed.unwrap_or(0));
            continue;
        }
        if image.pie && section.align > image.elf.load_align() {
            return Err("more alignment than the image is loaded at needs a full link".into());
        }
        let name = object.section_name(i);
        let identifier = bald_elf_types::is_c_identifier(name);
        // What an unchanged object has in a section ordered by place is
        // the same size, and goes where it is.
        let arrayed = matches!(
            section.kind,
            bald_elf_types::SHT_INIT_ARRAY | bald_elf_types::SHT_FINI_ARRAY | bald_elf_types::SHT_PREINIT_ARRAY
        );
        let was = old.was.as_ref().and_then(|was| was.get(&i)).copied();
        // So does a section others were folded into: the bytes are theirs.
        let held = |at: u64| old.held.iter().any(|&(start, size)| start <= at && at - start < size.max(1));
        let named = identifier || bald_elf_replace_elf::custom::is_custom(name, section.flags);
        let relaid = arrays::placed(&plan.arrays, k, i);
        if let Some(at) = relaid.or(was.filter(|&at| arrayed || object.ordered(i) || named || held(at))) {
            address[i] = Some(at);
            reused.push((at, section.size));
            continue;
        }
        // An array of initializers keeps its place among the others'.
        if let Some(&(at, _)) = arrays.iter().find(|&&(_, section)| section == i) {
            address[i] = Some(at);
            reused.push((at, section.size));
            continue;
        }
        // So is one that follows another section's place.
        if object.ordered(i) || named || section.flags & bald_elf_types::SHF_LINK_ORDER != 0 {
            return Err(format!(
                "{} is ordered by its place in the image",
                String::from_utf8_lossy(object.section_name(i))
            ));
        }
        let zeroed = section.kind == SHT_NOBITS || object.section_name(i).starts_with(b".bss");
        let told = old.zeroed && section.kind == SHT_NOBITS && section.size != 0;
        if old.present.is_some() && section.flags & SHF_WRITE != 0 && zeroed && !told {
            return Err(format!(
                "an unchanged object's writable data would be added: {}",
                String::from_utf8_lossy(object.section_name(i))
            ));
        }
        let executable = section.flags & SHF_EXECINSTR != 0;
        // `ld.lld` refuses the mergeable ones.
        if section.flags & SHF_WRITE != 0 && (executable || section.flags & bald_elf_types::SHF_MERGE != 0) {
            return Err("writable sections with code or mergeable data need a full link".into());
        }
        let shared = pinned_in[i].iter().any(|(_, pinned)| pinned.shared);
        // A definition folding put at an address that is other sections'
        // too is most often what it was: then it stays there, unwritten,
        // and the patch is checked to have the image's bytes for it.
        if let Some(&(value, pinned)) = pinned_in[i].first().filter(|_| shared) {
            let base = pinned.address.wrapping_sub(value);
            let consistent = pinned_in[i].iter().all(|&(v, p)| p.shared && p.address == base.wrapping_add(v));
            if consistent && !unfolded(i) && section.kind != SHT_NOBITS {
                address[i] = Some(base);
                verify.push(i);
                continue;
            }
        }
        if let Some(&(value, pinned)) = pinned_in[i].first().filter(|_| !shared) {
            let base = pinned.address.wrapping_sub(value);
            let consistent = pinned_in[i].iter().all(|&(v, p)| p.address == base.wrapping_add(v));
            let permits = image.elf.segments.iter().any(|segment| {
                segment.kind == bald_elf_types::PT_LOAD
                    && segment.vaddr <= base
                    && base.saturating_add(section.size) <= segment.vaddr.saturating_add(segment.memsz)
                    && (section.flags & SHF_WRITE == 0 || segment.flags & bald_elf_types::PF_W != 0)
                    && (!executable || segment.flags & bald_elf_types::PF_X != 0)
            });
            let owned =
                base.checked_add(section.size).is_some() && (owns(base, section.size) || released(base, section.size));
            let fits = bald_elf_replace_object::identity::protection(object, i, base, &image.elf)
                && consistent
                && owned
                && base % section.align.max(1) == 0
                && permits
                && pinned_in[i].iter().all(|&(v, p)| v <= section.size && section.size - v <= p.room);
            let free = !reused.meets(base, section.size);
            if fits && free {
                address[i] = Some(base);
                reused.push((base, section.size));
                continue;
            }
        }
        // What the loader protects once relocated goes where it does so.
        let area = if executable {
            &mut areas.code
        } else if section.flags & SHF_WRITE != 0 && areas.relro.end() != 0 && name.starts_with(b".data.rel.ro") {
            &mut areas.relro
        } else if section.flags & SHF_WRITE != 0 {
            &mut areas.data
        } else {
            &mut areas.rodata
        };
        // Where the object had such a section that no name pins, or new room.
        let kinds = bald_elf_replace_own::kinds(object, i);
        let bytes = zeroed && section.kind != SHT_NOBITS;
        let again = if bytes || section.size == 0 { None } else { own.take(kinds, section.size, section.align) };
        let at = match again {
            Some(at) => at,
            None => area.take(section.size, section.align)?,
        };
        if again.is_some() {
            reused.push((at, section.size));
        }
        address[i] = Some(at);
        // A function leaves a jump where it was. One that cannot (no room, or
        // its address is known otherwise than by its name) moves as data does
        // and its users are laid out again (`left`); so does all once folded.
        let (thunk_size, mut jumps) = (image.thunk_size(), Vec::new());
        let mut jump = |&(value, pinned): &(u64, Pinned)| {
            // Another name of the same function (a constructor's two) shares its jump.
            let (here, far) = ((pinned.address, value), |a: u64| a.abs_diff(pinned.address) >= thunk_size);
            let apart = |&(a, v): &(u64, u64)| (a, v) == here || far(a);
            let clear = !reused.meets(pinned.address, thunk_size) && jumps.iter().all(apart);
            jumps.push((pinned.address, value));
            let jumps = pinned.function && !options.interior && !movable.contains(&pinned.address);
            (jumps && executable && pinned.room >= thunk_size && clear)
                && pinned.address.wrapping_sub(value) % section.align.max(1) == 0
                && identity.prove(par, i, value).is_ok()
        };
        moved[i] = shared || old.folded.contains_key(&i);
        // Exact GC covers the input population. Rebind its callers when a
        // function grows so every surviving relocation uses the published symbol.
        let jumped: Vec<bool> =
            pinned_in[i].iter().map(|pin| old.gc_live.is_none() && !moved[i] && jump(pin)).collect();
        for (&(value, pinned), jumped) in pinned_in[i].iter().zip(jumped).filter(|_| !moved[i]) {
            if jumped && !reused.meets(pinned.address, thunk_size) {
                plan.thunks.push((pinned.address, at + value));
                reused.push((pinned.address, thunk_size));
            } else if !jumped {
                left.insert((i, value));
            }
        }
    }
    let mut names = FxHashMap::default();
    for (name, (section, value, (function, weak, visibility), size)) in defined {
        let Some(base) = address.get(section).copied().flatten() else {
            continue;
        };
        // Pinned names keep their address; new and moved ones follow their section.
        let pin = pinned.get(&name);
        // What is left at a shared address is the other sections'.
        let goes = moved[section] || left.contains(&(section, value));
        let alias = || pinned_in[section].iter().find(|(v, _)| *v == value).map(|(_, p)| p);
        let afresh = plan.template.is_some() && object.elf.sections[section].flags & SHF_TLS != 0;
        let placed = (base + value, object.elf.sections[section].size.saturating_sub(value));
        let entry = Pinned::publish(pin, alias, goes, afresh, placed);
        if let Some((old_address, room)) = entry.retired {
            plan.moved.push((name.clone(), old_address, room));
        }
        let (address, room, shared) = (entry.address, entry.room, entry.shared);
        names.insert(name, Pinned { address, room, function, size, weak, visibility: Some(visibility), shared });
    }
    plan.defined.push(names);
    // Their unwind records are the image's already.
    let eh = match eh_section.filter(|_| !verify.is_empty() && eh.is_some()) {
        Some(index) => Some({
            bald_elf_replace_live::select(
                par,
                object,
                index,
                &|section| live[section] && !verify.contains(&section),
                image.pie,
            )
        }?),
        None => eh,
    };
    let eh = eh_section.map(|index| UnwindSection { index, selected: eh });
    Ok(Laid { live, address, targets: Vec::new(), eh, verify })
}
