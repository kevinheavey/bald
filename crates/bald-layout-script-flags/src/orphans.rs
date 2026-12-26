//! Allocation and load classes for unclaimed inputs sharing a script name.
use bald_elf_types::{EM_PPC, EM_PPC64, EM_X86_64, SHF_ALLOC, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS};
use bald_input_types::FileRef;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_partial_sections::classes::Repeated;
use bald_layout_script_types::OutSecs;
use bald_par::Once;
use bald_script_claim::{Claim, FileClaims};
use bald_script_sections::{Place, SecCommand, Sections};
use rustc_hash::FxHashMap;

/// Whether a section is allocated and loaded, and its type.
type InputClass = (bool, bool, u32);

/// What an orphan of its name finds in a description, once GNU ld has run its
/// body.
#[derive(Clone, Copy, PartialEq)]
enum Class {
    /// Nothing: no section was made.
    Unused,
    /// A section without flags, which only assignments made. It takes any.
    Open,
    /// Only data statements, with the type the name implies, or 0.
    Data(u32),
    Of(InputClass),
}

struct Description<'a> {
    command: usize,
    output: &'a bald_script_sections::OutputSection,
    class: Once<Class>,
}

/// Where the script's descriptions of an orphan's name leave it.
enum Host {
    /// The one section of that name, described or not.
    Named,
    /// This one of several descriptions.
    Command(usize),
    /// A section of its own: GNU ld found no description of its class.
    Separate,
}

pub struct Classes<'a, 'link> {
    script: &'a Sections,
    files: &'a [FileRef<'link>],
    discarded: &'a [Option<Vec<bool>>],
    /// Built only when an input is left unclaimed.
    names: Once<FxHashMap<&'a [u8], Vec<Description<'a>>>>,
    /// By the rank of the input pattern that takes them.
    held: Once<Vec<Option<Held>>>,
}
/// What an input pattern takes.
#[derive(Clone, Copy)]
struct Held {
    /// The first input's place among all, and its type.
    first: (usize, u32),
    allocated: bool,
    loaded: bool,
}
impl<'a, 'link> Classes<'a, 'link> {
    pub fn new(script: &'a Sections, files: &'a [FileRef<'link>], discarded: &'a [Option<Vec<bool>>]) -> Self {
        Self { script, files, discarded, names: Default::default(), held: Default::default() }
    }
    fn held(&self) -> &[Option<Held>] {
        self.held.get_or_init(|| {
            let mut held: Vec<Option<Held>> = Vec::new();
            let mut place = 0;
            for (fi, file) in self.files.iter().enumerate() {
                let mut claims = FileClaims::new(self.script, file.origin.source(file.name));
                for (si, input) in file.sections.iter().enumerate().skip(1) {
                    if self.discarded[fi].as_ref().is_some_and(|mask| mask[si]) {
                        continue;
                    }
                    if let Some(Place::Into { rank, .. }) = claims.place(file.section_name(input), input.sh_flags) {
                        if held.len() <= rank.index() {
                            held.resize(rank.index() + 1, None);
                        }
                        let entry = held[rank.index()].get_or_insert(Held {
                            first: (place, input.sh_type),
                            allocated: false,
                            loaded: false,
                        });
                        entry.allocated |= input.sh_flags & SHF_ALLOC != 0;
                        entry.loaded |= input.sh_flags & SHF_ALLOC != 0 && input.sh_type != SHT_NOBITS;
                        place += 1;
                    }
                }
            }
            held
        })
    }
    // BFD compares allocation, load and the ELF type before final emission.
    // A retyped initialized description can still have SHT_NULL at that point.
    // Resolve actual input classes only for a colliding orphan.
    fn class(&self, description: &Description<'_>) -> Class {
        *description.class.get_or_init(|| {
            let output = description.output;
            let data = output.body.iter().any(|item| matches!(item, SecCommand::Data(_)));
            let assigned = output.body.iter().any(|item| matches!(item, SecCommand::Assign(_)));
            if output.noload && (data || assigned) {
                return Class::Of((data, false, 0));
            }
            let empty = if assigned { Class::Open } else { Class::Unused };
            let specs = output.body.iter().filter_map(SecCommand::input);
            let held: Vec<_> = specs.filter_map(|spec| *self.held().get(spec.rank.index())?).collect();
            let first_type = held.iter().map(|held| held.first).min().map(|(_, kind)| kind);
            let allocated = held.iter().any(|held| held.allocated);
            let loaded = held.iter().any(|held| held.loaded);
            if output.noload {
                return first_type.map_or(empty, |_| Class::Of((allocated, false, 0)));
            }
            if !output.nonalloc {
                // ld types `.init_array` and its kin by name, whatever fills them.
                let typed = |kind| bald_gnu_section_policy::array_type(output.name.as_bytes(), kind);
                return match first_type {
                    Some(kind) => Class::Of((allocated, loaded, typed(kind))),
                    None if data => Class::Data(self.data_type(output.name.as_bytes())),
                    None => empty,
                };
            }
            if let Some(kind) = first_type {
                Class::Of((false, loaded, if allocated { 0 } else { kind }))
            } else if data {
                Class::Of((false, false, 0))
            } else {
                empty
            }
        })
    }
    /// The type BFD's special-section tables give a section of data statements.
    /// One of another name has none yet when GNU ld places orphans.
    fn data_type(&self, name: &[u8]) -> u32 {
        let machine = self.files.first().map_or(0, |file| file.e_machine);
        let family = |base: &[u8]| name.strip_prefix(base).is_some_and(|rest| rest.is_empty() || rest[0] == b'.');
        let powerpc = match machine {
            EM_PPC => family(b".sdata") || family(b".sdata2"),
            EM_PPC64 => family(b".sdata") || matches!(name, b".toc" | b".toc1"),
            _ => false,
        };
        if name.starts_with(b".note") {
            SHT_NOTE
        } else if powerpc {
            SHT_PROGBITS
        } else {
            let large = if machine == EM_X86_64 { 0x1000_0000 } else { 0 };
            bald_gnu_section_policy::partial_space(name, large).map_or(0, |(_, kind)| kind)
        }
    }
    /// LLD gives an orphan to the first description of its name. GNU ld gives
    /// it to the first that holds inputs of its class or only assigns symbols,
    /// else to the last that is unused. Input order must not decide between
    /// them. A lone description of data also takes ordinary data here.
    fn host(&self, name: &[u8], class: InputClass, lld: bool) -> Host {
        let names = self.names.get_or_init(|| {
            let mut names: FxHashMap<_, Vec<_>> = FxHashMap::default();
            for (command, item) in self.script.commands().iter().enumerate() {
                if let Some(output) = item.output()
                    && !self.script.dropped(command)
                {
                    let description = Description { command, output, class: Once::new() };
                    names.entry(output.name.as_bytes()).or_default().push(description);
                }
            }
            names
        });
        let Some(descriptions) = names.get(name) else {
            return Host::Named;
        };
        let host = if lld {
            descriptions.first()
        } else {
            let takes = |description: &&Description<'_>| match self.class(description) {
                Class::Unused => false,
                Class::Open => true,
                Class::Data(kind) => {
                    class == (true, true, kind) || descriptions.len() == 1 && class == (true, true, SHT_PROGBITS)
                }
                Class::Of(held) => held == class,
            };
            let unused = |description: &&Description<'_>| self.class(description) == Class::Unused;
            descriptions.iter().find(takes).or_else(|| descriptions.iter().rfind(unused))
        };
        match host {
            None => Host::Separate,
            Some(_) if descriptions.len() == 1 => Host::Named,
            Some(description) => Host::Command(description.command),
        }
    }
    /// The one of several descriptions that takes an orphan of a partial link
    /// in GNU mode.
    pub fn partial(&self, outputs: &mut OutSecs, name: &[u8], flags: u64, kind: u32) -> Option<OutputSectionId> {
        // `-r` keeps differing SHF_MASKOS and SHF_MASKPROC flags apart.
        if outputs.append_descriptions || flags & 0xfff0_0000 != 0 {
            return None;
        }
        let Host::Command(command) = self.host(name, input_class(flags, kind), false) else { return None };
        Some(outputs.get_script_sec(name, flags, kind, command))
    }
    pub fn section(&self, outputs: &mut OutSecs, name: &[u8], flags: u64, kind: u32, lld: bool) -> OutputSectionId {
        self.section_in(outputs, &mut Repeated::unindexed(), (name, flags, kind), lld)
    }
    /// As [`Self::section`], with what the link has found so far.
    pub fn section_in(
        &self,
        outputs: &mut OutSecs,
        repeated: &mut Repeated,
        (name, flags, kind): (&[u8], u64, u32),
        lld: bool,
    ) -> OutputSectionId {
        // GNU ld's default script, which an INSERT script only adds to, claims
        // these inputs: they are no orphans and join its statement whatever
        // their class is.
        let claimed = outputs.append_descriptions && bald_layout_default_names::named_by_default_script(name);
        if (self.script.default_precedes || claimed) && !lld {
            let usual = |outputs: &mut OutSecs| outputs.get_default_sec(name, flags, kind);
            return repeated.section(outputs, (name, flags, kind), true, usual);
        }
        match self.host(name, input_class(flags, kind), lld) {
            Host::Named if lld => return outputs.get_sec_for(name, flags, kind, lld),
            Host::Named => {
                return repeated
                    .section(outputs, (name, flags, kind), false, |outputs| outputs.get_sec(name, flags, kind));
            }
            Host::Command(command) => return outputs.get_script_sec(name, flags, kind, command),
            Host::Separate => {}
        }
        let same = |o: &OutputSection| {
            !o.script_name_primary
                && o.script_index().is_none()
                && (o.flags & SHF_ALLOC) == (flags & SHF_ALLOC)
                && (o.sh_type == SHT_NOBITS) == (kind == SHT_NOBITS)
        };
        if let Some(index) = repeated.first(outputs, name, same) {
            return index;
        }
        let index = outputs.add_unique(name, flags, kind);
        outputs.secs[index].script_name_primary = false;
        index
    }
}

fn input_class(flags: u64, kind: u32) -> InputClass {
    (flags & SHF_ALLOC != 0, flags & SHF_ALLOC != 0 && kind != SHT_NOBITS, kind)
}

/// GNU's x86 backends create empty tables before orphan placement. They
/// participate in LMA propagation even when their headers are later stripped.
pub fn add_backend_tables(script: &Sections, outputs: &mut OutSecs, machine: u16, disabled: bool) {
    use bald_elf_types::{EM_386, EM_X86_64, SHF_WRITE, SHT_PROGBITS, SHT_REL, SHT_RELA};
    if disabled || script.insert().is_some() || !matches!(machine, EM_386 | EM_X86_64) {
        return;
    }
    let (rel, kind, align): (&[u8], _, _) =
        if machine == EM_X86_64 { (b".rela.dyn", SHT_RELA, 8) } else { (b".rel.dyn", SHT_REL, 4) };
    for (name, flags, kind) in [
        (&b".got"[..], SHF_ALLOC | SHF_WRITE, SHT_PROGBITS),
        (&b".got.plt"[..], SHF_ALLOC | SHF_WRITE, SHT_PROGBITS),
        (&b".igot.plt"[..], SHF_ALLOC | SHF_WRITE, SHT_PROGBITS),
        (rel, SHF_ALLOC, kind),
    ] {
        if outputs.secs.iter().any(|o| o.name.as_ref() == name) || script.claim_linker_made(name).is_some() {
            continue;
        }
        let index = outputs.get_sec(name, flags, kind);
        outputs.secs[index].set_generated_alignment(align);
    }
}
