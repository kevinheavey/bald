//! Allocation and load classes for unclaimed inputs sharing a script name.
use bald_elf_types::{SHF_ALLOC, SHT_NOBITS};
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;
use bald_par::Once;
use bald_script_claim::Claim;
use bald_script_sections::{Place, SecCommand, Sections};
use rustc_hash::FxHashMap;

struct Description<'a> {
    command: usize,
    output: &'a bald_script_sections::OutputSection,
    class: Once<Option<(bool, bool, u32)>>,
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
}
impl<'a, 'link> Classes<'a, 'link> {
    pub fn new(script: &'a Sections, files: &'a [FileRef<'link>], discarded: &'a [Option<Vec<bool>>]) -> Self {
        Self { script, files, discarded, names: Default::default() }
    }
    // BFD compares allocation, load and the ELF type before final emission.
    // A retyped initialized description can still have SHT_NULL at that point.
    // Resolve actual input classes only for a colliding orphan.
    fn class(&self, description: &Description<'_>) -> Option<(bool, bool, u32)> {
        *description.class.get_or_init(|| {
            let output = description.output;
            let data = output.body.iter().any(|item| matches!(item, SecCommand::Data(_)));
            let assigned = output.body.iter().any(|item| matches!(item, SecCommand::Assign(_)));
            if output.noload && (data || assigned) {
                return Some((data, false, 0));
            }
            let specs: Vec<_> = output
                .body
                .iter()
                .filter_map(|item| match item {
                    SecCommand::Input(spec) => Some(spec.rank),
                    SecCommand::Assign(_) | SecCommand::Data(_) | SecCommand::Fill(_) => None,
                })
                .collect();
            let mut first_type = None;
            let mut allocated = false;
            let mut loaded = false;
            if !specs.is_empty() {
                for (fi, file) in self.files.iter().enumerate() {
                    for (si, input) in file.sections.iter().enumerate().skip(1) {
                        if self.discarded[fi].as_ref().is_some_and(|mask| mask[si]) {
                            continue;
                        }
                        if let Some(Place::Into { rank, .. }) =
                            self.script.place(file.origin.source(file.name), file.section_name(input), input.sh_flags)
                            && specs.contains(&rank)
                        {
                            first_type.get_or_insert(input.sh_type);
                            allocated |= input.sh_flags & SHF_ALLOC != 0;
                            loaded |= input.sh_flags & SHF_ALLOC != 0 && input.sh_type != SHT_NOBITS;
                        }
                    }
                }
            }
            if output.noload {
                return first_type.map(|_| (allocated, false, 0));
            }
            if !output.nonalloc {
                // ld types `.init_array` and its kin by name, whatever fills them.
                let typed = |kind| bald_gnu_section_policy::array_type(output.name.as_bytes(), kind);
                return first_type
                    .map(|kind| (allocated, loaded, typed(kind)))
                    .or_else(|| data.then_some((true, true, typed(bald_elf_types::SHT_PROGBITS))));
            }
            if let Some(kind) = first_type {
                Some((false, loaded, if allocated { 0 } else { kind }))
            } else {
                data.then_some((false, false, 0))
            }
        })
    }
    /// LLD gives an orphan to the first description of its name. GNU ld gives
    /// it to the first that holds inputs of its class, else to the last that
    /// holds none. Input order must not decide between them.
    fn host(&self, name: &[u8], class: (bool, bool, u32), lld: bool) -> Host {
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
            let unused = |description: &&Description<'_>| self.class(description).is_none();
            (descriptions.iter().find(|description| self.class(description) == Some(class)))
                .or_else(|| descriptions.iter().rfind(unused))
        };
        match host {
            None => Host::Separate,
            Some(_) if descriptions.len() == 1 => Host::Named,
            Some(description) => Host::Command(description.command),
        }
    }
    pub fn section(&self, outputs: &mut OutSecs, name: &[u8], flags: u64, kind: u32, lld: bool) -> OutputSectionId {
        // GNU ld's default script, which an INSERT script only adds to, claims
        // these inputs: they are no orphans and join its statement whatever
        // their class is.
        let claimed = outputs.append_descriptions && bald_layout_default_names::named_by_default_script(name);
        if (self.script.default_precedes || claimed) && !lld {
            return outputs.get_default_sec(name, flags, kind);
        }
        let class = (flags & SHF_ALLOC != 0, flags & SHF_ALLOC != 0 && kind != SHT_NOBITS, kind);
        match self.host(name, class, lld) {
            Host::Named => return outputs.get_sec_for(name, flags, kind, lld),
            Host::Command(command) => return outputs.get_script_sec(name, flags, kind, command),
            Host::Separate => {}
        }
        if let Some(index) = outputs.secs.iter().position(|o| {
            o.name.as_ref() == name
                && !o.script_name_primary
                && o.script_index().is_none()
                && (o.flags & SHF_ALLOC) == (flags & SHF_ALLOC)
                && (o.sh_type == SHT_NOBITS) == (kind == SHT_NOBITS)
        }) {
            return OutputSectionId::from_usize_unchecked(index);
        }
        let index = outputs.add_unique(name, flags, kind);
        outputs.secs[index].script_name_primary = false;
        index
    }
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
