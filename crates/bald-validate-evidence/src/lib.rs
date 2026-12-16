//! Requested link semantics and the evidence a successful checker returns.
//! Shared by executable and library checks, independently of the CLI and JSON.
#![forbid(unsafe_code)]
pub mod script;
pub mod static_link;

/// These facts come from the invocation, never from the image.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options<'a> {
    /// Captured script and debug-output policy for command validation.
    pub invocation: Option<&'a bald_validate_invocation::Invocation>,
    pub icf: Option<bald_validate_invocation::Icf>,
    pub keep_unique: &'a [&'a [u8]],
    pub stripped: bool,
    pub emit_relocs: bool,
    /// Collect unreachable input sections from the entry and explicit retain roots.
    pub gc_sections: bool,
    /// The link uses the ordinary x86-64 incremental text reservation policy.
    pub reserved: bool,
    /// Unstripped incremental code and data with independent placement evidence.
    pub replaced: bool,
    /// Require ET_DYN and check the specified dynamic pointer representation.
    pub pie: Option<bald_validate_pie::Mode>,
    pub driver: Option<bald_validate_invocation::Driver>,
    pub execstack: Option<bool>,
    pub build_id: bald_validate_build_id::BuildId,
    pub eh_frame_hdr: bool,
    pub text: Option<u64>,
    pub data: Option<u64>,
}

impl<'a> Options<'a> {
    pub fn packed_crt(&self) -> bool {
        self.reserved
            && self.driver == Some(bald_validate_invocation::Driver::Gnu)
            && !self.replaced
            && self.eh_frame_hdr
    }

    pub fn check_layout(&self, client: bool) -> Result<(), String> {
        if self.icf.is_none() && !self.keep_unique.is_empty() {
            return Err("--keep-unique requires explicit ICF mode".into());
        }
        if let Some(mode) = self.icf
            && client
            && (mode != bald_validate_invocation::Icf::All
                || self.driver != Some(bald_validate_invocation::Driver::Lld)
                || self.stripped
                || self.reserved
                || self.replaced)
        {
            return Err("hosted folding requires --icf=all and a full, unstripped LLD link".into());
        }
        if self.pie.is_some() && (self.replaced || self.text.is_some() || self.data.is_some()) {
            return Err("PIE with re-placement or fixed bases".into());
        }
        if self.replaced && (self.reserved || self.stripped) {
            return Err("re-placement needs unstripped output and no fixed slots".into());
        }
        let gnu = self.driver == Some(bald_validate_invocation::Driver::Gnu);
        if self.emit_relocs && (client || self.reserved || self.replaced || self.stripped && !gnu) {
            return Err("retained records need a full standalone link and GNU mode if stripped".into());
        }
        if self.pie.is_some() && self.eh_frame_hdr && self.reserved {
            return Err("reserved PIE unwind search table".into());
        }
        Ok(())
    }

    pub fn direct_client(&self) -> Result<(Self, bald_validate_pie::Mode), String> {
        if self.emit_relocs
            || self.icf.is_some()
            || self.text.is_some()
            || self.data.is_some()
            || self.gc_sections && !(self.replaced || self.reserved)
            || self.eh_frame_hdr
        {
            return Err("unsupported direct client layout".into());
        }
        let mode = self.pie.unwrap_or(bald_validate_pie::Mode::Rela);
        let opts = Options { pie: None, ..*self };
        Ok((opts, mode))
    }

    pub fn command(cmd: &'a bald_validate_invocation::Invocation, keep_unique: &'a [&'a [u8]]) -> Self {
        Self {
            invocation: Some(cmd),
            reserved: cmd.incremental,
            icf: cmd.icf,
            keep_unique,
            stripped: cmd.stripped,
            emit_relocs: cmd.emit_relocs,
            gc_sections: cmd.gc_sections,
            driver: Some(cmd.driver),
            execstack: cmd.execstack,
            build_id: cmd.build_id,
            eh_frame_hdr: cmd.eh_frame_hdr,
            pie: (cmd.pie || cmd.shared && cmd.relr).then_some(if cmd.relr {
                bald_validate_pie::Mode::Relr
            } else {
                bald_validate_pie::Mode::Rela
            }),
            ..Options::default()
        }
    }
}

/// Evidence returned by the checking path. Even an absent note, unwind table
/// or TLS module has a policy to check on a final image.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Checks {
    pub build_id: bool,
    pub protections: bool,
    pub tls: bool,
    pub versions: bool,
    pub unwind: bool,
    pub contributions: bool,
    pub collection: bool,
    pub folding: bool,
    pub retained: bool,
    pub dynamic: bool,
    pub stripped_copy: bool,
}

/// Nonempty input contributions, checked relocation fields and contributed bytes
/// (including zero fill, excluding padding). Returned only after complete coverage.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    pub checks: Checks,
    /// Checked (VA, length) pairs inside incremental extension sections.
    pub extensions: Vec<(u64, u64)>,
    pub sections: usize,
    pub fields: usize,
    pub checked: bald_validate_got::Inventory,
    pub bytes: u64,
    /// Live unwind descriptions, checked separately from ordinary contributions.
    pub frames: usize,
    /// Distinct dynamic relocations, including static startup IRELATIVE writes.
    pub dynamic_fields: usize,
    pub retained_fields: usize,
    pub partial_symbols: Option<usize>,
    /// Number of additional functions sharing a checked placement.
    pub folded: usize,
    /// Non-allocated input DWARF outside the checked runtime image.
    pub excluded_debug: bald_validate_bindings::debug::Exclusions,
}

impl Coverage {
    /// The last switch controls GOTPCREL(X) rewrites. TLS model transitions
    /// have their own rules and do not participate in this option.
    pub fn check_relaxation(&self, cmd: Option<&bald_validate_invocation::Invocation>) -> Result<(), String> {
        let Some(cmd) = cmd else { return Ok(()) };
        let last = cmd.unchecked.iter().map(String::as_str).rfind(|s| matches!(*s, "--relax" | "--no-relax"));
        if last == Some("--no-relax") {
            for (&kind, uses) in &self.checked {
                if bald_validate_got::is_got(kind)
                    && !bald_validate_got::is_gottpoff(kind)
                    && (uses.contains_key("direct") || uses.contains_key("immediate"))
                {
                    return Err(format!("relaxed GOT relocation type {kind} under --no-relax"));
                }
            }
        }
        Ok(())
    }

    pub fn summary(&self) -> String {
        if let Some(symbols) = self.partial_symbols {
            return format!(
                "verified {} contributions, {} retained relocations, {} bytes, {} symbols",
                self.sections, self.retained_fields, self.bytes, symbols
            );
        }
        let mut message = format!(
            "verified {} contributions, {} relocation fields, {} bytes, {} unwind records, {} dynamic fields, {} retained relocations",
            self.sections, self.fields, self.bytes, self.frames, self.dynamic_fields, self.retained_fields
        );
        if self.checks.stripped_copy {
            message.push_str("\nverified stripped copy");
        }
        if self.folded != 0 {
            message.push_str(&format!("\nverified {} folded contributions", self.folded));
        }
        let bald_validate_bindings::debug::Exclusions { sections, fields, bytes } = self.excluded_debug;
        if sections != 0 {
            message.push_str(&format!(
                "\nexcluded {sections} non-allocated input DWARF sections, {fields} relocation fields, {bytes} bytes"
            ));
        }
        message
    }
}

impl From<bald_validate_relocatable::Coverage> for Coverage {
    fn from(partial: bald_validate_relocatable::Coverage) -> Self {
        Self {
            sections: partial.sections,
            retained_fields: partial.fields,
            bytes: partial.bytes,
            partial_symbols: Some(partial.symbols),
            checks: Checks { contributions: true, retained: true, ..Checks::default() },
            ..Self::default()
        }
    }
}

/// Report the input-side owner of a failed executable relocation.
pub fn explain(
    objects: &[bald_validate_elf::Elf<'_>],
    bindings: &bald_validate_bindings::Bindings<'_>,
    file: usize,
    r: &bald_validate_elf::Rela,
) -> String {
    let obj = &objects[file];
    let s = &obj.sections[r.section];
    let sym = obj.symbols[r.symbol];
    let name = String::from_utf8_lossy(sym.name);
    let section = String::from_utf8_lossy(s.name);
    let mut context = format!(", {section} symbol {name:?}");
    if let Ok(Some((owner, row))) = bindings.target(file, r.symbol, sym) {
        let definition = objects[owner].symbols[row];
        context.push_str(&format!(
            ", definition input {owner}, symbol {row}, section {} + {:#x}",
            definition.section, definition.value
        ));
    }
    context
}

pub mod pie;
