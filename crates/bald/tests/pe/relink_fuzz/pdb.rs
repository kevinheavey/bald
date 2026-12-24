//! Whether a patched PDB holds the records a fresh link's does.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use bald_test_support_pe::pe::pdb_streams_without_invocation;
use bald_test_support_relink::exec::checked;
use bald_test_support_relink::session::bytes_equal;

/// The GUID by which the image beside `path` names its PDB.
fn guid(path: &Path) -> Option<[u8; 16]> {
    let image = std::fs::read(path.with_extension("exe")).ok()?;
    let at = image.windows(4).position(|bytes| bytes == b"RSDS")? + 4;
    image.get(at..at + 16)?.try_into().ok()
}

/// A file of a link, without the GUID of the link's image. A link that keeps
/// state for patches takes it from its inputs, and others from the PDB. A PDB
/// with another GUID than its image keeps it, and so differs.
fn without_guid(path: &Path) -> Result<Vec<u8>, String> {
    let mut bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if let Some(guid) = guid(path) {
        while let Some(at) = bytes.windows(16).position(|bytes| bytes == guid) {
            bytes[at..at + 16].fill(0);
            if guid == [0; 16] {
                break;
            }
        }
    }
    Ok(bytes)
}

/// Images must agree in every byte but the GUID.
pub(crate) fn image_equal(live: &Path, scratch: &Path) -> Result<(), String> {
    let bytes = bytes_equal(live, scratch);
    if bytes.is_err() && without_guid(live)? == without_guid(scratch)? {
        return Ok(());
    }
    bytes
}

/// A PDB records the invocation that wrote it (lld-link's `* Linker *`
/// module), and the live and scratch links write to different directories:
/// their PDBs must agree in every stream but that record, and the GUID.
pub(crate) fn pdb_equal(live: &Path, scratch: &Path) -> Result<(), String> {
    let bytes = bytes_equal(live, scratch);
    if bytes.is_err() {
        let streams = |path: &Path| without_guid(path).map(|bytes| pdb_streams_without_invocation(&bytes));
        if streams(live)? == streams(scratch)? {
            return Ok(());
        }
    }
    bytes
}

/// One PDB module's records, normalised: its object, its symbol records
/// and its section contributions, each a sorted list of text.
#[derive(Debug, Default, PartialEq, Clone)]
struct ModuleRecords {
    object: String,
    symbols: Vec<String>,
    contributions: Vec<String>,
    /// Its line tables: each block's file, place and rows.
    lines: Vec<String>,
}

/// A section contribution.
pub(crate) struct Place {
    /// The number of the output section, from 1.
    pub(crate) section: u32,
    pub(crate) start: u32,
    pub(crate) size: u32,
    pub(crate) crc: u32,
    /// The output section's name.
    output: String,
    module: String,
    code: bool,
    /// The public names in it, with where.
    publics: BTreeSet<String>,
}

impl Place {
    pub(crate) fn module(&self) -> &str {
        base(&self.module)
    }

    pub(crate) fn is_code(&self) -> bool {
        self.code
    }

    pub(crate) fn is_linker_code(&self) -> bool {
        self.code && self.module.starts_with("* ")
    }

    /// Whether the linker made it: for itself, or from resources or an import
    /// library, which are compared by what the image says of them.
    pub(crate) fn synthetic(&self) -> bool {
        let import = self.module.starts_with("Import:") || self.module().to_lowercase().ends_with(".dll");
        self.module.starts_with("* ") || self.module().ends_with("<resources>") || import
    }

    pub(crate) fn is_tls_directory(&self) -> bool {
        self.publics.iter().any(|name| name.trim_start_matches('_') == "tls_used+0x0")
    }

    /// What it is, in words that hold for any layout.
    pub(crate) fn name(&self) -> String {
        if self.module.starts_with("* ") {
            // Its size depends on the layout, and a patch may add a table where
            // it has room.
            return "the linker's own".into();
        }
        format!("{}'s {} ({} bytes, crc {}) {:?}", self.module(), self.output, self.size, self.crc, self.publics)
    }
}

/// What a PDB says is where.
#[derive(Default)]
pub(crate) struct Places {
    /// The section contributions, by section and start.
    contributions: BTreeMap<(u32, u32), Place>,
    /// The section and offset of each public name.
    pub(crate) publics: BTreeMap<String, (u32, u32)>,
}

impl Places {
    /// Read from a dump with `--modules`, `--section-contribs` and `--publics`.
    fn parse(dump: &str) -> Places {
        let mut places = Places::default();
        let mut names: Vec<String> = Vec::new();
        let mut public = String::new();
        let mut last = None;
        for (part, line) in parts(dump) {
            if part == "modules" && line.starts_with("Mod ") {
                names.push(quoted(line));
            } else if part == "contributions" && line.starts_with("SC[") {
                let field = |name: &str| line.split(name).nth(1).and_then(|s| s.split(',').next()).unwrap_or("");
                let place = line.split(", ").nth(1).and_then(address);
                let (Some((section, start)), Ok(size), Ok(module)) =
                    (place, field("size = ").parse(), field("mod = ").parse::<usize>())
                else {
                    continue;
                };
                last = (size != 0).then_some((section, start));
                if size != 0 {
                    let place = Place {
                        section,
                        start,
                        size,
                        crc: field("data crc = ").parse().unwrap_or(0),
                        output: line.split(']').next().unwrap_or("").to_owned() + "]",
                        module: names.get(module).cloned().unwrap_or_default(),
                        code: false,
                        publics: BTreeSet::new(),
                    };
                    places.contributions.insert((section, start), place);
                }
            } else if part == "contributions"
                && line.contains("IMAGE_SCN_CNT_CODE")
                && let Some(place) = last.and_then(|at| places.contributions.get_mut(&at))
            {
                place.code = true;
            }
        }
        for (part, line) in parts(dump) {
            if part != "publics" {
                continue;
            }
            if line.contains(" | S_PUB32 ") {
                public = quoted(line);
            } else if let Some((section, offset)) = line.split("addr = ").nth(1).and_then(address) {
                places.publics.insert(public.clone(), (section, offset));
                if let Some((_, place)) = places.contributions.range_mut(..=(section, offset)).next_back()
                    && place.section == section
                    && offset - place.start < place.size
                {
                    place.publics.insert(format!("{public}+{:#x}", offset - place.start));
                }
            }
        }
        places
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &Place> {
        self.contributions.values()
    }

    /// The contribution that holds `offset` of a section.
    pub(crate) fn find(&self, section: u32, offset: u32) -> Option<&Place> {
        let (_, place) = self.contributions.range(..=(section, offset)).next_back()?;
        (place.section == section && offset - place.start < place.size).then_some(place)
    }

    /// What is at `offset` of a section: a contribution and where in it.
    pub(crate) fn label(&self, section: u32, offset: u32) -> String {
        match self.find(section, offset) {
            Some(place) if place.module.starts_with("* ") => format!("<{}>", place.name()),
            Some(place) => format!("<{} + {:#x}>", place.name(), offset - place.start),
            None => "<no contribution>".into(),
        }
    }
}

/// The section and offset that `0001:0040` at the start of `text` says.
fn address(text: &str) -> Option<(u32, u32)> {
    let (section, rest) = text.split_once(':')?;
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    Some((section.parse().ok()?, rest[..digits].parse().ok()?))
}

/// A module's name without what tells it from others of the name.
pub(crate) fn base(name: &str) -> &str {
    name.trim_end_matches('+')
}

fn quoted(line: &str) -> String {
    line.split('`').nth(1).unwrap_or("").to_owned()
}

/// The lines of a dump, each with the part it is in.
fn parts(dump: &str) -> impl Iterator<Item = (&'static str, &str)> {
    let mut part = "";
    dump.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with("====")).filter_map(move |line| {
        let heading = match line {
            "Modules" => "modules",
            "Symbols" => "symbols",
            "Section Contributions" => "contributions",
            "Global Symbols" => "globals",
            "Public Symbols" => "publics",
            "Lines" => "lines",
            "Inlinee Lines" => "inlinees",
            _ => return Some((part, line)),
        };
        part = heading;
        None
    })
}

fn dump(pdb: &Path) -> Result<String, String> {
    let arguments = ["dump", "--modules", "--symbols", "--section-contribs", "--globals", "--publics", "-l", "--il"];
    checked(Command::new("llvm-pdbutil").args(arguments).arg(pdb), 120)
}

pub(crate) fn places(pdb: &Path) -> Result<Places, String> {
    let arguments = ["dump", "--modules", "--section-contribs", "--publics"];
    Ok(Places::parse(&checked(Command::new("llvm-pdbutil").args(arguments).arg(pdb), 120)?))
}

/// What `llvm-pdbutil dump` shows of a PDB's modules (by name), their
/// symbols, contributions and lines, its globals and its publics. Addresses are
/// given by the contribution they are in, and type indices by their type, as
/// both differ between equivalent layouts; sizes of output sections and stream
/// offsets are masked. Globals that differ only in the index of an equal type
/// are one.
#[derive(Debug, Default)]
pub(crate) struct PdbSummary {
    modules: BTreeMap<String, ModuleRecords>,
    globals: Vec<String>,
    /// What each public name is and where.
    publics: BTreeMap<String, BTreeSet<String>>,
}

/// Each type record of an `llvm-pdbutil dump --types`, by its index, with the
/// types that it refers to written out: a patch appends records rather than
/// share the ones that other modules use, so equal types differ in index.
fn type_texts(dump: &str) -> BTreeMap<String, String> {
    // A forward reference is shown with the definition that a reader finds for
    // it, `(= 0x1008)`, which may come later and refer back to it: write that
    // out with only the names of the definitions it needs in turn.
    let names = dump.lines().filter_map(|line| line.trim().split_once(" | LF_"));
    let names = names.map(|(index, rest)| (index.to_owned(), format!("LF_{rest}"))).collect();
    texts_with(dump, &texts_with(dump, &names))
}

/// `type_texts`, where forward references have the `definitions`.
fn texts_with(dump: &str, definitions: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let resolved =
        |line: &str| match line.split_once("(= ").and_then(|(head, rest)| Some((head, rest.split_once(')')?))) {
            Some((head, (index, tail))) if index.starts_with("0x") => {
                // (Without an index, which would be taken for another's.)
                let definition = definitions.get(index).map_or("nothing", String::as_str).replace("0x", "x");
                format!("{head}(= {definition}){tail}")
            }
            _ => line.to_owned(),
        };
    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    let mut open: Option<(String, String)> = None;
    for line in dump.lines().map(str::trim) {
        if let Some((index, rest)) = line.split_once(" | LF_") {
            texts.extend(open.take());
            open = Some((index.to_owned(), written_out(&resolved(&format!("LF_{rest}")), &texts)));
        } else if let Some((_, text)) = open.as_mut() {
            text.push_str(" | ");
            text.push_str(&written_out(&resolved(line), &texts));
        }
    }
    texts.extend(open);
    texts
}

/// `line` with each type index replaced by its type's text. Records refer
/// only to earlier ones.
fn written_out(line: &str, texts: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find("0x") {
        let end = at + 2 + rest[at + 2..].bytes().take_while(u8::is_ascii_hexdigit).count();
        out.push_str(&rest[..at]);
        match texts.get(&rest[at..end]) {
            Some(text) => out.push_str(&format!("<{text}>")),
            None => out.push_str(&rest[at..end]),
        }
        rest = &rest[end..];
    }
    out + rest
}

/// `line` with each address (`0001:0040`) replaced by what is there, and the
/// values of layout-dependent fields masked.
fn mask(line: &str, places: &Places) -> String {
    const FIELDS: &[&str] = &["end = ", "parent = ", "next = ", "offset = ", "module = ", "length = ", "rva = "];
    let bytes = line.as_bytes();
    let mut out = String::new();
    let mut at = 0;
    while at < bytes.len() {
        let rest = &line[at..];
        let digit_run = |from: usize| {
            from + rest[from..]
                .find(|c: char| !(c.is_ascii_hexdigit() || c == 'x' || c == ':'))
                .unwrap_or(rest.len() - from)
        };
        if let Some(field) = FIELDS.iter().find(|f| rest.starts_with(**f))
            && rest[field.len()..].starts_with(|c: char| c.is_ascii_digit())
        {
            out.push_str(field);
            out.push('_');
            at += digit_run(field.len());
        } else if rest.len() >= 6
            && rest.as_bytes()[..4].iter().all(u8::is_ascii_digit)
            && rest.as_bytes()[4] == b':'
            && (at == 0 || !bytes[at - 1].is_ascii_alphanumeric())
        {
            match address(rest) {
                Some((0, offset)) => out.push_str(&format!("absolute {offset}")),
                Some((section, offset)) => out.push_str(&places.label(section, offset)),
                None => out.push_str("S:O"),
            }
            at += digit_run(0);
        } else {
            let c = rest.chars().next().unwrap();
            out.push(c);
            at += c.len_utf8();
        }
    }
    out
}

/// One block of `dump -l`: `0001:00001000-00001010, line/addr entries = 3` and
/// its rows, relative to where it starts.
fn line_block(text: &str, places: &Places) -> Option<String> {
    let (range, rows) = text.split_once(", line/addr entries = ")?;
    let (section, range) = range.split_once(':')?;
    let (start, end) = range.split_once('-')?;
    let hex = |digits: &str| u32::from_str_radix(digits, 16).ok();
    let (start, end) = (hex(start)?, hex(end)?);
    let mut out = format!("{} for {:#x} bytes:", places.label(section.parse().ok()?, start), end.checked_sub(start)?);
    for row in rows.split_once(' ').map_or("", |(_, rows)| rows).split('!').map(str::trim).filter(|r| !r.is_empty()) {
        let (line, at) = row.rsplit_once(' ')?;
        out.push_str(&format!(" {}@{:#x}", line.trim(), i64::from(hex(at)?) - i64::from(start)));
    }
    Some(out)
}

pub(crate) fn pdb_summary(pdb: &Path) -> Result<PdbSummary, String> {
    let part = |part: &str| checked(Command::new("llvm-pdbutil").args(["dump", part]).arg(pdb), 120);
    summary(&dump(pdb)?, &part("--types")?, &part("--ids")?).map_err(|e| format!("{}: {e}", pdb.display()))
}

fn summary(text: &str, types: &str, ids: &str) -> Result<PdbSummary, String> {
    let places = Places::parse(text);
    let types = type_texts(types);
    let ids = type_texts(ids);
    // Items (functions, build information) are numbered apart from types,
    // and refer to them.
    let ids: BTreeMap<String, String> =
        ids.into_iter().map(|(index, text)| (index, written_out(&text, &types))).collect();
    let readable = |line: &str| {
        let items = ["inlinee", "BuildId", "FuncId"].iter().any(|word| line.contains(word));
        written_out(&mask(line, &places), if items { &ids } else { &types })
    };
    let mut summary = PdbSummary::default();
    let mut names: Vec<String> = Vec::new();
    let mut current = String::new();
    // The records of each module by their offset, which references give.
    let mut offsets: BTreeMap<(usize, usize), String> = BTreeMap::new();
    let mut references = Vec::new();
    let mut module = 0;
    // The record being read: its part, its module or, for a public, its
    // name, and its text.
    let mut record: Option<(&str, String, String)> = None;
    // The file whose lines are being read.
    let mut file = String::new();
    let flush = |summary: &mut PdbSummary, record: &mut Option<(&str, String, String)>| -> Result<(), String> {
        let Some((part, owner, text)) = record.take() else { return Ok(()) };
        match part {
            "symbols" => summary.modules.entry(owner).or_default().symbols.push(text),
            "contributions" => summary.modules.entry(owner).or_default().contributions.push(text),
            "lines" => {
                let (file, block) = text.split_once('\n').unwrap_or_default();
                let block = line_block(block, &places).ok_or_else(|| format!("unreadable lines {text}"))?;
                summary.modules.entry(owner).or_default().lines.push(format!("{file} {block}"));
            }
            "publics" => {
                summary.publics.entry(owner).or_default().insert(text);
            }
            _ => summary.globals.push(text),
        }
        Ok(())
    };
    let module_of = |line: &str| -> usize {
        line.trim_start_matches("Mod ").split(' ').next().and_then(|n| n.parse().ok()).unwrap_or(usize::MAX)
    };
    for (part, t) in parts(text) {
        if record.as_ref().is_some_and(|(open, _, _)| *open != part) {
            flush(&mut summary, &mut record)?;
        }
        let header = t.split_once(" | S_").map(|(at, rest)| (at.trim().parse::<usize>().ok(), format!("S_{rest}")));
        let header = header.map(|(at, h)| match h.split_once(" [size = ") {
            Some((kind, rest)) => {
                let rest = rest.split_once("] ").map_or("", |(_, rest)| rest);
                (at, readable(&format!("{kind} {rest}")))
            }
            None => (at, readable(&h)),
        });
        match part {
            "modules" if t.starts_with("Mod ") => {
                let mut name = quoted(t);
                while summary.modules.contains_key(&name) {
                    name.push('+');
                }
                summary.modules.insert(name.clone(), ModuleRecords::default());
                names.push(name);
            }
            "modules" if t.starts_with("Obj: ") => {
                if let Some(name) = names.last() {
                    summary.modules.get_mut(name).unwrap().object = quoted(t);
                }
            }
            "symbols" | "lines" | "inlinees" if t.starts_with("Mod ") => {
                flush(&mut summary, &mut record)?;
                module = module_of(t);
                current = names.get(module).cloned().unwrap_or_default();
            }
            "symbols" | "globals" if header.is_some() => {
                flush(&mut summary, &mut record)?;
                let (at, header) = header.unwrap();
                if part == "symbols" {
                    offsets.insert((module, at.unwrap_or(usize::MAX)), header.clone());
                }
                record = Some((part, current.clone(), header));
            }
            "symbols" | "lines" if t.starts_with("Error loading") => {}
            "contributions" if t.starts_with("SC[") => {
                flush(&mut summary, &mut record)?;
                let field = |name: &str| {
                    let value = t.split(name).nth(1).and_then(|s| s.split(',').next());
                    value.unwrap_or("").to_owned()
                };
                let module = field("mod = ").parse::<usize>().ok().and_then(|m| names.get(m).cloned());
                let section = t.split(']').next().unwrap_or("");
                // Its size, then the CRC of its section's bytes, which a
                // patch must give a re-placed object's contributions too.
                let (size, crc) = (field("size = "), field("data crc = "));
                record = Some((part, module.unwrap_or_default(), format!("{section}] {size} | crc {crc}")));
            }
            "publics" if header.is_some() => {
                flush(&mut summary, &mut record)?;
                record = Some((part, quoted(t), String::new()));
            }
            // A reference gives a record of a module by its offset.
            "globals" if t.starts_with("module = ") => {
                let field = |name: &str| t.split(name).nth(1).and_then(|s| s.split(',').next()?.parse::<usize>().ok());
                let target = (field("module = ").unwrap_or(0).wrapping_sub(1), field("offset = ").unwrap_or(0));
                if let Some((_, _, text)) = record.take() {
                    references.push((text, target));
                }
            }
            "lines" if t.contains(", line/addr entries = ") => {
                flush(&mut summary, &mut record)?;
                record = Some((part, current.clone(), format!("{file}\n{t} ")));
            }
            "lines" if t.contains(" (MD5: ") || t.contains(" (SHA") || t.contains(" (no checksum)") => {
                flush(&mut summary, &mut record)?;
                file = t.to_owned();
            }
            "lines" => match record.as_mut() {
                Some((_, _, text)) => text.push_str(&format!("{t} ")),
                None => return Err(format!("unknown line record {t}")),
            },
            "inlinees" if t.starts_with("0x") => {
                summary.modules.entry(current.clone()).or_default().lines.push(written_out(t, &ids));
            }
            "symbols" | "contributions" | "globals" | "publics" => {
                if let Some((_, _, text)) = record.as_mut() {
                    text.push_str(" | ");
                    text.push_str(&readable(t));
                }
            }
            _ => {}
        }
    }
    flush(&mut summary, &mut record)?;
    for (text, (module, offset)) in references {
        let target = offsets.get(&(module, offset)).map_or("no record", String::as_str);
        let name = names.get(module).map_or("no module", |name| base(name));
        summary.globals.push(format!("{text} -> {name}: {target}"));
    }
    for module in summary.modules.values_mut() {
        module.symbols.sort();
        module.contributions.sort();
        module.lines.sort();
    }
    summary.globals.sort();
    summary.globals.dedup();
    Ok(summary)
}

/// Whether a re-placing patch's PDB (`live`) holds the records a fresh
/// link's (`scratch`) does. What patches leave behind may stay, as for the
/// image: publics of definitions nothing uses, import
/// thunks no code calls any more (and their DLLs' modules), the modules of
/// objects that are gone (defining nothing, their contributions empty), and
/// `S_COFFGROUP`s a patch's sections no longer need. Only a patched image has
/// the jumps `S_TRAMPOLINE`s describe. The linker module's
/// contributions describe each image's own layout: the live ones must name
/// every output section the scratch ones do.
/// In a link that leaves unused code out (`collects`), the live PDB may also
/// describe sections of the inputs that a scratch link would leave out: a
/// patch keeps what unchanged objects had placed. It may miss nothing.
pub(crate) fn same_records(live: &PdbSummary, scratch: &PdbSummary, collects: bool) -> Result<(), String> {
    for (name, want) in &scratch.publics {
        let have = live.publics.get(name);
        if have != Some(want) {
            return Err(format!("the public {name} is {have:?}, not {want:?}"));
        }
    }
    if live.globals != scratch.globals {
        let gone: Vec<_> = scratch.globals.iter().filter(|g| !live.globals.contains(g)).collect();
        let extra: Vec<_> = live.globals.iter().filter(|g| !scratch.globals.contains(g)).collect();
        if !collects || !gone.is_empty() {
            return Err(format!("globals differ: missing {gone:?}, extra {extra:?}"));
        }
    }
    let contains = |big: &[String], small: &[String]| {
        let mut big = big.to_vec();
        small.iter().all(|s| big.iter().position(|b| b == s).map(|i| big.remove(i)).is_some())
    };
    let same = |name: &str, have: &ModuleRecords, want: &ModuleRecords| {
        if have.object != want.object {
            return false;
        }
        if name == "* Linker *" {
            let kept = |m: &ModuleRecords| -> Vec<String> {
                m.symbols
                    .iter()
                    .filter(|s| {
                        !["S_ENVBLOCK", "S_COFFGROUP", "S_SECTION", "S_TRAMPOLINE"].iter().any(|k| s.starts_with(k))
                    })
                    .cloned()
                    .collect()
            };
            // Sections (their numbers aside) and groups: a patched image
            // may keep a section a fresh link no longer needs (a delay-load
            // table no code uses any more).
            let groups = |m: &ModuleRecords| -> Vec<String> {
                let mut g: Vec<String> = m
                    .symbols
                    .iter()
                    .filter(|s| s.starts_with("S_COFFGROUP") || s.starts_with("S_SECTION"))
                    .map(|s| match s.split_once("section # = ") {
                        Some((head, tail)) => {
                            let tail = tail.trim_start_matches(|c: char| c.is_ascii_digit());
                            format!("{head}section # = _{tail}")
                        }
                        // Where a group starts is the layout's own.
                        None => match (s.split_once(", addr = "), s.split_once(" | characteristics")) {
                            (Some((head, _)), Some((_, tail))) => format!("{head} | characteristics{tail}"),
                            _ => s.clone(),
                        },
                    })
                    .collect();
                g.dedup();
                g
            };
            let sections = |m: &ModuleRecords| -> BTreeSet<String> {
                m.contributions.iter().map(|c| c.split(']').next().unwrap_or("").to_owned()).collect()
            };
            kept(have) == kept(want)
                && contains(&groups(have), &groups(want))
                && sections(want).is_subset(&sections(have))
        } else if name.starts_with("Import:") {
            contains(&have.symbols, &want.symbols)
        } else {
            // Zero-length contributions describe no bytes. A new output
            // section can make a scratch link add one for an unchanged
            // module, just as a retained output can leave one behind.
            // Symbols and all nonempty contributions must still agree.
            let meaningful = |module: &ModuleRecords| ModuleRecords {
                contributions: module
                    .contributions
                    .iter()
                    .filter(|c| c.split_once("] ").is_none_or(|(_, rest)| rest.split(" |").next() != Some("0")))
                    .cloned()
                    .collect(),
                ..module.clone()
            };
            let (have, want) = (meaningful(have), meaningful(want));
            have == want
                || collects
                    && contains(&have.symbols, &want.symbols)
                    && contains(&have.contributions, &want.contributions)
                    && contains(&have.lines, &want.lines)
        }
    };
    // A patch adds a module for an object it re-places under a new path,
    // and the old path's may stay (`name+` for a second module of a name):
    // any live module of the name may be the one a fresh link writes.
    let mut matched = BTreeSet::new();
    for (name, want) in &scratch.modules {
        let candidates: Vec<(&String, &ModuleRecords)> =
            (live.modules.iter()).filter(|(key, _)| base(key) == base(name) && !matched.contains(*key)).collect();
        let Some(&(_, first)) = candidates.first() else {
            return Err(format!("module {name} missing"));
        };
        let Some(&(key, _)) = candidates.iter().find(|(_, have)| same(name, have, want)) else {
            return Err(format!("module {name} differs:\nlive {first:#?}\nscratch {want:#?}"));
        };
        matched.insert(key.clone());
    }
    for (name, have) in &live.modules {
        if matched.contains(name) {
            continue;
        }
        // A gone object is re-placed as one that defines nothing: its
        // module may keep contributions, all empty.
        let empty = have
            .contributions
            .iter()
            .all(|c| c.split_once("] ").is_some_and(|(_, rest)| rest.split(" |").next() == Some("0")))
            && have.symbols.iter().all(|s| ["S_OBJNAME", "S_COMPILE3", "S_BUILDINFO"].iter().any(|k| s.starts_with(k)));
        let import = name.starts_with("Import:") || live.modules.contains_key(&format!("Import:{name}"));
        if !empty && !import {
            return Err(format!("extra module {name}: {have:#?}"));
        }
    }
    Ok(())
}

#[test]
fn empty_pdb_contributions_do_not_mask_real_record_differences() {
    let summary = |contributions: &[&str]| PdbSummary {
        modules: BTreeMap::from([(
            "unit".into(),
            ModuleRecords {
                object: "unit.obj".into(),
                contributions: contributions.iter().map(|s| (*s).into()).collect(),
                ..Default::default()
            },
        )]),
        ..Default::default()
    };
    let empty = summary(&["SC[.data] 0 | crc 0"]);
    let absent = summary(&[]);
    assert!(same_records(&empty, &absent, false).is_ok());
    assert!(same_records(&absent, &empty, false).is_ok());
    let nonempty = summary(&["SC[.data] 4 | crc 1"]);
    assert!(same_records(&nonempty, &empty, false).is_err());
    assert!(same_records(&empty, &nonempty, false).is_err());
    assert!(same_records(&nonempty, &empty, true).is_ok());
    assert!(same_records(&empty, &nonempty, true).is_err());
    assert!(same_records(&nonempty, &summary(&["SC[.data] 4 | crc 2"]), false).is_err());
}

/// A dump of an object's function and its variable, each at an offset of its section.
#[cfg(test)]
fn dumped(places: [u32; 2], records: [u32; 2], lines: u32, public: u32) -> PdbSummary {
    let [code, data] = places;
    let [function, variable] = records;
    let text = format!(
        "Modules\n====\nMod 0000 | `u.obj`:\nObj: `u.obj`:\n\
         Lines\n====\nMod 0000 | `u.obj`:\nu.c (MD5: 00)\n\
         0001:{lines:08X}-{:08X}, line/addr entries = 2\n3 {lines:08X} !  4 {:08X} !\n\
         Public Symbols\n====\n0 | S_PUB32 [size = 16] `f`\nflags = function, addr = 0001:{public:04}\n\
         Symbols\n====\nMod 0000 | `u.obj`:\n\
         4 | S_GPROC32 [size = 44] `f`\nparent = 0, end = 9, addr = 0001:{function:04}, code size = 16\n\
         48 | S_LDATA32 [size = 16] `v`\ntype = 0x0075 (unsigned), addr = 0002:{variable:04}\n\
         Section Contributions\n====\n\
         SC[.text]  | mod = 0, 0001:{code:04}, size = 16, data crc = 7, reloc crc = 0\nIMAGE_SCN_CNT_CODE\n\
         SC[.data]  | mod = 0, 0002:{data:04}, size = 4, data crc = 8, reloc crc = 0\n",
        lines + 16,
        lines + 8,
    );
    summary(&text, "", "").unwrap()
}

#[test]
fn stale_addresses_differ_and_moved_ones_do_not() {
    let scratch = dumped([64, 0], [64, 0], 64, 64);
    same_records(&dumped([256, 32], [256, 32], 256, 256), &scratch, false).unwrap();
    // What a patch that moved the function or the variable left as it was.
    for (what, live) in [
        ("a procedure", dumped([256, 32], [64, 32], 256, 256)),
        ("a variable", dumped([256, 32], [256, 0], 256, 256)),
        ("lines", dumped([256, 32], [256, 32], 64, 256)),
        ("a public", dumped([256, 32], [256, 32], 256, 64)),
    ] {
        assert!(same_records(&live, &scratch, false).is_err(), "{what}");
    }
}

#[test]
fn equal_types_have_equal_texts() {
    let texts = type_texts(
        "0x1000 | LF_MODIFIER [size = 12]\n  referent = 0x0075 (unsigned), modifiers = const\n\
         0x1001 | LF_POINTER [size = 12]\n  referent = 0x1000, mode = pointer\n\
         0x1002 | LF_MODIFIER [size = 12]\n  referent = 0x0075 (unsigned), modifiers = const\n\
         0x1003 | LF_POINTER [size = 12]\n  referent = 0x1002, mode = pointer\n\
         0x1004 | LF_POINTER [size = 12]\n  referent = 0x0075 (unsigned), mode = pointer\n",
    );
    assert_eq!(texts.len(), 5);
    let global = |index: &str| written_out(&format!("type = {index} (), addr = 0002:0384"), &texts);
    assert_eq!(global("0x1001"), global("0x1003"));
    assert_ne!(global("0x1001"), global("0x1004"));
}

#[test]
fn a_forward_reference_is_told_by_its_definition() {
    let texts = |found: &str, definition: &str, members: u32| {
        let dump = format!(
            "0x1000 | LF_STRUCTURE [size = 40] `s`\n  options: forward ref{found}, sizeof 0\n\
             {definition} | LF_STRUCTURE [size = 40] `s`\n  # members = {members}, options: has unique name, sizeof 8\n"
        );
        type_texts(&dump)["0x1000"].clone()
    };
    let one = texts(" (= 0x1008)", "0x1008", 2);
    assert_eq!(one, texts(" (= 0x1006)", "0x1006", 2));
    assert_ne!(one, texts(" (= 0x1006)", "0x1006", 1));
    assert_ne!(one, texts(" (= 0x1006)", "0x1008", 2));
    assert_ne!(one, texts("", "0x1008", 2));
}
