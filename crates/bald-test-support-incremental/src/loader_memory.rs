use std::collections::{BTreeMap, HashMap};

/// Where an image's sections and named functions and variables are, from
/// `readelf`'s listings.
pub struct Memory<'a> {
    sections: Vec<Section<'a>>,
    /// The size and the name of what begins at an address.
    named: BTreeMap<u64, (u64, &'a str)>,
}

struct Section<'a> {
    name: &'a str,
    start: u64,
    size: u64,
    writable: bool,
    executable: bool,
}

/// What the loader writes when it relocates the image, and nothing after.
const LOADED_ONCE: [&str; 7] =
    [".dynamic", ".got", ".data.rel.ro", ".tdata", ".init_array", ".fini_array", ".preinit_array"];

fn hex(text: &str) -> u64 {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).unwrap()
}

impl<'a> Memory<'a> {
    /// `sections` is `readelf -S`'s listing, `symbols` `.symtab`'s.
    pub fn new(sections: &'a str, symbols: &'a str) -> Self {
        let mut taking = Vec::new();
        for line in sections.lines() {
            let Some((_, row)) = line.trim_start().strip_prefix('[').and_then(|row| row.split_once(']')) else {
                continue;
            };
            // The flags are left out where a section has none.
            let fields: Vec<&str> = row.split_whitespace().collect();
            if let [name, kind, start, _, size, _, flags, _, _, _] = fields[..]
                && flags.contains('A')
                // Thread-local zeros take no memory of the image.
                && !(kind == "NOBITS" && flags.contains('T'))
                && hex(size) != 0
            {
                let (writable, executable) = (flags.contains('W'), flags.contains('X'));
                taking.push(Section { name, start: hex(start), size: hex(size), writable, executable });
            }
        }
        let mut named: BTreeMap<u64, (bool, &str, u64)> = BTreeMap::new();
        for line in symbols.lines() {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if let [_, start, size, "FUNC" | "OBJECT", binding, _, section, name, ..] = fields[..]
                && section.parse::<u16>().is_ok()
                && let Some(size) = size.strip_prefix("0x").map_or_else(|| size.parse().ok(), |size| Some(hex(size)))
                && size != 0
            {
                // Of several names of one address, the first global one.
                let this = (binding == "LOCAL", name, size);
                let first = named.entry(hex(start)).or_insert(this);
                *first = this.min(*first);
            }
        }
        let named = named.into_iter().map(|(start, (_, name, size))| (start, (size, name))).collect();
        Self { sections: taking, named }
    }

    /// Names an address by the variable or function that holds it, or else
    /// by its section: where either is, is layout.
    pub fn place(&self, address: u64) -> String {
        if let Some((start, (size, name))) = self.named.range(..=address).next_back()
            && address - start < *size
        {
            return format!("{name}+{:#x}", address - start);
        }
        let holds = |section: &&Section<'_>| address.checked_sub(section.start).is_some_and(|at| at < section.size);
        self.sections.iter().find(holds).map_or_else(|| "no section".to_owned(), |section| section.name.to_owned())
    }

    /// By `readelf -l`'s listing: where a segment lets the program do more or
    /// less with a section than the section says, which variables the loader
    /// write-protects once it has relocated the image, and which sections it
    /// should but does not. That a section which is only read lies in a
    /// segment with code is layout.
    pub fn permissions(&self, segments: &str) -> Vec<String> {
        let mut view = Vec::new();
        for line in segments.lines() {
            let fields: Vec<&str> = line.split_whitespace().collect();
            let [kind @ ("LOAD" | "GNU_RELRO"), _, start, _, _, size, ref flags @ .., _] = fields[..] else {
                continue;
            };
            let (start, end) = (hex(start), hex(start) + hex(size));
            let held: Vec<_> = (self.sections.iter())
                .filter(|section| start <= section.start && section.start + section.size <= end)
                .collect();
            if kind == "GNU_RELRO" {
                // Which section a patch puts a constant table in is layout,
                // but not that nothing writes it.
                let left = (self.sections.iter())
                    .filter(|section| section.writable && LOADED_ONCE.contains(&section.name))
                    .filter(|section| section.start < start || end < section.start + section.size);
                view.extend(left.map(|section| format!("segment GNU_RELRO leaves out {}", section.name)));
                let named = self.named.range(start..end).filter(|(at, (size, _))| *at + size <= end);
                view.extend(named.map(|(_, (_, name))| format!("segment GNU_RELRO protects {name}")));
                continue;
            }
            let flags = flags.concat();
            let (writes, runs) = (flags.contains('W'), flags.contains('E'));
            let code = held.iter().any(|section| section.executable);
            for section in held {
                let name = section.name;
                match (writes, section.writable) {
                    (true, false) => view.push(format!("segment LOAD lets {name} be written")),
                    (false, true) => view.push(format!("segment LOAD keeps {name} from being written")),
                    _ => {}
                }
                match (runs, section.executable) {
                    (true, false) if !code || writes => view.push(format!("segment LOAD lets {name} be run")),
                    (false, true) => view.push(format!("segment LOAD keeps {name} from being run")),
                    _ => {}
                }
            }
        }
        view
    }
}

/// Rows of which an image may have several alike, each numbered: one too
/// many or too few is a difference.
pub fn counted(rows: Vec<String>) -> Vec<String> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    rows.into_iter()
        .map(|row| {
            let number = seen.entry(row.clone()).or_default();
            *number += 1;
            format!("{row} ({number})")
        })
        .collect()
}
