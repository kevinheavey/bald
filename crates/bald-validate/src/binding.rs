use crate::{Error, Locations, gc::Discarded};
use bald_validate_elf::{Elf, Symbol};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
struct Definition {
    file: usize,
    row: usize,
    strong: bool,
}

// Visit definitions in command order. A collision is a failed obligation
// even if no surviving instruction references the name.
fn select(previous: Option<Definition>, next: Definition) -> Option<Definition> {
    match previous {
        None => Some(next),
        Some(old) if old.strong && next.strong => None,
        Some(_) if next.strong => Some(next),
        other => other,
    }
}

#[derive(Default)]
pub(super) struct Bindings<'a> {
    defs: BTreeMap<&'a [u8], Definition>,
    required: BTreeSet<&'a [u8]>,
}

fn label(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

fn value(s: Symbol<'_>, locations: &Locations, file: usize) -> Result<(usize, u64), Error> {
    let loc = locations
        .get(&(file, s.section))
        .ok_or_else(|| Error::Unsupported(format!("no placement for symbol {:?}", label(s.name))))?;
    Ok((
        loc.output,
        loc.address.checked_add(s.value).ok_or_else(|| Error::Contradiction("symbol value overflow".into()))?,
    ))
}

fn local(s: &Symbol<'_>) -> bool {
    s.bind == 0 && s.kind <= 2 && !s.name.is_empty() && !s.name.starts_with(b".L")
}

impl<'a> Bindings<'a> {
    pub(super) fn add(&mut self, file: usize, obj: &Elf<'a>) -> Result<(), Error> {
        for (row, &s) in obj.symbols.iter().enumerate().skip(1) {
            if s.bind == 0 && s.kind == 4 && s.section == 0xfff1 {
                continue;
            } // STT_FILE
            if s.bind > 2 || s.vis != 0 || s.kind > 3 || s.bind != 0 && (s.kind == 3 || s.name.is_empty()) {
                return Err(Error::Unsupported(format!("symbol {row} metadata")));
            }
            if s.section == 0 {
                if s.bind == 1 {
                    self.required.insert(s.name);
                }
                continue;
            }
            let section = obj
                .sections
                .get(s.section)
                .filter(|sec| sec.flags & 2 != 0)
                .ok_or_else(|| Error::Unsupported(format!("symbol {row} outside ordinary sections")))?;
            if s.value > section.size || s.size > section.size - s.value {
                return Err(Error::Unsupported(format!("symbol {row} outside its contribution")));
            }
            if s.bind == 0 {
                continue;
            }
            let next = Definition { file, row, strong: s.bind == 1 };
            let def = select(self.defs.get(s.name).copied(), next)
                .ok_or_else(|| Error::Contradiction(format!("duplicate strong definition {:?}", label(s.name))))?;
            self.defs.insert(s.name, def);
        }
        Ok(())
    }

    pub(super) fn complete(&self, gc: bool) -> Result<(), Error> {
        if !gc && let Some(&name) = self.required.iter().find(|name| !self.defs.contains_key(**name)) {
            return Err(Error::Contradiction(format!("unresolved strong name {:?}", label(name))));
        }
        if !self.defs.contains_key(b"_start".as_slice()) {
            return Err(Error::Unsupported("expected _start".into()));
        }
        Ok(())
    }

    pub(super) fn root(&self) -> (usize, usize) {
        let d = self.defs[b"_start".as_slice()];
        (d.file, d.row)
    }

    // Reachability and field checks must use the same input symbol identity.
    pub(super) fn target(&self, file: usize, row: usize, s: Symbol<'_>) -> Result<Option<(usize, usize)>, Error> {
        if s.bind == 0 {
            return Ok((row != 0).then_some((file, row)));
        }
        match self.defs.get(s.name) {
            Some(d) => Ok(Some((d.file, d.row))),
            None if s.bind == 2 => Ok(None),
            None => Err(Error::Contradiction(format!("unresolved {:?}", label(s.name)))),
        }
    }

    pub(super) fn address(
        &self,
        objects: &[Elf<'_>],
        locations: &Locations,
        file: usize,
        row: usize,
    ) -> Result<u64, Error> {
        match self.target(file, row, objects[file].symbols[row])? {
            Some((owner, index)) => Ok(value(objects[owner].symbols[index], locations, owner)?.1),
            None => Ok(0),
        }
    }

    pub(super) fn check_symbols(
        &self,
        objects: &[Elf<'_>],
        locations: &Locations,
        out: &Elf<'_>,
        stripped: bool,
        dead: &Discarded,
    ) -> Result<(), Error> {
        let (file, row) = self.root();
        let sym = objects[file].symbols[row];
        let input = objects[file].sections[sym.section];
        if crate::family(input.name) != Some(b".text") || sym.value >= input.size {
            return Err(Error::Unsupported("entry outside input code".into()));
        }
        if out.entry != value(sym, locations, file)?.1 {
            return Err(Error::Contradiction("wrong entry address".into()));
        }
        if stripped != out.symbols.is_empty() {
            return Err(Error::Contradiction("symbol table disagrees with strip mode".into()));
        }
        if stripped {
            return Ok(());
        }

        let mut globals = BTreeMap::new();
        let mut locals = BTreeMap::new();
        for s in &out.symbols {
            if out.kind == 3
                && local(s)
                && s.name == b"_DYNAMIC"
                && s.size == 0
                && s.kind == 0
                && s.vis == 2
                && out.sections.get(s.section).is_some_and(|t| t.name == b".dynamic" && s.value == t.addr)
            {
                continue;
            }
            // The GNU driver adds a local anchor for the unwind search table.
            if local(s)
                && s.name == b"__GNU_EH_FRAME_HDR"
                && s.kind == 0
                && s.size == 0
                && out.sections.get(s.section).is_some_and(|t| t.name == b".eh_frame_hdr" && s.value == t.addr)
            {
                continue;
            }
            if local(s) {
                *locals.entry((s.name, s.kind, s.size, s.section, s.value)).or_insert(0usize) += 1;
            } else if s.bind != 0 && globals.insert(s.name, s).is_some() {
                return Err(Error::Contradiction(format!("duplicate output symbol {:?}", label(s.name))));
            }
        }
        for (&name, d) in &self.defs {
            let expected = objects[d.file].symbols[d.row];
            if dead.contains(&(d.file, expected.section)) {
                if globals.contains_key(name) {
                    return Err(Error::Contradiction(format!("discarded definition {:?}", label(name))));
                }
                continue;
            }
            let (section, address) = value(expected, locations, d.file)?;
            if !globals.get(name).is_some_and(|s| {
                (s.section, s.value, s.size, s.kind, s.bind, s.vis)
                    == (section, address, expected.size, expected.kind, expected.bind, expected.vis)
            }) {
                return Err(Error::Contradiction(format!("wrong output definition {:?}", label(name))));
            }
        }
        // Match repeated local names across files as a multiset.
        for (file, obj) in objects.iter().enumerate() {
            for &s in obj.symbols.iter().filter(|s| local(s)) {
                if dead.contains(&(file, s.section)) {
                    continue;
                }
                let (section, address) = value(s, locations, file)?;
                let count = locals
                    .get_mut(&(s.name, s.kind, s.size, section, address))
                    .filter(|n| **n > 0)
                    .ok_or_else(|| Error::Contradiction(format!("input {file}: missing local {:?}", label(s.name))))?;
                *count -= 1;
            }
        }
        if !dead.is_empty() && locals.values().any(|&count| count != 0) {
            return Err(Error::Contradiction("unexpected retained local symbol".into()));
        }
        Ok(())
    }
}

#[cfg(kani)]
#[kani::proof]
fn first_weak_or_unique_strong() {
    let (a, b, c): (bool, bool, bool) = kani::any();
    let def = |file, strong| Definition { file, row: file + 1, strong };
    let first = select(None, def(0, a)).unwrap();
    let result = select(Some(first), def(1, b)).and_then(|d| select(Some(d), def(2, c)));
    let count = u8::from(a) + u8::from(b) + u8::from(c);
    assert!(result.is_none() == (count > 1));
    if let Some(d) = result {
        let winner = if c {
            2
        } else if b {
            1
        } else {
            0
        };
        assert!(d.file == winner && d.row == winner + 1 && d.strong == (count == 1));
        kani::cover!(count == 0, "three weak definitions use the first");
        kani::cover!(c, "last strong overrides weak");
    }
    kani::cover!(result.is_none(), "multiple strong definitions rejected");
}
